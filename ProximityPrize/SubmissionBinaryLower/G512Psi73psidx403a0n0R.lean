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
theorem G512Psi73psidx403a0n0R:JRulesB72 .d .psi 512 ⟨13216705900070920192,13216705900070920192,-25025195410026618880,3690387290815539688,8822210414197769752,-12512597705013309440,-1874461231053845016,0,296537171689680400,0,290972062260973568,-3473874591571962368,-5580062858459101758,290136225532455874,543313565274687240,193928627267759976,0⟩ 468615307763461254 6665434488152673:=by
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
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,h.cz,z0x1,z0x2,d0x3,d1x3,bzero]
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,h.cz,z0x1,z0x2,d0x3,d1x3,d2x0]
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x2,d0x3,d1x4,bzero,d1x3]
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x2,d0x4,d1x3,bzero,d0x3]
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x2,d0x4,d1x4,bzero,d0x3]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,h.pay.floor,z0x0]
     ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,uv,h.q.hi,h.cz,h.q.hL,h.q.hX,d0x1,d2x0,d1x1,bzero,z0x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[d2x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d2x2,d2x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d3x0,d1x1,bzero,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,d1x1,bzero,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,un,h.limit,d3x1,ezr,d2x0,h.cz,h.q.hL,h.q.hX,d0x1,h.q.he.1,d1x1,bzero,z0x0]
      ·linarith only[d3x0,ut,h.q.hv.1,ezr,d2x2,h.q.hc,erz,h.q.he.1,d2x0,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,erz,un,h.q.hc,h.q.he.1,h.q.hv.1,ezr,d2x0,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,d1x1,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.limit,erz,h.q.hc,h.q.he.1,h.q.hv.1,un,d2x0,h.cz,h.q.hL,h.q.hX,d0x1,ezr,d1x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d5x0,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.limit,h.q.hv.1,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d2x3,d5x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x1,erz,h.q.hc,ezr,h.q.hv.2,h.q.he.1,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,erz,h.q.hc,ezr,h.q.hr,h.q.he.1,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,ezr,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,ezr,erz,d2x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,erz,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
       ·linarith only[d2x3,d4x0,erz,re,h.q.hc,d3x0,h.q.he.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[d2x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,d3x1,d1x1,bzero,z0x0]
     ·linarith only[d2x3,h.q.hv.2,ezr,erz,h.q.hc,d2x2,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d4x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,d2x0,h.q.he.1,ezr,h.q.hc,hz.hw,d5x0,erz,h.q.hr,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hr,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,erz,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d5x1,erz,d5x0,h.q.he.1,h.q.hc,h.q.hr,ezr,d2x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.limit,ezr,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.q.hr,d3x0,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,d3x0,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,ezr,erz,d2x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.limit,h.q.he.1,h.q.hc,erz,h.q.hv.2,ezr,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[vw,vr,h.q.hv.2,d2x2,d3x0,h.q.he.1,d4x0,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d5x0,d2x1]
        ·linarith only[d2x3,h.q.hi,d3x0,ezr,h.q.hc,vr,d5x0,un,d2x0,h.cz,h.q.hL,h.q.hX,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x1,h.q.he.1,ez,h.q.hc,vr,h.q.hi,uv,d2x0,h.cz,h.q.hL,h.q.hX,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,d2x0,h.cz,h.q.hL,h.q.hX,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d2x3,uv,d2x0,h.cz,h.q.hL,h.q.hX,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,d2x3,ez,h.q.hc,h.q.hi,h.q.hv.2,d3x1,uv,d2x0,h.cz,h.q.hL,h.q.hX,d0x1,vr,d1x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d4x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,h.q.hr,h.q.he.1,ut,h.q.hc,d5x0,erz,d2x0,ezr,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hr,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,erz,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d2x3,d5x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,d3x0,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d2x3,d2x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.2,d3x0,h.q.hr,h.q.hc,erz,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.he.1,d2x3,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,d3x0,h.limit,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.he.1,d1x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[d2x3,rb,ut,vr,h.q.hv.2,h.q.hc,h.q.hi,d2x0,ez,h.cz,h.q.hL,h.q.hX,d0x1,d3x1,d1x1,bzero,z0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d1x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,d2x1,h.q.hL,h.q.hX,d0x1,d1x2,h.pay.floor,z0x0]
     ·linarith only[d1x1,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,uv,h.q.hi,rb,h.q.hL,h.q.hX,d0x1,d2x0,d1x2,bzero,z0x0]
     ·linarith only[d1x1,erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d2x0,ut,d2x3,h.q.hL,h.q.hX,d0x1,h.limit,d1x2,bzero,z0x0]
     ·linarith only[d1x1,ezr,ez,erz,h.q.hc,h.q.hi,d2x0,un,h.q.he.1,d2x3,h.q.hL,h.q.hX,d0x1,h.limit,d1x2,bzero,z0x0]
     ·linarith only[d1x1,h.q.hv.2,ezr,erz,h.q.hc,d2x2,d2x0,ut,d2x3,h.q.hL,h.q.hX,d0x1,h.q.hv.1,d1x2,bzero,z0x0]
     ·linarith only[d1x1,rb,ez,ezr,d2x0,h.q.hc,h.limit,uv,h.q.he.1,d2x3,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x2,bzero,z0x0]
     ·linarith only[d1x1,rb,ez,ezr,h.q.hv.2,h.q.hc,h.limit,un,d2x0,d2x3,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x2,bzero,z0x0]
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[d0x1,hz.hw,ezr,h.q.hc,erz,h.q.hv.2,um,bone,rb,h.q.hL,h.q.hX,d0x2,ez,d1x1,bzero,z0x0]
    ·linarith only[d0x1,hz.hw,ezr,h.q.hc,erz,h.q.hv.2,um,bone,rb,h.q.hL,h.q.hX,d0x2,ez,d1x2,bzero,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,h.pay.floor,z0x0]
     ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,uv,h.q.hi,h.cz,h.q.hL,h.q.hX,d0x1,d2x0,d1x1,bzero,z0x0]
     ·linarith only[d2x3,erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,d1x1,bzero,z0x0]
     ·linarith only[d2x3,ezr,ez,erz,h.q.hc,h.q.hi,d2x0,un,h.q.he.1,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,d1x1,bzero,z0x0]
     ·linarith only[d2x3,h.q.hv.2,ezr,erz,h.q.hc,d2x2,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
     ·linarith only[d2x3,rb,ez,ezr,d2x0,h.q.hc,h.limit,uv,h.q.he.1,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x1,bzero,z0x0]
     ·linarith only[d2x3,rb,ez,ezr,h.q.hv.2,h.q.hc,h.limit,un,d2x0,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x1,bzero,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·linarith only[rb,hz.hw,ezr,h.q.hc,erz,h.q.hv.2,um,bone,h.cz,h.q.hL,h.q.hX,d0x1,ez,d1x1,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.cz,h.q.hL,d0x1,d0x2,uk,d1x2,bzero,z0x0]
    ·linarith only[d1x1,ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.q.hL,d0x1,d0x2,uk,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d0x1,ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.q.hL,d1x1,d0x2,uk,d1x2,bzero,z0x0]
    ·linarith only[d0x1,ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.q.hL,h.q.hX,d0x2,uk,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·rcases cashZ with d2x0|d2x0|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·rcases splitGap53 h.q.hp (by decide) (127) with d5x0|d5x0
        ·exfalso;linarith only[kwz,d5x0,h.q.hv.1,ez,d0x0]
        ·rcases splitMultiple53 hb0 (by decide) (-3) with d6x0|d6x0
         ·linarith only[h.q.he.2,d2x0,ut,h.q.hc,h.q.hi,h.q.hK,h.pay.pos,d4x0,d3x0,kwz,h.q.hL,h.q.hX,d0x1,d1x1,bzero,d6x0]
         ·linarith only[d4x0,d2x0,d3x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,ut,d5x0,h.q.hL,h.q.hX,d0x1,h.q.he.2,d1x1,bzero,d6x0]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.q.hp (by decide) (127) with d6x0|d6x0
         ·exfalso;linarith only[kwz,h.q.hv.1,d6x0,ez,d0x0]
         ·rcases splitGap53 h.modT (by decide) (0) with d7x0|d7x0
          ·exfalso;linarith only[d4x0,d5x0,d7x0]
          ·rcases splitMultiple53 hb0 (by decide) (-3) with d8x0|d8x0
           ·linarith only[d3x0,h.q.he.2,d2x0,h.q.hc,h.q.hi,d7x0,h.pay.pos,bone,kwz,h.q.hL,h.q.hX,d0x1,h.q.hK,d1x1,un,d8x0]
           ·linarith only[d7x0,un,d2x0,d3x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,bone,d6x0,h.q.hL,h.q.hX,d0x1,h.q.he.2,d1x1,d8x0]
        ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
         ·exfalso;linarith only[d4x0,d6x0]
         ·rcases splitGap53 h.q.hp (by decide) (127) with d7x0|d7x0
          ·exfalso;linarith only[kwz,h.q.hv.1,ez,d7x0,d0x0]
          ·linarith only[h.q.he.2,d6x1,d7x0,d2x0,h.q.hi,h.q.hc,d5x4,bone,av,d3x0,h.q.hL,h.q.hX,d0x1,d5x0,d1x1,bzero,d0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[d4x0,ut,ez,d2x0,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,d3x0,d3x4,h.q.hL,h.q.hX,d0x1,d1x1,bzero,d0x0]
       ·rcases splitGap53 h.q.hp (by decide) (128) with d5x0|d5x0
        ·exfalso;linarith only[d3x0,d4x1,ve,d5x0,d0x0]
        ·linarith only[ez,ut,d2x0,h.q.hi,h.q.hc,d3x0,h.pay.pos,d3x4,d5x0,h.q.hL,h.q.hX,d0x1,d1x1,bzero,kz]
     ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d0x1,uk,d1x1,bzero,d2x0]
     ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d2x2,uk,d0x0,bzero,d2x1]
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
    ·linarith only[h.q.hi,d1x0,h.q.he.2,h.q.hK,h.q.hc,h.q.hv.2,h.pay.pos,bone,h.cz,h.q.hL,h.q.hX,d0x1,uv,jetCost,bzero,hg]
    ·linarith only[z0x0,d1x0,h.q.he.2,h.so,h.q.hi,h.q.hc,h.b0,h.q.hv.2,av,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,d0x1,jetCost,bzero,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d0x2,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d1x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d0x2,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.pay.pos,h.so,d2x0,h.q.he.2,d1x0,h.q.hc,h.b0,hg,h.q.hv.2,bone,h.cz,d0x1,h.q.hX,d0x2,um,jetCost,bzero,d0x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·rcases step53 k (256) with d6x0|d6x0
         ·linarith only[h.pay.pos,her,cm,d6x0,ef,h.q.hi,d3x0,d4x0,d1x0,h.b0,d5x0,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,z0x0]
         ·linarith only[h.pay.pos,her,d1x0,d6x0,h.q.hi,d3x0,d4x0,cm,h.q.he.2,d5x0,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,d0x0]
        ·rcases step53 k (256) with d6x0|d6x0
         ·linarith only[d5x0,bone,her,un,d6x0,ef,h.b0,d3x0,cm,d1x0,z0x0,h.pay.pos,h.cz,d0x1,h.q.hX,d0x2,jetCost,h.q.hi]
         ·linarith only[d5x0,her,d1x0,d6x0,h.q.hi,d3x0,h.q.he.2,cm,bone,un,h.pay.pos,h.cz,d0x1,h.q.hX,d0x2,jetCost,d0x0]
       ·rcases splitGap53 h.q.hp (by decide) (256) with d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0,hw,d4x2,hg,h.q.he.2]
        ·linarith only[cm,h.so,d1x0,h.q.he.2,d5x0,d3x0,h.b0,h.q.hi,bone,um,h.cz,d0x1,h.q.hX,d0x2,h.pay.pos,jetCost,bzero,d0x0]
      ·linarith only[d3x0,h.so,d1x0,h.q.hi,d3x1,h.pay.pos,h.q.ha,h.b0,h.q.he.2,d2x0,av,bone,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,d0x0]
      ·linarith only[d2x0,d3x1,h.q.he.2,d1x0,d0x0,h.so,h.b0,av,h.q.hi,h.pay.pos,bone,un,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,d3x0]
      ·linarith only[av,d0x0,h.q.he.2,d1x0,d3x1,d2x0,h.b0,h.so,h.q.hi,h.pay.pos,bone,un,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,d3x0]
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.pay.pos,h.so,d2x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,hg,h.q.hv.2,uv,d1x4,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,d0x0]
     ·rcases step53 r (513) with d3x0|d3x0
      ·exfalso;linarith only[d2x0,d1x3,d1x1,hg,d3x0,d0x0]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases splitGap53 h.q.hp (by decide) (256) with d5x0|d5x0
        ·exfalso;linarith only[d5x0,h.q.he.2,d3x0]
        ·rcases step53 k (258) with d6x0|d6x0
         ·exfalso;linarith only[ie,d1x3,h.q.hi,d6x0,d5x0,d1x0,z0x0]
         ·linarith only[h.q.he.2,cm,h.pay.pos,ie,d6x0,d4x0,d5x0,h.q.hi,uv,d1x4,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,d0x0]
       ·linarith only[d4x0,h.so,d1x0,h.q.hi,d4x1,h.q.he.2,d1x1,h.b0,h.pay.pos,d2x0,uv,d1x4,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,d0x0]
       ·linarith only[d2x0,d4x1,h.q.hv.2,d1x1,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pos,uv,d1x4,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,d4x0]
       ·linarith only[d0x0,h.so,h.q.he.2,h.q.hi,d4x1,d2x0,h.b0,av,d1x1,h.pay.pos,d1x4,d1x0,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,d4x0]
   ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,gr,av,cm,h.q.hi,uv,bone,h.cz,h.q.hL,h.q.hX,d0x1,jetCost,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,bone,cm,uv,h.q.hi,h.cz,h.q.hL,h.q.hX,d0x1,jetCost,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,uv,cm,h.q.hi,bone,h.cz,h.q.hL,h.q.hX,d0x1,jetCost,bzero,z0x0]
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
    ·linarith only[hk,h.q.hv.2,h.so,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,bone,un,h.cz,d1x0,hX,d0x1,hg,lmu,bzero,d1x1]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,h.cz,d1x0,hX,d0x1,hg,lmu,bzero,d1x1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.hv.2,h.so,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,bone,un,h.cz,d1x0,d1x3,d0x3,hg,xmu,bzero,wax1]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,h.cz,d1x0,d1x3,d0x3,hg,xmu,bzero,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.hv.2,h.so,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,bone,un,h.cz,d1x3,d2x0,xmu,d0x3,hg,lmu,bzero]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,h.cz,d1x3,d2x0,xmu,d0x3,hg,lmu,bzero]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.hv.2,h.so,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pos,bone,un,h.cz,rv,d1x2,d0x2,xmu,hg,lmu,bzero]
    ·have d3x0:=d2x0
     have d4x0:=d2x0
     rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
     ·rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d5x0,d2x0,g0x0,h.b0,h.q.he.2,h.pay.pos,bone,h.cz,wax1,d1x2,d0x2,wax0,d6x0,um,cm,bzero]
      ·have d7x0:=d6x0
       have d7x1:=d6x1
       have d8x0:=d6x0
       have d8x1:=d6x1
       rcases splitGap53 h.modT (by decide) (0) with d9x0|d9x0
       ·rcases h.fix with d10x0|⟨d10x0,d10x1,d10x2⟩
        ·rcases step53 k (0) with d11x0|d11x0
         ·rcases step53 i (0) with d12x0|d12x0
          ·linarith only[re,h.b0,h.q.he.1,d12x0,g0x0,hk,h.so,h.pay.pos,d11x0,ut,h.cz,wax1,d1x2,d0x2,wax0,d10x0,cm,bzero]
          ·linarith only[h.so,re,d10x0,ie,g0x0,h.b0,hk,h.pay.pos,ut,h.cz,wax1,d1x2,d0x2,wax0,d12x0,h.q.he.2,cm,bzero]
         ·linarith only[hk,d5x0,ue,g0x0,h.q.hi,h.pay.pos,h.q.he.2,h.cz,wax1,d1x2,d0x2,wax0,d11x0,d10x0,cm,bzero]
        ·rcases h.cash67 with d11x0|⟨d11x0,d11x1⟩
         ·exfalso;linarith only[d11x0,d10x0]
         ·rcases splitGap53 h.q.hp (by decide) (0) with d12x0|d12x0
          ·linarith only[hk,d12x0,h.q.he.2,g0x0,uv,d11x1,d9x0,av,h.cz,wax1,d1x2,d0x2,wax0,d10x0,uk,ur,cm,bzero]
          ·linarith only[h.so,d5x0,um,d9x0,g0x0,h.b0,hk,h.pay.pos,h.q.he.2,h.cz,wax1,d1x2,d0x2,wax0,h.q.hi,d12x0,cm,bzero]
       ·rcases step53 k (0) with d10x0|d10x0
        ·rcases step53 i (0) with d11x0|d11x0
         ·linarith only[re,d5x0,hk,g0x0,h.b0,h.so,d11x0,h.pay.pos,bone,un,h.cz,wax1,d1x2,d0x2,wax0,d9x0,d10x0,cm]
         ·linarith only[h.so,re,ie,g0x0,h.b0,hk,h.pay.pos,d11x0,un,h.cz,wax1,d1x2,d0x2,wax0,d9x0,bone,cm,h.q.he.2]
        ·linarith only[hk,re,bone,d5x0,g0x0,h.q.hi,h.pay.pos,d10x0,un,h.cz,wax1,d1x2,d0x2,wax0,d9x0,h.q.he.2,cm]
     ·have vr:=hv d5x0
      rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pos,uv,d5x4,h.cz,wax1,d1x2,d0x2,wax0,d6x0,cm,bzero]
      ·have d7x0:=d6x0
       have d7x1:=d6x1
       have d8x0:=d6x0
       have d8x1:=d6x1
       rcases splitGap53 h.q.hp (by decide) (0) with d9x0|d9x0
       ·exfalso;linarith only[vr,h.q.he.2,d9x0]
       ·rcases step53 k (2) with d10x0|d10x0
        ·exfalso;linarith only[d5x3,d9x0,d10x0,h.q.hi,ie,hk,d5x0]
        ·linarith only[d9x0,h.q.he.2,g0x0,hk,d5x0,h.pay.pos,d5x4,h.q.hi,h.cz,wax1,d1x2,d0x2,wax0,d10x0,ut,cm,bzero]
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
    ·linarith only[hk,h.q.hv.2,h.so,h.q.hi,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pos,bone,un,h.cz,y2,hX,hL,lmu3,y3,d1x0,bzero,g0x0]
    ·linarith only[cm,hk,h.q.hv.2,d1x0,d0x0,h.so,h.b0,un,h.q.he.2,h.q.hi,bone,h.cz,y2,h.pay.pos,rv,xmu3,av,y3,lmu3,bzero,g0x0]
   ·rcases nu2 with d1x0|d1x0
    ·linarith only[cm,hk,h.q.hv.2,d0x0,d1x0,h.so,h.b0,un,h.q.he.2,h.q.hi,bone,h.cz,xmu3,h.pay.pos,lmu2,y2,av,y3,lmu3,bzero,g0x0]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.he.2,h.b0,cm,h.pay.pos,uv,bone,h.cz,y2,rv,xmu3,lmu3,ue,y3,d1x0,bzero,g0x0]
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
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases step53 r (511) with d5x0|d5x0
       ·exfalso;linarith only[h.so,h.q.hv.1,h.q.hv.2,h.b0,h.q.ha,hg,d5x0,high.eq,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (255) with d6x0|d6x0
        ·exfalso;linarith only[d6x0,h.q.he.2,d5x0]
        ·exfalso;linarith only[h.q.hv.1,h.so,ie,h.b0,d6x0,hw,h.q.hv.2,wax0]
      ·exfalso;linarith only[h.b0,h.q.hv.1,h.so,d4x2,hg,h.q.hv.2,high.eq,hw,wax0]
     ·rcases step53 r (511) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.q.ha,hg,high.eq,h.so,d4x0,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (255) with d5x0|d5x0
       ·exfalso;linarith only[d4x0,d5x0,h.q.he.2]
       ·exfalso;linarith only[h.q.hv.1,ie,h.b0,d5x0,hw,h.q.hv.2,h.so,wax0]
    ·exfalso;linarith only[d2x3,d2x1,hg,high.eq,hw,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    obtain ⟨d1x0,d1x1⟩:=jetCell
    rcases fresh73 with d2x0|⟨d2x0,d2x1⟩|d2x0
    ·exfalso;linarith only[d2x0,wax0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (229) with d6x0|d6x0
        ·exfalso;linarith only[d6x0,high.eq,h.q.he.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,h.q.hv.2,wax0]
        ·linarith only[h.pay.pos,la,high.eq,d6x0,d5x0,wax0,h.q.hc,h.b0,d3x0,h.q.he.2,hg,av,d4x0,h.cz,h.q.hL,h.q.hX,d2x1,bzero,d1x1]
       ·rcases step53 r (462) with d6x0|d6x0
        ·linarith only[h.q.he.2,high.eq,h.so,d5x2,h.q.hv.2,h.q.hc,d6x0,h.pay.pos,hg,h.b0,um,d4x0,h.cz,h.q.hL,h.q.hX,d2x1,wax0,bzero,d1x1]
        ·linarith only[d6x0,h.q.hi,d5x1,wax0,g0x0,h.b0,uv,h.so,cm,d4x0,h.cz,h.q.hL,h.q.hX,d2x1,h.pay.pos,h.q.he.2,bzero,d1x1]
      ·rcases splitGap53 h.q.hp (by decide) (229) with d5x0|d5x0
       ·exfalso;linarith only[high.eq,h.q.he.2,h.q.ha,h.so,h.b0,hg,h.q.hv.2,d5x0,wax0,h.q.hv.1]
       ·linarith only[d4x0,la,high.eq,d5x0,h.q.ha,wax0,h.q.hc,h.b0,d3x0,h.q.he.2,hg,un,h.pay.pos,h.cz,h.q.hL,h.q.hX,d2x1,bone,d1x1]
     ·rcases splitGap53 h.q.hp (by decide) (230) with d4x0|d4x0
      ·exfalso;linarith only[high.eq,d4x0,d3x1,d3x3,h.q.he.2,hg,wax0]
      ·linarith only[d3x0,high.eq,h.q.hi,ie,wax0,g0x0,d4x0,h.pay.pos,uv,d3x4,h.cz,h.q.hL,h.q.hX,d2x1,d3x1,cm,bzero,d1x1]
    ·exfalso;linarith only[wax0,d2x0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    linarith only[h.b0,high.eq,h.so,h.q.hv.2,h.q.hi,h.q.hc,h.q.he.2,h.pay.pos,d1x3,av,bone,un,h.cz,wax1,wax2,d0x3,hg,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (178) with d5x0|d5x0
       ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,d5x0,wax0]
       ·linarith only[cm,high.eq,d5x0,la,d4x0,d2x0,h.q.hc,h.q.hi,h.b0,h.pay.pos,h.q.he.2,d3x0,h.cz,h.q.hL,wax1,d0x2,d1x2,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (179) with d5x0|d5x0
       ·exfalso;linarith only[h.q.hv.1,h.so,h.q.hv.2,d4x2,high.eq,d5x0,hg,h.q.he.2,h.b0,wax0]
       ·linarith only[h.pay.pos,d5x0,h.q.he.2,h.b0,g0x0,h.so,d3x0,h.q.hi,um,d2x0,h.cz,h.q.hL,wax1,d0x2,cm,d1x2,bzero,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (178) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.2,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,d4x0,h.q.hv.1,wax0]
      ·linarith only[cm,high.eq,d4x0,bone,h.q.he.2,d2x0,h.q.hc,h.q.hi,h.b0,d3x0,un,h.pay.pos,h.cz,h.q.hL,wax1,d0x2,d1x2,la,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
     ·exfalso;linarith only[d2x1,high.eq,d2x3,h.q.he.2,hg,d3x0,wax0]
     ·linarith only[ie,h.pay.floor,cm,g0x0,d3x0,h.q.hi,uv,h.q.hv.2,high.eq,d2x4,h.cz,h.q.hL,wax1,d0x2,d2x1,d1x2,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,_⟩:=jetCell
    rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·linarith only[d2x1,av,h.q.hv.2,high.w2,lm,g0x0,h.q.he.2,cm,high.eq,bone,h.cz,wax1,h.q.hX,d0x2,uv,d1x2,h.pay.floor,wax0]
    ·rcases step53 p (1653) with d3x0|d3x0
     ·linarith only[d2x3,d2x2,h.q.he.2,h.q.hv.1,high.eq,g0x0,cm,ie,d2x0,ut,h.cz,wax1,h.q.hX,d0x2,d3x0,d1x2,bzero,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 k (426) with d5x0|d5x0
       ·linarith only[d5x0,lm,high.w2,h.q.hv.2,h.q.he.2,g0x0,cm,d3x0,high.eq,av,d2x0,h.cz,wax1,h.q.hX,d0x2,d1x2,bzero,wax0]
       ·linarith only[d2x3,d4x0,d2x2,d5x0,h.q.ha,high.eq,g0x0,cm,h.q.he.2,d2x0,ut,h.cz,wax1,h.q.hX,d0x2,d1x2,bzero,wax0]
      ·linarith only[d2x3,d4x0,cm,high.eq,high.w2,h.q.hv.2,g0x0,h.q.he.2,uv,d2x0,h.cz,wax1,h.q.hX,d0x2,d4x1,d1x2,bzero,wax0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[d2x3,cm,h.q.ha,lm,g0x0,h.q.he.2,d2x1,d3x0,d2x0,ut,h.cz,wax1,h.q.hX,d0x2,high.eq,d1x2,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d2x2,high.w2,h.q.he.2,d3x0,d3x1]
    ·linarith only[d2x3,d2x2,h.q.he.2,high.eq,lm,g0x0,d2x1,cm,d2x0,ut,h.cz,wax1,h.q.hX,d0x2,ie,d1x2,bzero,wax0]
    ·linarith only[d2x3,h.q.he.2,cm,d2x1,high.eq,g0x0,d2x2,lm,d2x0,ut,h.cz,wax1,h.q.hX,d0x2,ie,d1x2,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,av,h.q.hv.2,high.w2,h.q.he.2,g0x0,lm,cm,high.eq,bone,h.cz,h.q.hL,h.q.hX,d0x1,uv,d1x1,h.pay.floor,wax0]
     ·linarith only[d2x3,high.eq,h.q.he.2,h.q.hv.1,d2x2,g0x0,cm,ie,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,high.w2,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hv.2,cm,high.w5,high.w2,g0x0,h.q.he.2,h.q.hi,uv,d2x0,h.cz,h.q.hL,h.q.hX,d0x1,high.eq,d1x1,bzero,wax0]
     ·linarith only[d2x3,d2x2,h.q.he.2,high.eq,lm,g0x0,d2x1,cm,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,ie,d1x1,bzero,wax0]
     ·linarith only[d2x3,d2x2,cm,d2x1,h.q.he.2,g0x0,high.eq,lm,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,ie,d1x1,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     linarith only[ge8,h.pay.floor,lm,bone,h.q.hv.2,g0x0,h.q.he.2,cm,high.w2,av,high.eq,h.cz,h.q.hL,h.q.hX,d0x1,uv,d1x1,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.hv.2,g0x1,h.q.hi,d0x0,h.b0,h.q.he.2,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.hv.2,h.b0,h.pay.pos,g0x0,h.q.he.2,bone,un,h.cz,d0x1,h.q.hX,y2,y3,bzero,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,g0x1,h.q.hv.2,high.w2,lm,av,h.q.he.2,g0x0,high.eq,bone,h.cz,h.q.hL,h.q.hX,y2,uv,y3,h.pay.floor,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,h.q.he.2,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 a (0) with d4x0|d4x0
       ·linarith only[d1x3,lm,g0x1,d4x0,high.eq,av,d1x2,g0x0,d2x0,d1x0,un,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,d0x0]
       ·rcases step53 p (798) with d5x0|d5x0
        ·linarith only[d1x3,h.q.he.2,h.q.hv.1,g0x1,high.eq,h.q.hv.2,d1x1,g0x0,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,d5x0,y3,bzero,d0x0]
        ·rcases step53 k (725) with d6x0|d6x0
         ·linarith only[high.eq,h.q.hv.2,g0x1,g0x0,d5x0,d6x0,d4x0,d1x2,d1x1,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,d0x0]
         ·linarith only[d1x3,high.eq,d1x2,g0x1,d6x0,d3x0,d4x0,h.q.he.2,g0x0,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,d0x0]
      ·rcases splitGap53 h.q.hp (by decide) (341) with d4x0|d4x0
       ·exfalso;linarith only[d4x0,high.w2,d3x1,high.eq,d3x0,h.q.hv.2,g0x0,h.q.he.2]
       ·linarith only[d1x3,ie,g0x1,high.eq,h.q.he.2,h.q.hi,g0x0,d4x0,uv,d1x0,h.cz,h.q.hL,h.q.hX,y2,d3x1,y3,bzero,d0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 i (0) with d3x0|d3x0
      ·rcases step53 k (725) with d4x0|d4x0
       ·exfalso;linarith only[g0x0,d2x0,lm,d3x0,d1x1,d4x0,high.eq,d0x0]
       ·linarith only[d1x3,g0x1,high.eq,h.q.ha,d4x0,h.q.hi,d2x0,h.q.he.2,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,g0x0,y3,bzero,lm]
      ·exfalso;linarith only[d3x0,h.q.he.2,d1x1,d2x0]
     ·exfalso;linarith only[d1x2,h.q.hi,high.w2,h.q.he.2,d2x0,d2x1]
    ·linarith only[d1x3,d1x2,h.q.he.2,high.eq,lm,d1x1,g0x1,g0x0,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,ie,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,d1x1,high.eq,h.q.he.2,d1x2,lm,d1x0,ut,h.cz,h.q.hL,h.q.hX,y2,ie,y3,bzero,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.hv.2,d0x0,h.q.hi,high.eq,h.b0,h.q.he.2,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,g0x0]
   ·linarith only[h.pay.pos,g0x0,h.q.hi,av,high.eq,high.w2,h.b0,h.q.he.2,cm,bone,uv,h.cz,d0x1,d0x2,y2,h.so,y3,bzero,d0x0]
   ·linarith only[d0x0,g0x0,h.q.hv.2,lm,h.q.he.2,high.eq,h.pay.floor,av,cm,high.w2,bone,h.cz,h.q.hL,h.q.hX,y2,uv,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,high.w2,g0x1,h.q.hv.2,h.b0,h.q.he.2,h.so,h.pay.pos,h.q.hi,bone,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,g0x0]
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
theorem G32Psi73psiex199a0n0sbL:JRulesB72 .e .psi 32 ⟨2424145445351126966355003038149760,2424145445351126966355003038149760,-2887678510194728286262914332259904,754361603010239140050815990233120,1594745596447080304967723745498240,-2349107199457319445018539735731360,-503361465835491441008143059240640,0,153552809189033244147565347026420,4698214398914638890037079471462720,46419324929874438049857172344640,-545692065305794431979790343128800,-938382191216938801114240638035605,0,115638684278828320073300399120005,0,7518751124500212343246794034345⟩ 49908020064139230938733315280090 27177643399072056024854500891485:=by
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
     ·linarith only[d2x0,z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,h.q.hv.1,z0x1,z0x3,d0x3,d1x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x3,d0x3,d1x3,d2x0]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[d2x0,z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,h.q.hv.1,z0x1,z0x3,d0x3,d1x4,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x3,d1x4]
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[d2x0,z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,h.q.hv.1,z0x1,z0x3,d0x4,d1x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x3]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[d2x0,z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,h.q.hv.1,z0x1,z0x3,d0x4,d1x4,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x4]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d2x0,d4x0]
       ·linarith only[h.q.hv.1,h.so,h.limit,h.q.hv.2,h.q.hc,h.b0,d4x1,h.pay.pos,d2x0,ut,h.q.hL,z0x1,d0x1,d3x0,d1x1,bzero,z0x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d5x0,d4x1]
        ·linarith only[d4x3,ezr,h.q.hv.1,erz,h.q.hc,hz.hw,d4x2,d2x0,un,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.he.1,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
        ·linarith only[h.limit,h.q.hv.2,h.q.hv.1,h.q.hc,ezr,erz,d5x1,d2x0,h.q.hr,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.q.he.1,d4x2,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.1,ezr,h.limit,h.q.hc,h.q.he.1,erz,d2x0,un,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.1,ezr,h.limit,h.q.hc,h.q.he.1,erz,d2x0,un,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d4x1,d5x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d4x1,d6x0]
         ·linarith only[d4x3,h.q.hr,d2x0,h.q.hc,ezr,erz,un,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,hz.hw,h.limit,h.q.hr,ut,h.q.hc,h.q.hv.2,erz,d2x0,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x1,h.q.hv.2,h.q.he.1,h.q.hc,erz,h.q.hv.1,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,d4x3,h.q.hr,h.q.hc,erz,h.q.hv.1,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.limit,h.q.hr,h.q.hc,erz,h.q.hv.1,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d4x3,d5x0,ez,d3x0,h.q.hc,h.q.hv.2,d4x2,d2x0,ut,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
       ·linarith only[d4x3,h.q.hv.2,ez,h.q.hv.1,h.q.hc,erz,d4x2,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d4x1,d5x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.alignedZero73 d4x0 d4x1 with ⟨d7x0,alignedPay⟩|⟨⟨d7x0,d7x1⟩,alignedPay⟩|⟨d7x0,alignedPay⟩|⟨d7x0,alignedPay⟩|⟨d7x0,alignedPay⟩
          ·rcases alignedPay with d8x0|d8x0
           ·linarith only[d4x3,erz,re,d8x0,h.q.hc,ezr,d6x0,d3x0,d2x0,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
           ·linarith only[h.limit,d8x0,h.q.he.1,h.q.hv.1,h.q.hc,d2x0,h.q.hr,erz,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
          ·rcases alignedPay with d8x0|⟨d8x0,d8x1⟩
           ·linarith only[d4x3,d8x0,d3x0,erz,h.q.hv.1,h.q.hc,ezr,d2x0,un,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
           ·linarith only[erz,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,ezr,d8x1,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
          ·linarith only[d4x3,d7x0,ez,hz.hw,h.q.hc,erz,h.q.hv.2,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
          ·rcases alignedPay with d8x0|d8x0
           ·linarith only[d4x3,erz,h.q.hv.1,h.q.hr,h.q.hc,ezr,d3x0,d2x0,un,h.q.hL,z0x1,d0x1,d8x0,d1x1,bzero,z0x0]
           ·linarith only[d8x0,hz.hw,ez,h.q.hv.2,h.q.hc,erz,h.limit,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
          ·rcases alignedPay with d8x0|d8x0
           ·linarith only[d4x3,erz,d2x0,un,h.q.hc,h.q.hv.1,d3x0,ezr,h.q.hr,h.q.hL,z0x1,d0x1,d8x0,d1x1,bzero,z0x0]
           ·linarith only[d8x0,hz.hw,h.q.hv.2,h.q.hc,erz,h.limit,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,ez,d1x1,bzero,z0x0]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          exfalso;linarith only[vw,h.q.he.1,d3x0,d6x0,vr,d4x2,h.q.hv.2,z0x0]
        ·linarith only[d4x3,ez,h.q.hv.2,d3x0,h.q.hc,d4x2,d5x0,erz,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d4x1,d5x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.alignedZero73 d4x0 d4x1 with ⟨d7x0,alignedPay⟩|⟨⟨d7x0,d7x1⟩,alignedPay⟩|⟨d7x0,alignedPay⟩|⟨d7x0,alignedPay⟩|⟨d7x0,alignedPay⟩
          ·rcases alignedPay with d8x0|d8x0
           ·linarith only[d4x3,erz,d8x0,d6x0,h.q.hc,d2x0,re,d3x0,ezr,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
           ·linarith only[h.limit,d8x0,ut,h.q.hc,d2x0,h.q.hr,erz,h.q.hv.1,h.q.he.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
          ·rcases alignedPay with d8x0|⟨d8x0,d8x1⟩
           ·linarith only[d4x3,erz,h.q.hr,re,h.q.hc,ezr,d3x0,d2x0,un,h.q.hL,z0x1,d0x1,d8x0,d1x1,bzero,z0x0]
           ·linarith only[d8x1,h.q.hr,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hv.2,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
          ·linarith only[d4x3,d7x0,ez,h.q.hc,erz,h.q.hv.2,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,hz.hw,d1x1,bzero,z0x0]
          ·rcases alignedPay with d8x0|d8x0
           ·linarith only[d4x3,erz,h.q.hv.1,h.q.hr,h.q.hc,ezr,d3x0,d2x0,un,h.q.hL,z0x1,d0x1,d8x0,d1x1,bzero,z0x0]
           ·linarith only[h.limit,d8x0,ez,h.q.hc,erz,h.q.hv.2,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,hz.hw,d1x1,bzero,z0x0]
          ·rcases alignedPay with d8x0|d8x0
           ·linarith only[d4x3,erz,h.q.hv.1,h.q.hr,h.q.hc,ezr,d3x0,d2x0,un,h.q.hL,z0x1,d0x1,d8x0,d1x1,bzero,z0x0]
           ·linarith only[h.limit,d8x0,ez,h.q.hc,erz,h.q.hv.2,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,hz.hw,d1x1,bzero,z0x0]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          exfalso;linarith only[h.q.he.1,d3x0,d6x0,vr,vw,d4x2,h.q.hv.2,z0x0]
        ·linarith only[d4x3,ez,h.q.hv.2,d3x0,h.q.hc,erz,d5x0,d4x2,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
      ·exfalso;linarith only[d2x0,d3x0]
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d2x0,d4x0]
       ·linarith only[d3x0,h.limit,ez,ezr,d2x0,h.q.hc,d4x1,un,h.q.he.2,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d4x1,d5x0]
        ·linarith only[d4x3,ezr,h.q.hv.1,erz,h.q.hc,hz.hw,d4x2,d2x0,un,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.he.1,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
        ·linarith only[d5x0,un,erz,h.q.hc,ezr,h.limit,h.q.hv.2,d2x0,h.q.hr,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.q.he.1,d4x2,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,d2x0,h.q.hc,h.q.he.1,erz,h.q.hv.1,ezr,h.q.hv.2,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
        ·linarith only[d5x0,d2x0,ezr,h.limit,h.q.hv.2,h.q.hc,h.q.he.1,erz,h.q.hr,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d4x1,d5x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d4x1,d6x0]
         ·rcases h.zero67 with d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d7x0,d2x0]
          ·exfalso;linarith only[d7x0,d4x1]
          ·linarith only[d4x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d7x0,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
          ·linarith only[d4x3,d7x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
          ·linarith only[d4x3,d7x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d4x3,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.he.1,d4x3,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.hr,ez,h.q.hc,h.q.he.1,h.q.hv.1,d2x0,ut,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x1,erz,ez,h.q.hc,h.q.he.1,h.q.hr,h.q.hv.1,d2x0,h.q.hL,z0x1,d0x1,ut,d1x1,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.he.1,d4x3,h.q.hc,h.q.hv.1,h.q.hv.2,ezr,d2x0,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,ut,h.limit,h.q.hv.1,d2x0,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.limit,erz,h.q.hc,ut,h.q.hv.2,h.q.hv.1,d2x0,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
        ·linarith only[d4x3,d5x0,ez,erz,h.q.hc,h.q.hi,d2x0,h.q.he.2,re,h.q.hL,z0x1,d0x1,ezr,d1x1,bzero,z0x0]
       ·linarith only[d4x3,h.q.hv.2,ez,h.q.hv.1,h.q.hc,erz,d4x2,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
       ·rcases h.alignedZero73 d4x0 d4x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d4x3,hz.hw,ut,h.q.he.1,h.q.hc,d5x0,h.q.hr,d2x0,erz,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hv.2,h.q.hr,erz,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d6x0,d5x1,h.q.hr,d5x0,erz,h.q.hc,ezr,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
         ·linarith only[h.q.hv.2,d6x1,h.limit,h.q.hr,erz,h.q.hc,ezr,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·linarith only[d4x3,d5x0,ez,hz.hw,h.q.hc,erz,h.q.hv.2,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d4x3,d5x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,hz.hw,ez,h.q.hv.2,h.q.hc,erz,h.limit,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d4x3,d5x0,d2x0,h.q.hv.1,h.q.hc,h.q.he.1,erz,ezr,h.q.hr,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,hz.hw,h.q.hv.2,h.q.hc,erz,h.limit,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,ez,d1x1,bzero,z0x0]
       ·rcases h.alignedZero73 d4x0 d4x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d4x3,hz.hw,ut,h.q.he.1,h.q.hc,d5x0,h.q.hr,d2x0,erz,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hv.2,h.q.hr,erz,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d4x3,d5x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x1,h.limit,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d4x3,d5x0,ez,h.q.hc,erz,h.q.hv.2,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,hz.hw,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d4x3,d5x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hc,erz,h.q.hv.2,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,hz.hw,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d4x3,d5x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hc,erz,h.q.hv.2,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,hz.hw,d1x1,bzero,z0x0]
     ·linarith only[d2x2,hz.hw,re,az,ez,h.q.hc,bone,ezr,h.pay.pos,erz,un,h.q.hL,z0x1,d0x1,d1x1,z0x0]
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d2x0,d4x0]
       ·linarith only[h.q.hv.1,h.so,h.limit,h.q.hv.2,h.q.hc,h.b0,d4x1,h.pay.pos,d2x0,ut,h.q.hL,z0x1,d0x1,d3x0,d1x2,bzero,z0x0]
       ·linarith only[erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d2x0,ut,d4x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
       ·linarith only[d3x0,h.q.hv.1,h.q.hc,ezr,erz,ez,d2x0,un,d4x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
       ·linarith only[h.q.hv.2,ez,h.q.hv.1,h.q.hc,erz,d4x2,d2x0,ut,d4x3,h.q.hL,z0x1,d0x1,h.q.hr,d1x2,bzero,z0x0]
       ·linarith only[h.limit,ez,d3x0,h.q.hc,ezr,d2x0,erz,h.q.hv.1,un,d4x3,h.q.hL,z0x1,d0x1,d1x2,bzero,z0x0]
       ·linarith only[ez,h.limit,h.q.hv.1,h.q.hc,ezr,d3x0,erz,d2x0,d4x3,h.q.hL,z0x1,d0x1,un,d1x2,bzero,z0x0]
      ·exfalso;linarith only[d2x0,d3x0]
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d2x0,d4x0]
       ·linarith only[h.limit,ez,ezr,d2x0,h.q.hc,d4x1,un,h.q.he.2,d3x0,h.q.hL,z0x1,d0x1,h.q.hi,d1x2,bzero,z0x0]
       ·linarith only[erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d2x0,ut,d4x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
       ·linarith only[h.q.he.2,ez,erz,h.q.hc,h.q.hv.1,d2x0,ezr,un,d4x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
       ·linarith only[h.q.hv.2,ez,h.q.hv.1,h.q.hc,erz,d4x2,d2x0,ut,d4x3,h.q.hL,z0x1,d0x1,h.q.hr,d1x2,bzero,z0x0]
       ·linarith only[d3x0,ez,h.q.hv.1,h.q.hc,erz,ezr,d2x0,re,d4x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
       ·linarith only[d3x0,ez,h.q.hv.1,h.q.hc,ezr,erz,d2x0,un,d4x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
     ·linarith only[hz.hw,re,az,ez,h.q.hc,bone,ezr,h.pay.pos,erz,un,d2x2,h.q.hL,z0x1,d0x1,d1x2,z0x0]
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hr,ut,erz,h.pay.floor,h.q.hc,av,re,d2x0,h.q.hv.1,h.pay.pos,h.q.hL,z0x1,d0x2,d1x1,bzero,z0x0]
     ·linarith only[hz.hw,re,az,ez,h.q.hc,bone,ezr,h.pay.pos,erz,un,d2x2,h.q.hL,z0x1,d0x2,d1x1,z0x0]
    ·linarith only[h.q.hr,ezr,erz,h.pay.floor,h.q.hc,av,re,bone,h.q.hv.1,h.pay.pos,h.q.hL,z0x1,d0x2,d1x2,bzero,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.hv.1,ez,az,hz.hw,h.q.hc,d2x0,h.q.hv.2,h.pay.pos,um,bone,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
     ·linarith only[d2x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.1,bone,ezr,h.q.hL,z0x1,d0x1,d1x1,h.pay.floor,z0x0]
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d2x0,h.q.hr,ez,az,hz.hw,h.q.hc,erz,h.q.hv.1,d3x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
      ·linarith only[d3x2,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,h.q.hL,z0x1,d0x1,ezr,d1x1,d2x0,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·linarith only[rb,hz.hw,ez,ezr,h.q.hc,uv,erz,um,bone,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
      ·exfalso;linarith only[d3x0,h.q.hv.1,kwz,ez,z0x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·linarith only[d4x0,d3x0,d2x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,d5x0,h.q.hL,z0x1,d0x2,h.q.he.2,d1x2,bzero,d0x0]
        ·linarith only[un,d3x0,d2x0,h.q.hc,h.b0,d5x0,h.q.hi,h.pay.pos,bone,h.so,h.q.hL,z0x1,d0x2,h.q.he.2,d1x2,d0x0]
       ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
        ·exfalso;linarith only[d4x1,d5x0]
        ·linarith only[bone,d4x2,d3x0,h.q.hc,d4x4,d5x2,h.pay.pos,d2x0,ez,h.q.hL,z0x1,d0x2,um,d1x2,h.q.he.2,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[kz,ez,h.q.hi,h.q.hc,kwz,h.pay.pos,uv,d2x4,h.q.hL,z0x1,d0x2,d2x0,d1x2,bzero,z0x0]
    ·linarith only[kz,kwz,ez,h.q.hc,h.q.hi,uk,h.pay.pos,bone,h.q.hL,z0x1,d0x2,uv,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[kz,kwz,ez,h.q.hc,h.q.hi,uk,h.pay.pos,bone,h.q.hL,z0x1,d0x2,uv,d1x2,bzero,z0x0]
    ·linarith only[kz,kwz,ez,h.q.hc,h.q.hi,uk,h.pay.pos,bone,h.q.hL,z0x1,d0x2,uv,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x1,kz,d1x1,bzero,d0x0]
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
    ·linarith only[h.q.hi,d1x0,ie,h.q.he.1,h.so,h.q.hc,h.b0,h.pay.pos,uk,bone,h.q.hL,z0x1,d0x1,um,jetCost,bzero,hg]
    ·linarith only[z0x0,d1x0,h.q.hi,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.pay.pos,av,bone,h.q.hL,z0x1,d0x1,jetCost,bzero,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,ie,h.q.hv.1,h.q.hc,h.b0,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,h.q.he.1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.hc,h.b0,ie,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,h.q.he.1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.pay.pos,h.so,d1x0,ie,h.q.hv.1,h.q.hc,h.b0,hg,uv,bone,d0x1,z0x2,d0x2,h.q.he.1,jetCost,bzero,z0x0]
    ·linarith only[h.pay.pos,h.so,d1x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,hg,un,bone,d0x1,z0x2,d0x2,jetCost,bzero,d0x0]
   ·linarith only[hw,h.pay.floor,ie,her,gr,uv,cm,h.q.hi,av,bone,h.q.hL,z0x2,d0x1,um,jetCost,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,uv,her,gr,bone,cm,av,h.q.hi,h.q.hL,z0x2,d0x1,um,jetCost,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,uv,her,gr,av,cm,h.q.hi,bone,h.q.hL,z0x1,d0x1,um,jetCost,bzero,z0x0]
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
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d2x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,d1x0,wax1,d0x1,d1x1,lmu,bzero,hg]
    ·linarith only[h.so,hk,h.q.hv.1,d2x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,d1x0,wax1,d0x1,h.q.he.1,d1x1,lmu,bzero,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d2x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,wax3,d1x0,hg,d0x3,d1x3,bzero,wax1]
    ·linarith only[h.so,hk,h.q.hv.1,d2x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,wax3,d1x0,hg,d0x3,h.q.he.1,d1x3,bzero,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,hg,d2x0,d0x3,d1x3,lmu,bzero,wax3]
    ·have d3x0:=d2x0
     have d4x0:=d2x0
     rcases step53 k (5) with d5x0|d5x0
     ·linarith only[hk,ie,h.so,wax0,h.q.hc,d5x0,lmu,h.pay.pos,um,bone,hg,d2x0,d0x3,h.b0,h.q.hv.1,d1x3,bzero,wax3]
     ·linarith only[d5x0,hk,h.q.hi,wax0,h.q.hc,ie,h.pay.pos,uv,bone,hg,d2x0,d0x3,lmu,h.q.he.1,d1x3,bzero,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.he.1,h.so,ie,d2x0,h.q.hc,h.b0,h.q.hi,un,h.pay.pos,av,bone,d1x2,cm,d0x2,h.q.hr,lmu,bzero,wax2]
    ·have d3x0:=d2x0
     have d4x0:=d2x0
     rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
     ·linarith only[h.so,h.q.he.1,h.q.hi,g0x0,hk,h.b0,ie,h.pay.pos,d5x0,d1x2,cm,d0x2,wax0,ur,h.q.hr,bzero,wax2]
     ·linarith only[hk,h.q.hs,h.q.he.1,d5x0,h.q.hi,g0x0,un,ie,h.pay.pos,bone,d1x2,cm,d0x2,wax0,rv,wax2]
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
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hv.1,h.b0,h.q.hi,cm,h.pay.pos,av,bone,y2,y,hL,lmu3,d2x0,y3,d1x0,bzero,g0x0]
     ·linarith only[cm,hk,h.q.hi,d2x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,h.q.hv.1,bone,y,h.q.hr,lmu3,h.pay.pos,y2,av,y3,d1x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hi,d1x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,un,bone,y2,lmu3,h.q.hr,y,h.pay.pos,av,y3,d2x0,bzero,g0x0]
     ·linarith only[cm,hk,h.q.hi,d1x0,ie,d0x0,h.so,h.b0,h.q.he.1,un,bone,y2,h.q.hr,y,h.pay.pos,d2x0,av,y3,lmu3,bzero,g0x0]
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hi,d0x0,h.q.ha,d1x0,h.so,h.b0,h.q.he.1,h.q.hv.1,lmu3,bone,lmu2,y,y2,d2x0,av,y3,h.pay.pos,bzero,g0x0]
     ·linarith only[cm,hk,h.q.hi,h.q.ha,d1x0,h.so,h.b0,h.q.he.1,h.q.hv.1,bone,y,h.q.hr,lmu2,h.pay.pos,y2,av,y3,d2x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hi,h.q.ha,d2x0,h.so,h.b0,h.q.he.1,un,bone,y2,lmu,h.q.hr,y,h.pay.pos,av,y3,d1x0,bzero,g0x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d3x0,g0x0]
      ·linarith only[h.so,h.q.he.1,h.q.hi,d0x0,ie,hk,h.b0,d3x1,h.pay.pos,bone,y2,ur,y,lmu3,d2x0,h.q.hr,y3,d1x0,bzero,g0x0]
      ·linarith only[h.so,d3x1,h.q.hi,d0x0,h.q.he.1,hk,h.b0,ie,h.pay.pos,bone,y2,ur,y,lmu3,d2x0,h.q.hr,y3,d1x0,bzero,d3x0]
      ·linarith only[h.so,h.q.he.1,h.q.hi,d3x1,d0x0,hk,h.b0,ie,h.pay.pos,bone,y2,ur,y,lmu3,d2x0,h.q.hr,y3,d1x0,bzero,d3x0]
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
   ·exfalso;linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    linarith only[hw,high.eq,bone,h.q.hv.1,h.q.ha,h.so,h.q.hc,h.b0,av,hg,ie,h.pay.pos,wax1,wax2,d0x2,d1x2,bzero,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    obtain ⟨d1x0,d1x1⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (14) with d3x0|d3x0
     ·rcases step53 r (28) with d4x0|d4x0
      ·exfalso;linarith only[h.so,high.eq,h.q.hv.1,h.q.ha,d4x0,h.b0,h.q.hv.2,hg,wax0]
      ·linarith only[hg,h.pay.pos,d2x0,av,d4x0,h.q.hc,h.b0,wax0,d3x0,h.so,high.eq,h.q.hv.1,h.q.hL,wax1,d0x1,d1x1,bzero,la]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[d3x0,d4x0,h.q.he.1,h.q.hi,cm,g0x0,h.b0,wax0,h.pay.pos,d2x0,h.q.hL,wax1,d0x1,h.so,d1x1,bzero,ie]
      ·rcases step53 r (30) with d5x0|d5x0
       ·exfalso;linarith only[hg,h.so,high.eq,d3x0,d4x2,ie,h.b0,d5x0,h.q.hv.1,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (15) with d6x0|d6x0
        ·linarith only[h.q.hi,d5x0,d2x0,cm,uv,g0x0,h.b0,wax0,h.so,h.pay.pos,h.q.hv.1,h.q.hL,wax1,d0x1,d6x0,d1x1,bzero]
        ·linarith only[h.q.hi,d6x0,h.q.he.1,d2x0,h.so,cm,g0x0,h.b0,wax0,uv,h.q.hv.1,h.q.hL,wax1,d0x1,h.pay.pos,d1x1,bzero]
    ·rcases splitGap53 h.q.hp (by decide) (14) with d3x0|d3x0
     ·rcases step53 r (28) with d4x0|d4x0
      ·exfalso;linarith only[high.eq,h.q.hv.2,h.q.ha,d4x0,h.b0,hg,h.so,h.q.hv.1,wax0]
      ·linarith only[hg,h.pay.pos,un,av,d2x0,h.q.hc,h.b0,wax0,bone,h.q.hv.2,high.eq,d4x0,h.q.hL,wax1,d0x1,d1x1,d3x0,la]
     ·linarith only[d2x0,h.q.he.1,un,h.q.hi,g0x0,bone,h.b0,wax0,h.pay.pos,d3x0,h.q.hL,wax1,d0x1,h.so,d1x1,cm,ie]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases step53 r (25) with d3x0|d3x0
     ·linarith only[d3x0,high.eq,h.b0,h.q.hv.1,h.q.ha,h.q.hc,h.so,h.pay.pos,hg,ie,av,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases step53 k (19) with d5x0|d5x0
       ·linarith only[h.pay.pos,h.q.hv.1,h.so,d4x0,d5x0,d3x0,g0x0,h.b0,ie,cm,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
       ·linarith only[ie,h.q.he.1,d5x0,d2x0,h.q.hi,av,h.q.hc,hg,h.pay.pos,high.eq,d4x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
      ·rcases step53 r (27) with d5x0|d5x0
       ·linarith only[h.so,wax0,um,d4x2,h.q.hc,ie,h.q.hv.1,hg,h.b0,high.eq,d2x0,wax1,wax3,d0x3,h.pay.pos,d1x3,bzero,d5x0]
       ·linarith only[d5x0,ie,um,h.pay.pos,h.q.hi,g0x0,h.b0,h.q.he.1,h.so,cm,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
    ·rcases step53 r (25) with d3x0|d3x0
     ·linarith only[bone,high.eq,h.b0,h.q.hv.1,h.q.ha,d2x0,h.q.hc,h.so,h.pay.pos,hg,ie,un,wax1,wax3,d0x3,d1x3,d3x0,wax0]
     ·rcases step53 k (19) with d4x0|d4x0
      ·linarith only[d2x0,bone,h.so,un,d4x0,d3x0,g0x0,h.b0,ie,cm,h.pay.pos,wax1,wax3,d0x3,d1x3,h.q.hv.1,wax0]
      ·linarith only[ie,h.q.he.1,d4x0,un,bone,av,h.q.hc,hg,d2x0,high.eq,h.pay.pos,wax1,wax3,d0x3,d1x3,h.q.hi,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases step53 r (22) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,d4x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
      ·exfalso;linarith only[ie,high.eq,h.q.hv.1,d3x0,h.q.ha,h.so,h.b0,hg,d4x0,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith only[h.q.hi,h.pay.pos,h.so,cm,g0x0,h.b0,d6x0,d5x0,d3x0,d4x0,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
        ·exfalso;linarith only[high.eq,d6x3,d6x1,h.q.he.2,d5x0,hg,wax0]
       ·rcases step53 k (21) with d6x0|d6x0
        ·linarith only[cm,d4x0,h.pay.pos,ie,g0x0,h.so,d5x0,h.b0,d6x0,d2x0,h.q.hL,wax2,d0x2,h.q.hv.1,d1x2,bzero,wax0]
        ·linarith only[ie,h.q.he.1,d6x0,h.pay.pos,h.q.hi,g0x0,d5x0,cm,d2x0,h.q.hL,wax2,d0x2,d4x0,d1x2,bzero,wax0]
      ·rcases step53 k (21) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·exfalso;linarith only[high.eq,d6x0,d5x0,h.q.hv.1,h.so,h.b0,hg,d4x2,ie,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exfalso;linarith only[high.eq,h.q.he.2,h.q.hv.1,d7x0,h.b0,h.so,hg,d4x2,h.q.hv.2,wax0]
         ·linarith only[cm,d5x0,um,d7x0,g0x0,h.so,d6x0,h.q.hv.1,h.pay.pos,h.b0,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
       ·rcases h.fix with d6x0|⟨d6x0,d6x1,d6x2⟩
        ·exfalso;linarith only[d4x1,d6x0]
        ·rcases step53 r (24) with d7x0|d7x0
         ·exfalso;linarith only[high.eq,d7x0,d5x0,d4x2,hg,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (12) with d8x0|d8x0
          ·linarith only[d6x2,high.eq,d2x0,bone,cm,g0x0,d7x0,d5x0,uv,d8x0,h.q.hi,h.q.hL,wax2,d0x2,d6x1,d1x2,wax0]
          ·linarith only[d6x2,high.eq,bone,d2x0,d8x0,ie,g0x0,h.q.hi,uv,d5x0,h.q.hL,wax2,d0x2,cm,d1x2,h.q.he.1,wax0]
    ·rcases step53 r (22) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
      ·exfalso;linarith only[d4x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,h.q.hv.2,h.q.hv.1,wax0]
      ·exfalso;linarith only[high.eq,h.q.hv.1,h.q.ha,h.so,h.b0,hg,d4x0,ie,d3x0,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[d2x0,h.pay.pos,h.so,bone,g0x0,h.b0,d5x0,d4x0,d3x0,un,h.q.hi,h.q.hL,wax2,d0x2,d1x2,cm,wax0]
       ·exfalso;linarith only[d2x0,d5x4,un]
      ·rcases step53 k (21) with d5x0|d5x0
       ·linarith only[bone,un,h.pay.pos,d2x0,g0x0,h.so,d4x0,h.b0,d5x0,ie,h.q.hL,wax2,d0x2,h.q.hv.1,d1x2,cm,wax0]
       ·linarith only[d2x0,h.q.he.1,h.pay.pos,h.q.hi,g0x0,d4x0,un,bone,ie,h.q.hL,wax2,d0x2,d5x0,d1x2,cm,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,_⟩:=jetCell
    rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·linarith only[d2x1,h.q.hi,h.pay.floor,h.q.ha,lm,g0x0,ie,bone,h.q.he.1,cm,av,wax1,wax2,d0x2,d1x2,high.eq,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
     ·linarith only[d2x3,av,lm,d2x1,d3x0,high.eq,h.q.hc,h.q.hv.2,h.q.he.2,d2x0,un,wax1,wax2,d0x2,d1x2,bzero,wax0]
     ·rcases step53 p (79) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[d2x3,high.eq,d5x0,d4x0,d3x0,g0x0,cm,ie,d2x0,ut,wax1,wax2,d0x2,d2x1,d1x2,bzero,wax0]
       ·exfalso;linarith only[d2x3,d4x0,high.w2,d5x0,high.eq,g0x0,h.q.hv.2,d5x1,wax0]
      ·linarith only[h.q.he.1,high.eq,h.q.hi,d3x0,g0x0,cm,d4x0,ie,d2x0,ut,wax1,wax2,d0x2,d2x1,d1x2,bzero,wax0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[d2x3,high.eq,cm,h.q.ha,g0x0,h.q.hi,d2x1,lm,d2x0,ut,wax1,wax2,d0x2,d3x0,d1x2,bzero,wax0]
     ·exfalso;linarith only[high.w2,h.q.hi,d3x0,h.q.he.2,d2x2,d3x1]
    ·linarith only[d2x3,h.q.hv.1,d2x1,high.eq,ie,g0x0,lm,cm,h.q.he.1,d2x0,ut,wax1,wax2,d0x2,d1x2,bzero,wax0]
    ·linarith only[d2x3,h.q.hv.1,cm,h.q.he.1,high.eq,g0x0,ie,d2x1,lm,d2x0,ut,wax1,wax2,d0x2,d1x2,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,h.q.hi,h.q.he.1,h.pay.floor,ie,g0x0,lm,cm,h.q.ha,bone,av,h.q.hL,y7,d0x1,d1x1,high.eq,wax0]
     ·linarith only[d2x3,h.q.hi,high.eq,h.q.he.1,d2x1,g0x0,cm,h.q.hv.1,d2x0,ut,h.q.hL,y7,d0x1,high.w2,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hi,cm,high.w5,high.w2,g0x0,ie,lm,d2x0,ut,h.q.hL,y7,d0x1,high.eq,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hv.1,cm,high.eq,ie,d2x1,g0x0,h.q.he.1,lm,d2x0,ut,h.q.hL,y7,d0x1,d1x1,bzero,wax0]
     ·linarith only[d2x3,cm,h.q.he.1,d2x1,high.eq,g0x0,h.q.hv.1,lm,d2x0,ut,h.q.hL,y7,d0x1,ie,d1x1,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     linarith only[ge8,h.pay.floor,high.eq,lm,h.q.hi,ie,g0x0,h.q.he.1,cm,high.w2,av,bone,h.q.hL,wax1,d0x1,d1x1,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hv.1,high.eq,h.q.he.1,g0x1,h.q.ha,d0x0,h.b0,h.q.hi,h.so,h.pay.pos,av,bone,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,h.q.hv.1,bone,un,d0x1,y,y2,y3,bzero,d0x0]
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[d2x3,av,h.q.he.1,g0x1,high.eq,h.q.hi,g0x0,ie,lm,d1x0,ut,h.q.hL,y,y2,y3,bzero,d0x0]
     ·linarith only[d2x3,g0x1,g0x0,lm,high.w2,high.eq,d2x1,h.pay.pos,d1x0,ut,h.q.hL,y,y2,h.q.hi,y3,bzero,d0x0]
     ·linarith only[d2x3,h.q.hv.1,g0x0,h.q.he.1,ie,lm,g0x1,high.eq,d1x0,ut,h.q.hL,y,y2,d2x1,y3,bzero,d0x0]
     ·linarith only[d2x3,g0x1,high.eq,g0x0,lm,h.q.hv.1,ie,d2x1,h.q.he.1,d1x0,ut,h.q.hL,y,y2,y3,bzero,d0x0]
    ·linarith only[d1x2,g0x1,h.q.he.1,g0x0,h.q.hi,lm,high.w2,ie,bone,h.pay.pos,high.eq,av,h.q.hL,y,y2,y3,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hv.1,g0x1,h.q.he.1,d0x0,h.q.ha,high.eq,h.b0,h.q.hi,h.so,h.pay.pos,av,bone,h.q.hL,y,y2,y3,bzero,g0x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,h.q.hv.1,g0x0,d1x0,h.so,d0x1,y,y2,y3,bzero,d0x0]
    ·linarith only[d1x0,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,bone,h.so,un,h.pay.pos,d0x1,y,y2,y3,h.q.hv.1,g0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,high.eq,ie,h.pay.floor,h.q.he.1,cm,high.w2,av,bone,h.q.hL,y,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hi,high.eq,h.q.he.1,h.q.ha,g0x1,lm,h.b0,ie,h.so,h.pay.pos,av,bone,h.q.hL,y,y2,y3,bzero,cm]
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
theorem G64Psi73psiex324a0n0sb:JRulesB72 .e .psi 64 ⟨113129272713454912,113129272713454912,-166863613703488512,26371911888789996,80740689150353684,-107112601039143680,-20989676486008852,0,5390488457454489,166863613703488512,2491070810199296,-29875506332172416,-43683178215048341,0,4106808900900186,0,1078257479862881⟩ 2012646681913570 1368936300300062:=by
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
     ·linarith only[z0x0,h.q.hi,erz,h.q.hv.1,h.q.hc,ezr,h.pay.pos,d2x0,z0x1,z0x3,d0x3,d1x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x3,d0x3,d1x3,d2x0]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,h.q.hi,erz,h.q.hv.1,h.q.hc,ezr,h.pay.pos,d2x0,z0x1,z0x3,d0x3,d1x4,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x3,d1x4]
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,h.q.hi,erz,h.q.hv.1,h.q.hc,ezr,h.pay.pos,d2x0,z0x1,z0x3,d0x4,d1x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x3]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,h.q.hi,erz,h.q.hv.1,h.q.hc,ezr,h.pay.pos,d2x0,z0x1,z0x3,d0x4,d1x4,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x4]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.hv.1,ez,az,hz.hw,h.q.hc,d2x0,h.q.hv.2,h.pay.pos,um,bone,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
     ·linarith only[d2x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,z0x1,d0x1,d1x1,h.pay.floor,z0x0]
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d4x0,d3x0]
       ·linarith only[d2x0,h.limit,ez,ezr,d3x0,h.q.hc,d4x1,un,h.q.he.1,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d3x0]
        ·exfalso;linarith only[d5x0,d4x1]
        ·linarith only[d4x3,ezr,h.q.hv.1,erz,h.q.hc,hz.hw,d4x2,d3x0,un,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,d3x0,ut,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
        ·linarith only[d5x0,un,h.q.hv.2,h.q.hc,ezr,h.limit,d5x1,d3x0,erz,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,h.q.hv.1,ezr,d3x0,h.q.hc,erz,h.q.he.1,d4x2,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,un,h.q.hc,h.q.he.1,erz,h.q.hv.1,ezr,d3x0,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
        ·linarith only[d5x0,d3x0,h.limit,erz,h.q.hv.1,h.q.hc,h.q.he.1,un,h.q.hv.2,h.q.hL,z0x1,d0x1,ezr,d1x1,bzero,z0x0]
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d3x0]
        ·exfalso;linarith only[d4x1,d5x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.alignedZero73 d4x0 d4x1 with ⟨d7x0,alignedPay⟩|⟨⟨d7x0,d7x1⟩,alignedPay⟩|⟨d7x0,alignedPay⟩|⟨d7x0,alignedPay⟩|⟨d7x0,alignedPay⟩
          ·rcases alignedPay with d8x0|d8x0
           ·linarith only[d4x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d7x0,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d8x0,d1x1,bzero,z0x0]
           ·linarith only[d8x0,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,erz,h.limit,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
          ·rcases alignedPay with d8x0|⟨d8x0,d8x1⟩
           ·linarith only[d4x3,d7x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d8x0,d1x1,bzero,z0x0]
           ·linarith only[h.limit,d8x1,h.q.hr,h.q.hv.2,h.q.hc,h.q.hv.1,erz,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
          ·linarith only[d4x3,d7x0,h.q.he.1,h.q.hc,ezr,h.q.hr,erz,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
          ·rcases alignedPay with d8x0|d8x0
           ·linarith only[d7x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d4x3,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d8x0,d1x1,bzero,z0x0]
           ·linarith only[d8x0,erz,h.q.hv.2,h.q.hc,h.q.hv.1,h.limit,h.q.he.1,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
          ·rcases alignedPay with d8x0|d8x0
           ·linarith only[d7x0,h.q.hr,d4x3,h.q.he.1,h.q.hc,ezr,erz,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d8x0,d1x1,bzero,z0x0]
           ·linarith only[d8x0,h.q.he.1,h.limit,erz,h.q.hc,h.q.hv.1,h.q.hv.2,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          linarith only[d4x3,vr,ez,erz,h.q.hc,h.q.hi,ut,uv,d3x0,h.q.hL,z0x1,d0x1,d6x1,d1x1,bzero,z0x0]
        ·linarith only[d4x3,d5x0,ez,erz,h.q.hc,h.q.hi,d3x0,un,h.q.he.2,h.q.hL,z0x1,d0x1,ezr,d1x1,bzero,z0x0]
       ·linarith only[d4x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,d4x2,ez,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.neg hz with d6x0|⟨d6x0,d6x1⟩
         ·rcases h.alignedZero73 d4x0 d4x1 with ⟨d7x0,alignedPay⟩|⟨⟨d7x0,d7x1⟩,alignedPay⟩|⟨d7x0,alignedPay⟩|⟨d7x0,alignedPay⟩|⟨d7x0,alignedPay⟩
          ·rcases alignedPay with d8x0|d8x0
           ·linarith only[d4x3,hz.hw,ut,h.q.he.1,h.q.hc,d7x0,h.q.hr,d3x0,erz,h.q.hL,z0x1,d0x1,d8x0,d1x1,bzero,z0x0]
           ·linarith only[h.limit,d8x0,h.q.hv.1,ez,h.q.hc,h.q.he.1,h.q.hr,d3x0,ut,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
          ·rcases alignedPay with d8x0|⟨d8x0,d8x1⟩
           ·linarith only[d7x1,h.q.hr,d7x0,h.q.he.1,h.q.hc,ezr,erz,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d8x0,d1x1,bzero,z0x0]
           ·linarith only[d8x1,h.limit,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
          ·linarith only[d4x3,d7x0,h.q.he.1,h.q.hv.1,h.q.hc,erz,h.q.hr,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
          ·rcases alignedPay with d8x0|d8x0
           ·linarith only[d7x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d4x3,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d8x0,d1x1,bzero,z0x0]
           ·linarith only[d8x0,hz.hw,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
          ·rcases alignedPay with d8x0|d8x0
           ·linarith only[d7x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d4x3,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d8x0,d1x1,bzero,z0x0]
           ·linarith only[d8x0,hz.hw,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
         ·rcases h.zero67 with d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d3x0,d7x0]
          ·exfalso;linarith only[d7x0,d4x1]
          ·linarith only[h.limit,d3x0,h.q.hi,re,ut,h.q.hc,d5x0,d7x0,h.q.hr,d6x0,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
          ·linarith only[re,d7x1,h.q.he.1,h.limit,h.q.hc,d6x0,h.q.hi,d5x0,d3x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
          ·linarith only[re,d7x0,h.q.he.1,d6x0,h.q.hc,av,h.q.hi,d5x0,d3x0,un,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.he.1,h.q.hi,d6x0,h.q.hc,h.limit,re,d5x0,d3x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.he.1,h.q.hi,d6x0,h.q.hc,h.limit,re,d5x0,d3x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         linarith only[d4x3,d2x0,ez,h.q.he.1,h.q.hc,h.q.hi,vr,uv,d3x0,h.q.hL,z0x1,d0x1,d5x1,d1x1,bzero,z0x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.alignedZero73 d4x0 d4x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d4x3,erz,ut,h.q.hr,h.q.hc,d6x0,hz.hw,d3x0,h.q.he.1,h.q.hL,z0x1,d0x1,d7x0,d1x1,bzero,z0x0]
          ·linarith only[h.limit,d7x0,h.q.hv.1,ez,h.q.hc,h.q.he.1,h.q.hr,d3x0,ut,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[d4x3,d6x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d7x0,d1x1,bzero,z0x0]
          ·linarith only[d7x1,h.limit,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
         ·linarith only[d4x3,d6x0,h.q.he.1,hz.hw,h.q.hc,erz,h.q.hv.2,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d4x3,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d7x0,d1x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.hv.2,h.q.he.1,hz.hw,h.q.hc,erz,h.limit,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d4x3,d3x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d7x0,d1x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.hv.2,h.q.hr,hz.hw,h.q.hc,erz,h.limit,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         linarith only[d4x3,d2x0,ez,h.q.he.1,h.q.hc,h.q.hi,vr,uv,d3x0,h.q.hL,z0x1,d0x1,d5x1,d1x1,bzero,z0x0]
      ·linarith only[d3x2,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,h.q.hL,z0x1,d0x1,ezr,d1x1,d2x0,z0x0]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.hv.1,ez,az,hz.hw,h.q.hc,d2x0,h.q.hv.2,h.pay.pos,um,bone,h.q.hL,z0x1,d0x1,d1x2,bzero,z0x0]
     ·linarith only[hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,d2x1,h.q.hL,z0x1,d0x1,d1x2,h.pay.floor,z0x0]
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d4x0,d3x0]
       ·linarith only[h.limit,ez,ezr,d3x0,h.q.hc,d4x1,un,h.q.he.1,d2x0,h.q.hL,z0x1,d0x1,h.q.hi,d1x2,bzero,z0x0]
       ·linarith only[erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d3x0,ut,d4x3,h.q.hL,z0x1,d0x1,h.q.hr,d1x2,bzero,z0x0]
       ·linarith only[ezr,ez,erz,h.q.hc,h.q.hi,d3x0,un,h.q.he.2,d4x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
       ·linarith only[h.q.hv.2,h.q.hv.1,erz,h.q.hc,d4x2,ez,d3x0,ut,d4x3,h.q.hL,z0x1,d0x1,h.q.hr,d1x2,bzero,z0x0]
       ·linarith only[d2x0,ez,erz,h.q.hc,ezr,h.q.hi,d3x0,un,d4x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
       ·linarith only[d2x0,ez,h.q.hi,h.q.hc,ezr,d3x0,un,h.q.he.1,d4x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
      ·linarith only[hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,d3x2,h.q.hL,z0x1,d0x1,ezr,d1x2,d2x0,z0x0]
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.hv.1,ez,az,hz.hw,h.q.hc,d2x0,h.q.hv.2,h.pay.pos,um,bone,h.q.hL,z0x1,d0x2,d1x1,bzero,z0x0]
     ·linarith only[hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,d2x1,h.q.hL,z0x1,d0x2,d1x1,h.pay.floor,z0x0]
     ·linarith only[h.q.hr,ez,az,hz.hw,h.q.hc,erz,h.q.hv.2,bone,d2x0,h.q.hL,z0x1,d0x2,ezr,d1x1,bzero,z0x0]
    ·linarith only[hz.hw,ez,az,h.pay.floor,h.q.hc,erz,h.q.hv.2,ezr,bone,rb,h.q.hL,z0x1,d0x2,d1x2,bzero,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exfalso;linarith only[hz.hw,h.q.he.1,az,d2x0,h.b0,h.q.hv.1,h.q.hv.2,h.so,z0x0]
     ·linarith only[d2x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,z0x1,d0x1,d1x1,h.pay.floor,z0x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[d3x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,h.q.hL,z0x1,d0x1,ezr,d1x1,d2x0,z0x0]
      ·linarith only[d2x0,h.limit,ez,ezr,d3x0,h.q.hc,d3x1,un,h.q.he.1,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
      ·linarith only[d3x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
      ·linarith only[d3x3,ezr,ez,erz,h.q.hc,h.q.hi,d3x0,un,h.q.he.2,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
      ·linarith only[d3x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,d3x2,ez,d3x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
      ·linarith only[d3x3,d2x0,ez,h.q.hi,h.q.hc,ezr,d3x0,un,h.q.he.1,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
      ·linarith only[d3x3,d2x0,ez,h.q.hi,h.q.hc,ezr,d3x0,un,h.q.he.1,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·linarith only[rb,hz.hw,ez,ezr,h.q.hc,uv,h.q.hv.2,um,bone,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x1,kz,d1x1,bzero,d0x0]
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
    ·linarith only[z0x0,d1x0,h.q.hi,h.so,h.q.hv.1,h.q.hc,h.b0,h.q.he.1,av,h.pay.pos,bone,un,h.q.hL,z0x1,d0x1,jetCost,bzero,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,h.q.he.1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,h.q.he.1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·linarith only[h.pay.pos,ie,her,gr,h.b0,h.q.hc,h.q.he.1,h.q.hi,uv,bone,d0x1,z0x2,d0x2,h.so,jetCost,bzero,z0x0]
   ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,gr,av,cm,h.q.hi,uv,bone,h.q.hL,z0x2,d0x1,jetCost,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,bone,cm,uv,h.q.hi,h.q.hL,z0x2,d0x1,jetCost,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,uv,cm,h.q.hi,bone,h.q.hL,z0x1,d0x1,jetCost,bzero,z0x0]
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
    ·linarith only[hk,re,h.so,uk,d2x0,g0x0,h.b0,ie,h.q.hi,h.pay.pos,av,bone,d1x2,cm,d0x2,h.q.hr,lmu,bzero,wax2]
    ·have d3x0:=d2x0
     have d4x0:=d2x0
     rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
     ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
      ·linarith only[h.q.hK,hk,h.q.he.1,d6x0,g0x0,h.q.hi,h.pay.pos,d5x0,d1x2,cm,d0x2,wax0,ur,bzero,wax2]
      ·have vr:=hv d6x0
       linarith only[h.so,hk,uv,g0x0,h.b0,h.q.hi,ie,h.pay.pos,d6x0,d5x0,d1x2,cm,d0x2,wax0,rv,bzero,wax2]
     ·linarith only[h.q.hK,hk,h.q.he.1,d5x0,h.q.hi,g0x0,un,ie,h.pay.pos,bone,d1x2,cm,d0x2,wax0,rv,wax2]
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
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,bone,y2,hL,y,lmu3,d2x0,y3,d1x0,bzero,g0x0]
     ·linarith only[cm,hk,d2x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,ie,h.q.hr,bone,y,h.q.hi,h.pay.pos,lmu3,y2,av,y3,d1x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d1x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,ie,h.q.hr,bone,y2,h.q.hi,lmu3,h.pay.pos,y,av,y3,d2x0,bzero,g0x0]
     ·linarith only[cm,hk,d1x0,uk,d0x0,h.so,h.b0,re,ie,h.q.hr,bone,y2,h.q.hi,h.pay.pos,y,d2x0,av,y3,lmu3,bzero,g0x0]
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hi,d0x0,h.q.ha,d1x0,h.so,h.b0,h.q.he.1,ie,bone,h.pay.pos,lmu2,y,y2,d2x0,av,y3,lmu3,bzero,g0x0]
     ·linarith only[cm,hk,h.q.ha,d1x0,h.so,h.b0,h.q.he.1,ie,h.q.hr,bone,y,h.q.hi,h.pay.pos,lmu2,y2,av,y3,d2x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.ha,d2x0,h.so,h.b0,h.q.he.1,ie,h.q.hr,bone,y2,h.q.hi,lmu,h.pay.pos,y,av,y3,d1x0,bzero,g0x0]
     ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,uv,bone,y2,d3x0,y,lmu3,d2x0,h.q.he.1,y3,d1x0,bzero,g0x0]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exfalso;linarith only[d4x0,g0x0]
       ·linarith only[h.so,d3x0,h.q.hi,hk,h.b0,h.q.he.1,ie,h.pay.pos,ur,bone,d4x1,y2,rv,y,d2x0,y3,d1x0,bzero,g0x0]
       ·linarith only[h.so,d3x0,h.q.hi,d4x1,h.b0,h.q.he.1,ie,h.pay.pos,ur,bone,hk,y2,rv,y,d2x0,y3,d1x0,bzero,d4x0]
       ·linarith only[h.so,d3x0,h.q.hi,d4x1,h.b0,h.q.he.1,ie,h.pay.pos,ur,bone,hk,y2,rv,y,d2x0,y3,d1x0,bzero,d4x0]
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
    ·rcases step53 r (57) with d3x0|d3x0
     ·linarith only[ie,high.eq,h.q.hv.1,h.q.ha,h.so,h.q.hc,h.b0,d3x0,hg,h.pay.pos,av,d2x0,h.q.hL,wax1,d0x1,d1x1,bzero,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 k (35) with d6x0|d6x0
        ·linarith only[h.pay.pos,h.q.hv.1,h.so,d4x0,d6x0,d3x0,g0x0,h.b0,ie,cm,d2x0,h.q.hL,wax1,d0x1,d1x1,bzero,wax0]
        ·linarith only[cm,d3x0,h.q.hi,d2x0,h.pay.pos,g0x0,d6x0,d5x0,wax0,d4x0,h.q.hL,wax1,d0x1,d1x1,bzero,ie]
       ·linarith only[d5x0,h.so,hg,d4x0,h.q.hi,h.pay.pos,h.q.hc,h.b0,d5x1,wax0,high.eq,d2x0,h.q.hL,wax1,d0x1,d1x1,bzero,ie]
      ·rcases step53 r (59) with d5x0|d5x0
       ·linarith only[h.pay.pos,h.so,d5x0,um,ie,h.q.hc,h.b0,wax0,d4x2,hg,high.eq,d2x0,h.q.hL,wax1,d0x1,h.q.hv.1,d1x1,bzero]
       ·linarith only[h.q.he.1,d5x0,d2x0,cm,uv,g0x0,h.b0,wax0,h.so,h.q.hi,h.q.hv.1,h.q.hL,wax1,d0x1,h.pay.pos,d1x1,bzero]
    ·rcases step53 r (57) with d3x0|d3x0
     ·linarith only[d2x0,high.eq,bone,h.q.ha,h.so,h.q.hc,h.b0,un,hg,h.pay.pos,h.q.hv.1,ie,h.q.hL,wax1,d0x1,d1x1,d3x0,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 k (35) with d5x0|d5x0
       ·linarith only[d2x0,bone,h.so,un,d5x0,d3x0,g0x0,h.b0,ie,cm,h.pay.pos,h.q.hL,wax1,d0x1,d1x1,h.q.hv.1,wax0]
       ·linarith only[cm,d3x0,h.q.hi,d5x0,h.pay.pos,d2x0,h.q.ha,un,d4x0,wax0,high.eq,bone,h.q.hL,wax1,d0x1,d1x1,ie]
      ·exfalso;linarith only[d2x0,un,d4x4]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (25) with d3x0|d3x0
     ·rcases step53 k (37) with d4x0|d4x0
      ·exfalso;linarith only[d4x0,high.eq,h.b0,h.q.hv.1,h.q.ha,h.so,hg,h.q.hv.2,wax0]
      ·linarith only[high.eq,av,h.b0,d3x0,h.pay.pos,h.q.hc,h.q.ha,d4x0,hg,la,h.pay.pole.1,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exfalso;linarith only[d5x0,d4x0,d2x0]
       ·linarith only[d3x0,high.eq,ie,d5x0,g0x0,h.pay.pos,d2x0,h.q.hi,cm,h.q.he.1,wax1,wax3,d0x3,d4x0,d1x3,bzero,wax0]
       ·linarith only[h.q.hi,ie,h.so,d2x0,h.q.hc,h.b0,high.eq,hg,h.pay.pos,d4x0,d5x1,wax1,wax3,d0x3,h.q.he.1,d1x3,bzero,wax0]
       ·linarith only[h.pay.floor,h.q.he.2,d5x2,h.so,h.q.hv.2,h.q.hc,h.b0,high.eq,hg,d4x0,d2x0,wax1,wax3,d0x3,h.q.hv.1,d1x3,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (26) with d5x0|d5x0
       ·rcases step53 r (52) with d6x0|d6x0
        ·exfalso;linarith only[h.so,h.q.hv.1,high.eq,hg,d4x2,h.b0,ie,d3x0,d6x0,wax0]
        ·linarith only[d5x0,d6x0,h.q.hv.1,d4x2,uv,h.q.hc,h.pay.pos,h.so,hg,high.eq,d2x0,wax1,wax3,d0x3,h.b0,d1x3,bzero,wax0]
       ·linarith only[h.q.he.1,d5x0,uv,h.so,h.q.hi,g0x0,h.q.hv.1,cm,h.b0,d2x0,wax1,wax3,d0x3,h.pay.pos,d1x3,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (25) with d3x0|d3x0
     ·rcases step53 k (37) with d4x0|d4x0
      ·exfalso;linarith only[h.b0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,hg,d4x0,h.so,wax0]
      ·linarith only[h.q.ha,high.eq,la,h.b0,d4x0,d2x0,h.q.hc,av,h.pay.pos,hg,bone,un,wax1,wax3,d0x3,d1x3,d3x0,wax0]
     ·rcases step53 k (38) with d4x0|d4x0
      ·linarith only[d3x0,bone,cm,h.so,h.q.hv.1,g0x0,h.b0,d2x0,un,d4x0,h.pay.pos,wax1,wax3,d0x3,ie,d1x3,wax0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[d3x0,bone,h.q.he.1,d5x0,g0x0,h.pay.pos,un,d2x0,h.q.hi,cm,wax1,wax3,d0x3,d4x0,d1x3,wax0]
       ·exfalso;linarith only[un,d2x0,d5x4]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (22) with d3x0|d3x0
     ·rcases step53 r (44) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,d4x0,h.q.ha,high.eq,h.b0,hg,wax0]
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith only[d4x0,high.eq,h.pay.pos,d5x0,la,h.q.hc,h.b0,d6x0,d3x0,hg,av,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
        ·exfalso;linarith only[h.q.he.2,high.eq,d6x1,d6x3,hg,d3x0,wax0]
       ·exfalso;linarith only[h.so,high.eq,h.q.he.2,h.q.hv.1,d5x2,h.b0,hg,h.q.hv.2,d3x0,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[d3x0,d4x0,ie,g0x0,h.b0,h.pay.pos,h.q.he.1,h.q.hi,h.so,d2x0,h.q.hL,wax2,d0x2,cm,d1x2,bzero,wax0]
      ·rcases step53 r (46) with d5x0|d5x0
       ·exfalso;linarith only[h.b0,high.eq,h.so,d4x2,ie,d5x0,d3x0,h.q.hv.1,hg,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (23) with d6x0|d6x0
        ·linarith only[h.pay.pos,h.q.hv.1,h.so,d5x0,g0x0,uv,cm,h.q.hi,h.b0,d2x0,h.q.hL,wax2,d0x2,d6x0,d1x2,bzero,wax0]
        ·linarith only[d6x0,h.q.hv.1,uv,cm,g0x0,h.q.hi,h.q.he.1,h.so,h.b0,d2x0,h.q.hL,wax2,d0x2,h.pay.pos,d1x2,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (22) with d3x0|d3x0
     ·rcases step53 r (44) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.ha,high.eq,hg,h.b0,d4x0,wax0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[d4x0,high.eq,h.pay.pos,h.q.ha,la,h.q.hc,h.b0,d5x0,d3x0,d2x0,un,bone,h.q.hL,wax2,d0x2,d1x2,hg,wax0]
       ·exfalso;linarith only[d2x0,d5x4,un]
     ·linarith only[d3x0,d2x0,g0x0,bone,h.b0,h.pay.pos,un,h.q.hi,h.q.he.1,ie,h.q.hL,wax2,d0x2,h.so,d1x2,cm,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,_⟩:=jetCell
    rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·linarith only[d2x1,high.w2,h.q.hi,h.pay.floor,h.q.he.1,lm,g0x0,ie,cm,bone,av,wax1,wax2,d0x2,d1x2,high.eq,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
     ·rcases step53 r (42) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d2x1,d4x0,lm,hg,high.eq,h.q.ha]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 p (158) with d6x0|d6x0
        ·exfalso;linarith only[d2x3,high.eq,h.q.hv.2,h.q.hv.1,g0x0,d2x1,h.q.he.2,d6x0,d3x0,wax0]
        ·rcases step53 k (53) with d7x0|d7x0
         ·linarith only[high.eq,d3x0,d7x0,h.q.hv.2,d4x0,g0x0,cm,d6x0,d2x2,d2x0,ut,wax1,wax2,d0x2,d1x2,bzero,wax0]
         ·linarith only[d2x3,d3x0,h.q.hi,av,h.q.he.2,hg,h.q.hc,d7x0,high.eq,d2x0,un,wax1,wax2,d0x2,d1x2,bzero,wax0]
       ·exfalso;linarith only[high.eq,d5x0,d3x0,high.w2,hg,h.q.hv.2,d5x1,h.q.he.2]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exfalso;linarith only[d5x0,d2x0]
       ·linarith only[d2x3,h.q.he.1,h.q.hi,d3x0,g0x0,cm,high.eq,ie,d2x0,ut,wax1,wax2,d0x2,d5x0,d1x2,bzero,wax0]
       ·linarith only[d5x3,d2x1,d4x0,h.q.he.1,high.eq,d3x0,g0x0,cm,d2x0,ut,wax1,wax2,d0x2,h.q.hi,d1x2,bzero,wax0]
       ·linarith only[d5x3,cm,d2x1,high.eq,d3x0,g0x0,d4x0,d5x2,d2x0,ut,wax1,wax2,d0x2,h.q.hi,d1x2,bzero,wax0]
      ·linarith only[d2x3,high.eq,d4x0,d3x0,g0x0,h.q.hi,cm,ie,uv,d2x0,wax1,wax2,d0x2,d4x1,d1x2,bzero,wax0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 k (53) with d4x0|d4x0
      ·exfalso;linarith only[lm,d4x0,g0x0,h.q.he.2,d2x1,d3x0,high.eq,wax0]
      ·linarith only[d2x3,h.q.ha,d2x2,h.q.he.2,h.q.hi,h.q.hc,d4x0,d3x0,d2x0,ut,wax1,wax2,d0x2,high.eq,d1x2,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d3x0,d2x2,h.q.he.2,high.w2,d3x1]
    ·linarith only[d2x3,lm,h.q.hv.1,high.eq,d2x1,g0x0,cm,ie,h.q.he.1,d2x0,ut,wax1,wax2,d0x2,d1x2,bzero,wax0]
    ·linarith only[d2x3,cm,h.q.he.1,d2x1,ie,high.eq,g0x0,h.q.hv.1,lm,d2x0,ut,wax1,wax2,d0x2,d1x2,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,av,h.q.he.1,high.w2,ie,g0x0,lm,cm,high.eq,bone,h.q.hi,h.q.hL,y7,d0x1,d1x1,h.pay.floor,wax0]
     ·linarith only[d2x3,high.eq,h.q.hi,d2x1,h.q.he.1,g0x0,cm,h.q.hv.1,d2x0,ut,h.q.hL,y7,d0x1,high.w2,d1x1,bzero,wax0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d2x3,cm,h.q.ha,lm,g0x0,h.q.hi,d2x1,d3x0,d2x0,ut,h.q.hL,y7,d0x1,high.eq,d1x1,bzero,wax0]
      ·exfalso;linarith only[h.q.hi,d2x2,high.w2,h.q.he.2,d3x0,d3x1]
     ·linarith only[d2x3,h.q.hv.1,cm,high.eq,d2x1,g0x0,h.q.he.1,lm,d2x0,ut,h.q.hL,y7,d0x1,ie,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.he.1,cm,d2x1,high.eq,g0x0,h.q.hv.1,lm,d2x0,ut,h.q.hL,y7,d0x1,ie,d1x1,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,av,h.q.he.1,high.w2,ie,g0x0,cm,high.eq,lm,bone,h.q.hi,h.q.hL,wax1,d0x1,d1x1,h.pay.floor,ge8]
     ·linarith only[d2x3,high.eq,h.q.hv.1,d2x1,h.q.he.1,g0x0,cm,h.q.hi,high.w2,d2x0,ut,h.q.hL,wax1,d0x1,d1x1,bzero,ge8]
     ·linarith only[d2x3,ie,cm,high.w5,h.q.hi,g0x0,high.w2,h.q.he.2,d2x0,ut,h.q.hL,wax1,d0x1,high.eq,d1x1,bzero,ge8]
     ·linarith only[d2x3,lm,h.q.he.1,high.eq,d2x1,g0x0,h.q.hv.1,cm,d2x0,ut,h.q.hL,wax1,d0x1,ie,d1x1,bzero,ge8]
     ·linarith only[d2x3,h.q.hv.1,cm,d2x1,h.q.he.1,g0x0,high.eq,lm,d2x0,ut,h.q.hL,wax1,d0x1,ie,d1x1,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hv.1,d0x0,h.b0,h.q.hi,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,h.q.hv.1,bone,un,d0x1,y,y2,y3,bzero,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,g0x1,h.pay.floor,h.q.hi,lm,high.w2,ie,bone,h.q.he.1,g0x0,av,h.q.hL,y,y2,y3,high.eq,d0x0]
    ·linarith only[d1x3,h.q.hi,g0x1,h.q.he.1,high.eq,d1x1,g0x0,h.q.hv.1,d1x0,ut,h.q.hL,y,y2,high.w2,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,high.w5,h.q.hv.2,ie,high.w2,h.q.hi,d1x0,ut,h.q.hL,y,y2,high.eq,y3,bzero,d0x0]
    ·linarith only[d1x3,lm,h.q.hv.1,high.eq,ie,d1x1,g0x1,g0x0,h.q.he.1,d1x0,ut,h.q.hL,y,y2,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,h.q.he.1,high.eq,h.q.hv.1,ie,d1x1,lm,d1x0,ut,h.q.hL,y,y2,y3,bzero,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.he.1,d0x0,h.q.hv.1,high.eq,h.b0,h.q.hi,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.ha,high.eq,h.q.he.1,h.b0,ie,g0x0,d1x0,h.so,d0x1,y,y2,y3,bzero,d0x0]
    ·linarith only[d1x0,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,bone,h.so,un,h.pay.pos,d0x1,y,y2,y3,h.q.hv.1,g0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,ie,high.eq,h.pay.floor,h.q.he.1,cm,high.w2,av,bone,h.q.hL,y,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,lm,h.b0,h.q.hi,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,cm]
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
theorem G256Psi73psiex319a0n0R:JRulesB72 .e .psi 256 ⟨370434520901101539349650432,370434520901101539349650432,-737525885835465171097763840,81837055780788221056932544,286925887136944364491949376,-368762942917732585548881920,-61572185266519167560704320,0,12374666410609747876568705,645971327516850755260777472,8996127825241520113311744,-112451597815519001416396800,-159705985464197731561330374,0,15332726669750454873607454,0,1587977381997497165446250⟩ 10629114170637300393837330 5077149330848658803715082:=by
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
     ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[d2x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d2x2,d2x0,un,h.q.hL,z0x1,d0x1,d3x0,d1x1,bzero,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,d2x0,h.limit,d3x1,ezr,un,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
      ·linarith only[d3x0,ut,h.q.hv.1,ezr,d2x2,h.q.hc,erz,h.q.he.1,d2x0,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,erz,un,h.q.hc,h.q.he.1,h.q.hv.1,ezr,d2x0,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.limit,erz,h.q.hv.1,h.q.hc,h.q.he.1,un,d2x0,h.q.hL,z0x1,d0x1,ezr,d1x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d2x1,d6x0]
         ·linarith only[d2x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d6x0,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
         ·linarith only[d2x3,d6x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
         ·linarith only[d2x3,d6x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ut,h.limit,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[h.limit,d5x1,erz,h.q.hc,ezr,h.q.hv.2,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,d2x3,h.q.hc,ezr,h.q.hr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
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
         ·linarith only[d2x3,d2x0,h.q.he.1,ezr,h.q.hc,hz.hw,d5x0,erz,h.q.hr,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d5x1,erz,d5x0,h.q.he.1,h.q.hc,h.q.hr,ezr,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.limit,ezr,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.q.hr,d3x0,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,d3x0,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,ezr,h.q.hc,d2x3,erz,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.limit,h.q.he.1,h.q.hc,erz,h.q.hv.2,ezr,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[vw,h.q.he.1,vr,h.q.hv.2,d2x2,d3x0,d4x0,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d5x0,d2x1]
        ·linarith only[d2x3,h.q.hi,d3x0,ezr,h.q.hc,vr,d5x0,un,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x1,vr,ez,h.q.hc,h.q.hi,h.q.he.1,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d2x3,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,vr,ez,h.q.hi,h.q.hc,d2x3,h.q.hv.2,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d4x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,d2x0,h.q.he.1,ezr,h.q.hc,erz,d5x0,h.q.hr,hz.hw,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d2x3,d5x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,d3x0,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.2,d3x0,h.q.hr,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,ezr,h.q.he.1,h.q.hr,h.q.hc,d2x3,erz,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.limit,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d0x1,d3x0,d1x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[d2x3,rb,ez,vr,h.q.hv.2,h.q.hc,h.q.hi,ut,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,d2x1,h.q.hL,z0x1,d0x1,d1x2,h.pay.floor,z0x0]
     ·linarith only[h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,d2x0,ut,rb,h.q.hL,z0x1,d0x1,h.q.hi,d1x2,bzero,z0x0]
     ·linarith only[erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d2x0,ut,d2x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
     ·linarith only[ezr,ez,erz,h.q.hc,h.q.hi,d2x0,un,h.q.he.1,d2x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
     ·linarith only[h.q.hv.2,ezr,d2x2,h.q.hc,erz,d2x0,ut,d2x3,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x2,bzero,z0x0]
     ·linarith only[rb,ez,ezr,d2x0,h.q.hc,h.limit,uv,h.q.he.1,d2x3,h.q.hL,z0x1,d0x1,h.q.hi,d1x2,bzero,z0x0]
     ·linarith only[rb,ez,ezr,d2x0,h.q.hc,h.limit,un,h.q.he.1,d2x3,h.q.hL,z0x1,d0x1,h.q.hi,d1x2,bzero,z0x0]
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[hz.hw,ez,ezr,h.q.hc,uv,h.q.hv.2,erz,bone,rb,h.q.hL,z0x1,d0x2,d1x1,bzero,z0x0]
    ·linarith only[hz.hw,ez,ezr,h.q.hc,uv,h.q.hv.2,erz,bone,rb,h.q.hL,z0x1,d0x2,d1x2,bzero,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,z0x1,d0x1,d1x1,h.pay.floor,z0x0]
     ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
     ·linarith only[d2x3,erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
     ·linarith only[d2x3,ezr,ez,erz,h.q.hc,h.q.hi,d2x0,un,h.q.he.1,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
     ·linarith only[d2x3,h.q.hv.2,ezr,d2x2,h.q.hc,erz,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
     ·linarith only[d2x3,rb,ez,ezr,d2x0,h.q.hc,h.limit,uv,h.q.he.1,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
     ·linarith only[d2x3,rb,ez,ezr,d2x0,h.q.hc,h.limit,un,h.q.he.1,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·linarith only[rb,hz.hw,ezr,h.q.hc,uv,h.q.hv.2,erz,bone,h.q.hL,z0x1,d0x1,ez,d1x1,bzero,z0x0]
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
    ·linarith only[h.q.hi,d1x0,ie,h.q.hK,h.q.hc,h.q.he.2,h.pay.pos,bone,h.q.hL,z0x1,d0x1,uv,jetCost,bzero,hg]
    ·linarith only[z0x0,d1x0,ie,h.so,h.q.hi,h.q.hc,h.b0,h.q.he.1,av,h.pay.pos,bone,un,h.q.hL,z0x1,d0x1,jetCost,bzero,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,ie,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·linarith only[h.pay.pos,ie,her,gr,h.b0,h.q.hc,h.q.he.1,h.q.hi,uv,bone,d0x1,z0x2,d0x2,h.so,jetCost,bzero,z0x0]
   ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,gr,av,cm,h.q.hi,uv,bone,h.q.hL,z0x2,d0x1,jetCost,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,bone,cm,uv,h.q.hi,h.q.hL,z0x2,d0x1,jetCost,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,uv,cm,h.q.hi,bone,h.q.hL,z0x1,d0x1,jetCost,bzero,z0x0]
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
    ·linarith only[hk,h.q.he.1,h.so,h.q.hi,d2x0,h.q.hc,h.b0,ie,av,h.pay.pos,bone,un,d1x0,wax1,d0x1,d1x1,lmu,bzero,hg]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,d1x0,wax1,d0x1,d1x1,lmu,bzero,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.hi,d2x0,h.q.hc,h.b0,ie,av,h.pay.pos,bone,un,wax3,d1x0,hg,d0x3,d1x3,bzero,wax1]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,wax3,d1x0,hg,d0x3,d1x3,bzero,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.hi,d1x0,h.q.hc,h.b0,ie,av,h.pay.pos,bone,un,hg,d2x0,d0x3,d1x3,lmu,bzero,wax3]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,hg,d2x0,d0x3,d1x3,lmu,bzero,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,re,h.so,h.q.hi,d2x0,g0x0,h.b0,ie,av,h.pay.pos,bone,uk,d1x2,cm,d0x2,ur,lmu,bzero,wax2]
    ·have d3x0:=d2x0
     have d4x0:=d2x0
     rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
     ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
      ·linarith only[h.q.hK,hk,h.q.he.1,d6x0,g0x0,h.q.hr,h.q.hi,h.pay.pos,d5x0,d1x2,cm,d0x2,wax0,ur,bzero,wax2]
      ·have vr:=hv d6x0
       linarith only[h.so,hk,uv,g0x0,h.b0,h.q.hi,ie,h.pay.pos,d6x0,d5x0,d1x2,cm,d0x2,wax0,rv,bzero,wax2]
     ·linarith only[h.q.hK,hk,h.q.hs,d5x0,h.q.hi,g0x0,ie,h.pay.pos,bone,ur,d1x2,cm,d0x2,wax0,rv,wax2]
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
     ·linarith only[hk,h.q.he.1,h.so,h.q.hi,d0x0,av,h.b0,ie,cm,h.pay.pos,bone,un,y2,hL,y,lmu3,d2x0,y3,d1x0,bzero,g0x0]
     ·linarith only[cm,hk,d2x0,h.q.he.1,d0x0,h.so,h.b0,un,ie,h.q.hi,bone,y,h.pay.pos,h.q.hr,lmu3,y2,av,y3,d1x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d1x0,re,d0x0,h.so,h.b0,un,ie,h.q.hi,bone,y2,h.pay.pos,lmu3,h.q.hr,y,av,y3,d2x0,bzero,g0x0]
     ·linarith only[cm,hk,d1x0,re,d0x0,h.so,h.b0,ue,ie,h.q.hi,bone,y2,h.pay.pos,rv,y,d2x0,av,y3,lmu3,bzero,g0x0]
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d0x0,h.q.he.1,d1x0,h.so,h.b0,un,ie,h.q.hi,bone,h.pay.pos,lmu2,y,y2,d2x0,av,y3,lmu3,bzero,g0x0]
     ·linarith only[cm,hk,h.q.he.1,d1x0,h.so,h.b0,un,ie,h.q.hi,bone,y,h.pay.pos,h.q.hr,lmu2,y2,av,y3,d2x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,re,d2x0,h.so,h.b0,un,ie,h.q.hi,bone,y2,h.pay.pos,lmu,h.q.hr,y,av,y3,d1x0,bzero,g0x0]
     ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,uv,bone,y2,d3x0,y,lmu3,d2x0,y3,d1x0,bzero,g0x0]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exfalso;linarith only[d4x0,g0x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·linarith only[uk,d3x0,h.q.he.1,d5x0,hk,h.q.hr,h.q.hi,h.pay.pos,d6x0,d4x1,y2,ur,y,d2x0,y3,d1x0,bzero,g0x0]
         ·linarith only[h.q.hK,d3x0,h.q.he.1,d6x0,d5x0,hk,h.q.hi,h.pay.pos,bone,ur,d4x1,y2,h.q.hr,y,d2x0,y3,d1x0,g0x0]
        ·have vr:=hv d5x0
         linarith only[h.so,d3x0,ut,hk,h.b0,h.q.hi,ie,h.pay.pos,d5x0,d5x4,d4x1,y2,rv,y,d2x0,y3,d1x0,bzero,g0x0]
       ·linarith only[h.so,d3x0,h.q.hi,d4x1,h.b0,ie,h.pay.pos,uv,bone,hk,y2,rv,y,d2x0,ur,y3,d1x0,bzero,d4x0]
       ·linarith only[h.so,d3x0,h.q.hi,d4x1,h.b0,ie,h.pay.pos,uv,bone,hk,y2,rv,y,d2x0,ur,y3,d1x0,bzero,d4x0]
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
    ·rcases step53 r (230) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d4x0|d4x0
      ·exfalso;linarith only[d4x0,high.eq,h.q.he.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,h.q.hv.2,wax0]
      ·exfalso;linarith only[d4x0,high.eq,h.so,h.q.ha,d3x0,h.b0,wax0,hg,h.q.hv.1,ie]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with d6x0|d6x0
        ·linarith only[d6x0,h.pay.pos,h.so,d3x0,wax0,g0x0,h.b0,d5x0,d4x0,cm,d2x0,h.q.hL,wax1,d0x1,d1x1,bzero,h.q.hi]
        ·rcases step53 k (141) with d7x0|d7x0
         ·linarith only[d6x0,cm,h.pay.pos,d4x0,d7x0,ie,g0x0,h.b0,h.so,d2x0,h.q.hL,wax1,d0x1,h.q.hv.1,d1x1,bzero,wax0]
         ·linarith only[h.q.he.1,d6x0,wax0,h.pay.pos,h.q.hi,g0x0,d5x0,d4x0,cm,d2x0,h.q.hL,wax1,d0x1,d7x0,d1x1,bzero]
       ·rcases splitGap53 h.q.hp (by decide) (115) with d6x0|d6x0
        ·exfalso;linarith only[d6x0,wax0,h.q.he.2,d5x3,d5x1,hg,high.eq]
        ·linarith only[d6x0,h.pay.floor,wax0,uv,d5x0,h.q.hi,g0x0,cm,high.eq,d2x0,h.q.hL,wax1,d0x1,d5x1,d1x1,bzero,ie]
      ·rcases step53 k (141) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·exfalso;linarith only[h.so,h.q.hv.1,ie,d5x0,h.b0,hg,d4x2,high.eq,d6x0,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (115) with d7x0|d7x0
         ·exfalso;linarith only[hg,h.q.he.2,h.q.hv.2,h.q.hv.1,h.so,h.b0,d4x2,high.eq,d7x0,wax0]
         ·linarith only[cm,h.so,um,d5x0,g0x0,h.b0,d6x0,d7x0,uv,d2x0,h.q.hL,wax1,d0x1,h.pay.pos,d1x1,bzero,wax0]
       ·rcases h.fix with d6x0|⟨d6x0,d6x1,d6x2⟩
        ·exfalso;linarith only[d4x1,d6x0]
        ·rcases step53 r (232) with d7x0|d7x0
         ·exfalso;linarith only[d4x2,d7x0,high.eq,d5x0,hg,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (116) with d8x0|d8x0
          ·linarith only[d6x2,d7x0,d5x0,high.eq,h.q.hi,cm,g0x0,d8x0,d6x1,uv,wax0,h.q.hL,wax1,d0x1,bone,d1x1,d2x0]
          ·linarith only[d6x2,h.q.hi,high.eq,d4x0,ie,g0x0,d8x0,cm,uv,bone,h.q.hL,wax1,d0x1,d5x0,d1x1,d2x0,wax0]
    ·rcases step53 r (230) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d4x0|d4x0
      ·exfalso;linarith only[high.eq,h.q.he.2,h.q.ha,h.so,h.b0,hg,h.q.hv.2,d4x0,h.q.hv.1,wax0]
      ·exfalso;linarith only[d4x0,high.eq,h.so,h.q.ha,h.b0,wax0,hg,h.q.hv.1,d3x0,ie]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with d6x0|d6x0
        ·linarith only[d2x0,h.pay.pos,d5x0,d3x0,wax0,g0x0,h.b0,d4x0,h.so,cm,d6x0,h.q.hL,wax1,d0x1,d1x1,h.q.hi,bone]
        ·rcases step53 k (141) with d7x0|d7x0
         ·linarith only[d2x0,bone,h.pay.pos,d5x0,d7x0,ie,g0x0,h.b0,h.so,d6x0,h.q.hL,wax1,d0x1,h.q.hv.1,d1x1,cm,wax0]
         ·linarith only[d2x0,d6x0,wax0,d5x0,bone,h.q.hi,g0x0,d4x0,cm,h.q.he.1,h.q.hL,wax1,d0x1,d7x0,d1x1,h.pay.pos]
       ·linarith only[h.q.hi,h.so,um,d4x0,wax0,h.q.hc,h.b0,d2x0,d5x2,hg,high.eq,h.pay.pos,h.q.hL,wax1,d0x1,bone,d1x1,h.q.he.1]
      ·exfalso;linarith only[d2x0,un,d4x4]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (102) with d3x0|d3x0
     ·rcases step53 r (204) with d4x0|d4x0
      ·exfalso;linarith only[h.b0,high.eq,h.q.hv.1,h.q.ha,d4x0,h.so,hg,h.q.hv.2,wax0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·linarith only[d4x0,h.pay.pos,av,d6x0,la,h.q.hc,h.b0,d5x0,d3x0,hg,high.eq,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
        ·exfalso;linarith only[h.so,d6x2,d3x0,h.b0,h.q.hv.1,h.q.hv.2,hg,high.eq,h.q.he.2,wax0]
       ·exfalso;linarith only[h.q.he.2,d5x1,d3x0,d5x3,hg,high.eq,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[d3x0,h.pay.pos,g0x0,h.b0,h.so,cm,h.q.he.1,h.q.hi,ie,d2x0,wax1,wax3,d0x3,d4x0,d1x3,bzero,wax0]
      ·rcases step53 r (206) with d5x0|d5x0
       ·exfalso;linarith only[d3x0,h.so,high.eq,d5x0,d4x2,ie,hg,h.q.hv.1,h.b0,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (103) with d6x0|d6x0
        ·linarith only[h.q.hi,d4x1,h.so,d5x0,g0x0,h.b0,h.pay.pos,cm,uv,d2x0,wax1,wax3,d0x3,d6x0,d1x3,bzero,wax0]
        ·linarith only[d6x0,d4x1,uv,h.q.he.1,g0x0,h.b0,cm,h.so,h.q.hi,d2x0,wax1,wax3,d0x3,h.pay.pos,d1x3,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (102) with d3x0|d3x0
     ·rcases step53 r (204) with d4x0|d4x0
      ·exfalso;linarith only[h.b0,high.eq,h.q.ha,d4x0,hg,h.q.hv.2,h.so,h.q.hv.1,wax0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[d4x0,h.pay.pos,av,h.q.ha,la,h.q.hc,h.b0,d5x0,d3x0,d2x0,high.eq,bone,wax1,wax3,d0x3,d1x3,hg,wax0]
       ·exfalso;linarith only[d5x4,un,d2x0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[d3x0,h.pay.pos,g0x0,h.b0,h.q.he.1,bone,d4x0,d2x0,ie,h.q.hi,wax1,wax3,d0x3,h.so,d1x3,cm,wax0]
      ·linarith only[h.so,high.eq,h.q.he.1,d4x2,h.q.hc,h.q.hi,hg,d4x0,uv,d2x0,h.b0,wax1,wax3,d0x3,bone,d1x3,h.pay.pos,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (89) with d3x0|d3x0
     ·rcases step53 k (165) with d4x0|d4x0
      ·exfalso;linarith only[high.eq,h.q.hv.1,h.q.hv.2,h.q.ha,h.so,h.b0,hg,d4x0,wax0]
      ·linarith only[la,h.b0,av,d4x0,high.eq,h.q.hc,h.q.he.2,h.pay.pos,hg,d3x0,d2x0,un,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exfalso;linarith only[d5x0,d4x0,d2x0]
       ·linarith only[ie,high.eq,d3x0,h.pay.pos,d5x0,cm,g0x0,d2x0,h.q.hi,h.q.he.1,h.q.hL,wax2,d0x2,d4x0,d1x2,bzero,wax0]
       ·linarith only[d2x0,high.eq,d4x0,h.so,ie,h.q.hc,h.b0,hg,h.pay.pos,h.q.hi,d5x1,h.q.hL,wax2,d0x2,uv,d1x2,bzero,wax0]
       ·linarith only[h.pay.floor,h.q.he.2,high.eq,h.so,h.q.hv.2,h.q.hc,h.b0,d5x2,hg,d4x0,d2x0,h.q.hL,wax2,d0x2,h.q.hv.1,d1x2,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (90) with d5x0|d5x0
       ·rcases step53 r (180) with d6x0|d6x0
        ·exfalso;linarith only[h.b0,high.eq,h.q.hv.1,d4x2,ie,h.so,d3x0,hg,d6x0,wax0]
        ·linarith only[d5x0,high.eq,d6x0,d4x2,uv,h.q.hc,h.pay.pos,h.so,hg,h.q.hv.1,d2x0,h.q.hL,wax2,d0x2,h.b0,d1x2,bzero,wax0]
       ·linarith only[h.q.hi,d5x0,h.so,h.b0,g0x0,h.q.he.1,uv,d4x1,cm,d2x0,h.q.hL,wax2,d0x2,h.pay.pos,d1x2,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (89) with d3x0|d3x0
     ·rcases step53 k (165) with d4x0|d4x0
      ·exfalso;linarith only[high.eq,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,hg,d4x0,h.so,wax0]
      ·linarith only[la,h.b0,av,d2x0,d4x0,high.eq,h.q.hc,h.q.he.2,h.pay.pos,hg,bone,un,h.q.hL,wax2,d0x2,d1x2,d3x0,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases step53 k (166) with d5x0|d5x0
       ·linarith only[h.so,bone,ie,h.q.hv.1,d3x0,g0x0,h.b0,h.pay.pos,d2x0,d4x0,d5x0,h.q.hL,wax2,d0x2,d1x2,cm,wax0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith only[bone,d3x0,h.pay.pos,h.q.he.1,h.q.hi,g0x0,d4x0,d2x0,d6x0,cm,h.q.hL,wax2,d0x2,d5x0,d1x2,wax0]
        ·exfalso;linarith only[d2x0,un,d6x4]
      ·linarith only[h.b0,high.eq,h.so,d2x0,d4x2,h.q.hi,h.q.hc,h.q.he.1,hg,d4x0,h.pay.pos,h.q.hL,wax2,d0x2,bone,d1x2,uv,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,_⟩:=jetCell
    rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·linarith only[d2x1,av,high.w2,lm,g0x0,ie,cm,high.eq,bone,h.q.hi,wax1,wax2,d0x2,uv,d1x2,h.pay.floor,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
     ·rcases step53 r (170) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d2x1,d4x0,lm,hg,high.eq,h.q.ha]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 p (798) with d6x0|d6x0
        ·exfalso;linarith only[d2x3,high.eq,h.q.hv.2,h.q.hv.1,g0x0,d2x1,h.q.he.2,d6x0,d3x0,wax0]
        ·rcases step53 k (213) with d7x0|d7x0
         ·linarith only[high.eq,d3x0,d7x0,h.q.hv.2,d4x0,g0x0,cm,d6x0,d2x2,d2x0,ut,wax1,wax2,d0x2,d1x2,bzero,wax0]
         ·linarith only[d2x3,d3x0,h.q.hi,av,h.q.he.2,hg,h.q.hc,d7x0,high.eq,d2x0,un,wax1,wax2,d0x2,d1x2,bzero,wax0]
       ·exfalso;linarith only[high.eq,d5x0,d5x1,high.w2,hg,h.q.hv.2,d3x0,h.q.he.2]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exfalso;linarith only[d2x0,d5x0]
       ·linarith only[d2x3,high.eq,h.q.he.1,h.q.hi,ie,g0x0,cm,d3x0,d2x0,ut,wax1,wax2,d0x2,d5x0,d1x2,bzero,wax0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exfalso;linarith only[d5x1,ay,d6x0]
        ·rcases step53 p (829) with d7x0|d7x0
         ·linarith only[d5x3,high.eq,d4x0,d7x0,ie,d3x0,g0x0,d2x1,cm,d2x0,ut,wax1,wax2,d0x2,d1x2,bzero,wax0]
         ·linarith only[d2x1,high.eq,d4x0,h.q.he.1,g0x0,d5x1,d7x0,h.q.hi,d2x0,ut,wax1,wax2,d0x2,cm,d1x2,bzero,wax0]
       ·linarith only[d5x3,d4x0,d2x1,h.q.hi,high.eq,g0x0,cm,d5x2,d2x0,ut,wax1,wax2,d0x2,d3x0,d1x2,bzero,wax0]
      ·linarith only[d2x3,ie,d4x0,high.eq,g0x0,h.q.hi,cm,d3x0,uv,d2x0,wax1,wax2,d0x2,d4x1,d1x2,bzero,wax0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 k (213) with d4x0|d4x0
      ·exfalso;linarith only[lm,d3x0,g0x0,h.q.he.2,d2x1,d4x0,high.eq,wax0]
      ·linarith only[d2x3,high.eq,d2x2,hg,h.q.hc,d4x0,d2x1,d3x0,d2x0,ut,wax1,wax2,d0x2,h.q.hi,d1x2,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d2x2,high.w2,h.q.he.2,d3x0,d3x1]
    ·linarith only[d2x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d2x1,cm,d2x0,ut,wax1,wax2,d0x2,ie,d1x2,bzero,wax0]
    ·linarith only[d2x3,h.q.he.1,cm,d2x1,high.eq,g0x0,h.q.hi,lm,d2x0,ut,wax1,wax2,d0x2,ie,d1x2,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,av,high.w2,ie,g0x0,lm,cm,high.eq,bone,h.q.hi,h.q.hL,y7,d0x1,uv,d1x1,h.pay.floor,wax0]
     ·linarith only[d2x3,high.eq,h.q.hi,d2x1,h.q.he.1,g0x0,cm,ie,d2x0,ut,h.q.hL,y7,d0x1,high.w2,d1x1,bzero,wax0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d2x3,cm,h.q.ha,lm,g0x0,h.q.hi,d2x1,d3x0,d2x0,ut,h.q.hL,y7,d0x1,high.eq,d1x1,bzero,wax0]
      ·exfalso;linarith only[h.q.hi,d2x2,high.w2,h.q.he.2,d3x0,d3x1]
     ·linarith only[d2x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d2x1,cm,d2x0,ut,h.q.hL,y7,d0x1,ie,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hi,cm,d2x1,h.q.he.1,g0x0,high.eq,lm,d2x0,ut,h.q.hL,y7,d0x1,ie,d1x1,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,av,high.w2,ie,g0x0,cm,high.eq,lm,bone,h.q.hi,h.q.hL,wax1,d0x1,uv,d1x1,h.pay.floor,ge8]
     ·linarith only[d2x3,high.eq,ie,d2x1,h.q.he.1,g0x0,cm,h.q.hi,high.w2,d2x0,ut,h.q.hL,wax1,d0x1,d1x1,bzero,ge8]
     ·linarith only[d2x3,ie,cm,high.w5,h.q.hi,g0x0,high.w2,h.q.he.2,d2x0,ut,h.q.hL,wax1,d0x1,high.eq,d1x1,bzero,ge8]
     ·linarith only[d2x3,lm,h.q.he.1,high.eq,d2x1,g0x0,h.q.hi,cm,d2x0,ut,h.q.hL,wax1,d0x1,ie,d1x1,bzero,ge8]
     ·linarith only[d2x3,h.q.hi,cm,d2x1,h.q.he.1,g0x0,high.eq,lm,d2x0,ut,h.q.hL,wax1,d0x1,ie,d1x1,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hi,d0x0,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,ie,bone,un,d0x1,y,y2,y3,bzero,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,g0x1,high.w2,lm,av,ie,g0x0,high.eq,bone,h.q.hi,h.q.hL,y,y2,uv,y3,h.pay.floor,d0x0]
    ·linarith only[d1x3,h.q.hi,g0x1,h.q.he.1,high.eq,d1x1,g0x0,ie,d1x0,ut,h.q.hL,y,y2,high.w2,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,high.w5,high.w2,h.q.hi,ie,h.q.he.2,d1x0,ut,h.q.hL,y,y2,high.eq,y3,bzero,d0x0]
    ·linarith only[d1x3,h.q.hi,g0x0,high.eq,lm,d1x1,h.q.he.1,g0x1,d1x0,ut,h.q.hL,y,y2,ie,y3,bzero,d0x0]
    ·linarith only[d1x3,g0x1,h.q.hi,d1x1,high.eq,h.q.he.1,g0x0,lm,d1x0,ut,h.q.hL,y,y2,ie,y3,bzero,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.he.1,d0x0,h.q.hi,high.eq,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,ie,g0x0,d1x0,h.so,d0x1,y,y2,y3,bzero,d0x0]
    ·linarith only[d1x0,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,bone,h.so,un,h.pay.pos,d0x1,y,y2,y3,ie,g0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,ie,high.eq,h.pay.floor,cm,high.w2,av,bone,h.q.hL,y,y2,uv,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,h.q.ha,h.b0,h.q.hi,h.so,h.pay.pos,bone,ie,h.q.hL,y,y2,y3,bzero,g0x0]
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
theorem G64Psi73psizx324a0n0sb:JRulesB72 .z .psi 64 ⟨168829006333145316836176497073967275712,168829006333145316836176497073967275712,-273113903730158905172742393987681939648,21811238743078897614597474904763500584,134226102908342443949883954176658373656,-156037341651421341564481429081421874240,-17149540829604880341622989270398308248,0,7121024556852532112688211192909635252,273113903730158905172742393987681939648,5001330080806532925320100072749953856,-58538281039368781804130482453130032704,-81427180912771637135288314982573012529,0,6852683638888615564890196570753461219,0,604719903213081115031895909824476253⟩ 5811433325087035618443345394938659823 0:=by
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
    ·linarith only[z0x0,h.q.hi,erz,h.q.hv.1,h.q.hc,ezr,h.pay.pos,d1x0,z0x1,z0x3,d0x3,bzero]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x3,d0x3,d1x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[z0x0,h.q.hi,erz,h.q.hv.1,h.q.hc,ezr,h.pay.pos,d1x0,z0x1,z0x3,d0x4,bzero]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d1x0,z0x1,z0x3,d0x4]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hv.1,ez,az,hz.hw,h.q.hc,d1x0,h.q.hv.2,h.pay.pos,um,bone,h.q.hL,z0x1,d0x1,bzero,z0x0]
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,z0x1,d0x1,h.pay.floor,z0x0]
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d3x0,d2x0]
      ·linarith only[d1x0,h.limit,ez,ezr,d2x0,h.q.hc,d3x1,un,h.q.he.1,h.q.hL,z0x1,d0x1,h.q.hi,bzero,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d4x0,d3x1]
       ·linarith only[d3x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d3x2,d2x0,un,h.q.hL,z0x1,d0x1,d4x0,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
       ·linarith only[d4x0,un,h.q.hv.2,h.q.hc,ezr,h.limit,d4x1,d2x0,erz,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.1,ezr,d3x2,h.q.hc,erz,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,d2x0,h.q.hc,h.q.he.1,erz,h.q.hv.1,ezr,un,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
       ·linarith only[d4x0,d2x0,h.limit,erz,h.q.hv.1,h.q.hc,h.q.he.1,un,h.q.hv.2,h.q.hL,z0x1,d0x1,ezr,bzero,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d3x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d5x0,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.1,h.q.hr,h.q.hv.2,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d3x3,d5x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[h.limit,d6x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
        ·linarith only[d3x3,d5x0,h.q.he.1,h.q.hc,ezr,h.q.hr,erz,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d3x3,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.hv.2,h.q.hc,ezr,h.limit,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,d3x3,h.q.he.1,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.limit,erz,h.q.hc,ezr,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d3x3,vr,ez,d1x0,h.q.hc,h.q.hi,h.q.he.1,uv,d2x0,h.q.hL,z0x1,d0x1,d4x1,bzero,z0x0]
      ·linarith only[d3x3,h.q.hv.2,h.q.hv.1,d3x2,h.q.hc,erz,ez,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,ezr,ut,h.q.he.1,h.q.hc,d6x0,h.q.hr,d2x0,erz,h.q.hL,z0x1,d0x1,d7x0,bzero,z0x0]
          ·linarith only[h.limit,d7x0,h.q.hv.1,ez,h.q.hc,h.q.he.1,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,erz,bzero,z0x0]
         ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[d6x1,h.q.hr,d6x0,h.q.he.1,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d7x0,bzero,z0x0]
          ·linarith only[d7x1,h.limit,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
         ·linarith only[d3x3,d6x0,h.q.he.1,ezr,h.q.hc,erz,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d3x3,d2x0,un,h.q.hL,z0x1,d0x1,d7x0,bzero,z0x0]
          ·linarith only[d7x0,ezr,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d3x3,d2x0,un,h.q.hL,z0x1,d0x1,d7x0,bzero,z0x0]
          ·linarith only[d7x0,ezr,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d2x0,d6x0]
         ·exfalso;linarith only[d6x0,d3x1]
         ·linarith only[h.limit,d2x0,h.q.hi,re,ut,h.q.hc,d4x0,d6x0,h.q.hr,d5x0,h.q.hL,z0x1,d0x1,bzero,z0x0]
         ·linarith only[h.q.hr,d6x1,re,h.limit,h.q.hc,d5x0,h.q.hi,d4x0,d2x0,ut,h.q.hL,z0x1,d0x1,bzero,z0x0]
         ·linarith only[h.q.hr,d6x0,re,d5x0,h.q.hc,av,h.q.hi,d4x0,d2x0,un,h.q.hL,z0x1,d0x1,bzero,z0x0]
         ·linarith only[d6x0,re,h.q.hi,d5x0,h.q.hc,h.limit,h.q.hr,d4x0,d2x0,ut,h.q.hL,z0x1,d0x1,bzero,z0x0]
         ·linarith only[d6x0,re,h.q.hi,d5x0,h.q.hc,h.limit,h.q.hr,d4x0,d2x0,ut,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d3x3,d1x0,ez,h.q.he.1,h.q.hc,h.q.hi,vr,uv,d2x0,h.q.hL,z0x1,d0x1,d4x1,bzero,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d3x3,erz,ut,h.q.hr,h.q.hc,d5x0,ezr,d2x0,h.q.he.1,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[h.limit,d6x0,h.q.hv.1,ez,h.q.hc,h.q.he.1,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,erz,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d3x3,d5x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x1,h.limit,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
        ·linarith only[d3x3,d5x0,h.q.he.1,hz.hw,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d3x3,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.2,h.q.he.1,d4x0,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d3x3,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.2,h.q.hr,ezr,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d3x3,d1x0,ez,h.q.he.1,h.q.hc,h.q.hi,vr,uv,d2x0,h.q.hL,z0x1,d0x1,d4x1,bzero,z0x0]
     ·linarith only[d2x2,hz.hw,ez,az,h.q.hr,h.q.hc,h.q.hv.2,bone,erz,h.q.hL,z0x1,d0x1,ezr,d1x0,z0x0]
   ·linarith only[hz.hw,ez,az,h.pay.floor,h.q.hc,h.q.hv.1,h.q.hv.2,ezr,bone,rb,h.q.hL,z0x1,d0x2,bzero,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[hz.hw,h.q.he.1,az,d1x0,h.b0,h.q.hv.1,h.q.hv.2,h.so,z0x0]
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,z0x1,d0x1,h.pay.floor,z0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.q.hv.2,bone,erz,h.q.hL,z0x1,d0x1,ezr,d1x0,z0x0]
     ·linarith only[d1x0,h.limit,ez,ezr,d2x0,h.q.hc,d2x1,un,h.q.he.1,h.q.hL,z0x1,d0x1,h.q.hi,bzero,z0x0]
     ·linarith only[d2x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
     ·linarith only[d2x3,ezr,ez,d1x0,h.q.hc,h.q.hi,d2x0,un,h.q.he.1,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
     ·linarith only[d2x3,h.q.hv.2,h.q.hv.1,d2x2,h.q.hc,erz,ez,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
     ·linarith only[d2x3,d1x0,ez,h.q.hi,h.q.hc,ezr,d2x0,un,h.q.he.1,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
     ·linarith only[d2x3,d1x0,ez,h.q.hi,h.q.hc,ezr,d2x0,un,h.q.he.1,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[rb,hz.hw,ez,ezr,h.q.hc,uv,h.q.hv.2,um,bone,h.q.hL,z0x1,d0x1,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,kz,bzero,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,kz,bzero,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x1,kz,bzero,d0x0]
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
    ·linarith only[h.q.hi,d1x0,ie,h.q.he.2,h.pay.floor,h.q.hc,av,uk,h.pay.pos,bone,h.q.hL,z0x1,d0x1,uv,bzero,hg]
    ·linarith only[z0x0,d1x0,ie,h.so,h.q.hi,h.q.hc,h.b0,h.q.he.1,av,h.pay.pos,bone,un,h.q.hL,z0x1,d0x1,bzero,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[d0x0,ie,h.q.hi,h.q.hc,h.b0,h.q.he.1,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,h.so,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x2,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[z0x0,h.q.hi,h.q.he.1,h.q.hc,h.b0,ie,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,h.so,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x2,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·linarith only[h.pay.pos,h.so,ie,her,gr,h.b0,uv,cm,h.q.hi,bone,d0x1,z0x2,d0x2,um,bzero,z0x0]
   ·linarith only[hw,h.pay.floor,ie,her,gr,av,cm,h.q.hi,uv,bone,h.q.hL,z0x2,d0x1,h.q.he.2,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,her,gr,bone,cm,uv,h.q.hi,h.q.hL,z0x2,d0x1,h.q.he.2,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,her,gr,uv,cm,h.q.hi,bone,h.q.hL,z0x1,d0x1,h.q.he.2,bzero,z0x0]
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
   have jlz : L<0 ∨ (2*64≤L ∧ L<4*64) ∨ 6*64≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   simp only[TSpec62,psiSpec,JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.he.1,h.so,h.q.hi,d1x0,h.q.hc,h.b0,ie,av,h.pay.pos,bone,un,d0x0,wax1,d0x1,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·have d3x0:=d1x0
      linarith only[hk,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,d0x0,wax1,d0x1,lmu,h.so,bzero,hg]
     ·have d3x0:=d1x0
      linarith only[d2x0,h.q.hi,hk,h.q.hc,h.b0,h.q.he.1,h.pay.pos,uv,bone,ie,wax1,d0x1,d0x0,h.so,d3x0,bzero,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.he.1,h.so,h.q.hi,h.q.hc,h.b0,ie,av,h.pay.pos,bone,un,wax3,d0x0,hg,d0x3,d2x0,bzero,wax1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·have d3x0:=d1x0
      linarith only[hk,h.q.hi,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,wax3,d0x0,hg,d0x3,h.so,d3x0,bzero,wax1]
     ·have d3x0:=d1x0
      linarith only[h.q.hi,hk,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,wax3,d0x0,hg,d0x3,d2x0,h.so,d3x0,bzero]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.he.1,h.so,h.q.hi,d0x0,h.q.hc,h.b0,ie,av,h.pay.pos,bone,un,hg,d1x0,d0x3,lmu,bzero,wax3]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·have d3x0:=d1x0
      have d4x0:=d1x0
      rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
      ·linarith only[hk,h.q.hi,wax0,h.q.hc,h.b0,ut,ie,h.pay.pos,uv,d5x0,hg,d1x0,d0x3,lmu,h.so,bzero,wax3]
      ·rcases step53 k (10) with d6x0|d6x0
       ·linarith only[hk,h.so,d6x0,g0x0,lmu,h.b0,uv,ie,h.pay.pos,h.q.hv.1,d2x0,cm,d1x0,d0x3,bone,bzero,wax3]
       ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
        ·exfalso;linarith only[d5x0,d7x0]
        ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
         ·linarith only[bone,hk,d5x1,ie,wax0,h.q.hc,h.q.hi,h.pay.pos,d8x0,hg,d1x0,d0x3,lmu,d6x0,bzero,wax3]
         ·linarith only[bone,hk,h.q.he.1,d8x2,d7x1,wax0,g0x0,uv,h.q.hi,lmu,cm,d1x0,d0x3,d6x0,d8x0,bzero,wax3]
     ·have d3x0:=d1x0
      linarith only[h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,uv,bone,hg,hk,d0x3,d2x0,h.so,d3x0,bzero,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,re,h.so,h.q.hi,d1x0,g0x0,h.b0,ie,av,h.pay.pos,bone,uk,ur,cm,d0x2,lmu,bzero,wax2]
    ·have d2x0:=d1x0
     have d3x0:=d1x0
     rcases jlz with d4x0|⟨d4x0,d4x1⟩|d4x0
     ·exfalso;linarith only[d4x0,wax0]
     ·exfalso;linarith only[d4x1,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
      ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
       ·linarith only[h.q.hK,hk,h.q.he.1,d6x0,g0x0,h.q.hi,h.pay.pos,d5x0,cm,d0x2,d4x0,ur,bzero,wax2]
       ·have vr:=hv d6x0
        linarith only[h.so,hk,uv,g0x0,h.b0,h.q.hi,ie,h.pay.pos,d6x0,d5x0,cm,d0x2,d4x0,rv,bzero,wax2]
      ·linarith only[h.q.hK,hk,h.q.he.1,d5x0,h.q.hi,g0x0,ie,h.pay.pos,bone,un,cm,d0x2,d4x0,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.hi,d0x0,av,h.b0,ie,cm,h.pay.pos,bone,un,y2,y,hL,lmu3,d2x0,d1x0,bzero,g0x0]
     ·linarith only[cm,hk,d2x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,ie,h.q.hr,bone,y,h.q.hi,h.pay.pos,lmu3,y2,av,d1x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d1x0,uk,d0x0,h.so,h.b0,re,ie,h.q.hr,bone,y2,h.q.hi,lmu3,h.pay.pos,y,av,d2x0,bzero,g0x0]
     ·linarith only[cm,hk,ur,d1x0,h.q.he.1,d0x0,h.so,h.b0,ie,rv,bone,y2,h.q.hi,h.pay.pos,y,d2x0,av,lmu3,bzero,g0x0]
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hi,d0x0,h.q.ha,d1x0,h.so,h.b0,h.q.he.1,ie,bone,h.pay.pos,lmu2,y,y2,d2x0,av,lmu3,bzero,g0x0]
     ·linarith only[cm,hk,h.q.ha,d1x0,h.so,h.b0,h.q.he.1,ie,h.q.hr,bone,y,h.q.hi,h.pay.pos,lmu2,y2,av,d2x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,uk,d2x0,h.so,h.b0,re,ie,h.q.hr,bone,y2,h.q.hi,lmu,h.pay.pos,y,av,d1x0,bzero,g0x0]
     ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[hk,h.q.hi,d0x0,ie,h.b0,h.q.he.1,cm,h.pay.pos,uv,bone,y2,d3x0,y,lmu3,d2x0,h.so,d1x0,bzero,g0x0]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exfalso;linarith only[d4x0,g0x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·linarith only[uk,d3x0,h.q.he.1,d5x0,hk,h.q.hi,h.pay.pos,d6x0,d4x1,y2,ur,y,d2x0,um,d1x0,bzero,g0x0]
         ·linarith only[h.q.hK,d3x0,h.q.he.1,d6x0,d5x0,hk,h.q.hi,h.pay.pos,bone,un,d4x1,y2,h.q.hr,y,d2x0,d1x0,g0x0]
        ·have vr:=hv d5x0
         linarith only[h.so,d3x0,ut,hk,h.b0,h.q.hi,ie,h.pay.pos,d5x0,d5x4,d4x1,y2,rv,y,d2x0,d1x0,bzero,g0x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·rcases nearDiv53 nuq2 with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[h.so,d3x0,h.q.he.1,d5x0,d4x1,h.b0,ie,h.pay.pos,d6x0,hk,y2,d7x0,y,d2x0,um,d1x0,bzero,d4x0]
          ·linarith only[h.q.hK,d3x0,h.q.he.1,d5x0,d7x1,h.q.hs,h.q.hi,h.pay.pos,d6x0,hk,ur,d4x1,y,d2x0,y2,bzero,d4x0]
         ·linarith only[h.q.hK,d3x0,h.q.he.1,d6x0,d5x0,d4x1,h.q.hi,h.pay.pos,bone,un,hk,y2,h.q.hr,y,d2x0,d1x0,d4x0]
        ·have vr:=hv d5x0
         linarith only[h.so,d3x0,ut,d4x1,h.b0,h.q.hi,ie,h.pay.pos,d5x0,d5x4,hk,y2,rv,y,d2x0,d1x0,bzero,d4x0]
       ·linarith only[h.so,d3x0,h.q.hi,d4x1,h.b0,ie,h.pay.pos,ur,bone,hk,y2,rv,y,d2x0,uv,d1x0,bzero,cm]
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
  ·have jlz : L<0 ∨ (2*64≤L ∧ L<4*64) ∨ 6*64≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,zSpec72,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,wax2,d0x2,bzero,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases step53 r (59) with d2x0|d2x0
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 r (57) with d4x0|d4x0
       ·linarith only[ie,high.eq,h.q.hv.1,h.q.ha,h.so,h.q.hc,h.b0,d4x0,hg,h.pay.pos,av,d1x0,h.q.hL,wax1,d0x1,bzero,wax0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 k (35) with d6x0|d6x0
         ·linarith only[h.pay.pos,h.q.hv.1,h.so,d3x0,d6x0,d4x0,g0x0,h.b0,ie,cm,d1x0,h.q.hL,wax1,d0x1,bzero,wax0]
         ·linarith only[cm,h.q.hi,d6x0,h.pay.pos,d4x0,g0x0,d5x0,d3x0,wax0,d1x0,h.q.hL,wax1,d0x1,bzero,ie]
        ·linarith only[av,hg,d3x0,h.q.hi,h.pay.pos,h.q.hc,h.b0,h.so,d5x1,wax0,high.eq,d1x0,h.q.hL,wax1,d0x1,bzero,ie]
      ·linarith only[ie,high.eq,h.so,d3x2,h.q.hc,d2x0,h.pay.pos,hg,h.q.hv.1,um,d1x0,h.q.hL,wax1,d0x1,h.b0,bzero,wax0]
     ·linarith only[h.pay.pos,h.q.he.1,cm,d2x0,h.so,g0x0,h.b0,wax0,d1x0,uv,h.q.hL,wax1,d0x1,h.q.hi,bzero,h.q.hv.1]
    ·rcases step53 r (57) with d2x0|d2x0
     ·linarith only[d1x0,high.eq,bone,h.q.ha,h.so,h.q.hc,h.b0,un,hg,h.pay.pos,h.q.hv.1,ie,h.q.hL,wax1,d0x1,d2x0,wax0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (35) with d4x0|d4x0
       ·linarith only[d1x0,bone,h.so,un,d4x0,d2x0,g0x0,h.b0,ie,cm,h.pay.pos,h.q.hL,wax1,d0x1,h.q.hv.1,wax0]
       ·linarith only[cm,d2x0,h.q.hi,d4x0,h.pay.pos,d1x0,g0x0,un,d3x0,wax0,bone,h.q.hL,wax1,d0x1,ie]
      ·exfalso;linarith only[d1x0,un,d3x4]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[ie,high.eq,h.b0,h.so,h.q.he.1,h.q.hi,h.q.hc,av,h.pay.pos,hg,bone,un,wax1,wax3,d0x3,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases step53 r (46) with d2x0|d2x0
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (22) with d4x0|d4x0
       ·rcases step53 r (44) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,d5x0,h.q.ha,high.eq,h.b0,hg,wax0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[d5x0,high.eq,h.pay.pos,d3x0,la,h.q.hc,h.b0,d6x0,d4x0,hg,av,d1x0,h.q.hL,wax2,d0x2,bzero,wax0]
         ·exfalso;linarith only[h.q.he.2,high.eq,d6x1,d6x3,hg,d4x0,wax0]
       ·linarith only[d4x0,ie,cm,h.q.he.1,g0x0,h.b0,d3x0,h.q.hi,h.pay.pos,d1x0,h.q.hL,wax2,d0x2,h.so,bzero,wax0]
      ·linarith only[h.b0,h.so,h.pay.pos,d2x0,d3x2,high.eq,h.q.hc,ie,hg,h.q.hv.1,um,d1x0,h.q.hL,wax2,d0x2,bzero,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (23) with d3x0|d3x0
      ·linarith only[h.q.hv.1,d3x0,cm,uv,h.q.hi,d2x0,g0x0,h.b0,h.so,h.pay.pos,d1x0,h.q.hL,wax2,d0x2,bzero,wax0]
      ·linarith only[h.q.hv.1,h.q.he.1,cm,uv,h.q.hi,g0x0,h.b0,d3x0,h.pay.pos,d1x0,h.q.hL,wax2,d0x2,h.so,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (22) with d2x0|d2x0
     ·rcases step53 r (44) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.ha,high.eq,hg,h.b0,d3x0,wax0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[d3x0,high.eq,h.pay.pos,h.q.ha,la,h.q.hc,h.b0,d4x0,d2x0,d1x0,un,bone,h.q.hL,wax2,d0x2,hg,wax0]
       ·exfalso;linarith only[d1x0,d4x4,un]
     ·linarith only[d2x0,d1x0,g0x0,bone,h.b0,h.pay.pos,un,h.q.hi,h.q.he.1,ie,h.q.hL,wax2,d0x2,h.so,cm,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,high.w2,h.q.hv.1,h.pay.floor,h.q.he.1,lm,g0x0,ie,cm,bone,av,wax1,wax2,d0x2,high.eq,wax0]
    ·rcases jlz with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exfalso;linarith only[d2x0,wax1]
     ·linarith only[d1x3,h.q.hv.1,d1x1,h.q.he.1,high.eq,g0x0,cm,d2x0,d1x0,ut,ie,wax2,d0x2,high.w2,bzero,wax0]
     ·linarith only[d2x0,h.q.hv.1,d1x1,h.q.he.1,high.eq,g0x0,cm,ie,d1x0,ut,d1x3,wax2,d0x2,high.w2,bzero,wax0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases jlz with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exfalso;linarith only[wax1,d3x0]
      ·linarith only[d1x3,cm,h.q.ha,lm,g0x0,h.q.hi,d3x0,d2x0,d1x0,ut,d1x1,wax2,d0x2,high.eq,bzero,wax0]
      ·linarith only[d3x0,cm,h.q.ha,lm,g0x0,h.q.hi,d1x1,d2x0,d1x0,ut,d1x3,wax2,d0x2,high.eq,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d2x0,d1x2,h.q.he.2,high.w2,d2x1]
    ·linarith only[d1x3,lm,h.q.hv.1,high.eq,d1x1,g0x0,cm,ie,h.q.he.1,d1x0,ut,wax1,wax2,d0x2,bzero,wax0]
    ·linarith only[d1x3,cm,h.q.he.1,d1x1,ie,high.eq,g0x0,h.q.hv.1,lm,d1x0,ut,wax1,wax2,d0x2,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d1x1,av,h.q.he.1,h.q.hi,ie,g0x0,lm,cm,high.eq,bone,un,h.q.hL,y7,d0x1,h.pay.floor,wax0]
     ·linarith only[d1x3,high.eq,h.q.hv.1,d1x1,h.q.he.1,g0x0,cm,ie,d1x0,ut,h.q.hL,y7,d0x1,high.w2,bzero,wax0]
     ·linarith only[d1x3,h.q.hi,cm,high.w5,high.w2,g0x0,ie,h.q.he.2,d1x0,ut,h.q.hL,y7,d0x1,high.eq,bzero,wax0]
     ·linarith only[d1x3,h.q.hv.1,cm,high.eq,d1x1,g0x0,h.q.he.1,lm,d1x0,ut,h.q.hL,y7,d0x1,ie,bzero,wax0]
     ·linarith only[d1x3,h.q.he.1,cm,d1x1,high.eq,g0x0,h.q.hv.1,lm,d1x0,ut,h.q.hL,y7,d0x1,ie,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d1x1,av,h.q.he.1,h.q.hi,ie,g0x0,cm,high.eq,lm,bone,un,h.q.hL,wax1,d0x1,h.pay.floor,ge8]
     ·linarith only[d1x3,high.eq,ie,d1x1,h.q.he.1,g0x0,cm,h.q.hv.1,high.w2,d1x0,ut,h.q.hL,wax1,d0x1,bzero,ge8]
     ·linarith only[d1x3,ie,cm,high.w5,h.q.hi,g0x0,high.w2,h.q.he.2,d1x0,ut,h.q.hL,wax1,d0x1,high.eq,bzero,ge8]
     ·linarith only[d1x3,lm,h.q.he.1,high.eq,d1x1,g0x0,h.q.hv.1,cm,d1x0,ut,h.q.hL,wax1,d0x1,ie,bzero,ge8]
     ·linarith only[d1x3,h.q.hv.1,cm,d1x1,h.q.he.1,g0x0,high.eq,lm,d1x0,ut,h.q.hL,wax1,d0x1,ie,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hi,d0x0,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,ie,bone,un,d0x1,y,y2,bzero,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,g0x1,h.pay.floor,h.q.hv.1,lm,high.w2,ie,bone,h.q.he.1,g0x0,av,h.q.hL,y,y2,high.eq,d0x0]
    ·linarith only[d1x3,h.q.hv.1,g0x1,h.q.he.1,high.eq,d1x1,g0x0,ie,d1x0,ut,h.q.hL,y,y2,high.w2,bzero,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,high.w5,h.q.hv.2,ie,high.w2,h.q.hi,d1x0,ut,h.q.hL,y,y2,high.eq,bzero,d0x0]
    ·linarith only[d1x3,lm,h.q.hv.1,high.eq,ie,d1x1,g0x1,g0x0,h.q.he.1,d1x0,ut,h.q.hL,y,y2,bzero,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,h.q.he.1,high.eq,h.q.hv.1,ie,d1x1,lm,d1x0,ut,h.q.hL,y,y2,bzero,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.he.1,d0x0,h.q.hi,high.eq,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,bzero,g0x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases step53 k (128) with d2x0|d2x0
     ·linarith only[h.pay.pos,g0x1,d2x0,h.so,lm,ie,h.q.hi,h.b0,g0x0,h.q.he.1,av,d1x0,d0x1,y,y2,bzero,d0x0]
     ·linarith only[h.pay.pos,g0x1,h.q.hi,av,high.eq,d2x0,h.b0,ie,g0x0,d1x0,h.so,d0x1,y,y2,uv,bzero,d0x0]
    ·linarith only[d1x0,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,bone,h.so,un,h.pay.pos,d0x1,y,y2,ie,g0x0]
   ·linarith only[d0x0,g0x0,h.q.hv.1,lm,ie,high.eq,h.pay.floor,h.q.he.1,cm,high.w2,av,bone,h.q.hL,y,y2,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,ie,h.b0,h.q.hi,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,bzero,cm]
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
theorem G512Psi73psiex379a0n0R:JRulesB72 .e .psi 512 ⟨1487894991232592028821105664,1487894991232592028821105664,-2963148579387878135695114240,319708657147821947627412224,1161865632546117120220144896,-1481574289693939067847557120,-239194569791066174650266880,0,1299343676864756304873443850,2963148579387878135695114240,36152388405394925108854784,-451904855067436563860684800,-649671838432378152436721925,0,64685067276849623871344683,0,5744916944980869446121683⟩ 42563891612823935324201671 20960991785802054997759505:=by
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
     ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[d2x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d2x2,d2x0,un,h.q.hL,z0x1,d0x1,d3x0,d1x1,bzero,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,d2x0,h.limit,d3x1,ezr,un,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
      ·linarith only[d3x0,ut,h.q.hv.1,ezr,d2x2,h.q.hc,erz,h.q.he.1,d2x0,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,erz,un,h.q.hc,h.q.he.1,h.q.hv.1,ezr,d2x0,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.limit,erz,h.q.hv.1,h.q.hc,h.q.he.1,un,d2x0,h.q.hL,z0x1,d0x1,ezr,d1x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d2x1,d6x0]
         ·linarith only[d2x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d6x0,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
         ·linarith only[d2x3,d6x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
         ·linarith only[d2x3,d6x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ut,h.limit,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[h.limit,d5x1,erz,h.q.hc,ezr,h.q.hv.2,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
        ·linarith only[d5x0,erz,d2x3,h.q.hc,ezr,h.q.hr,h.q.he.1,d2x0,un,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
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
         ·linarith only[d2x3,d2x0,h.q.he.1,ezr,h.q.hc,hz.hw,d5x0,erz,h.q.hr,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d5x1,erz,d5x0,h.q.he.1,h.q.hc,h.q.hr,ezr,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.limit,ezr,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.q.hr,d3x0,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,d3x0,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.limit,h.q.he.1,h.q.hc,erz,h.q.hv.2,d3x0,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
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
      ·rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d4x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,d2x0,h.q.he.1,ezr,h.q.hc,d5x0,erz,h.q.hr,hz.hw,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d2x3,d5x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,d3x0,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.2,d3x0,h.q.hr,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.he.1,d2x3,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,d3x0,h.limit,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[vw,vr,h.q.hv.2,d2x2,d3x0,h.q.he.1,d4x0,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d5x0,d2x1]
        ·linarith only[d2x3,h.q.hi,h.q.he.1,ezr,h.q.hc,d2x0,d5x0,vr,un,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x1,ez,vr,h.q.hc,h.q.hi,h.q.he.1,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,ez,vr,h.q.hc,h.q.hi,d2x3,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,ez,d2x3,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,d2x1,h.q.hL,z0x1,d0x1,d1x2,h.pay.floor,z0x0]
     ·linarith only[h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,d2x0,ut,rb,h.q.hL,z0x1,d0x1,h.q.hi,d1x2,bzero,z0x0]
     ·linarith only[erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d2x0,ut,d2x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
     ·linarith only[ezr,ez,erz,h.q.hc,h.q.hi,d2x0,un,h.q.he.1,d2x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
     ·linarith only[h.q.hv.2,ezr,d2x2,h.q.hc,erz,d2x0,ut,d2x3,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x2,bzero,z0x0]
     ·linarith only[rb,ez,ezr,d2x0,h.q.hc,h.limit,uv,h.q.he.1,d2x3,h.q.hL,z0x1,d0x1,h.q.hi,d1x2,bzero,z0x0]
     ·linarith only[rb,ez,ezr,d2x0,h.q.hc,h.limit,un,h.q.he.1,d2x3,h.q.hL,z0x1,d0x1,h.q.hi,d1x2,bzero,z0x0]
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[hz.hw,ezr,h.q.hc,uv,h.q.hv.2,erz,bone,rb,h.q.hL,z0x1,d0x2,ez,d1x1,bzero,z0x0]
    ·linarith only[hz.hw,ezr,h.q.hc,uv,h.q.hv.2,erz,bone,rb,h.q.hL,z0x1,d0x2,ez,d1x2,bzero,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,z0x1,d0x1,d1x1,h.pay.floor,z0x0]
     ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
     ·linarith only[d2x3,erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
     ·linarith only[d2x3,ezr,ez,erz,h.q.hc,h.q.hi,d2x0,un,h.q.he.1,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
     ·linarith only[d2x3,h.q.hv.2,ezr,d2x2,h.q.hc,erz,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
     ·linarith only[d2x3,rb,ez,ezr,d2x0,h.q.hc,h.limit,uv,h.q.he.1,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
     ·linarith only[d2x3,rb,ez,ezr,d2x0,h.q.hc,h.limit,un,h.q.he.1,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·linarith only[rb,hz.hw,ezr,h.q.hc,uv,h.q.hv.2,erz,bone,h.q.hL,z0x1,d0x1,ez,d1x1,bzero,z0x0]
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
    ·linarith only[z0x0,d1x0,ie,h.so,h.q.hi,h.q.hc,h.b0,h.q.he.1,av,h.pay.pos,bone,un,h.q.hL,z0x1,d0x1,jetCost,bzero,hg]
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
      ·linarith only[h.q.hK,hk,h.q.he.1,d6x0,h.q.hc,h.q.hr,h.q.hi,h.pay.pos,d5x0,d1x2,cm,d0x2,wax0,ur,bzero,wax2]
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
        ·linarith only[bone,d3x0,h.q.hi,av,d6x0,h.q.hc,d4x0,cm,d2x0,high.eq,h.pay.pos,wax1,wax3,d0x3,d1x3,h.q.he.1,wax0]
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
         ·linarith only[cm,d6x0,d5x0,h.pay.pos,h.q.hi,h.q.hc,d4x0,bone,d2x0,h.q.he.1,h.q.hL,wax2,d0x2,d7x0,d1x2,wax0]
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
       ·linarith only[high.eq,h.q.he.1,d4x0,d3x0,h.q.hc,cm,d5x0,h.q.hi,d2x0,ut,wax1,wax2,d0x2,d2x1,d1x2,bzero,wax0]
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
     ·linarith only[d2x3,high.eq,h.q.hv.1,d2x1,h.q.he.1,g0x0,cm,ie,d2x0,ut,h.q.hL,y7,d0x1,high.w2,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hi,cm,high.w5,high.w2,g0x0,ie,h.q.he.2,d2x0,ut,h.q.hL,y7,d0x1,high.eq,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d2x1,cm,d2x0,ut,h.q.hL,y7,d0x1,ie,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hi,cm,d2x1,h.q.he.1,g0x0,high.eq,lm,d2x0,ut,h.q.hL,y7,d0x1,ie,d1x1,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,av,h.q.he.1,high.w2,ie,g0x0,cm,high.eq,lm,bone,h.q.hi,h.q.hL,wax1,d0x1,d1x1,h.pay.floor,ge8]
     ·linarith only[d2x3,high.eq,ie,d2x1,h.q.he.1,g0x0,cm,h.q.hv.1,high.w2,d2x0,ut,h.q.hL,wax1,d0x1,d1x1,bzero,ge8]
     ·linarith only[d2x3,ie,cm,high.w5,h.q.hi,g0x0,high.w2,h.q.he.2,d2x0,ut,h.q.hL,wax1,d0x1,high.eq,d1x1,bzero,ge8]
     ·linarith only[d2x3,lm,h.q.he.1,high.eq,d2x1,g0x0,h.q.hi,cm,d2x0,ut,h.q.hL,wax1,d0x1,ie,d1x1,bzero,ge8]
     ·linarith only[d2x3,h.q.hi,cm,d2x1,h.q.he.1,g0x0,high.eq,lm,d2x0,ut,h.q.hL,wax1,d0x1,ie,d1x1,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,g0x1,high.w2,h.q.ha,h.b0,h.q.hi,h.so,h.pay.pos,bone,ie,h.q.hL,y,y2,y3,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,g0x1,h.q.he.1,high.w2,h.q.ha,high.eq,h.b0,h.q.hi,h.so,h.pay.pos,bone,ie,h.q.hL,y,y2,y3,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,h.q.ha,h.b0,h.q.hi,h.so,h.pay.pos,bone,ie,h.q.hL,y,y2,y3,bzero,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

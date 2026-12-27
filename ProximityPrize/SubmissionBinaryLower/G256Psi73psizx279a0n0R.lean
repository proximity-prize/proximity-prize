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
theorem G256Psi73psizx279a0n0R:JRulesB72 .z .psi 256 ⟨5188416346860350953430260224,5188416346860350953430260224,-9983338502364457212598272000,1023711768730439846116105912,3967957482451788760183030088,-4991669251182228606299136000,-811368259546577235269629768,0,4490201623773362118638771646,9983338502364457212598272000,117929369612766598552576000,-757180834429611058689923840,-2245100811886681059319385823,0,157268648231659611733537577,35642321542116097426289982,2498936827721195140572693⟩ 195345254403480723395689363 0:=by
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
    ·linarith only[d1x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,h.q.hX,z0x1,d0x1,d1x0,z0x0]
    ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d1x1,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hi,bzero,z0x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[d1x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d1x2,d1x0,un,h.q.hL,h.q.hX,z0x1,d0x1,d2x0,bzero,z0x0]
     ·linarith only[d2x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.limit,bzero,z0x0]
     ·linarith only[d2x0,erz,h.q.hv.2,h.q.hc,un,h.limit,d2x1,ezr,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,h.q.he.1,bzero,z0x0]
     ·linarith only[d2x0,ut,h.q.hv.1,ezr,d1x2,h.q.hc,erz,h.q.he.1,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
     ·linarith only[d2x0,h.q.hv.2,erz,un,h.q.hc,h.q.he.1,h.q.hv.1,ezr,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,h.limit,bzero,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.limit,erz,h.q.hc,h.q.he.1,h.q.hv.1,un,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,ezr,bzero,z0x0]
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
       ·linarith only[d1x3,d4x0,h.q.he.1,h.q.hc,ezr,h.q.hr,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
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
        ·linarith only[d4x0,h.q.hr,h.q.he.1,ezr,h.q.hc,d1x3,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,erz,h.q.hr,d2x0,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exfalso;linarith only[vw,h.q.he.1,vr,h.q.hv.2,d1x2,d2x0,d3x0,z0x0]
      ·exfalso;linarith only[d3x0,d1x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d4x0,d1x1]
       ·linarith only[d1x3,h.q.hi,d2x0,ezr,h.q.hc,vr,d4x0,un,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,d2x1,bzero,z0x0]
       ·linarith only[d1x3,d4x1,vr,ez,h.q.hc,h.q.hi,h.q.he.1,uv,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,d2x1,bzero,z0x0]
       ·linarith only[d1x3,d4x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,d2x1,bzero,z0x0]
       ·linarith only[d4x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d1x3,uv,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,d2x1,bzero,z0x0]
       ·linarith only[d4x0,vr,ez,h.q.hi,h.q.hc,d1x3,h.q.hv.2,uv,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,d2x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d3x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
      ·exfalso;linarith only[d3x0,d1x0]
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x3,d1x0,h.q.he.1,ezr,h.q.hc,erz,d4x0,h.q.hr,hz.hw,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,erz,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d1x3,d4x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d1x3,d4x0,d2x0,h.q.hv.2,h.q.hc,erz,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.he.1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d1x3,d1x0,un,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,d2x0,h.q.hv.2,h.q.hc,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,re,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,ezr,h.q.he.1,h.q.hr,h.q.hc,d1x3,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,h.limit,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,d2x0,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[d1x3,rb,ez,vr,h.q.hv.2,h.q.hc,h.q.hi,ut,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,d2x1,bzero,z0x0]
   ·linarith only[hz.hw,ez,ezr,h.q.hc,uv,h.q.hv.2,erz,bone,rb,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,h.q.hX,z0x1,d0x1,d1x0,z0x0]
    ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d1x1,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hi,bzero,z0x0]
    ·linarith only[d1x3,erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.limit,bzero,z0x0]
    ·linarith only[d1x3,ezr,ez,erz,h.q.hc,h.q.hi,d1x0,un,h.q.he.1,h.q.hL,h.q.hX,z0x1,d0x1,h.limit,bzero,z0x0]
    ·linarith only[d1x3,ut,ez,ezr,d1x2,h.q.hc,erz,h.q.he.1,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.1,bzero,z0x0]
    ·linarith only[d1x3,rb,ez,ezr,d1x0,h.q.hc,h.limit,uv,h.q.he.1,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hi,bzero,z0x0]
    ·linarith only[d1x3,rb,ez,ezr,h.q.hv.2,h.q.hc,h.limit,un,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hi,bzero,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[rb,hz.hw,ezr,h.q.hc,uv,h.q.hv.2,erz,bone,h.q.hL,h.q.hX,z0x1,d0x1,ez,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.q.hL,d0x1,z0x1,d0x2,uk,bzero,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,d0x2,uk,bzero,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,d0x1,uk,bzero,d0x0]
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
    ·linarith only[h.q.hi,d1x0,ie,h.q.he.2,h.q.hc,uk,h.pay.pos,bone,h.q.hL,h.q.hX,z0x1,d0x1,uv,bzero,hg]
    ·linarith only[z0x0,d1x0,ie,h.so,h.q.hi,h.q.hc,h.b0,h.q.he.1,av,h.pay.pos,bone,un,h.q.hL,h.q.hX,z0x1,d0x1,bzero,hg]
   ·linarith only[h.so,z0x0,h.q.hi,her,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,d0x2,h.q.he.1,bzero,cm]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·linarith only[h.so,z0x0,h.q.hi,her,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,d0x2,h.q.he.1,bzero,cm]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·linarith only[h.pay.pos,h.so,ie,her,h.q.hc,h.b0,h.q.he.1,cm,h.q.hi,bone,d0x1,h.q.hX,z0x2,d0x2,um,bzero,ef]
   ·linarith only[hw,h.pay.floor,ie,her,h.q.hc,uv,cm,h.q.hi,av,bone,h.q.hL,h.q.hX,z0x2,d0x1,um,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,uv,her,h.q.hc,bone,cm,av,h.q.hi,h.q.hL,h.q.hX,z0x2,d0x1,um,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,uv,her,h.q.hc,av,cm,h.q.hi,bone,h.q.hL,h.q.hX,z0x1,d0x1,um,bzero,z0x0]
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
   have jlz : L<0 ∨ (2*256≤L ∧ L<4*256) ∨ 6*256≤L:=by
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
      linarith only[h.so,hk,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,d0x0,hX,wax1,d0x1,lmu,h.q.he.1,bzero,hg]
     ·have d3x0:=d1x0
      exfalso;linarith only[d2x1,d0x0,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,wax3,d0x0,hg,d0x3,xmu,bzero,wax1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·have d3x0:=d1x0
      linarith only[h.so,hk,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,wax3,d0x0,hg,d0x3,xmu,h.q.he.1,bzero,wax1]
     ·have d3x0:=d1x0
      exfalso;linarith only[d2x1,d0x0,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,hg,d1x0,xmu,d0x3,lmu,bzero,wax3]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·have d3x0:=d1x0
      have d4x0:=d1x0
      rcases step53 k (42) with d5x0|d5x0
      ·linarith only[hk,ie,h.so,wax2,h.q.hc,h.b0,d2x0,d5x0,h.pay.pos,uv,bone,cm,d1x0,wax1,d0x3,h.q.hv.1,bzero,wax3]
      ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
       ·rcases h.fix with d7x0|⟨d7x0,d7x1,d7x2⟩
        ·linarith only[d5x0,hk,h.q.he.1,d6x0,wax0,h.q.hc,h.q.hi,h.pay.pos,d7x0,ut,hg,d1x0,xmu,d0x3,lmu,bzero,wax3]
        ·linarith only[d7x2,hk,d6x0,bone,ie,wax0,h.q.hc,av,h.q.hi,ut,cm,d1x0,xmu,d0x3,lmu,d5x0,um,wax3]
       ·have vr:=hv d6x0
        linarith only[h.so,hk,ut,wax0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pos,uv,d6x4,hg,d1x0,xmu,d0x3,lmu,bzero,wax3]
     ·have d3x0:=d1x0
      exfalso;linarith only[d2x1,d0x0,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,re,h.so,uk,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,h.q.hr,cm,d0x2,xmu,lmu,bzero,wax2]
    ·have d2x0:=d1x0
     have d3x0:=d1x0
     rcases jlz with d4x0|⟨d4x0,d4x1⟩|d4x0
     ·exfalso;linarith only[d4x0,wax0]
     ·exfalso;linarith only[d4x1,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
      ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,ur,d5x0,wax1,cm,d0x2,d4x0,rv,bzero,wax2]
      ·linarith only[h.q.hK,hk,h.q.he.1,d5x0,h.q.hi,h.q.hc,ie,h.pay.pos,bone,un,wax1,cm,d0x2,d4x0,rv,wax2]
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
    ·linarith only[cm,hk,d1x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,y,h.pay.pos,xmu,lmu2,xmu2,y2,av,bzero,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,d0x0,uk,d1x0,h.so,h.b0,re,ie,h.q.hi,bone,y2,h.pay.pos,lmu,ur,y,xmu,av,bzero,g0x0]
    ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,uv,bone,y2,rv,xmu2,y,lmu2,d1x0,ur,bzero,g0x0]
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
  ·have jlz : L<0 ∨ (2*256≤L ∧ L<4*256) ∨ 6*256≤L:=by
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
    ·rcases step53 r (230) with d2x0|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d3x0|d3x0
      ·exfalso;linarith only[d3x0,high.eq,h.q.he.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,h.q.hv.2,wax0]
      ·exfalso;linarith only[d3x0,high.eq,h.so,h.q.ha,d2x0,h.b0,wax0,hg,h.q.hv.1,ie]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with d5x0|d5x0
        ·linarith only[d5x0,h.pay.pos,h.so,d2x0,wax0,h.q.hc,h.b0,d4x0,d3x0,cm,d1x0,h.q.hL,h.q.hX,wax1,d0x1,bzero,h.q.hi]
        ·rcases step53 k (141) with d6x0|d6x0
         ·linarith only[d5x0,cm,h.pay.pos,d3x0,d6x0,ie,h.q.hc,h.b0,h.so,d1x0,h.q.hL,h.q.hX,wax1,d0x1,h.q.hv.1,bzero,wax0]
         ·linarith only[h.q.he.1,d5x0,wax0,h.pay.pos,h.q.hi,h.q.hc,d4x0,d3x0,cm,d1x0,h.q.hL,h.q.hX,wax1,d0x1,d6x0,bzero]
       ·rcases splitGap53 h.q.hp (by decide) (115) with d5x0|d5x0
        ·exfalso;linarith only[d5x0,wax0,h.q.he.2,d4x3,d4x1,hg,high.eq]
        ·linarith only[d5x0,h.pay.floor,wax0,uv,d4x0,h.q.hi,g0x0,cm,high.eq,d1x0,h.q.hL,h.q.hX,wax1,d0x1,d4x1,bzero,ie]
      ·rcases step53 k (141) with d4x0|d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exfalso;linarith only[h.so,h.q.hv.1,ie,d4x0,h.b0,hg,d3x2,high.eq,d5x0,wax0]
        ·linarith only[hg,uv,h.q.hv.1,d4x0,h.so,h.q.hc,h.b0,d5x0,d3x2,high.eq,d1x0,h.q.hL,h.q.hX,wax1,d0x1,h.pay.pos,bzero,wax0]
       ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
        ·exfalso;linarith only[d3x1,d5x0]
        ·rcases step53 r (232) with d6x0|d6x0
         ·exfalso;linarith only[d3x2,d6x0,high.eq,d4x0,hg,wax0]
         ·linarith only[d5x2,h.q.hi,d4x0,high.eq,ie,cm,h.q.hc,d6x0,d3x0,uv,h.q.hL,h.q.hX,wax1,d0x1,bone,ut,wax0]
    ·rcases step53 r (230) with d2x0|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d3x0|d3x0
      ·exfalso;linarith only[high.eq,h.q.he.2,h.q.ha,h.so,h.b0,hg,h.q.hv.2,d3x0,h.q.hv.1,wax0]
      ·exfalso;linarith only[d3x0,high.eq,h.so,h.q.ha,h.b0,wax0,hg,h.q.hv.1,d2x0,ie]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with d4x0|d4x0
       ·linarith only[d1x0,h.pay.pos,un,d2x0,wax0,h.q.hc,h.b0,d3x0,h.so,cm,d4x0,h.q.hL,h.q.hX,wax1,d0x1,h.q.hi,bone]
       ·linarith only[d1x0,d4x0,wax0,un,bone,h.q.hi,h.q.hc,h.b0,d3x0,cm,h.q.he.1,h.q.hL,h.q.hX,wax1,d0x1,h.so,h.pay.pos]
      ·exfalso;linarith only[d1x0,un,d3x4]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,ie,h.pay.pos,hg,av,bone,un,wax1,wax2,wax3,d0x3,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (89) with d2x0|d2x0
     ·linarith only[ie,h.b0,av,h.so,high.eq,h.q.hc,h.q.ha,h.pay.pos,hg,d2x0,h.q.hv.1,d1x0,h.q.hL,wax1,wax2,d0x2,bzero,wax0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d4x0,d3x0,d1x0]
       ·linarith only[ie,high.eq,d2x0,h.pay.pos,d4x0,cm,g0x0,d1x0,h.q.hi,h.q.he.1,h.q.hL,wax1,wax2,d0x2,d3x0,bzero,wax0]
       ·linarith only[d1x0,high.eq,d3x0,h.so,ie,h.q.hc,h.b0,hg,h.pay.pos,h.q.hi,d4x1,h.q.hL,wax1,wax2,d0x2,h.q.he.1,bzero,wax0]
       ·linarith only[h.pay.floor,h.q.he.2,high.eq,h.so,h.q.hv.2,h.q.hc,h.b0,d4x2,hg,d3x0,d1x0,h.q.hL,wax1,wax2,d0x2,h.q.hv.1,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (90) with d4x0|d4x0
       ·linarith only[h.b0,high.eq,h.pay.pos,d3x2,ie,h.q.hc,h.so,d4x0,hg,h.q.hv.1,d1x0,h.q.hL,wax1,wax2,d0x2,uv,bzero,wax0]
       ·linarith only[h.q.hi,d4x0,h.so,h.b0,h.q.hc,h.q.he.1,uv,d3x1,cm,d1x0,h.q.hL,wax1,wax2,d0x2,h.pay.pos,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (89) with d2x0|d2x0
     ·linarith only[ie,h.b0,bone,h.so,high.eq,h.q.hc,h.q.ha,h.pay.pos,hg,d1x0,un,d2x0,h.q.hL,wax1,wax2,d0x2,av,wax0]
     ·linarith only[ie,d2x0,h.pay.pos,un,cm,h.q.hc,h.b0,h.q.he.1,d1x0,bone,h.q.hL,wax1,wax2,d0x2,h.so,h.q.hi,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,av,h.q.he.1,high.w2,lm,g0x0,ie,cm,high.eq,bone,h.q.hi,wax1,h.q.hX,wax2,d0x2,d1x0,wax0]
    ·rcases jlz with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exfalso;linarith only[d2x0,wax1]
     ·linarith only[d1x3,h.q.hi,d1x1,h.q.he.1,high.eq,g0x0,cm,d2x0,d1x0,ut,h.q.hv.1,h.q.hX,wax2,d0x2,high.w2,bzero,wax0]
     ·linarith only[d2x0,h.q.hi,d1x1,h.q.he.1,high.eq,g0x0,cm,h.q.hv.1,d1x0,ut,d1x3,h.q.hX,wax2,d0x2,high.w2,bzero,wax0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases jlz with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exfalso;linarith only[d3x0,wax1]
      ·linarith only[d1x3,cm,h.q.ha,lm,g0x0,h.q.hi,d3x0,d2x0,d1x0,ut,d1x1,h.q.hX,wax2,d0x2,high.eq,bzero,wax0]
      ·linarith only[d3x0,cm,h.q.ha,lm,g0x0,h.q.hi,d1x1,d2x0,d1x0,ut,d1x3,h.q.hX,wax2,d0x2,high.eq,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
    ·linarith only[d1x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d1x1,cm,d1x0,ut,wax1,h.q.hX,wax2,d0x2,ie,bzero,wax0]
    ·linarith only[d1x3,h.q.he.1,cm,d1x1,high.eq,g0x0,h.q.hi,lm,d1x0,ut,wax1,h.q.hX,wax2,d0x2,ie,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d1x1,av,h.q.he.1,high.w2,ie,g0x0,lm,cm,high.eq,bone,h.q.hi,h.q.hL,h.q.hX,y7,d0x1,d1x0,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·rcases step53 r (170) with d3x0|d3x0
       ·exfalso;linarith only[lm,h.q.hv.2,d1x1,d3x0,h.q.hv.1,hg,high.eq,h.q.ha]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·linarith only[d1x3,d4x0,d3x0,high.eq,ie,d1x2,g0x0,cm,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,d2x0,bzero,wax0]
        ·exfalso;linarith only[h.q.hv.2,high.eq,d4x1,d4x0,hg,high.w2,d2x0,h.q.he.2]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·exfalso;linarith only[d1x0,d4x0]
        ·linarith only[d1x3,h.q.he.1,cm,h.q.hi,g0x0,ie,high.eq,d2x0,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,d4x0,bzero,wax0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
         ·exfalso;linarith only[d4x1,ay,d5x0]
         ·rcases step53 p (2109) with d6x0|d6x0
          ·linarith only[d4x3,d1x1,d3x0,cm,d2x0,d6x0,g0x0,ie,high.eq,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,bzero,wax0]
          ·linarith only[d1x1,high.eq,d3x0,h.q.he.1,h.q.hc,d4x1,h.q.hi,wax0,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,cm,bzero,d6x0]
        ·linarith only[d4x3,d3x0,d1x1,high.eq,cm,g0x0,h.q.hi,d4x2,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,d2x0,bzero,wax0]
       ·linarith only[d1x3,h.q.hi,cm,d3x0,g0x0,ie,high.eq,d2x0,uv,d1x0,h.q.hL,h.q.hX,y7,d0x1,d3x1,bzero,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (277) with d3x0|d3x0
       ·exfalso;linarith only[lm,d2x0,g0x0,h.q.he.2,d1x1,d3x0,high.eq,wax0]
       ·linarith only[d1x3,high.eq,d1x2,hg,h.q.hc,d3x0,d1x1,d2x0,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,h.q.hi,bzero,eq7]
      ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
     ·linarith only[d1x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d1x1,cm,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,ie,bzero,wax0]
     ·linarith only[d1x3,h.q.hi,cm,d1x1,h.q.he.1,g0x0,high.eq,lm,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,ie,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d1x1,av,h.q.he.1,high.w2,ie,g0x0,cm,high.eq,lm,bone,h.q.hi,h.q.hL,h.q.hX,wax1,d0x1,d1x0,ge8]
     ·linarith only[d1x3,high.eq,h.q.hv.1,d1x1,h.q.he.1,g0x0,cm,h.q.hi,high.w2,d1x0,ut,h.q.hL,h.q.hX,wax1,d0x1,bzero,ge8]
     ·linarith only[d1x3,ie,cm,high.w5,h.q.hi,g0x0,high.w2,ut,uv,d1x0,h.q.hL,h.q.hX,wax1,d0x1,high.eq,bzero,ge8]
     ·linarith only[d1x3,lm,h.q.he.1,high.eq,d1x1,g0x0,h.q.hi,cm,d1x0,ut,h.q.hL,h.q.hX,wax1,d0x1,ie,bzero,ge8]
     ·linarith only[d1x3,h.q.hi,cm,d1x1,h.q.he.1,g0x0,high.eq,lm,d1x0,ut,h.q.hL,h.q.hX,wax1,d0x1,ie,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,g0x1,high.w2,h.q.ha,h.b0,h.q.hi,h.so,h.pay.pos,bone,ie,h.q.hL,h.q.hX,y,y2,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,g0x1,h.q.he.1,high.w2,h.q.ha,high.eq,h.b0,h.q.hi,h.so,h.pay.pos,bone,ie,h.q.hL,h.q.hX,y,y2,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,h.q.ha,h.b0,h.q.hi,h.so,h.pay.pos,bone,ie,h.q.hL,h.q.hX,y,y2,bzero,g0x0]

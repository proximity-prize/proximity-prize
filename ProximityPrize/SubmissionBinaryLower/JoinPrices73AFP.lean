import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
section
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
theorem A32Case73x300cAllb4m0u0:Rules53 .a 32 ⟨714409930403648,714409930403648,-1301995009454720,241962165294188,409035339433172,-650997504727360,-21449742927508,0,175427333388497,1301995009454720,14548323296192,35848894991328,-383120178704458,86946883270548,32870232494305,11424013516956,14491147211758⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,re,ut,rb,erz,az,hz.hw,z0x0,z0x1,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.limit,h.pay.pos,h.pay.floor,h.oddLimit,re,av,yn,erz,az,z0x0,z0x1,d2x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.cz,h.limit,ut,rb,ez,z0x0,z0x1,d0x0,d1x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ezr,erz,z0x0,z0x1,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x0,d1x0,d2x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pos,ut,z0x0,z0x1,d0x0,d1x0,d3x0]
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pole.1,re,ezr,erz,z0x0,z0x1,d0x0,d1x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,re,ut,erz,z0x0,z0x1,d1x0,d5x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x0,d1x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x0,d5x0,d5x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d0x0,d1x3,d4x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x0,d1x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ezr,erz,z0x0,z0x1,d5x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x0,d1x3,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hs,h.cz,h.pay.pole.1,ez,ezr,erz,z0x0,z0x1,d0x0,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,d0x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d1x0,d4x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,d0x0,d1x3,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d3x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,d0x0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ezr,erz,z0x0,z0x1,d0x0,d4x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x0,d1x0,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pos,ut,z0x0,z0x1,d0x0,d1x0,d3x0]
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d0x0,d1x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d1x0,d5x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,re,ezr,erz,z0x0,z0x1,d0x0,d1x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x0,d5x0,d5x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d4x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d0x0,d1x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ezr,erz,z0x0,z0x1,d0x0,d5x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x0,d1x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pole.1,rb,ez,ezr,erz,z0x0,z0x1,d0x0,d1x3,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.so,h.cz,h.pay.pole.1,ez,ezr,erz,z0x0,z0x1,d0x0,d1x3,d2x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,re,ut,rb,erz,az,hz.hw,z0x0,z0x1,d0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,h.pay.pos,h.pay.floor,h.oddLimit,ur,yn,erz,az,z0x0,z0x1,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,re,ut,rb,erz,az,hz.hw,z0x0,z0x1,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.cz,h.limit,h.pay.pos,h.oddLimit,ur,yn,erz,az,z0x0,z0x1,d0x0,d2x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.limit,ut,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ezr,erz,z0x0,z0x1,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,hz.hw,z0x0,z0x1,d2x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,rb,ezr,z0x0,z0x1,d0x0,d3x0]
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d1x0,d5x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pole.1,re,un,ezr,erz,z0x0,z0x1,d4x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d5x0,d5x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,av,ezr,erz,z0x0,z0x1,d1x3,d4x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ezr,erz,z0x0,z0x1,d5x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d5x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,rb,ezr,z0x0,z0x1,d0x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d3x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.cz,ut,av,ez,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d3x0,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d2x1,ve,vr]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d1x0,d4x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pole.1,re,un,ezr,erz,z0x0,z0x1,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d4x0,d4x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d1x3,d3x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d4x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,ezr,z0x0,z0x1,d0x0,d1x3,d2x1,ve,vr]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,ezr,erz,z0x0,z0x1,d1x0,d4x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d4x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pos,ut,ezr,erz,z0x0,z0x1,d1x3,d3x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,re,ezr,erz,hz.hw,z0x0,z0x1,d2x0,d4x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ezr,erz,z0x0,z0x1,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,ezr,z0x0,z0x1,d0x0,d1x3,d2x1,ve,vr]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.ha,h.pay.pos,h.pay.floor,h.oddLimit,re,yn,rb,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.q.ha,h.cz,h.pay.pos,h.pay.floor,re,rb,ezr,erz,z0x0,z0x1]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.cz,h.pay.pos,h.pay.floor,ut,av,uk,ez,kwz,z0x0,z0x1,z0x2,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (8) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,ay,ez,z0x0,z0x1,z0x2,d0x0,d1x0,d3x1,d4x0,d5x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.pos,ut,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,ez,z0x0,z0x1,z0x2,d1x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hK,h.cz,h.pay.pole.1,h.pay.floor,um,ez,z0x0,z0x1,z0x2,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.cz,h.pay.pos,ut,z0x0,z0x1,z0x2,d1x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,uv,rb,ez,z0x0,z0x1,z0x2,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,av,rb,ez,z0x0,z0x1,z0x2,d3x1,d3x2,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,ut,av,rb,ez,z0x0,z0x1,z0x2,d3x1,d3x2,d3x3]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.cz,h.pay.pos,av,uk,ez,kwz,z0x0,z0x1,z0x2,d1x0,d1x2,d3x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d1x0,d2x0,d4x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.pos,ez,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0,d4x0,d5x0]
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (3) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.cz,h.pay.pos,uk,ez,kwz,z0x0,z0x1,z0x2,d2x0,d2x2,d3x1,d4x0]
       ·rcases step53 T (10) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,uk,ez,z0x0,z0x1,z0x2,d0x0,d2x0,d2x2,d3x1,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,uv,uk,z0x0,z0x1,z0x2,d0x0,d4x0,d5x0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ez,z0x0,z0x1,z0x2,d0x1,d0x3,ve,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (4) with d2x0|d2x0
     ·exfalso;linarith only[z0x0,d0x0,ve,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,ut,av,z0x0,z0x1,z0x2,d0x1,d1x0,d2x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hK,h.cz,h.pay.pos,ut,uv,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.q.hK,h.q.hs,h.cz,h.pay.floor,um,ut,av,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,hg,ie,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,uv,av,hg,ie,lf,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,ut,av,hg,ie,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.hK,h.q.hs,h.cz,h.pay.floor,um,ut,av,hg,hX,lmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,ut,av,hg,ie,hs,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,ie,hk,xmu,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.q.hK,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,lmu,xmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,hg,ie,hk,lmu,xmu,wax0,wax3,d0x0]
   ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,ut,ur,cm,ie,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,av,hs,hL,lmu,xmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[g0x0,d1x0]
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.2,h.q.hK,h.q.hs,h.b0,h.so,h.cz,h.limit,h.pay.pos,h.pay.pole.1,av,lmu,xmu,g0x0,y,d0x0,d1x1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.he.1,h.q.hi,h.q.hv.2,h.q.hs,h.cz,h.pay.floor,um,ut,av,hk,lmu,xmu,y,d0x0,d1x0,d1x1,d2x0]
     ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ur,ie,hk,rv,xmu,y,d1x0,d1x1,d2x0,d2x1]
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.so,h.cz,h.limit,h.pay.pole.1,h.pay.floor,av,cm,rb,lmu,xmu,y,d0x0,d1x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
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
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hc,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hw,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,hg,ie,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,ie,la,high.eq,wax0,d1x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,cm,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
       ·rcases step53 k (21) with d4x0|d4x0
        ·linarith only[h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,cm,ie,high.eq,wax0,wax1,wax2,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,cm,ie,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0,d4x0]
      ·rcases step53 k (21) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,av,hg,ie,high.eq,wax0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,av,hg,high.eq,wax0,wax1,wax2,d2x0,d2x1,d3x0,d4x0]
       ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
        ·exfalso;linarith only[d2x1,d4x0]
        ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
         ·exfalso;linarith only[d2x1,d5x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,uv,cm,high.eq,wax0,wax1,wax2,d1x0,d2x2,d3x0,d5x1]
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,uv,cm,ie,high.eq,g0x0,wax0,wax1,wax2,d1x0,d1x1,d2x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,un,av,cm,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1]
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·linarith only[h.q.hX,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,cm,lm,high.w2,high.w5,wax0,wax1,wax2,d0x1,d0x3,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 p (79) with d3x0|d3x0
       ·linarith only[h.q.hX,h.q.he.1,h.cz,ut,cm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hX,h.q.hi,h.cz,ut,cm,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hX,h.q.hi,h.cz,ut,av,cm,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d2x0,d2x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hX,h.q.hi,h.q.ha,h.cz,ut,cm,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0]
     ·linarith only[h.q.hX,h.q.hi,h.cz,ut,av,cm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2,d0x3,d1x0,d1x1]
    ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.cz,ut,cm,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,h.cz,ut,av,cm,lm,high.eq,g0x0,wax0,wax1,wax2,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.floor,ut,uv,av,cm,ie,lm,high.w2,high.w5,g0x0,wax0,wax1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,cm,high.eq,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,hw,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,ut,av,hw,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,cm,hw,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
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
theorem A32Case73x307cAllb8m1u1:RulesB72 .a 32 ⟨2662759744632494426326503121783520,2662759744632494426326503121783520,-4428032495803813017734775025327040,1015970674912372686270001941580552,1198045572989533822597385571082968,-2214016247901906508867387512663520,-269337344204118655206504182293816,0,226414847845246389536551117529251,2885308350881092582233492317914272,44433926629548486608064419287392,-291022638309616688641654433491088,-1058311852653117886552416271010948,162524620952835502011048974500117,91404971061708821706138069414431,116942819719996370078889625643923,22790900616419565966079674428097⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases splitGap53 h.modT (by decide) (0) with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ezr,erz,boost0,z0x0,z0x1,z0x2,z0x3,d0x0]
   ·linarith only[h.q.hc,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,h.oddLimit,un,av,yn,ezr,erz,boost1,z0x0,z0x1,z0x2,z0x3,d0x0]
  ·linarith only[h.q.hc,h.q.hi,h.pay.pos,un,ezr,erz,boost0,boost1,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,um,erz,az,boost0,boost1,z0x0,z0x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,h.pay.pos,ut,av,rb,ez,boost1,z0x0,z0x1,d1x0,d2x1]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,h.pay.pos,ut,ez,boost0,boost1,z0x0,z0x1,d1x0,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,boost0,z0x0,z0x1,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ezr,erz,boost0,z0x0,z0x1,d0x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,boost0,z0x0,z0x1,d0x0,d1x0,d2x2,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ezr,erz,boost0,z0x0,z0x1,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,boost0,z0x0,z0x1,d0x0,d1x0,d3x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,boost0,boost1,z0x0,z0x1,d1x0,d2x3,d4x0]
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,re,ezr,erz,boost0,z0x0,z0x1,d0x0,d1x0,d2x3,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,boost0,z0x0,z0x1,d0x0,d6x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,un,ezr,erz,boost0,z0x0,z0x1,d0x0,d1x0,d2x3,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,un,ezr,erz,boost0,z0x0,z0x1,d0x0,d3x0,d6x0,d6x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.ha,h.cz,h.pay.pos,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d5x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,boost0,z0x0,z0x1,d0x0,d6x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ezr,erz,boost0,z0x0,z0x1,d0x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,boost0,z0x0,z0x1,d0x0,d1x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pos,un,ezr,erz,boost0,z0x0,z0x1,d0x0,d1x0,d2x3,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,av,ez,az,boost0,boost1,z0x0,z0x1,d1x0,d2x3,d3x1,vr]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,ut,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x2,d2x3]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pos,ut,boost0,boost1,z0x0,z0x1,d1x0,d4x0]
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,re,ezr,erz,boost0,z0x0,z0x1,d0x0,d1x0,d2x3,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,boost0,z0x0,z0x1,d0x0,d6x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,re,ezr,erz,boost0,z0x0,z0x1,d0x0,d1x0,d2x3,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,un,ezr,erz,boost0,z0x0,z0x1,d0x0,d3x0,d6x0,d6x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,boost0,z0x0,z0x1,d0x0,d1x0,d2x3,d5x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,un,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ezr,erz,hz.hw,boost0,z0x0,z0x1,d0x0,d6x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ezr,erz,hz.hw,boost0,z0x0,z0x1,d0x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pos,ez,ezr,erz,boost0,z0x0,z0x1,d0x0,d1x0,d2x3,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,re,ezr,erz,boost0,z0x0,z0x1,d0x0,d1x0,d2x3,d3x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pos,ut,boost0,boost1,z0x0,z0x1,d1x0,d4x0]
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,re,ut,erz,boost0,z0x0,z0x1,d0x0,d1x0,d2x3,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,boost0,z0x0,z0x1,d0x0,d6x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,un,ezr,erz,boost0,z0x0,z0x1,d0x0,d1x0,d2x3,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,un,ezr,erz,boost0,z0x0,z0x1,d0x0,d3x0,d6x0,d6x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,boost0,z0x0,z0x1,d0x0,d1x0,d2x3,d5x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,re,ezr,erz,boost0,z0x0,z0x1,d0x0,d1x0,d2x3,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ezr,erz,hz.hw,boost0,z0x0,z0x1,d0x0,d6x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ezr,erz,hz.hw,boost0,z0x0,z0x1,d0x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pos,ez,ezr,erz,boost0,z0x0,z0x1,d0x0,d1x0,d2x3,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,re,ezr,erz,boost0,z0x0,z0x1,d0x0,d1x0,d2x3,d3x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pos,re,ezr,erz,az,hz.hw,boost0,boost1,z0x0,z0x1,d1x1]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pos,re,ezr,erz,az,hz.hw,boost0,boost1,z0x0,z0x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.limit,un,ez,ezr,boost0,boost1,z0x0,z0x1,d1x0,d2x1]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.limit,rb,ez,ezr,boost0,boost1,z0x0,z0x1,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,boost0,z0x0,z0x1,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,un,ezr,erz,boost0,z0x0,z0x1,d0x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,ut,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x2,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,boost0,z0x0,z0x1,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ezr,erz,boost0,z0x0,z0x1,d0x0,d3x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,h.limit,h.pay.floor,rb,ez,ezr,boost0,boost1,z0x0,z0x1,d3x0,d4x0]
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ezr,erz,boost0,z0x0,z0x1,d0x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,boost0,z0x0,z0x1,d0x0,d6x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,un,ezr,erz,boost0,z0x0,z0x1,d0x0,d5x1,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,un,ezr,erz,boost0,z0x0,z0x1,d0x0,d3x0,d6x0,d6x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.ha,h.cz,h.pay.pos,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d5x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,un,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d6x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,boost0,z0x0,z0x1,d0x0,d6x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d0x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.oddLimit,un,ay,ez,ezr,boost0,boost1,z0x0,z0x1,d1x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.oddLimit,ut,av,yn,erz,boost0,z0x0,z0x1,d0x0,d2x3,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,ezr,erz,boost0,z0x0,z0x1,d0x0,d3x0,d4x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.cz,h.pay.pos,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.ha,h.cz,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.cz,h.pay.pos,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d4x0,d5x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d3x1,ve,vr]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,ut,ez,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x2,d2x3]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ezr,erz,boost0,z0x0,z0x1,d0x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,ezr,erz,boost0,z0x0,z0x1,d0x0,d5x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,un,ezr,erz,boost0,z0x0,z0x1,d0x0,d4x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,un,ezr,erz,boost0,z0x0,z0x1,d0x0,d5x0,d5x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d4x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,un,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d5x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ezr,erz,boost0,z0x0,z0x1,d0x0,d5x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,ezr,boost0,z0x0,z0x1,d0x0,d1x0,d2x3,d3x1,ve,vr]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,re,ezr,erz,boost0,z0x0,z0x1,d0x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,boost0,z0x0,z0x1,d0x0,d5x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,un,ezr,erz,boost0,z0x0,z0x1,d0x0,d4x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,un,ezr,erz,boost0,z0x0,z0x1,d0x0,d5x0,d5x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d4x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,un,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d5x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,boost0,z0x0,z0x1,d0x0,d5x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,ezr,erz,boost0,z0x0,z0x1,d0x0,d2x3,d3x1,ve,vr]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pos,re,ezr,erz,az,hz.hw,boost0,boost1,z0x0,z0x1,d0x2]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.limit,h.pay.pos,av,ue,erz,az,boost0,boost1,z0x0,z0x1,z0x2,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.limit,h.pay.pos,ut,av,rb,ez,boost1,z0x0,z0x1,z0x2,d1x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.limit,h.pay.pos,ut,av,erz,az,boost0,boost1,z0x0,z0x1,z0x2,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.limit,h.oddLimit,re,yn,ezr,erz,boost0,boost1,z0x0,z0x1,z0x2,d1x0,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.pay.pos,ut,av,ez,erz,boost0,boost1,z0x0,z0x1,z0x2,d1x0,d2x2,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.limit,h.pay.pos,ezr,erz,boost0,boost1,z0x0,z0x1,z0x2,d1x0,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.limit,ezr,erz,boost0,boost1,z0x0,z0x1,z0x2,d1x0,d2x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.b0,h.so,h.limit,h.pay.pos,ezr,erz,az,boost0,boost1,z0x0,z0x1,z0x2,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.b0,h.so,h.limit,h.pay.pos,av,ezr,erz,boost0,z0x0,z0x1,z0x2,d0x0,d1x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.b0,h.so,h.limit,h.pay.pos,ezr,erz,az,boost0,boost1,z0x0,z0x1,z0x2,d0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.b0,h.so,h.cz,h.limit,h.pay.pos,rb,ez,ezr,erz,boost0,boost1,z0x0,z0x1]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hs,h.cz,h.pay.pos,uk,ez,kwz,boost0,boost1,z0x0,z0x1,z0x2,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d2x0,d3x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,boost0,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ay,ez,boost0,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0,d4x1,d5x0,d6x0]
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases step53 r (8) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,kz,boost0,z0x1,z0x2,d1x0,d2x0,d3x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,ez,boost0,z0x0,z0x1,z0x2,d4x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,boost0,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d3x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,uv,boost0,boost1,z0x0,z0x1,z0x2,d3x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,h.pay.floor,uk,boost0,z0x0,z0x1,z0x2,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,boost0,z0x0,z0x1,z0x2,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,av,rb,ez,boost0,boost1,z0x0,z0x1,z0x2,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,av,rb,ez,boost0,boost1,z0x0,z0x1,z0x2,d4x1,d4x2,d4x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,un,boost1,z0x0,z0x1,z0x2,d0x0,d1x0,d3x0]
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.cz,av,uk,ez,boost0,boost1,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d3x2]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.pos,av,ez,boost0,z0x0,z0x1,z0x2,d0x1,d0x3,d0x4,ve,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (4) with d2x0|d2x0
     ·exfalso;linarith only[z0x0,d0x0,ve,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,ez,boost0,z0x0,z0x1,z0x2,d0x1,d0x4,d1x0,d2x0]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hs,h.pay.pos,uk,ez,kwz,boost0,boost1,z0x0,z0x1,z0x2,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d2x0,d3x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.pay.pos,boost0,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.pay.pos,ay,ez,boost0,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0,d4x1,d5x0,d6x0]
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases step53 r (8) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.pay.pos,kz,boost0,z0x1,z0x2,d1x0,d2x0,d3x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,ez,boost0,z0x0,z0x1,z0x2,d4x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.pay.pos,boost0,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d3x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pos,uv,boost0,boost1,z0x0,z0x1,z0x2,d3x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.pay.pos,h.pay.floor,uk,boost0,z0x0,z0x1,z0x2,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,boost0,z0x0,z0x1,z0x2,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,av,rb,ez,boost0,boost1,z0x0,z0x1,z0x2,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,av,rb,ez,boost0,boost1,z0x0,z0x1,z0x2,d4x1,d4x2,d4x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,un,boost1,z0x0,z0x1,z0x2,d0x0,d1x0,d3x0]
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,av,uk,ez,boost0,boost1,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d3x2]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.pay.pos,ut,ez,boost0,z0x0,z0x1,z0x2,d0x3,d0x4,ve,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (4) with d2x0|d2x0
     ·exfalso;linarith only[z0x0,d0x0,ve,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.pay.floor,av,ez,boost0,z0x0,z0x1,z0x2,d0x1,d0x4,d1x0,d2x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,uk,ez,kwz,boost0,boost1,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.q.hs,h.cz,h.pay.floor,um,av,hg,ie,boost0,boost1,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,av,hg,ie,boost0,boost1,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,uv,hg,ie,boost0,boost1,z0x0,z0x2,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,hg,boost0,z0x1,z0x2,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,un,av,hg,ie,boost1,z0x1,z0x2,d0x0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,hg,ie,boost0,z0x1,z0x2,d0x0,d1x1,d1x4]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.floor,uv,hg,ie,boost0,boost1,z0x0,z0x1,z0x2,d1x0]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,boost0,z0x0,z0x1,z0x2,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,un,av,hg,ie,ef,boost1,z0x1,z0x2,d1x0,d2x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hs,h.b0,h.so,h.cz,h.pay.floor,av,hg,ie,boost0,boost1,z0x0,z0x1,z0x2,d0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,av,hg,ie,boost0,z0x0,z0x1,z0x2,d0x1,d0x3,d0x4,d1x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.floor,uv,av,cm,ie,gr,hw,boost0,boost1,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,hg,ie,hs,hL,boost0,boost1,lmu,xmu,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.floor,uv,hg,ie,hk,boost0,boost1,lmu,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,av,hg,ie,hs,boost0,boost1,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,uv,hg,ie,hk,rv,boost0,boost1,xmu,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,h.q.hs,h.cz,h.pay.pos,av,hg,hs,boost0,boost1,lmu,xmu,wax1,wax3,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,uv,av,hg,ie,hk,boost0,boost1,lmu,xmu,wax0,wax3,d0x0,d1x0]
     ·have vr:=hv d1x0
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,hg,ie,hk,boost0,lmu,xmu,wax0,wax3,d0x0,d1x1,d1x4]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.q.hK,h.cz,h.pay.floor,av,ie,hs,rv,boost0,boost1,lmu,xmu,wax0,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ur,cm,ie,hk,rv,boost0,g0x0,wax0,wax1,wax2,d1x0,d2x0]
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,re,un,cm,ie,hk,boost1,g0x0,wax0,wax1,wax2,d2x0]
     ·have vr:=hv d1x0
      linarith only[h.q.he.2,h.q.hi,h.cz,h.pay.pos,av,cm,ie,hk,boost0,g0x0,wax0,wax1,wax2,d1x1,d1x3,d1x4,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,av,cm,ie,hs,hL,boost0,boost1,lmu,xmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[g0x0,d1x0]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,uv,ie,hk,rv,boost0,boost1,lmu,xmu,g0x0,y,d0x0,d1x1,d2x0]
     ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,ur,ie,hk,rv,boost0,boost1,xmu,g0x0,y,d1x1,d2x0,d2x1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,ie,hk,boost0,boost1,lmu,xmu,y,d0x0,d1x0,d1x1,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ur,ie,hk,rv,boost0,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.he.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,h.oddLimit,un,av,yn,hk,rv,boost1,xmu,y,d1x0,d1x1,d2x0,d2x1,d4x0]
      ·have vr:=hv d3x0
       linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,ie,hk,rv,boost0,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x1,d3x4,vr]
    ·linarith only[h.q.he.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,uv,av,cm,rb,hk,rv,boost0,boost1,lmu,xmu,y,d0x0,d1x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,hg,ie,hw,high.eq,boost0,boost1,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,hg,ie,hw,high.eq,boost0,boost1,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,hg,ie,hw,high.eq,boost0,boost1,wax0,wax1,wax2]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (14) with d2x0|d2x0
      ·rcases step53 r (28) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,hg,ie,high.eq,boost0,wax0,wax1,d1x0,d3x0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,hg,la,high.eq,boost0,wax0,wax1,d0x0,d1x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,av,hg,high.eq,boost0,boost1,wax0,wax1,d2x0,d4x2]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,cm,boost0,g0x0,wax0,wax1,d0x0,d1x0,d2x0,d3x0]
       ·rcases step53 r (30) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,av,hg,high.eq,boost0,boost1,wax0,wax1,d3x2,d4x0]
        ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,cm,boost0,g0x0,wax0,wax1,d1x0,d3x1,d4x0]
     ·rcases splitGap53 h.q.hp (by decide) (14) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,un,av,hg,la,high.eq,boost1,wax0,wax1,d1x0,d2x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,un,av,cm,ie,high.eq,boost1,wax0,wax1,d1x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (14) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d0x1,d0x3,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,ie,high.eq,boost0,g0x0,wax0,wax1,d0x1,d0x4,d1x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,av,hg,ie,high.eq,boost0,boost1,wax0,wax1,wax2,wax3]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
     ·rcases step53 r (22) with d2x0|d2x0
      ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,hg,la,high.eq,wax0,d3x0]
       ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d2x0,d3x0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
        ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,cm,la,high.eq,boost0,g0x0,wax1,wax2,d0x0,d1x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,cm,boost0,g0x0,wax0,wax1,wax2,d0x0,d1x0,d3x0,d4x0]
       ·rcases step53 k (21) with d4x0|d4x0
        ·rcases step53 e (0) with d5x0|d5x0
         ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d3x2,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,av,hg,high.eq,boost0,boost1,wax0,wax1,wax2,d3x2,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,av,cm,high.eq,boost0,boost1,wax0,wax1,wax2,d0x0,d3x2,d4x0]
     ·rcases step53 r (22) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,un,hg,ie,high.eq,boost1,wax0,wax1,wax2,d1x0,d2x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,un,cm,boost1,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
    ·rcases splitGap53 h.q.hp (by decide) (11) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d0x1,d0x3,d1x0]
     ·linarith only[h.q.hL,h.q.hi,h.cz,h.pay.pos,av,cm,ie,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x4,d1x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,av,cm,ie,high.eq,high.w2,high.w5,boost1,g0x0,wax0,wax1,wax2,d1x1]
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·rcases step53 p (53) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,wax0,d1x3,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,av,hg,high.eq,high.w2,boost0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.cz,ut,cm,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x3,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,av,lm,high.eq,high.w2,boost0,wax0,wax1,wax2,d1x0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hX,h.q.hi,h.cz,ut,cm,lm,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x3,d2x0]
     ·linarith only[h.q.hX,h.q.he.1,h.cz,ut,cm,ie,high.eq,high.w2,high.w5,boost0,g0x0,wax0,wax1,wax2,d1x0,d1x3,d1x4]
     ·linarith only[h.q.hX,h.q.he.1,h.cz,ut,cm,ie,high.eq,high.w2,high.w5,boost0,g0x0,wax0,wax1,wax2,d1x0,d1x3,d1x4]
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exfalso;linarith only[d0x4,d1x0]
     ·linarith only[h.q.hX,h.q.hi,h.cz,av,cm,ie,high.eq,high.w2,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x4,d1x3]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.cz,av,cm,high.eq,high.w2,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x4,d1x3]
     ·exfalso;linarith only[ie,high.w2,d0x0,d0x1,d1x1]
     ·linarith only[h.q.hX,h.q.he.1,h.b0,h.so,h.cz,ut,cm,ie,high.w2,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x4,d1x1,d1x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pos,h.pay.floor,ut,uv,cm,high.eq,high.w2,high.w5,boost0,boost1,g0x0,wax0,wax1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,ut,cm,high.eq,high.w2,high.w5,boost0,boost1,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,av,ie,high.eq,high.w2,high.w5,boost0,boost1,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,av,ie,high.eq,high.w2,high.w5,boost0,boost1,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,high.eq,high.w5,boost0,boost1,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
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
theorem F32Case73x102cAllb8m1u1:RulesB72 .f 32 ⟨3288617369579490662193751943841185504194723200,2707518421567395252294355281131289463217869152,-4280274126520916568284679417193801678199494752,720047889117587582545002470095494844274825776,1802915942915881494281141316916167549856580208,-2522963832033469076826143787011662394131405984,-192374664900911420780191662576440164400806672,0,509948726084945049716707401642387972298469346,2792223850573734451923730639294407763715055392,57906318308028911257069714466430788856201184,0,-1330439996343200125570493280735111286801888684,0,107795778905060364279351850577329844244707029,12871914064708761458758315396994423302333476,28688037950961079469227031074493621330535338⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,un,ezr,erz,boost0,t0,l0,x0,y0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.pay.pos,re,ut,av,erz,hz.hw,boost0,boost1,t0,y0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.limit,ut,av,rb,ez,boost0,boost1,t0,y0,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.bi,h.limit,ut,ez,boost0,boost1,t0,y0,d0x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ezr,erz,boost0,t0,y0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.limit,re,un,ezr,erz,boost0,t0,y0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,boost0,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ezr,erz,boost0,t0,y0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ezr,erz,boost0,t0,y0,d2x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,boost0,boost1,t0,y0,d0x0,d1x3,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,ezr,erz,boost0,t0,y0,d0x0,d1x3,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,boost0,t0,y0,d1x0,d5x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,un,ezr,erz,boost0,t0,y0,d0x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.limit,un,ezr,erz,boost0,t0,y0,d5x0,d5x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,ut,ezr,erz,boost0,t0,y0,d1x0,d1x3,d4x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,ezr,erz,boost0,t0,y0,d0x0,d1x3,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d5x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,ezr,erz,boost0,t0,y0,d0x0,d1x3,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d5x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,av,erz,boost0,t0,y0,d0x0,d1x3,d2x0,d3x1,vr]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,ezr,erz,boost0,t0,y0,d0x0,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,re,ut,ez,ezr,erz,boost0,t0,y0,d1x0,d1x2,d1x3]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,ezr,erz,boost0,t0,y0,d0x0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d3x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,un,ezr,boost0,t0,y0,d0x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.limit,un,ezr,erz,boost0,t0,y0,d3x0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,un,ezr,erz,boost0,t0,y0,d1x3,d2x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,un,ezr,erz,boost0,t0,y0,d0x0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d3x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,re,ezr,erz,boost0,t0,y0,d0x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ezr,erz,boost0,t0,y0,d3x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.limit,h.pay.pos,ut,boost0,boost1,t0,y0,d0x0,d3x0]
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,ezr,erz,boost0,t0,y0,d0x0,d1x3,d2x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.limit,ut,ez,ezr,erz,boost0,t0,y0,d1x0,d5x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,ezr,erz,boost0,t0,y0,d0x0,d1x3,d2x0,d4x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ezr,erz,boost0,t0,y0,d5x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,ut,ezr,erz,boost0,t0,y0,d1x0,d1x3,d4x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,ezr,erz,boost0,t0,y0,d0x0,d1x3,d2x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d5x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.limit,re,ut,erz,boost0,t0,y0,d1x0,d2x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,ut,av,erz,boost0,boost1,t0,y0,d0x0,d1x3,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,rb,ez,ezr,erz,boost0,boost1,t0,y0,d0x0,d1x3,d2x1,vr]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.limit,re,ezr,az,boost0,boost1,t0,y0,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.limit,re,ezr,az,boost0,boost1,t0,y0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.so,h.limit,h.pay.pos,rb,ez,ezr,boost0,boost1,t0,y0,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.limit,rb,ez,ezr,erz,boost0,boost1,t0,y0,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ut,erz,boost0,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,boost0,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ezr,erz,boost0,t0,y0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,ut,ezr,erz,boost0,t0,y0,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ezr,erz,boost0,t0,y0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d2x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.so,h.limit,h.pay.pos,rb,ez,ezr,boost0,boost1,t0,y0,d0x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ezr,erz,boost0,t0,y0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d5x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,re,ezr,erz,boost0,t0,y0,d4x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.limit,re,un,ezr,erz,boost0,t0,y0,d5x0,d5x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,ut,ezr,erz,boost0,t0,y0,d1x0,d1x3,d4x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d5x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ezr,erz,boost0,t0,y0,d1x3,d5x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,ezr,erz,boost0,t0,y0,d0x0,d1x3,d2x0,d3x1,vr]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.oddLimit,ay,rb,ez,ezr,boost0,boost1,t0,y0,d0x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.bi,ut,rb,erz,boost0,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.bi,ur,ezr,erz,boost0,t0,y0,d1x3,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.bi,av,ezr,erz,boost0,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.bi,av,ezr,erz,boost0,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.bi,ut,ezr,erz,boost0,t0,y0,d1x0,d1x3,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,re,ut,ez,ezr,erz,boost0,t0,y0,d1x0,d1x2,d1x3]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ezr,erz,boost0,t0,y0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d3x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,un,ezr,erz,boost0,t0,y0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.limit,un,ezr,erz,boost0,t0,y0,d3x0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d2x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.limit,ezr,erz,boost0,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d3x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d3x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ezr,erz,boost0,t0,y0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.limit,ut,ez,ezr,erz,boost0,t0,y0,d1x0,d4x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ezr,erz,boost0,t0,y0,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.limit,un,ezr,erz,boost0,t0,y0,d4x0,d4x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d3x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.limit,ezr,erz,boost0,t0,y0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d4x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,ezr,boost0,t0,y0,d0x0,d1x3,d2x1,ve,vr]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.pay.pos,ut,uk,ez,kwz,boost0,boost1,tf,y0,d2x0]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.pay.pos,ut,rb,kwz,boost0,y0,d0x0,d1x0,d3x0]
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d1x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.pay.pos,ut,boost0,y0,d0x0,d1x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,ay,boost0,y0,d0x0,d1x0,d3x0,d4x1,d5x0,d6x0]
        ·rcases step53 k (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,boost0,y0,d1x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,boost0,y0,d0x0,d1x0,d2x0,d3x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pos,av,rb,boost0,boost1,tf,y0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pos,ut,ez,erz,boost0,tf,y0,d1x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.floor,av,boost0,tf,y0,d0x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,av,rb,ez,boost0,boost1,tf,y0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,av,rb,ez,boost0,boost1,tf,y0,d4x1,d4x2,d4x3]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.pay.pos,av,uk,ez,kwz,boost0,boost1,tf,y0,d1x2,d3x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.floor,un,kwz,az,boost1,y0,d0x0,d3x0,d4x0]
     ·rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.pay.pos,uk,ez,kwz,boost0,boost1,tf,y0,d1x2,d2x2,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,uv,uk,ez,boost0,boost1,tf,y0,d1x2,d2x0,d2x2,d3x0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.pay.pos,h.pay.floor,av,boost0,tf,y0,d0x1,d0x3,ve,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (4) with d2x0|d2x0
     ·exfalso;linarith only[tf,d0x0,ve,d1x1,d2x0]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.so,h.pay.pos,h.pay.floor,av,kwz,boost0,y0,d0x1,ve,d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.bi,h.pay.floor,av,boost0,y0,d0x1,d1x0,d2x0,d3x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases more (by omega) with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,ie,boost0,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.floor,uv,av,hg,ie,boost0,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.pay.floor,uv,av,hg,lf,boost0,boost1,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.floor,av,ie,ef,her,boost0,z0x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.floor,av,hg,ie,hs,boost0,lmu,xmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,h.q.hK,h.q.hs,h.bi,h.pay.floor,um,hg,hX,boost0,lmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.floor,av,hg,hs,rv,boost0,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.floor,ut,av,hg,hk,boost0,boost1,xmu,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.floor,av,hg,hs,rv,boost0,lmu,xmu,wax0,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pos,ut,hg,hk,boost0,lmu,xmu,wax0,wax3,d0x0,d1x0,d2x0]
      ·rcases step53 k (4) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hv.2,h.so,h.pay.pos,um,uv,hg,hk,boost0,lmu,xmu,wax0,wax3,d0x0,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,ut,av,hg,hs,boost0,boost1,lmu,xmu,wax0,wax3,d0x0,d1x0,d2x1,d3x0]
     ·rcases step53 k (5) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,ut,cm,ie,hk,boost0,boost1,lmu,xmu,wax0,wax3,d0x0,d1x0,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,ut,hs,boost0,lmu,xmu,wax0,wax3,d0x0,d1x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.he.2,h.q.hi,h.so,uv,av,cm,ie,hk,boost0,boost1,lmu,xmu,wax0,wax3,d0x0,d1x0,d2x0,d4x2]
       ·have vr:=hv d3x0
        linarith only[h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,av,cm,ie,hk,boost0,g0x0,wax1,wax2,wax3,d1x0,d3x1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.limit,h.pay.pos,av,cm,hs,rv,boost0,lmu,xmu,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hi,h.bi,h.so,h.pay.pos,ur,cm,ie,hk,rv,boost0,g0x0,wax0,wax1,wax2,d1x0]
     ·have vr:=hv d1x0
      linarith only[h.q.hi,h.bi,h.so,h.pay.floor,av,cm,ie,hk,rv,boost0,g0x0,wax0,wax1,wax2,d1x1,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.floor,av,cm,hs,hL,rv,boost0,lmu,xmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[g0x0,d1x0]
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.floor,uv,av,hk,rv,boost0,lmu,xmu,g0x0,y,d0x0,d1x1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.he.1,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.floor,uv,hk,rv,boost0,lmu,xmu,y,d0x0,d1x0,d1x1,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hi,h.bi,h.so,h.pay.pos,ur,ie,hk,rv,boost0,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0]
      ·have vr:=hv d3x0
       linarith only[h.q.hi,h.bi,h.so,h.pay.floor,av,ie,hk,rv,boost0,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x1,vr]
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.limit,h.pay.floor,av,cm,hk,rv,boost0,lmu,xmu,y,d0x0,d1x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,hw,high.eq,boost0,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,hw,high.eq,boost0,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.pay.pos,av,hg,ie,la,high.eq,boost0,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases step53 r (28) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,av,hg,high.eq,boost0,wax0,wax1,d0x0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.pay.pos,av,hg,la,high.eq,boost0,wax0,wax1,d0x0,d1x0,d2x0]
      ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d0x0,d2x1,d2x3]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.pay.pos,uv,av,cm,ie,high.eq,boost0,g0x0,wax0,wax1,d0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,hw,high.eq,boost0,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (11) with d0x0|d0x0
    ·rcases step53 k (20) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pos,av,hg,la,high.eq,boost0,wax0,wax1,wax2,d2x0]
      ·linarith only[h.q.hL,h.q.hv.1,h.b0,h.so,h.pay.pos,av,cm,ie,high.eq,high.w5,boost0,wax0,wax1,wax2,d1x0,d2x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 r (22) with d3x0|d3x0
       ·exfalso;linarith only[h.q.ha,hg,high.eq,wax0,d1x0,d3x0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.pay.pos,cm,la,high.eq,boost0,g0x0,wax1,wax2,d0x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,high.eq,boost0,wax0,wax1,wax2,d0x0,d4x2]
      ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d0x0,d2x1,d2x3]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.pay.pos,uv,av,cm,ie,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.bi,av,cm,ie,lm,high.w2,high.w5,boost0,boost1,g0x0,wax0,wax1,wax2,d1x1]
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·rcases step53 p (53) with d3x0|d3x0
       ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,av,cm,lm,boost0,wax0,wax1,wax2,d1x1,d1x3,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.bi,un,av,hg,lm,high.eq,high.w2,boost0,wax0,wax1,wax2,d1x2,d2x0,d3x0]
      ·linarith only[h.q.hX,h.q.he.1,h.bi,ut,cm,ie,lm,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hX,h.q.he.2,h.bi,ut,av,cm,lm,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x3]
     ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.bi,ut,cm,ie,lm,high.w2,high.w5,boost0,g0x0,wax0,wax1,wax2,d1x0,d1x3]
     ·linarith only[h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,ut,cm,ie,high.w2,high.w5,boost0,g0x0,wax0,wax1,wax2,d1x0,d1x3]
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exfalso;linarith only[d0x4,d1x0]
     ·linarith only[h.q.hX,h.q.hi,h.bi,av,cm,ie,high.eq,high.w2,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x3]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,av,cm,high.eq,high.w2,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x3]
     ·linarith only[h.q.hX,h.q.he.1,h.bi,av,cm,ie,lm,high.w2,high.w5,boost0,g0x0,wax0,wax1,wax2,d1x3,d1x4]
     ·linarith only[h.q.hX,h.q.he.1,h.bi,av,cm,ie,lm,high.w2,high.w5,boost0,g0x0,wax0,wax1,wax2,d1x3,d1x4]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.pay.pos,h.pay.floor,ut,av,cm,lm,high.w2,high.w5,boost0,boost1,g0x0,wax0,y7]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.pay.pos,h.pay.floor,ut,av,cm,lm,high.w2,high.w5,boost0,boost1,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.so,h.pay.pos,h.pay.floor,av,la,lb,high.eq,high.w2,high.w5,boost0,boost1,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.b0,h.so,h.pay.pos,h.pay.floor,av,ie,la,high.eq,high.w2,high.w5,boost0,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.floor,av,la,lb,high.eq,high.w2,high.w5,boost0,boost1,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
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
theorem F32Case73x82cAllb8m0u1:RulesB72 .f 32 ⟨302010598874448928930171725126553942891435040,224783315121039717356218917007599706821613440,-306815421495652497876132764902714000469617280,58552139570094313621760485837463800965815804,153756862674200442472584460149470368698941572,-212309002244294756094344945986934169664757376,-13130663330447107987455021079494331056315780,0,47182466286452782680885587865425125876335702,222475219057418387458924611961759855685946240,4938726200661235346677529357762631445144576,14050493181391420738365173965767282816609904,-115053521492613953006624156739600577225609994,0,9104019420464828801287044240973008524595956,0,2621248127025154593382532659190284770907539⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,re,un,ezr,erz,boost0,t0,l0,y0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.pay.pos,re,ut,av,erz,hz.hw,boost0,boost1,t0,y0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.limit,ut,av,rb,ez,boost0,boost1,t0,y0,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.ha,h.bi,h.limit,ut,ez,boost0,boost1,t0,y0,d0x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.pay.pole.1,ezr,erz,boost0,t0,y0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ezr,erz,boost0,t0,y0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,boost0,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ezr,erz,boost0,t0,y0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ezr,erz,boost0,t0,y0,d2x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,boost0,boost1,t0,y0,d0x0,d1x3,d2x0]
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.pay.pole.1,ezr,erz,boost0,t0,y0,d0x0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d4x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.pay.pole.1,un,ezr,erz,boost0,t0,y0,d0x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,h.pay.pole.1,ezr,erz,boost0,t0,y0,d4x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,re,ut,ezr,erz,boost0,t0,y0,d1x3,d3x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.pay.pole.1,ezr,erz,boost0,t0,y0,d0x0,d1x3,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,h.pay.pole.1,ezr,erz,boost0,t0,y0,d4x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.pay.pole.1,ezr,erz,hz.hw,boost0,t0,y0,d0x0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.limit,ut,ez,erz,boost0,t0,y0,d1x0,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hr,h.bi,ut,av,ez,erz,boost0,t0,y0,d0x0,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,ut,ezr,erz,boost0,t0,y0,d1x0,d1x2,d1x3]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.pay.pole.1,ezr,erz,boost0,t0,y0,d0x0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d3x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.pay.pole.1,re,un,ezr,boost0,t0,y0,d0x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ezr,erz,boost0,t0,y0,d3x0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,boost0,t0,y0,d0x0,d1x0,d1x3,d2x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.pay.pole.1,re,un,ezr,boost0,t0,y0,d0x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.limit,re,ut,ezr,erz,boost0,t0,y0,d1x0,d3x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,ut,ez,ezr,erz,boost0,t0,y0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,boost0,t0,y0,d1x0,d3x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.pay.pole.1,rb,ezr,erz,boost0,t0,y0,d0x0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d4x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.pay.pole.1,re,un,ezr,az,boost0,t0,y0,d0x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ezr,erz,boost0,t0,y0,d4x0,d4x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,re,ezr,erz,boost0,t0,y0,d1x3,d3x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,re,un,ezr,boost0,t0,y0,d0x0,d1x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.limit,re,ut,erz,boost0,t0,y0,d0x0,d1x0,d4x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,ut,ezr,erz,boost0,t0,y0,d1x0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,boost0,t0,y0,d1x0,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.bi,h.so,h.pay.pole.1,av,ez,az,boost0,t0,y0,d0x0,d1x3,d2x1,vr]
   ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.bi,h.limit,h.pay.pos,ez,ezr,erz,hz.hw,boost0,boost1,t0,y0,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.bi,h.pay.pos,ez,ezr,erz,hz.hw,boost0,boost1,t0,y0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.limit,h.pay.pole.1,rb,ezr,erz,boost0,t0,y0,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.bi,h.so,h.limit,h.pay.floor,rb,ez,ezr,boost0,boost1,t0,y0,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.pay.pole.1,ezr,erz,boost0,t0,y0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.limit,h.pay.pole.1,ezr,erz,boost0,t0,y0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.pay.pos,ut,erz,boost0,t0,y0,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.limit,re,ut,ezr,erz,boost0,t0,y0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ezr,erz,hz.hw,boost0,t0,y0,d2x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.limit,h.pay.pole.1,h.pay.floor,re,uv,boost0,t0,y0,d2x0]
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ut,ezr,erz,boost0,t0,y0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d4x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,re,ezr,erz,boost0,t0,y0,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.limit,h.pay.pole.1,re,un,ezr,erz,boost0,t0,y0,d4x0,d4x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,ut,ezr,erz,boost0,t0,y0,d1x0,d1x3,d3x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,ut,ezr,erz,boost0,t0,y0,d1x0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ezr,erz,hz.hw,boost0,t0,y0,d4x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,ut,ezr,erz,boost0,t0,y0,d1x0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ezr,erz,hz.hw,boost0,t0,y0,d4x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.pay.pos,rb,ez,ezr,erz,boost0,t0,y0,d0x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,ut,av,erz,boost0,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.bi,h.pay.pole.1,h.oddLimit,yn,ezr,erz,az,boost0,t0,y0,d1x3,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.ha,h.bi,h.pay.pole.1,av,erz,boost0,t0,y0,d1x2,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.bi,h.pay.pole.1,ezr,erz,az,boost0,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.bi,ut,ezr,erz,boost0,t0,y0,d1x0,d1x3,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,ut,ez,ezr,erz,boost0,t0,y0,d1x0,d1x2,d1x3]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ut,ezr,erz,boost0,t0,y0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,boost0,t0,y0,d1x0,d3x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,re,ezr,erz,boost0,t0,y0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.limit,re,ut,ezr,erz,boost0,t0,y0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,ut,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d2x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,re,ezr,erz,boost0,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.limit,h.pay.pole.1,re,ezr,erz,boost0,t0,y0,d3x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,ut,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.limit,h.pay.pole.1,ezr,erz,hz.hw,boost0,t0,y0,d3x0]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ut,ezr,erz,boost0,t0,y0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d3x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,re,ezr,erz,boost0,t0,y0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.limit,re,ut,ezr,erz,boost0,t0,y0,d3x0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,ut,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d2x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ezr,erz,boost0,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,h.pay.pole.1,ezr,erz,boost0,t0,y0,d3x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,ut,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ezr,erz,hz.hw,boost0,t0,y0,d3x0]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.pay.pos,ut,uk,ez,kwz,boost0,tf,y0,d1x0,d2x0]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,ut,ez,kwz,boost0,y0,d1x0,d3x0]
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d1x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.pay.pos,ut,boost0,y0,d0x0,d1x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,ay,boost0,y0,d0x0,d1x0,d3x0,d4x1,d5x0,d6x0]
        ·rcases step53 k (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,ut,boost0,y0,d1x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,boost0,y0,d0x0,d1x0,d2x0,d3x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,ut,av,rb,boost0,boost1,tf,y0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,ut,boost0,tf,y0,d1x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.floor,ut,uv,rb,boost0,tf,y0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.pay.pos,av,rb,ez,boost0,tf,y0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,um,ut,boost0,tf,y0,d4x1,d4x2,d4x3]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.pay.pos,av,uk,ez,kwz,boost0,boost1,tf,y0,d1x2,d3x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.pay.pos,un,av,ez,kwz,boost1,y0,d1x2,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,uv,uk,ez,kwz,boost0,boost1,tf,y0,d1x2,d2x0,d2x2]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.bi,h.so,h.pay.pos,h.pay.floor,ut,av,boost0,tf,y0,d0x3,d0x4,ve,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (4) with d2x0|d2x0
     ·exfalso;linarith only[tf,d0x0,ve,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,av,kz,boost0,y0,d0x0,d0x1,ve,d1x1,d2x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,av,hg,boost0,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.floor,ut,av,hg,ie,boost0,boost1,z0x1,d0x0,d1x0]
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,av,hg,boost0,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,av,hg,ie,boost0,z0x0,z0x1,d0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.bi,h.so,h.pay.pos,ut,uv,hg,ie,her,lf,boost0,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,av,hg,ie,ef,her,hw,boost0,z0x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,av,rb,hg,hs,boost0,lmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.q.hs,h.bi,h.pay.pole.1,h.pay.floor,uv,hg,boost0,lmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,av,rb,hg,hs,boost0,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,um,av,hg,ie,hk,boost0,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,av,rb,hg,hs,boost0,lmu,wax0,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,ut,hg,ie,hk,boost0,lmu,wax0,wax3,d0x0,d1x0,d2x0]
      ·rcases step53 k (4) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,ut,hg,hk,boost0,boost1,lmu,wax0,wax3,d0x0,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pos,um,av,hg,hk,boost0,lmu,wax0,wax3,d0x0,d1x0,d2x1,d3x0]
     ·rcases step53 k (5) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,ut,cm,ie,hk,boost0,boost1,lmu,wax0,wax3,d0x0,d1x0,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,ut,hk,boost0,lmu,wax0,wax3,d0x0,d1x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hi,h.bi,h.so,uv,av,cm,ie,hk,boost0,boost1,lmu,wax0,wax3,d0x0,d1x0,d2x0,d4x2]
       ·have vr:=hv d3x0
        linarith only[h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,cm,ie,hk,boost0,g0x0,wax1,wax3,d1x0,d3x0]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,ur,cm,hk,hs,rv,boost0,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.pay.pole.1,h.pay.floor,av,cm,hs,boost0,lmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[g0x0,d1x0]
    ·linarith only[h.q.he.1,h.bi,h.so,h.limit,h.pay.pos,h.pay.floor,ut,av,hk,rv,boost0,boost1,lmu,g0x0,y,d0x0,d1x1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.he.1,h.bi,h.so,h.pay.pos,h.pay.floor,ut,av,hk,rv,boost0,boost1,lmu,y,d0x0,d1x0,d1x1,d2x0]
     ·linarith only[h.q.hi,h.bi,h.so,h.pay.pos,ut,ur,ie,hk,rv,boost0,y,d0x0,d1x0,d1x1,d2x0,d2x1]
    ·linarith only[h.q.he.1,h.bi,h.so,h.pay.pos,h.oddLimit,ut,yn,cm,rb,hk,rv,boost0,boost1,lmu,y,d0x0,d1x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hc,h.q.he.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,la,lb,high.eq,high.w2,boost0,wax0,wax1,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.pay.pos,h.pay.floor,ut,av,hg,la,high.eq,high.w2,boost0,boost1,wax0,wax2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.hs,h.pay.pos,ut,av,hg,la,lb,high.eq,boost0,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,boost0,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,cm,ie,high.eq,boost0,wax0,wax1,d0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,av,hg,la,high.eq,high.w2,boost0,wax0,wax1,wax3]
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,av,hg,lm,la,high.eq,boost0,wax0,wax2,d1x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.pay.pos,ut,cm,la,high.eq,boost0,wax0,wax2,d0x0,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,cm,high.eq,boost0,wax0,wax2,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,hg,high.eq,boost0,boost1,wax0,wax2,d2x2]
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,cm,ie,high.eq,boost0,g0x0,wax2,d1x1,d1x3,d2x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.he.1,h.q.ha,h.bi,av,cm,ie,lm,high.w2,high.w5,boost0,boost1,g0x0,wax0,wax1,wax2,d0x1]
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·rcases step53 p (53) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,high.w2,wax0,d0x3,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,ut,av,hg,high.eq,high.w2,boost0,wax0,wax1,wax2,d1x0,d2x0]
     ·linarith only[h.q.he.1,h.bi,ut,cm,ie,lm,high.eq,high.w2,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.he.2,h.bi,ut,av,cm,lm,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0]
     ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,h.pay.floor,av,cm,high.eq,high.w2,boost0,g0x0,wax0,wax1,wax2,d0x3,d1x0,d1x1]
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,av,cm,lm,high.w2,high.w5,boost0,g0x0,wax0,wax1,wax2,d0x3]
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,av,cm,lm,high.w2,high.w5,boost0,g0x0,wax0,wax1,wax2,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hL,h.q.he.1,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,cm,lm,high.w2,high.w5,boost0,g0x0,wax0,y7]
    ·linarith only[h.q.hL,h.q.he.1,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,cm,lm,high.w2,high.w5,boost0,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hs,h.pay.pos,ut,av,la,lb,high.eq,high.w2,high.w5,boost0,boost1,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hs,h.pay.pos,h.pay.floor,ut,av,la,high.eq,high.w2,high.w5,boost0,boost1,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hs,h.pay.pos,h.pay.floor,ut,av,la,lb,high.eq,high.w2,high.w5,boost0,boost1,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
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
theorem F64Case73x108cAllb8m0u1:RulesB72 .f 64 ⟨24332046951658396740510750826423117879089472,24332046951658396740510750826423117879089472,-39162487189724716413545146326484261367600320,5764177270314458478060499533431480326778392,17727945795322082710364449503830621571129928,-23492123065636541188424949037262101897908320,-2057581671233907485244252214608462101437928,0,4464129481062023708277076860558987055818963,39162487189724716413545146326484261367600320,558382882072579399733842856467558273056448,0,-12183728032222425699499831730466938769908504,0,868805271520970485002372891275637956313752,330858559400479368442229234199845700423102,257197708931236855138788415425494994779473⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.pay.pos,re,un,ezr,erz,boost0,t0,l0,x0,y0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.pay.pos,ut,av,ez,hz.hw,boost0,boost1,t0,y0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.limit,h.pay.pos,re,ut,erz,az,boost0,boost1,t0,y0,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.limit,h.pay.pos,re,ut,erz,az,boost0,boost1,t0,y0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.limit,h.pay.pos,uv,rb,ez,ezr,boost0,boost1,t0,y0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.limit,rb,ez,ezr,boost0,boost1,t0,y0,d0x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,ut,ez,erz,boost0,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,hz.hw,boost0,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.limit,re,ezr,erz,boost0,t0,y0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,ut,ezr,erz,boost0,t0,y0,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d2x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.limit,h.pay.pos,uv,rb,ez,ezr,boost0,boost1,t0,y0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,ut,erz,hz.hw,boost0,t0,y0,d1x0,d1x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d5x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d4x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.limit,un,ezr,erz,boost0,t0,y0,d5x0,d5x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,ut,ezr,erz,boost0,t0,y0,d1x0,d1x3,d4x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d5x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d1x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d5x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,ezr,erz,boost0,t0,y0,d1x3,d2x0,d3x1,vr]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.oddLimit,ay,rb,ez,ezr,boost0,boost1,t0,y0,d0x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.oddLimit,ut,yn,erz,boost0,t0,y0,d1x0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.oddLimit,yn,ezr,erz,boost0,t0,y0,d1x3,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.oddLimit,yn,ezr,erz,boost0,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,av,ezr,erz,boost0,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,av,ezr,erz,boost0,t0,y0,d1x3,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,re,ut,ezr,erz,boost0,t0,y0,d1x0,d1x2,d1x3]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.limit,ut,ez,ezr,erz,boost0,t0,y0,d1x0,d5x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d4x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,re,ezr,erz,boost0,t0,y0,d5x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d4x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,un,ezr,erz,boost0,t0,y0,d1x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d5x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d5x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.limit,h.pay.pos,rb,ez,ezr,boost0,boost1,t0,y0,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.limit,h.pay.pos,h.oddLimit,yn,ezr,erz,boost0,t0,y0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.limit,h.oddLimit,un,yn,ezr,boost0,t0,y0,d3x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.oddLimit,re,av,yn,boost0,t0,y0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.limit,h.oddLimit,un,yn,ezr,boost0,t0,y0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d3x0,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,ezr,boost0,t0,y0,d0x0,d1x3,d2x1,ve,vr]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d4x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d1x3,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,re,ezr,erz,boost0,t0,y0,d4x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d3x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,ezr,erz,boost0,t0,y0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,boost0,t0,y0,d4x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,ezr,erz,hz.hw,boost0,t0,y0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ezr,erz,hz.hw,boost0,t0,y0,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,ezr,boost0,t0,y0,d0x0,d1x3,d2x1,ve,vr]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.pay.pos,ut,uk,ez,kwz,boost0,boost1,tf,y0,d2x0]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,uv,ez,kwz,boost0,y0,d3x0]
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d1x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.pay.pos,ut,ay,boost0,y0,d0x0,d1x0,d2x0,d3x0,d4x1,d5x0]
        ·rcases step53 k (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.so,h.pay.pos,ut,boost0,y0,d0x0,d1x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.pay.pos,ut,boost0,y0,d0x0,d1x0,d2x0,d3x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.floor,uv,boost0,tf,y0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,um,boost0,tf,y0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.pay.pos,h.pay.floor,uv,rb,ez,az,boost0,boost1,tf,y0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,av,rb,ez,boost0,boost1,tf,y0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hs,h.b0,h.so,av,ez,boost0,tf,y0,d4x1,d4x2,d4x3]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.pay.pos,av,uk,ez,kwz,boost0,boost1,tf,y0,d1x2,d3x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.pay.pos,un,av,ez,kwz,boost1,y0,d1x2,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.pay.pos,uv,uk,ez,kwz,boost0,boost1,tf,y0,d1x2,d2x0,d2x2]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.so,h.pay.pos,av,boost0,tf,y0,d0x1,d0x3,ve,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (8) with d2x0|d2x0
     ·exfalso;linarith only[tf,d0x0,ve,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.pay.pos,av,kz,boost0,y0,d0x1,ve,d1x1,d2x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.q.hK,h.pay.floor,uv,hg,ie,boost0,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.b0,h.so,h.pay.pos,uv,hg,ie,lf,boost0,boost1,z0x0,z0x1,d1x0]
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,h.q.hs,h.pay.pos,um,hg,boost0,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.b0,h.so,h.pay.pos,uv,hg,ie,lf,boost0,boost1,z0x0,z0x1,d1x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.so,h.pay.pos,h.pay.floor,uv,av,hg,ie,gr,boost0,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,av,rb,hg,ie,hs,hL,hX,boost0,boost1,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,h.q.hK,h.q.hs,h.pay.floor,uv,hg,hX,boost0,lmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,av,rb,hg,ie,hs,boost0,boost1,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,uv,hg,hk,rv,boost0,xmu,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,av,rb,hg,ie,hs,boost0,boost1,lmu,xmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.b0,h.so,h.pay.pos,h.pay.floor,uv,av,hg,ie,hk,boost0,lmu,xmu,wax0,wax3,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ur,cm,ie,hk,rv,boost0,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,h.q.hs,h.pay.pos,av,cm,rb,hs,boost0,boost1,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,uv,cm,hk,rv,boost0,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.1,h.q.hv.2,h.b0,h.so,h.limit,h.pay.pos,h.pay.floor,av,hk,rv,boost0,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.pay.pos,uk,ur,ie,rv,boost0,xmu,y,d1x0,d1x1,d2x0,d2x1]
     ·linarith only[h.q.he.1,h.q.hv.2,h.b0,h.so,h.limit,h.pay.pos,h.pay.floor,av,cm,hk,rv,boost0,xmu,y,d1x0,d1x1,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hc,h.q.he.1,h.b0,h.so,h.pay.pos,av,hg,ie,la,hw,high.eq,boost0,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.so,h.pay.pos,av,hg,ie,la,hw,high.eq,boost0,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,ie,la,high.eq,boost0,wax0,wax1,wax2]
   ·rcases step53 r (57) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,av,hg,ie,high.eq,boost0,wax0,wax1,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 k (35) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.pay.pos,av,cm,ie,high.eq,boost0,wax0,wax1,d0x0,d3x0]
       ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.pay.pos,cm,boost0,g0x0,wax0,wax1,d0x0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,av,hg,ie,high.eq,boost0,wax0,wax1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.pay.pos,un,av,hg,ie,high.eq,boost0,wax0,wax1,d1x3]
   ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,ie,high.eq,boost0,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,av,hg,ie,high.eq,boost0,wax0,wax1,wax2,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.pay.pos,cm,la,high.eq,boost0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.pay.pos,av,hg,ie,lm,high.eq,boost0,wax0,wax1,wax2,d0x0,d3x2]
      ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d0x0,d2x1,d2x3]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,cm,ie,boost0,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases step53 r (46) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.pay.pos,av,hg,ie,high.eq,boost0,wax0,wax1,wax2,d1x2,d2x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,uv,cm,ie,boost0,g0x0,wax0,wax1,wax2,d2x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hX,h.q.he.1,h.q.ha,av,cm,ie,lm,high.w2,high.w5,boost0,boost1,g0x0,wax0,wax1,wax2,d0x1]
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases step53 r (42) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.ha,hg,high.eq,d0x1,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (158) with d4x0|d4x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,ie,high.eq,g0x0,wax0,d0x1,d0x3,d1x0,d4x0]
        ·rcases step53 k (53) with d5x0|d5x0
         ·linarith only[h.q.hX,ut,cm,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x2,d1x0,d2x0,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,un,av,hg,high.eq,boost0,wax0,wax1,wax2,d0x3,d1x0,d5x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,av,high.eq,high.w2,boost0,wax0,wax1,wax2,d0x3,d1x0,d3x0,d3x1]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·linarith only[h.q.hX,h.q.hi,h.q.ha,av,cm,high.eq,high.w2,high.w5,boost0,boost1,g0x0,wax0,wax1,wax2,d0x1,d3x1]
       ·linarith only[h.q.hX,h.q.he.1,h.q.hi,ut,cm,ie,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d3x0]
       ·linarith only[h.q.hX,h.q.he.1,h.q.hi,ut,cm,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hX,h.q.hi,ut,cm,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d2x0,d3x2,d3x3]
      ·linarith only[h.q.hX,h.q.hi,av,cm,ie,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x3,d1x0,d2x0,d2x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (53) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,ut,high.eq,high.w2,boost0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x0,d2x0]
     ·linarith only[h.q.hX,h.q.hi,av,cm,high.eq,high.w2,boost0,g0x0,wax0,wax1,wax2,d0x2,d0x3,d1x0,d1x1]
    ·linarith only[h.q.hX,h.q.he.1,av,cm,ie,lm,high.w2,high.w5,boost0,g0x0,wax0,wax1,wax2,d0x3,d0x4]
    ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.q.hs,av,cm,lm,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hL,h.q.hX,h.q.he.1,h.pay.pos,h.pay.floor,ut,av,cm,high.eq,high.w2,high.w5,boost0,boost1,g0x0,wax0,y7]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.pay.pos,h.pay.floor,ut,av,cm,lm,high.w2,high.w5,boost0,boost1,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,high.eq,high.w2,high.w5,boost0,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,high.eq,high.w2,high.w5,boost0,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.pay.floor,av,ie,la,high.eq,high.w5,boost0,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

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
theorem A256Other73x289c6b4m0:Rules53 .a 256 ⟨37509918576056273123144591870246400,37509918576056273123144591870246400,-242298112333844351493334001953336320,37509918576056273123144591870246400,83639137590865902623522409106421760,-121149056166922175746667000976668160,0,0,16667744711099026186152191033516045,-10112828540025129987189766113280,4181956879543295131176120455321088,6272935319314942696764180682981632,-73260772012460337741625578152404772,11558367163883244346779086023474962,5876637043933603481387340546799308,8260162920471966528181840975681920,1670363561590005912515032606721910⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pos,um,ut,ez,az,z0x0,z0x1,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.limit,re,ut,az,z0x0,z0x1,d0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,z0x1,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,re,ut,erz,az,z0x0,z0x1,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.limit,h.pay.pos,re,ez,ezr,az,z0x0,z0x1,d0x0,d2x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ezr,z0x0,z0x1,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.limit,h.pay.pos,h.pay.pole.1,ezr,z0x0,z0x1,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,re,un,ezr,z0x0,z0x1,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,re,ut,erz,hz.hw,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,re,ut,erz,hz.hw,z0x0,z0x1,d1x0,d2x0]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d3x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,re,un,ezr,z0x0,z0x1,d3x0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x3,d2x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x2,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d3x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d3x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d4x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,re,ezr,z0x0,z0x1,d1x3,d2x0,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,z0x0,z0x1,d4x0,d4x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d3x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d4x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,un,rb,ezr,z0x0,z0x1,d0x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,ut,av,erz,z0x0,z0x1,d1x3,d2x1,vr,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,ezr,z0x0,z0x1,d1x3,d2x1,ve,vr,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d2x1,vr,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d2x1,vr,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,ut,ezr,erz,z0x0,z0x1,d1x3,d2x1,vr,d3x0]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d3x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,ez,ezr,erz,z0x0,z0x1,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,z0x0,z0x1,d3x0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x3,d2x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.pay.pole.1,re,ezr,erz,z0x0,z0x1,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d3x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d3x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.limit,h.pay.floor,um,ut,ez,az,z0x0,z0x1,z0x2,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,re,um,erz,az,z0x0,z0x1,z0x2,d0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.limit,h.pay.pos,re,ezr,erz,az,z0x0,z0x1,z0x2,d1x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.pay.pos,ut,av,ez,ezr,az,hz.hw,z0x0,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.floor,re,rb,ez,ezr,az,z0x0,z0x1]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.cz,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,z0x2,d1x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ay,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d3x1,d4x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.pos,ut,ez,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,z0x1,z0x2,d0x0,d1x0,d2x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,ez,z0x0,z0x1,z0x2,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,av,z0x0,z0x1,z0x2,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,ez,z0x0,z0x1,z0x2,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,z0x1,z0x2,d1x0,d2x0,d3x1,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ez,z0x0,z0x1,z0x2,d3x1,d3x2,d3x3]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.cz,h.pay.pos,av,uk,ez,kwz,z0x0,z0x1,z0x2,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,ez,az,z0x0,z0x1,z0x2,d0x0,d1x2,d3x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.cz,h.pay.pos,uk,ez,kwz,z0x0,z0x1,z0x2,d2x1,d3x0,d3x2,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.cz,h.pay.pos,uv,uk,ez,z0x0,z0x1,z0x2,d2x1,d3x0,d3x2,d4x0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,av,z0x0,z0x1,z0x2,d0x1,d0x3,ve,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (32) with d2x0|d2x0
     ·exfalso;linarith only[z0x0,d0x0,ve,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.2,h.cz,h.pay.floor,ut,av,z0x0,z0x1,z0x2,d0x1,d1x0,d2x0]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,z0x2,d1x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (64) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.pay.pos,ut,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.pay.pos,ut,ay,z0x0,z0x1,z0x2,d0x0,d1x0,d3x1,d4x0,d5x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·rcases step53 r (64) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.pay.pos,ut,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pos,ut,ez,z0x0,z0x1,z0x2,d1x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.pay.pos,ut,z0x1,z0x2,d0x0,d1x0,d2x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,av,ez,z0x0,z0x1,z0x2,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.pay.pole.1,av,z0x0,z0x1,z0x2,d3x1,d3x2,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.floor,ut,av,ez,z0x0,z0x1,z0x2,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,ut,z0x1,z0x2,d1x0,d2x0,d3x1,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,ut,z0x1,z0x2,d1x0,d2x0,d3x1,d3x3]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.pay.pos,av,uk,ez,kwz,z0x0,z0x1,z0x2,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pos,z0x0,z0x1,z0x2,d0x0,d1x0,d3x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.pay.pos,uk,ez,kwz,z0x0,z0x1,z0x2,d2x1,d3x0,d3x2,d4x0]
       ·rcases step53 T (10) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,uk,ez,z0x0,z0x1,z0x2,d0x0,d2x1,d3x0,d3x2,d5x0]
        ·rcases step53 a (3) with d6x0|d6x0
         ·rcases splitGap53 h.modT (by decide) (2) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.pay.pos,av,uk,z0x1,z0x2,d4x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.pay.pos,av,uk,z0x1,z0x2,d0x0,d4x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.pay.pos,uv,uk,ez,z0x0,z0x1,z0x2,d2x1,d3x0,d4x0,d6x0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.so,h.pay.pos,ut,av,z0x0,z0x1,z0x2,d0x1,d0x3,ve,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (32) with d2x0|d2x0
     ·exfalso;linarith only[z0x0,d0x0,ve,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.pay.floor,ut,av,z0x0,z0x1,z0x2,d0x1,d1x0,d2x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,h.b0,h.so,h.cz,h.pay.floor,ut,uv,av,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,h.cz,h.pay.pos,h.pay.floor,uv,hg,lf,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,ut,av,hg,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,cm,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ef,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,hg,hs,lmu,xmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,h.q.hs,h.cz,h.pay.floor,um,ut,av,hg,hX,lmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,h.cz,h.pay.pos,h.pay.floor,ut,av,hg,hs,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,uv,rb,hg,hk,xmu,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.q.hK,h.cz,h.pay.pos,av,rb,hg,hs,lmu,xmu,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,lmu,xmu,wax0,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.q.hK,h.cz,h.pay.pos,av,rb,hs,rv,lmu,xmu,wax0,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.floor,uv,cm,rb,hk,g0x0,wax0,wax1,wax2,d0x0,d2x0]
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·rcases step53 k (-1) with d4x0|d4x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hs,re,ie,hk,d4x0]
        ·rcases step53 i (0) with d5x0|d5x0
         ·rcases step53 k (0) with d6x0|d6x0
          ·linarith only[h.b0,h.so,h.cz,h.pay.pos,re,ut,cm,ie,hk,g0x0,wax1,wax2,d2x0,d3x0,d5x0,d6x0]
          ·linarith only[h.q.he.2,h.q.hi,h.cz,h.pay.pos,re,ut,cm,g0x0,wax1,wax2,d1x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.he.2,h.q.hv.2,h.cz,h.pay.pos,re,ut,cm,g0x0,wax1,wax2,d2x0,d3x0,d4x0,d5x0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,re,cm,hk,g0x0,wax1,wax2,d1x0,d2x0,d3x0,d4x0]
        ·rcases step53 T (7) with d5x0|d5x0
         ·rcases splitGap53 h.modT (by decide) (1) with d6x0|d6x0
          ·linarith only[h.q.he.2,h.cz,av,uk,cm,ie,hk,g0x0,wax0,wax1,wax2,d1x0,d3x1,d4x0,d6x0]
          ·exfalso;linarith only[d4x0,d5x0,d6x0]
         ·rcases splitGap53 h.modT (by decide) (1) with d6x0|d6x0
          ·exfalso;linarith only[h.q.hv.1,uv,d5x0,d6x0]
          ·linarith only[h.q.he.2,h.cz,h.pay.pos,re,um,uk,cm,g0x0,wax0,wax1,wax2,d1x0,d6x0]
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hk,g0x0,wax0,wax1,wax2,d0x0,d1x1,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,vr,d3x0]
       ·rcases step53 k (2) with d4x0|d4x0
        ·linarith only[h.q.hi,h.cz,h.pay.pos,ut,av,cm,ie,hk,g0x0,wax1,wax2,d1x1,d1x3,d2x0,d3x0,d4x0]
        ·linarith only[h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,g0x0,wax1,wax2,d1x1,d2x0,d3x0,d4x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.q.hK,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hs,h.cz,h.pay.pole.1,h.pay.floor,um,av,cm,hk,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,h.q.hs,h.cz,h.limit,h.pay.floor,re,av,rb,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 k (-1) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hs,re,ie,hk,d5x0]
        ·rcases step53 i (0) with d6x0|d6x0
         ·rcases step53 k (0) with d7x0|d7x0
          ·linarith only[h.b0,h.so,h.cz,h.pay.pos,re,ut,ie,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d4x0,d6x0,d7x0]
          ·linarith only[h.q.he.2,h.q.hi,h.cz,h.pay.pos,re,ut,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0,d7x0]
         ·linarith only[h.q.he.2,h.q.hv.2,h.cz,h.pay.pos,re,ut,xmu,y,d1x0,d1x1,d2x0,d2x1,d4x0,d5x0,d6x0]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,re,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0,d5x0]
        ·rcases step53 T (7) with d6x0|d6x0
         ·rcases splitGap53 h.modT (by decide) (1) with d7x0|d7x0
          ·linarith only[h.q.he.2,h.q.hv.2,h.cz,av,uk,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x1,d5x0,d7x0]
          ·exfalso;linarith only[d5x0,d6x0,d7x0]
         ·rcases splitGap53 h.modT (by decide) (1) with d7x0|d7x0
          ·exfalso;linarith only[um,d6x0,d7x0]
          ·linarith only[h.q.he.2,h.q.hv.2,h.cz,h.pay.pos,re,uk,ur,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d7x0]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,vr,d4x0]
       ·rcases step53 k (2) with d5x0|d5x0
        ·linarith only[h.b0,h.so,h.cz,h.pay.floor,ut,av,ie,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x1,d3x3,d4x0,d5x0]
        ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,ut,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x4,d4x0,d5x0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.cz,h.limit,h.pay.pos,ut,av,cm,rv,xmu,y,d1x0,d1x1,d2x1]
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
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hw,high.eq,wax0,wax1,wax2,wax3]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,av,hg,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (114) with d0x0|d0x0
    ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,hg,la,high.eq,wax0,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,ut,cm,g0x0,wax0,wax1,d0x0,d1x0,d2x0]
      ·rcases step53 r (231) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d2x2,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,high.eq,wax0,wax1,d1x0,d2x2,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (115) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,av,cm,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (178) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 k (165) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d3x0]
       ·rcases step53 i (0) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,d1x0,d4x0]
        ·linarith only[h.q.hL,h.q.he.2,h.cz,h.pay.pos,ut,cm,g0x0,wax1,wax2,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,av,hg,high.eq,wax0,wax1,wax2,d2x1,d2x2]
     ·rcases step53 r (180) with d2x0|d2x0
      ·exfalso;linarith only[hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,ut,uv,cm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,av,cm,lm,high.w5,g0x0,wax0,wax1,wax2,d0x1,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (84) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.floor,av,lm,high.w2,wax0,wax1,wax2,d1x1,d3x0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·linarith only[h.q.hX,h.q.he.2,h.cz,h.pay.floor,cm,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d4x0]
        ·rcases splitGap53 h.q.hp (by decide) (85) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,lm,high.w5,wax0,wax1,wax2,d1x1,d4x2,d5x0]
         ·linarith only[h.q.hX,h.q.he.2,h.cz,h.pay.floor,uv,cm,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0,d5x0]
      ·linarith only[h.q.hX,h.q.he.2,h.cz,av,cm,high.eq,high.w2,high.w5,g0x0,wax0,wax1,wax2,d1x1,d2x1,d2x3,d2x4]
    ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.cz,h.pay.pole.1,av,high.eq,high.w2,wax0,wax1,wax2,d0x1,d0x3,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 p (798) with d3x0|d3x0
       ·linarith only[h.q.hX,h.q.he.2,h.cz,ut,cm,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,d3x0]
       ·rcases step53 a (0) with d4x0|d4x0
        ·linarith only[h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.pay.pole.1,av,cm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d1x0,d4x0]
        ·linarith only[h.q.hX,h.cz,ut,cm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.cz,ut,av,cm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d2x0,d2x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hX,h.q.he.2,h.cz,ut,cm,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0]
     ·linarith only[h.q.hX,h.q.he.2,h.cz,ut,av,cm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2,d0x3,d1x0,d1x1]
    ·linarith only[h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,av,cm,high.w2,high.w5,g0x0,wax0,wax1,wax2,d0x3]
    ·linarith only[h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,av,cm,high.w2,high.w5,g0x0,wax0,wax1,wax2,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.floor,ut,av,cm,lm,high.w5,g0x0,wax0,wax1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pos,h.pay.floor,av,cm,lm,lb,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.cz,h.pay.pos,ut,av,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.q.hs,h.cz,h.pay.pos,um,ut,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,h.cz,h.pay.pos,h.pay.floor,ut,av,cm,high.eq,high.w2,g0x1,y]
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
theorem A512New73:Rules53 .a 512 ⟨1203194054513563335680,1203194054513563335680,-1654216438005960383104,490566397618663838720,857115552793981281280,-1347681950412645120000,0,0,435796180071011865165,2089857558546158740480,22987988932093532160,81113957492979421696,-800024953445284044350,214311452190166377060,50032562754714894860,21372023983669507420,35718575365027729510⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,re,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pos,h.pay.pole.1,re,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.limit,az,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.limit,h.pay.pos,re,ut,erz,az,z0x0,z0x1,d0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,h.limit,h.pay.pos,re,ezr,erz,az,z0x0,z0x1,d0x1,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.limit,h.pay.pos,re,ut,erz,az,z0x0,z0x1,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,h.limit,h.pay.pos,re,ezr,erz,az,z0x0,z0x1,d1x1,d2x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,h.limit,h.oddLimit,yn,rb,ez,ezr,erz,z0x0,z0x1,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.limit,ut,rb,ezr,z0x0,z0x1,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,re,ezr,erz,z0x0,z0x1,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d2x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hr,h.cz,h.limit,rb,ezr,z0x0,z0x1,d0x0,d2x0]
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d4x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,re,ezr,erz,z0x0,z0x1,d4x0,d4x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,re,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,re,ut,ezr,erz,z0x0,z0x1,d1x0,d4x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,re,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,re,ut,erz,z0x0,z0x1,d1x0,d1x3,d4x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hr,h.cz,rb,ezr,z0x0,z0x1,d0x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.oddLimit,re,ut,av,yn,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.oddLimit,re,ut,yn,ay,ezr,erz,z0x0,z0x1,d2x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.oddLimit,re,ut,yn,ezr,erz,az,z0x0,z0x1,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,re,ut,av,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,re,ut,av,ez,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,re,ut,ez,ezr,erz,z0x0,z0x1,d1x2,d1x3]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d3x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,re,ezr,erz,z0x0,z0x1,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,ezr,erz,z0x0,z0x1,d3x0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x3,d2x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d3x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d3x0]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,re,ezr,erz,z0x0,z0x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d3x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,re,ezr,erz,z0x0,z0x1,d3x0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x3,d2x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d3x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d3x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.limit,h.pay.pos,h.pay.floor,re,ut,ezr,erz,az,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.cz,h.limit,h.pay.floor,ut,ue,rb,ez,ezr,az,z0x0,z0x1]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (128) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.cz,h.pay.pos,ut,z0x1,z0x2,d0x0,d1x0,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,ay,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d3x1,d4x0,d5x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·rcases step53 r (128) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.pos,ut,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,ez,z0x0,z0x1,z0x2,d1x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,z0x1,z0x2,d0x0,d1x0,d2x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,ut,av,z0x0,z0x1,z0x2,d3x1,d3x2,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.cz,h.pay.floor,ut,av,z0x0,z0x1,z0x2,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hs,h.b0,h.so,h.cz,h.pay.floor,ut,av,ez,z0x0,z0x1,z0x2,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,ut,rb,ez,z0x0,z0x1,z0x2,d1x0,d3x1,d3x2,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,ut,av,ez,z0x0,z0x1,z0x2,d3x1,d3x2,d3x3]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d3x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d1x0,d2x0,d4x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,ez,z0x0,z0x1,z0x2,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,z0x1,z0x2,d0x0,d2x0,d3x0,d4x0,d5x0]
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.cz,h.pay.pos,uk,ez,kwz,z0x0,z0x1,z0x2,d2x0,d2x2,d3x1,d4x0]
       ·rcases step53 T (10) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,uk,ez,z0x0,z0x1,z0x2,d0x0,d2x0,d2x2,d3x1,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,uv,uk,z0x1,z0x2,d0x0,d4x0,d5x0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,ut,av,z0x0,z0x1,z0x2,d0x1,d0x3,ve,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,kz,z0x0,z0x1,z0x2,d0x0,d0x4,ve,d1x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pos,ut,uv,uk,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,uk,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hs,h.cz,h.pay.pos,uv,uk,hg,ie,lf,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,lf,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,ie,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,lf,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hX,h.q.he.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,uv,av,cm,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,h.cz,h.pay.pole.1,h.pay.floor,uv,cm,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.hK,h.q.hs,h.cz,h.pay.floor,um,ut,av,hg,hX,lmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,rb,hg,hs,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.q.hs,h.cz,h.pay.pos,um,ut,hg,hk,xmu,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,rb,hg,hs,lmu,xmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,hk,lmu,xmu,wax0,wax3,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ur,cm,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.2,h.q.ha,h.q.hK,h.cz,h.pay.pos,h.pay.pole.1,av,hs,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.2,h.q.hs,h.cz,h.pay.pole.1,h.pay.floor,um,av,cm,hk,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.1,h.b0,h.so,h.cz,h.limit,h.pay.pos,h.pay.floor,ut,av,rb,hk,rv,xmu,g0x0,y,d0x0,d1x0,d2x1]
     ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ur,ie,hk,rv,xmu,y,d0x0,d1x0,d2x0,d2x1]
     ·linarith only[h.q.he.1,h.b0,h.so,h.cz,h.limit,h.pay.pos,h.pay.floor,ut,av,cm,rb,hk,rv,xmu,y,d0x0,d1x0,d2x1]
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
   ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,lb,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,lb,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,lb,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,lb,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,lb,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (358) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,hg,la,high.eq,wax0,d1x0]
     ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
       ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,cm,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,cm,ie,g0x0,wax0,wax1,wax2,d1x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d2x1,d2x3,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,av,ie,high.eq,wax0,wax1,wax2,d2x1,d2x3,d3x0]
     ·rcases step53 k (333) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,av,hg,ie,high.eq,wax0,wax1,wax2,d1x1,d1x2,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,hg,ie,high.eq,wax0,wax1,wax2,d1x1,d1x2,d2x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.cz,av,cm,ie,lm,high.w2,high.w5,g0x0,wax0,wax1,wax2,d0x1,d1x0]
     ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.cz,h.pay.floor,av,cm,lm,high.w2,high.w5,g0x0,wax0,wax1,wax2,d0x1,d1x1]
    ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
     ·rcases step53 p (1653) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,high.w2,wax0,d0x3,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.cz,h.pay.pole.1,av,hg,lm,high.w2,wax0,wax1,wax2,d0x1,d0x2,d1x0,d2x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 p (1679) with d3x0|d3x0
       ·linarith only[h.q.hX,h.q.he.1,h.cz,ut,cm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hX,h.q.hi,h.cz,ut,cm,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hX,h.q.hi,h.cz,ut,av,cm,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d2x0,d2x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hX,h.q.hi,h.cz,ut,av,cm,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0]
     ·linarith only[h.q.hX,h.q.hi,h.cz,ut,av,cm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2,d0x3,d1x0,d1x1]
    ·linarith only[h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,av,cm,lm,high.w2,high.w5,g0x0,wax0,wax1,wax2,d0x3]
    ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.cz,h.pay.pole.1,av,cm,ie,lm,high.w5,g0x0,wax0,wax1,wax2,d0x3,d0x4]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,cm,high.eq,high.w2,high.w5,g0x0,wax0,wax1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,cm,lm,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lb,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,lb,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,ut,av,lb,high.eq,high.w2,g0x0,g0x1,y]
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
theorem A64Other73x195c3b4m1:Rules53 .a 64 ⟨6795913303973451082526313984,8308214524840706917287233120,-35455410786661863284835998720,6634832593518797804456265740,11092872799812133837961733620,-17727705393330931642417999360,-161080710454653278070048244,0,4924117959572970235033372064,2404351405836921871089366016,410076131230431323514022528,1011163982689661791286364032,-10218754482088914372123180448,2474389439277498446747376300,661905162591064770278192083,461720077843636391380657122,412398239879583074457896050⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.b0,h.pay.pos,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.pos,ut,ez,az,hz.hw,z0x0,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,re,ut,az,z0x0,z0x1,d0x0,d1x1]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,um,erz,az,z0x0,z0x1,d0x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ezr,z0x0,z0x1,d1x0,d2x1]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.limit,ut,ezr,z0x0,z0x1,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,ezr,erz,z0x0,z0x1,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.b0,h.cz,ut,ezr,erz,hz.hw,z0x0,z0x1,d0x0,d2x2,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.limit,re,ut,ezr,z0x0,z0x1,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,d2x2,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,ezr,erz,z0x0,z0x1,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,ut,ez,ezr,erz,hz.hw,z0x0,z0x1,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ezr,erz,z0x0,z0x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ezr,erz,z0x0,z0x1,d0x0,d2x2,d2x3]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d2x3,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d0x0,d6x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,d2x3,d5x1,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d6x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,ezr,erz,hz.hw,z0x0,z0x1,d2x3,d5x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,d2x3,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d6x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d2x3,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,re,ut,ezr,erz,hz.hw,z0x0,z0x1,d6x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d0x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.limit,re,ut,ezr,z0x0,z0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ezr,erz,z0x0,z0x1,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,un,rb,ezr,z0x0,z0x1,d4x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.cz,h.limit,h.pay.pole.1,av,ez,z0x0,z0x1,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,d1x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ezr,z0x0,z0x1,d4x0,d5x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,ezr,z0x0,z0x1,d1x0,d2x3,d3x1,ve,vr]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d2x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d0x0,d5x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d2x3,d4x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d5x0,d5x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,ezr,erz,hz.hw,z0x0,z0x1,d2x3,d4x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,d2x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ezr,erz,z0x0,z0x1,d5x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ezr,erz,z0x0,z0x1,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ezr,erz,z0x0,z0x1,d5x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,rb,ezr,z0x0,z0x1,d2x3,d3x1,ve,vr]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,re,ut,az,z0x0,z0x1,d0x2,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pos,re,ezr,erz,az,z0x0,z0x1,d1x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.pay.pos,re,ut,rb,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.floor,rb,ez,ezr,erz,az,z0x0,z0x1]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.cz,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,z0x2,d1x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (16) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.pos,ut,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,ut,ay,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d3x1,d4x0,d5x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·rcases step53 r (16) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.b0,h.cz,h.pay.pos,ut,kz,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,ez,z0x0,z0x1,z0x2,d1x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,ut,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,ut,av,ez,z0x0,z0x1,z0x2,d3x1,d3x2,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hs,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,z0x2,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,uv,rb,ez,z0x0,z0x1,z0x2,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,ut,av,ez,z0x0,z0x1,z0x2,d3x1,d3x2,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,ut,av,ez,z0x0,z0x1,z0x2,d3x1,d3x2,d3x3]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.cz,h.pay.pos,av,uk,ez,kwz,z0x0,z0x1,z0x2,d1x0,d1x2,d3x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d1x0,d2x0,d4x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.pos,ez,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0,d4x0,d5x0]
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (7) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.cz,h.pay.pos,uk,ez,kwz,z0x0,z0x1,z0x2,d1x0,d2x2,d3x1,d4x0]
       ·rcases step53 T (10) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.cz,uk,ez,z0x0,z0x1,z0x2,d0x0,d2x0,d2x2,d3x1,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.cz,h.pay.pos,uv,uk,z0x0,z0x1,z0x2,d0x0,d4x0,d5x0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.pos,ut,av,ez,z0x0,z0x1,z0x2,d0x1,d0x3,ve,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (8) with d2x0|d2x0
     ·exfalso;linarith only[z0x0,d0x0,ve,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.floor,ut,av,z0x0,z0x1,z0x2,d0x1,d1x0,d2x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,um,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,h.b0,h.cz,h.pay.pos,h.pay.floor,uv,hg,lf,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,ut,av,hg,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ef,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,ut,av,hg,hs,lmu,xmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hs,h.b0,h.cz,h.pay.floor,um,ut,av,hg,hk,hX,lmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,ut,av,hg,hs,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.q.hs,h.b0,h.cz,h.pay.pos,um,ut,hg,xmu,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,hg,hs,lmu,xmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,rb,hg,hk,lmu,xmu,wax0,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.limit,h.pay.pos,h.pay.pole.1,re,av,cm,lmu,xmu,wax0,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.floor,uv,cm,rb,hk,g0x0,wax0,wax1,wax2,d0x0,d2x0]
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·rcases step53 k (-1) with d4x0|d4x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hs,re,ie,hk,d4x0]
        ·rcases step53 i (0) with d5x0|d5x0
         ·rcases step53 k (0) with d6x0|d6x0
          ·linarith only[h.b0,h.so,h.cz,h.pay.pos,re,ut,cm,hk,g0x0,wax0,wax1,wax2,d1x0,d3x0,d5x0,d6x0]
          ·linarith only[h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,re,ut,cm,hk,g0x0,wax1,wax2,d1x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pos,re,ut,cm,hk,g0x0,wax1,wax2,d2x0,d3x0,d4x0,d5x0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
         ·exfalso;linarith only[d3x0,d4x0,d5x0]
         ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,re,cm,hk,g0x0,wax1,wax2,d1x0,d2x0,d4x0,d5x0]
        ·rcases step53 T (7) with d5x0|d5x0
         ·rcases splitGap53 h.modT (by decide) (1) with d6x0|d6x0
          ·linarith only[h.q.he.2,h.b0,h.cz,re,av,uk,cm,ie,hk,g0x0,wax0,wax1,wax2,d1x0,d3x1,d4x0,d6x0]
          ·exfalso;linarith only[d4x0,d5x0,d6x0]
         ·rcases splitGap53 h.modT (by decide) (1) with d6x0|d6x0
          ·linarith only[h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,av,ur,cm,hk,g0x0,wax1,wax2,d2x0,d3x1,d5x0,d6x0]
          ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,re,uv,uk,cm,g0x0,wax1,wax2,d2x0,d4x0,d6x0]
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,cm,hk,g0x0,wax0,wax1,wax2,d0x0,d1x1,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,vr,d3x0]
       ·rcases step53 k (2) with d4x0|d4x0
        ·linarith only[h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,av,cm,ie,hk,g0x0,wax1,wax2,d1x1,d1x3,d2x0,d3x0,d4x0]
        ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hk,g0x0,wax1,wax2,d1x1,d2x0,d3x0,d4x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,av,cm,rb,hs,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hk,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hk,rv,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 k (-1) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hs,re,ie,hk,d5x0]
        ·rcases step53 i (0) with d6x0|d6x0
         ·rcases step53 k (0) with d7x0|d7x0
          ·linarith only[h.b0,h.so,h.cz,h.pay.pos,re,ut,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0,d6x0,d7x0]
          ·linarith only[h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,re,ut,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0,d7x0]
         ·linarith only[h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pos,re,ut,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d4x0,d5x0,d6x0]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[d4x0,d5x0,d6x0]
         ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,re,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d5x0,d6x0]
        ·rcases step53 T (7) with d6x0|d6x0
         ·rcases splitGap53 h.modT (by decide) (1) with d7x0|d7x0
          ·linarith only[h.q.he.2,h.b0,h.cz,re,av,uk,ie,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x1,d5x0,d7x0]
          ·exfalso;linarith only[d5x0,d6x0,d7x0]
         ·rcases splitGap53 h.modT (by decide) (1) with d7x0|d7x0
          ·exfalso;linarith only[um,d6x0,d7x0]
          ·linarith only[h.q.he.2,h.q.hv.2,h.q.hs,h.b0,h.cz,h.pay.pos,uv,uk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d5x3,d7x0]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,vr,d4x0]
       ·rcases step53 k (2) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hi,ie,hk,d3x0,d3x3,d4x0,d5x0]
        ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,ut,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x4,d4x0,d5x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.floor,ut,uv,av,cm,hk,rv,xmu,y,d1x0,d1x1,d2x1]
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
   ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2,wax3]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,hg,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,um,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,high.w2,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (21) with d0x0|d0x0
    ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,hg,la,high.eq,wax0,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,av,hg,high.eq,wax0,wax1,wax2,d3x0,d4x0]
        ·linarith only[h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,cm,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d4x0]
       ·rcases step53 i (0) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,d1x0,d4x0]
        ·linarith only[h.q.hL,h.b0,h.cz,h.pay.pos,ut,cm,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,hg,high.eq,wax0,wax1,wax2,d1x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,high.eq,wax0,wax1,wax2,d0x0,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,high.eq,wax0,wax1,wax2,d1x0,d2x2]
     ·rcases splitGap53 h.q.hp (by decide) (22) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,ut,av,cm,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,av,cm,ie,lm,high.w2,high.w5,g0x0,wax0,wax1,wax2,d0x1,d1x0]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.floor,av,cm,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1]
    ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pole.1,av,high.eq,high.w2,wax0,wax1,wax2,d0x1,d0x3,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 p (158) with d3x0|d3x0
       ·linarith only[h.q.hX,h.q.he.2,h.b0,h.cz,ut,cm,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,d3x0]
       ·rcases step53 a (0) with d4x0|d4x0
        ·linarith only[h.q.hX,h.b0,h.cz,h.pay.pole.1,av,cm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d1x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hX,h.b0,h.cz,ut,cm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.cz,ut,av,cm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d2x0,d2x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 i (0) with d2x0|d2x0
      ·linarith only[h.q.hX,h.q.he.2,h.q.ha,h.b0,h.cz,ut,cm,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hv.2,d0x1,d2x0]
     ·linarith only[h.q.hX,h.q.he.2,h.b0,h.cz,ut,av,cm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2,d0x3,d1x0,d1x1]
    ·linarith only[h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,um,av,cm,high.w2,high.w5,g0x0,wax0,wax1,wax2,d0x3]
    ·linarith only[h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,cm,high.eq,high.w2,high.w5,g0x0,wax0,wax1,wax2,d0x0,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.floor,ut,av,cm,lm,high.w2,high.w5,g0x0,wax0,wax1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pos,ut,uv,av,cm,lm,lb,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,high.w2,g0x0,g0x1,y]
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
theorem A64Trim73x0u14208b1n1c1p8:RulesB72 .a 64 ⟨40979578859255115057885590436105856099673444048,40979578859255115057885590436105856099673444048,-139176617972496722615916846064710466135790816368,14475311248316126989739443914574776823595390812,55112997737932234318218979117780456244300017372,-69588308986248361307958423032355233067895408184,10449016039606792839542697059673502049384938364,0,34069780344872097864226705194637363602111960800,0,2492884960094763968894242762886529631730939160,-9598037432841473892321288880344024592583487852,-52387415310342466489080842702209467156131060508,16353494565538606974828818493425934529013741184,2875919724123987263002199117161157708399176887,0,2725582427589767829138136415570989088168956864⟩:=by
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
   ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ezr,erz,boost0,z0x0,z0x1,z0x3,d0x0]
   ·linarith only[h.q.hc,h.cz,h.pay.pos,un,rb,ezr,erz,boost1,z0x0,z0x1,z0x3,d0x0]
  ·rcases splitGap53 h.modT (by decide) (0) with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,ezr,erz,boost0,z0x0,z0x1,z0x3,z0x4,d0x0]
   ·linarith only[h.q.hc,h.pay.pos,un,rb,ezr,erz,boost1,z0x0,z0x1,z0x3,z0x4,d0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,ut,ez,az,hz.hw,boost0,boost1,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.cz,h.limit,av,ez,hz.hw,boost0,boost1,z0x0,z0x1,d0x1]
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.cz,h.pay.pos,ez,ezr,az,hz.hw,boost0,boost1,z0x0,z0x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pos,un,ez,ezr,boost0,boost1,z0x0,z0x1,d0x0,d2x1]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,rb,ez,ezr,boost0,boost1,z0x0,z0x1,d0x0,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ezr,erz,boost0,z0x0,z0x1,d1x0,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,boost0,z0x0,z0x1,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,un,ezr,boost0,z0x0,z0x1,d1x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,erz,boost0,z0x0,z0x1,d1x0,d2x2,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,boost0,z0x0,z0x1,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,boost0,z0x0,z0x1,d1x0,d3x0]
     ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ezr,erz,boost0,z0x0,z0x1,d1x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,h.limit,ut,ez,ezr,erz,boost0,z0x0,z0x1,d1x0,d4x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,un,ezr,boost0,z0x0,z0x1,d1x0,d2x3,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,un,ezr,boost0,z0x0,z0x1,d1x0,d4x0,d4x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,erz,boost0,z0x0,z0x1,d1x0,d2x3,d3x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,un,ezr,boost0,z0x0,z0x1,d1x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,un,ezr,erz,boost0,z0x0,z0x1,d1x0,d4x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ezr,erz,boost0,z0x0,z0x1,d1x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,boost0,z0x0,z0x1,d1x0,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,ut,ezr,erz,boost0,z0x0,z0x1,d1x0,d2x2,d2x3]
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ezr,erz,boost0,z0x0,z0x1,d1x0,d2x3,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,boost0,z0x0,z0x1,d1x0,d6x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,un,ezr,boost0,z0x0,z0x1,d1x0,d2x3,d5x1,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,un,ezr,boost0,z0x0,z0x1,d1x0,d6x0,d6x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,erz,boost0,z0x0,z0x1,d1x0,d2x3,d5x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,un,ezr,boost0,z0x0,z0x1,d1x0,d2x3,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,boost0,z0x0,z0x1,d1x0,d6x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ezr,erz,boost0,z0x0,z0x1,d1x0,d2x3,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,boost0,z0x0,z0x1,d1x0,d6x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.cz,ez,ezr,erz,boost0,z0x0,z0x1,d1x0,d2x3,d3x0,d4x1,vr]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pos,un,ez,ezr,boost0,boost1,z0x0,z0x1,d0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ezr,erz,boost0,z0x0,z0x1,d1x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,un,ezr,boost0,z0x0,z0x1,d1x0,d3x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.ha,h.cz,h.limit,av,erz,boost0,z0x0,z0x1,d1x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,un,ezr,boost0,z0x0,z0x1,d1x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,un,ezr,boost0,z0x0,z0x1,d0x0,d1x0,d3x0,d4x0]
     ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ezr,erz,boost0,z0x0,z0x1,d1x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,boost0,z0x0,z0x1,d1x0,d4x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,re,un,ez,ezr,boost0,z0x0,z0x1,d1x0,d2x3,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,un,ezr,boost0,z0x0,z0x1,d1x0,d4x0,d4x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,erz,boost0,z0x0,z0x1,d1x0,d2x3,d3x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,un,ezr,boost0,z0x0,z0x1,d1x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ezr,erz,boost0,z0x0,z0x1,d1x0,d4x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ezr,erz,boost0,z0x0,z0x1,d1x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,boost0,z0x0,z0x1,d1x0,d4x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.cz,h.pay.pos,ez,ezr,az,hz.hw,boost0,boost1,z0x0,z0x1,d1x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.ha,h.limit,h.pay.pos,rb,ez,ezr,erz,boost0,boost1,z0x0,z0x1,z0x2]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,ut,ez,az,hz.hw,boost0,boost1,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.cz,h.limit,h.pay.pos,re,ezr,erz,az,boost0,boost1,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.cz,re,av,ez,ezr,az,hz.hw,boost0,boost1,z0x0,z0x1,d0x0]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.cz,h.pay.pos,ut,uk,ez,kwz,boost0,z0x0,z0x2,d1x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (16) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,boost0,z0x0,z0x2,d0x0,d1x0,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,ay,boost0,z0x0,z0x2,d0x0,d1x0,d2x0,d3x1,d4x0,d5x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,boost0,z0x0,z0x2,d0x0,d1x0,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,boost0,z0x0,z0x2,d0x0,d1x0,d2x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,uv,ez,boost0,boost1,z0x0,z0x2,d3x1,d3x2,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,ut,uk,boost0,z0x0,z0x2,d1x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hs,h.cz,h.pay.pos,h.pay.floor,uv,rb,ez,boost0,boost1,z0x0,z0x2,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hs,h.b0,h.so,h.cz,av,rb,ez,boost0,boost1,z0x0,z0x2,d3x1,d3x2,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,av,ez,boost0,boost1,z0x0,z0x2,d3x1,d3x2,d3x3]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d3x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hs,h.cz,h.pay.pos,un,boost1,z0x0,z0x2,d0x0,d3x0,d4x0]
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (7) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.cz,uk,ez,kwz,boost0,boost1,z0x0,z0x2,d2x0,d2x2,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,uv,av,ez,boost0,boost1,z0x0,z0x2,d0x0,d2x4,d3x1,d4x0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,ez,kz,boost0,z0x0,z0x2,d0x0,d0x4,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (8) with d2x0|d2x0
     ·exfalso;linarith only[z0x0,d0x0,ve,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,av,boost0,z0x0,z0x2,d0x1,d0x4,d1x0,d2x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.pay.pos,uv,rb,ez,kwz,boost0,boost1,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,uv,rb,ez,kwz,boost0,boost1,z0x0,z0x1]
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
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.b0,h.cz,h.pay.floor,ut,av,hg,ef,lf,boost0,boost1,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,av,hg,boost0,boost1,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.q.hs,h.cz,h.pay.pos,uv,hg,lf,boost0,boost1,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,av,hg,boost0,boost1,z0x1,z0x2,d0x0]
  ·linarith only[h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,uv,cm,gr,her,boost0,boost1,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.floor,uv,av,cm,ef,gr,her,hw,boost0,boost1,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,av,hg,hs,boost0,boost1,lmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.hs,h.cz,h.pay.pos,uv,rb,hg,hk,boost0,boost1,lmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,av,hg,hs,boost0,boost1,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,h.cz,h.pay.pos,h.pay.floor,uv,hg,hk,boost0,boost1,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.q.hs,h.cz,h.pay.pos,h.pay.floor,av,hg,hs,boost0,boost1,lmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,uv,hg,hk,boost0,boost1,lmu,wax0,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.cz,h.limit,h.pay.pos,re,av,cm,boost0,boost1,lmu,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.cz,h.pay.floor,uv,cm,hk,boost0,boost1,g0x0,wax0,wax2,d0x0,d2x0]
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·rcases step53 k (0) with d4x0|d4x0
        ·linarith only[h.b0,h.so,h.cz,h.pay.pos,re,ut,cm,ie,hk,boost0,g0x0,wax0,wax2,d1x0,d3x0,d4x0]
        ·linarith only[h.q.he.2,h.cz,h.pay.pos,re,ut,ue,cm,hk,boost0,g0x0,wax0,wax2,d1x0,d3x0,d4x0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
         ·exfalso;linarith only[d3x0,d4x0,d5x0]
         ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.oddLimit,re,un,av,yn,cm,hk,boost1,g0x0,wax2,d2x0,d3x1,d5x0]
        ·linarith only[h.q.he.2,h.q.hv.2,h.cz,ut,uv,uk,cm,hk,boost1,g0x0,wax2,d2x0,d3x1,d4x0,d4x2,d4x3]
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.q.hs,h.cz,h.pay.pos,av,cm,hk,boost0,boost1,g0x0,wax0,wax2,d0x0,d1x1,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,vr,d3x0]
       ·rcases step53 k (2) with d4x0|d4x0
        ·linarith only[h.q.hi,h.cz,h.pay.floor,av,cm,ie,hk,boost0,g0x0,wax2,d1x1,d1x3,d1x4,d2x0,d3x0,d4x0]
        ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,av,cm,hk,boost0,g0x0,wax0,wax2,d1x1,d1x4,d3x0,d4x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.cz,h.pay.floor,av,cm,hs,boost0,boost1,lmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,uv,cm,hk,boost0,boost1,lmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hs,h.cz,h.limit,h.pay.pos,uv,av,rb,hk,rv,boost0,boost1,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 k (0) with d5x0|d5x0
        ·linarith only[h.b0,h.so,h.cz,h.pay.pos,re,ut,ie,hk,boost0,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0,d5x0]
        ·linarith only[h.q.he.2,h.cz,h.pay.pos,re,ut,ue,hk,boost0,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0,d5x0]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[d4x0,d5x0,d6x0]
         ·linarith only[h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,re,un,av,hk,rv,boost1,y,d1x0,d1x1,d2x0,d2x1,d4x1,d6x0]
        ·linarith only[h.q.he.2,h.q.hv.2,h.cz,uv,av,hk,boost0,boost1,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x1,d5x3,d5x4]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,vr,d4x0]
       ·rcases step53 k (2) with d5x0|d5x0
        ·linarith only[h.b0,h.so,h.cz,h.pay.floor,av,ie,hk,boost0,y,d1x0,d1x1,d2x0,d2x1,d3x1,d3x3,d3x4,d4x0,d5x0]
        ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,uv,hk,boost0,y,d1x0,d1x1,d2x0,d2x1,d3x4,d4x0,d5x0]
     ·linarith only[h.q.he.2,h.q.hs,h.cz,h.limit,h.pay.pos,uv,av,cm,rb,hk,rv,boost0,boost1,y,d1x0,d1x1,d2x1]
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
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hs,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pos,av,hg,la,lb,hw,high.eq,boost0,boost1,wax0,wax2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pos,av,hg,la,lb,hw,high.eq,boost0,boost1,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pos,av,hg,la,lb,hw,high.eq,boost0,boost1,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.floor,av,la,high.eq,high.w2,boost0,boost1,wax0,wax1,wax3]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,av,cm,la,high.eq,boost0,wax2,d0x0,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,av,hg,high.eq,boost0,boost1,wax0,wax2,d0x0,d3x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pos,un,av,hg,la,high.eq,boost1,wax0,wax2,d0x0,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d0x1,d0x3,d1x0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,av,cm,ie,high.eq,boost0,g0x0,wax0,wax2,d0x1,d0x4,d1x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hv.2,h.q.ha,h.cz,h.pay.pos,av,cm,lm,high.w2,high.w5,boost0,boost1,g0x0,wax0,wax1,wax2,d0x1]
    ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.cz,av,high.eq,high.w2,boost0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.he.2,h.cz,ut,cm,ie,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,d2x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.cz,av,cm,high.eq,high.w2,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x3,d2x0,d2x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases step53 i (0) with d3x0|d3x0
       ·linarith only[h.q.he.2,h.cz,ut,av,cm,lm,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d3x0]
       ·exfalso;linarith only[h.q.he.2,h.q.hv.2,d0x1,d3x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hv.2,h.bi,d0x1,d2x0]
     ·linarith only[h.q.he.2,h.cz,av,cm,high.eq,high.w2,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x0,d1x1]
    ·linarith only[h.q.he.2,h.q.hv.1,h.cz,av,cm,ie,lm,high.w2,high.w5,boost0,boost1,g0x0,wax0,wax1,wax2,d0x3]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.cz,av,cm,ie,lm,high.w5,boost0,boost1,g0x0,wax0,wax1,wax2,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hL,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,av,cm,lm,lb,high.w5,boost0,boost1,g0x0,wax0,wax1,d0x1]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,cm,high.eq,high.w2,boost0,boost1,g0x0,wax0,wax1,d0x1,d0x3]
     ·linarith only[h.q.hL,h.q.he.2,h.cz,h.pay.pos,ut,cm,lm,high.w2,high.w5,boost0,boost1,g0x0,wax0,wax1,d0x1,d0x3]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,av,cm,high.w2,high.w5,boost0,boost1,g0x0,wax0,wax1,d0x3]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,av,cm,lm,high.w2,high.w5,boost0,boost1,g0x0,wax0,wax1,d0x3]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.cz,h.pay.pos,h.pay.floor,av,cm,lm,lb,high.w2,high.w5,boost0,boost1,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,av,la,hw,high.eq,high.w2,boost0,boost1,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,hw,high.eq,high.w2,boost0,boost1,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,av,la,lb,hw,high.eq,high.w2,boost0,boost1,g0x1,y]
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
theorem G1024Pay73Mainx1028a0n0S:Rules53 .g 1024 ⟨1621743796222315910323200,1621743796222315910323200,-1983029732816835128374144,408318120319269723315060,1197026604348232255593100,-1605344724667501978908160,-309029249477267935616140,0,45178765484594939146915,2758725259156971384169344,29174078271799298432000,43676061785915276224000,-640316317502726682551090,0,62591895144679084053380,16233589777801752691510,37916440843400565362560⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,h.q.hv.1,z0x1,z0x2,z0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.q.he.1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,hz.hw,h.q.hr,h.q.hv.2,av,h.q.hc,erz,d1x1,h.q.hv.1,ezr,h.q.hL,h.q.hX,z0x1,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[d0x0,hz.hw,ezr,h.q.hv.2,h.q.hv.1,h.q.hc,d2x1,erz,h.q.hr,av,h.q.hL,h.q.hX,z0x1,z0x0]
    ·linarith only[d0x0,h.limit,ez,ezr,h.pay.pole.1,h.q.hc,d1x1,un,re,h.q.hL,h.q.hX,z0x1,h.q.hi,z0x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x0,d1x1]
     ·linarith only[d1x3,ezr,h.q.hv.1,erz,h.q.hc,hz.hw,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d2x0,z0x0]
     ·linarith only[d2x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
     ·linarith only[d2x0,h.pay.pole.1,erz,h.q.hc,h.q.hr,h.limit,d2x1,ezr,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
     ·linarith only[d2x0,d1x0,h.q.hv.1,ezr,d1x2,h.q.hc,erz,h.q.he.1,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.limit,h.q.hr,h.q.hc,h.q.he.1,erz,ezr,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.pay.pole.1,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.limit,erz,h.q.hv.1,h.q.hc,h.q.he.1,h.pay.pole.1,h.q.hr,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d3x0,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[d4x0,erz,ez,h.q.hr,h.q.hc,h.q.he.1,d1x0,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[d3x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[h.limit,d4x1,d1x0,h.q.hr,h.q.hc,re,erz,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,ez,z0x0]
      ·linarith only[d1x3,d3x0,erz,h.q.hc,d1x0,re,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d3x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d1x3,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,h.q.hv.1,h.limit,h.q.he.1,ezr,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d3x0,h.q.hr,d1x3,h.q.he.1,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[d4x0,erz,h.limit,re,h.q.hc,d1x0,h.q.hv.2,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[h.q.hr,erz,h.q.he.1,d1x2,h.q.hi,h.q.hc,d2x0,d3x0,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
      ·linarith only[d3x1,d2x0,h.q.hv.1,h.q.hr,h.q.hc,h.q.he.1,ezr,ut,h.q.hL,h.q.hX,z0x1,erz,z0x0]
      ·linarith only[d1x3,d3x0,h.q.hv.1,h.q.hr,h.q.hc,h.q.he.1,ezr,ut,h.q.hL,h.q.hX,z0x1,erz,z0x0]
      ·linarith only[d3x0,d2x0,ezr,h.q.hv.1,h.q.hc,d1x3,h.q.he.1,h.pay.pole.1,re,h.q.hL,h.q.hX,z0x1,erz,z0x0]
      ·linarith only[d3x0,d2x0,re,h.q.hv.1,d1x2,h.q.hc,d1x0,h.q.hr,ut,h.q.hL,h.q.hX,z0x1,erz,z0x0]
    ·linarith only[d1x3,d1x0,ez,h.q.hr,erz,h.q.hc,d1x2,h.q.hv.1,re,ut,h.q.hL,h.q.hX,z0x1,z0x0]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hr,h.q.he.1,ezr,h.q.hc,hz.hw,d2x0,erz,ut,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[h.limit,d3x0,ez,erz,h.q.hc,h.q.hv.1,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d2x1,erz,h.q.he.1,h.q.hc,h.q.hr,ezr,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x1,erz,h.limit,h.q.he.1,h.q.hc,h.q.hr,ezr,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
     ·linarith only[d1x3,d2x0,h.q.hv.1,h.q.hv.2,h.q.hc,erz,h.q.hr,hz.hw,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d2x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d1x3,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.q.hv.1,h.q.hr,h.q.hc,erz,h.limit,re,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d2x0,h.q.hr,d1x3,h.q.he.1,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.limit,h.q.hv.1,h.q.hc,erz,h.q.hr,re,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hr,h.q.he.1,ezr,h.q.hc,ut,d2x0,hz.hw,erz,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[h.limit,d3x0,ez,erz,h.q.hc,h.q.hv.1,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d2x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x1,h.q.he.1,h.limit,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
     ·linarith only[d1x3,d2x0,hz.hw,h.q.hv.2,h.q.hc,erz,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d2x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d1x3,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,h.q.hr,re,h.q.hv.2,h.q.hc,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[d2x0,h.q.he.1,d1x3,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d3x0,z0x0]
      ·linarith only[d3x0,re,h.limit,h.q.hv.2,h.q.hc,erz,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.q.he.1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,hz.hw,h.q.hr,h.q.hv.2,av,h.q.hc,erz,d1x1,h.q.hv.1,ezr,h.q.hL,h.q.hX,z0x1,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.q.hv.1,erz,d0x0,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
    ·linarith only[d0x0,h.limit,ez,ezr,h.pay.pole.1,h.q.hc,d1x1,un,re,h.q.hL,h.q.hX,z0x1,h.q.hi,z0x0]
    ·linarith only[d1x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
    ·linarith only[d1x3,ezr,h.q.hv.1,erz,h.q.hc,h.q.hi,h.q.he.2,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
    ·linarith only[d1x3,d1x0,ez,h.q.hr,erz,h.q.hc,d1x2,h.q.hv.1,re,ut,h.q.hL,h.q.hX,z0x1,z0x0]
    ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,ezr,h.pay.pole.1,un,re,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
    ·linarith only[d1x3,erz,ez,h.q.hi,h.q.hc,ezr,h.pay.pole.1,un,re,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.q.he.1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,hz.hw,h.q.hr,h.q.hv.2,av,h.q.hc,erz,d1x1,h.q.hv.1,ezr,h.q.hL,h.q.hX,z0x1,z0x0]
   ·linarith only[d0x0,h.q.hr,ez,az,hz.hw,h.q.hc,erz,h.q.hv.1,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
  ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,kz,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases step53 p (40909) with d3x0|d3x0
      ·rcases step53 w (-10246) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.pay.floor,d3x0,ie,h.q.hv.2,h.q.hK,d4x0]
       ·rcases splitGap53 h.q.hp (by decide) (1023) with d5x0|d5x0
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exfalso;linarith only[h.q.he.2,h.q.hK,h.q.hv.1,d5x0,h.q.hv.2,d4x0,d6x0]
         ·linarith only[d2x0,d0x0,ie,h.pay.floor,d1x0,h.q.hc,av,d5x0,d6x0,h.q.hK,ut,h.q.hL,h.q.hX,z0x1,hg]
        ·linarith only[av,h.q.hi,cm,d2x0,ie,d0x0,h.pay.floor,d1x0,d3x0,h.q.hK,ut,h.q.hL,h.q.hX,z0x1,d5x0]
      ·rcases step53 w (-10246) with d4x0|d4x0
       ·rcases step53 p (40913) with d5x0|d5x0
        ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
         ·rcases step53 r (2047) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hK,d7x0,lf,h.q.hv.2,h.q.hv.1,d4x0,uk,d5x0,d2x0]
          ·linarith only[h.q.hK,cm,h.pay.floor,d1x0,ie,d6x0,av,d7x0,d4x0,uk,ut,h.q.hL,h.q.hX,z0x1,d5x0]
         ·linarith only[ie,d6x1,h.q.ha,d1x0,d0x0,h.pay.floor,h.q.hK,d6x0,h.q.he.2,uk,ut,h.q.hL,h.q.hX,z0x1,d5x0]
         ·linarith only[ie,h.pay.floor,h.q.ha,d1x0,d6x1,d0x0,h.q.hK,d6x0,h.q.he.2,uk,ut,h.q.hL,h.q.hX,z0x1,d5x0]
         ·linarith only[ie,h.pay.floor,h.q.ha,d1x0,d6x1,d0x0,h.q.hK,d6x0,h.q.he.2,uk,ut,h.q.hL,h.q.hX,z0x1,d5x0]
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·linarith only[lf,h.q.he.2,h.q.hK,d1x0,ie,d0x0,h.q.hc,cm,uk,d2x0,h.q.hL,h.q.hX,z0x1,d6x0]
         ·linarith only[d1x0,d0x0,ie,lf,ut,h.q.hv.2,h.q.hc,d6x0,hg,d4x0,d2x0,h.q.hL,h.q.hX,z0x1]
       ·rcases step53 p (40910) with d5x0|d5x0
        ·rcases splitGap53 h.q.hp (by decide) (1023) with d6x0|d6x0
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exfalso;linarith only[h.q.he.2,h.q.hv.1,d4x0,d6x0,h.q.hv.2,h.q.hK,d7x0]
          ·linarith only[d2x0,d0x0,ie,d7x0,d1x0,h.q.hc,d6x0,hg,h.q.hK,ut,h.q.hL,h.q.hX,z0x1,d3x0]
         ·linarith only[av,h.q.hi,cm,d2x0,ie,d0x0,h.pay.floor,d1x0,d6x0,h.q.hK,ut,h.q.hL,h.q.hX,z0x1,d5x0]
        ·rcases splitGap53 h.q.hp (by decide) (1023) with d6x0|d6x0
         ·linarith only[d2x0,d0x0,ie,d4x0,d1x0,h.q.hc,d6x0,hg,h.q.hK,ut,h.q.hL,h.q.hX,z0x1,d5x0]
         ·rcases step53 w (-10241) with d7x0|d7x0
          ·linarith only[d2x0,cm,ie,lf,uk,h.pay.floor,d0x0,d1x0,d6x0,d7x0,h.q.hK,h.q.ha,h.q.hL,h.q.hX,z0x1]
          ·linarith only[av,h.q.hi,cm,d2x0,ie,d0x0,h.pay.floor,d1x0,d6x0,h.q.hK,ut,h.q.hL,h.q.hX,z0x1,d7x0]
     ·linarith only[ie,d0x0,d2x2,h.q.hK,d1x0,h.pay.floor,h.q.hc,h.q.he.1,h.pay.pos,h.q.ha,h.q.hL,h.q.hX,z0x1,uk,hg]
    ·rcases splitGap53 h.q.hp (by decide) (1023) with d2x0|d2x0
     ·exfalso;linarith only[d0x0,h.q.he.2,d2x0,d1x0,h.q.hv.2,hg]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitMultiple53 hb0 (by decide) (-49) with d4x0|d4x0
       ·linarith only[cm,ie,h.q.hK,h.q.hi,h.q.he.2,d3x0,d2x0,lf,uk,d1x4,h.q.hL,h.q.hX,z0x1,d4x0]
       ·linarith only[d1x0,cm,h.q.hK,ie,h.pay.floor,d3x0,d1x1,h.q.hi,d4x0,uv,ut,h.q.hL,h.q.hX,z0x1,d2x0]
      ·linarith only[uk,d3x0,d3x1,h.q.hK,d0x0,ie,av,h.q.hv.2,lf,uv,d1x4,h.q.hL,h.q.hX,z0x1,h.pay.floor]
      ·linarith only[h.q.he.2,d3x1,h.q.hK,ie,d0x0,h.pay.floor,uk,av,lf,uv,d1x4,h.q.hL,h.q.hX,z0x1,d3x0]
      ·linarith only[h.q.he.2,h.pay.floor,h.q.hK,ie,d3x1,d0x0,uk,av,lf,uv,d1x4,h.q.hL,h.q.hX,z0x1,d3x0]
   ·linarith only[z0x0,d0x0,h.q.hi,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.pay.pos,av,ut,h.q.hL,h.q.hX,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d0x0,h.pay.pos,h.q.he.1,ut,h.q.hL,h.q.hX,z0x1,um,hg]
   ·linarith only[h.so,z0x0,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,hg]
  ·linarith only[h.pay.pos,h.so,ie,her,gr,h.b0,h.q.hc,h.q.he.1,h.q.hi,ut,h.q.hL,h.q.hX,z0x2,um,z0x0]
  ·linarith only[hw,h.pay.floor,ie,av,her,gr,ut,h.q.he.1,uv,h.q.hi,h.q.hL,h.q.hX,z0x2,h.q.hc,z0x0]
  ·linarith only[hw,h.pay.floor,ie,av,her,gr,uv,h.q.he.1,h.q.hi,ut,h.q.hL,h.q.hX,z0x1,h.q.hc,z0x0]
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
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,ut,wax0,hX,wax1,lmu,hg]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,h.q.he.1,ut,wax0,hX,wax1,lmu,um,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,ut,wax3,wax0,hg,xmu,wax1]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,h.q.he.1,ut,wax3,wax0,hg,xmu,um,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,ut,hg,d0x0,xmu,lmu,wax3]
    ·linarith only[h.so,hk,h.q.hi,wax0,h.q.hc,h.b0,ie,h.pay.pos,h.q.he.1,ut,hg,d0x0,xmu,lmu,um,wax3]
   ·linarith only[h.q.hr,h.b0,ur,ie,g0x0,h.q.hs,h.so,h.q.hi,h.pay.pos,hk,ut,wax1,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hv.1,h.b0,h.q.hi,cm,h.pay.pos,av,ut,y,hX,hL,lmu,g0x0]
   ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,h.q.he.1,cm,h.pay.pos,ur,ut,y,rv,xmu,lmu,g0x0]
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
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·linarith only[hw,h.q.hv.1,ut,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,h.q.hX,wax2,wax0]
   ·rcases step53 r (921) with d0x0|d0x0
    ·linarith only[ie,high.eq,d0x0,h.q.ha,h.so,h.q.hc,h.b0,h.pay.pos,hg,h.q.hv.1,av,ut,h.q.hL,h.q.hX,wax1,wax0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 k (563) with d2x0|d2x0
      ·linarith only[h.pay.pos,h.q.hv.1,h.so,d1x0,d2x0,d0x0,g0x0,h.b0,ie,cm,ut,h.q.hL,h.q.hX,wax1,wax0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[h.pay.pos,d0x0,h.q.hi,d1x0,wax0,g0x0,d2x0,d3x0,cm,ut,h.q.hL,h.q.hX,wax1,ie]
       ·linarith only[d3x0,h.so,h.pay.pos,d1x0,h.q.hi,wax0,h.q.hc,h.b0,d3x1,hg,high.eq,ut,h.q.hL,h.q.hX,wax1,ie]
     ·linarith only[h.pay.pos,h.so,d1x1,h.q.he.1,h.q.hi,h.q.hc,h.b0,wax0,d1x2,hg,high.eq,h.q.hv.1,h.q.hL,h.q.hX,wax1,uv]
   ·linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,h.q.hv.1,h.pay.pos,hg,av,h.pay.pole.1,un,wax1,wax2,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (358) with d0x0|d0x0
    ·rcases step53 r (716) with d1x0|d1x0
     ·exfalso;linarith only[h.q.hv.1,d1x0,h.q.hv.2,h.q.ha,high.eq,h.b0,hg,h.so,wax0]
     ·linarith only[la,high.eq,d1x0,d0x0,av,h.q.hc,h.b0,ut,hg,h.pay.pos,h.so,h.q.hv.1,h.q.hL,wax1,wax2,wax0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[cm,g0x0,ie,h.b0,d0x0,h.pay.pos,d1x0,h.q.hi,h.q.he.1,ut,h.q.hL,wax1,wax2,h.so,wax0]
     ·rcases step53 r (718) with d2x0|d2x0
      ·exfalso;linarith only[high.eq,h.so,hg,d1x2,h.b0,d0x0,d2x0,h.q.hv.1,ie,wax0]
      ·linarith only[h.q.hi,d2x0,h.so,h.q.he.1,g0x0,h.b0,h.pay.pos,cm,uv,d1x1,d1x0,h.q.hL,wax1,wax2,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (341) with d2x0|d2x0
      ·rcases splitGap53 h.modT (by decide) (343) with d3x0|d3x0
       ·rcases step53 r (682) with d4x0|d4x0
        ·exfalso;linarith only[ie,hg,h.q.ha,h.q.hv.1,h.q.hv.2,lm,d4x0]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases splitGap53 h.modT (by decide) (342) with d7x0|d7x0
           ·linarith only[d7x0,cm,d5x0,d4x0,d2x0,g0x0,h.q.hi,d1x1,lm,d6x0,high.eq,wax1,h.q.hX,wax2,wax0]
           ·rcases step53 k (853) with d8x0|d8x0
            ·linarith only[cm,d3x0,d4x0,d2x0,high.eq,lm,g0x0,d5x0,d1x1,d8x0,d6x0,wax1,h.q.hX,wax2,wax0]
            ·linarith only[d8x0,d3x0,hg,high.eq,h.q.hi,h.q.hc,av,d1x1,h.q.he.2,un,wax1,h.q.hX,wax2,d2x0,wax0]
          ·exfalso;linarith only[h.q.hv.2,hg,d6x2,d2x0,lm,h.q.he.2,h.q.hv.1]
         ·exfalso;linarith only[d0x0,d5x4]
       ·rcases step53 r (682) with d4x0|d4x0
        ·exfalso;linarith only[hg,h.q.hv.2,h.q.hv.1,d4x0,h.q.ha,lm,ie]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 p (1310) with d7x0|d7x0
           ·rcases step53 i (0) with d8x0|d8x0
            ·exfalso;linarith only[d2x0,d4x0,d7x0,lm,g0x0,d8x0,high.eq,h.pay.floor,wax0]
            ·linarith only[cm,d2x0,d5x0,high.eq,lm,g0x0,d8x0,d1x1,d4x0,d6x0,h.pay.floor,wax1,h.q.hX,wax2,wax0]
           ·rcases step53 i (0) with d8x0|d8x0
            ·linarith only[d2x0,d3x0,d4x0,high.eq,d8x0,d5x0,g0x0,d6x0,lm,h.pay.floor,cm,wax1,h.q.hX,wax2,wax0]
            ·linarith only[d4x0,d3x0,ie,d8x0,g0x0,h.q.hv.2,lm,d6x0,high.eq,d7x0,wax1,h.q.hX,wax2,cm,wax0]
          ·exfalso;linarith only[hg,h.q.hv.2,h.q.hv.1,lm,h.q.he.2,d6x2,d2x0]
         ·exfalso;linarith only[d5x4,d3x0,un]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 k (853) with d4x0|d4x0
        ·linarith only[h.q.hv.1,cm,d4x0,high.eq,g0x0,ie,d1x1,h.pay.floor,d3x0,d2x0,wax1,h.q.hX,wax2,lm,wax0]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
          ·linarith only[h.pay.floor,h.q.he.1,d6x0,d5x0,ay,high.eq,g0x0,d2x0,d1x1,wax0,d3x0,wax1,h.q.hX,wax2,h.q.hi,cm]
          ·rcases step53 T (1371) with d7x0|d7x0
           ·linarith only[d7x0,d4x0,wax0,ya,high.eq,g0x0,d5x0,d1x1,cm,h.q.he.1,d3x0,wax1,h.q.hX,wax2,h.q.hi,d6x0]
           ·linarith only[d4x0,d7x0,cm,h.q.hi,d2x0,high.eq,g0x0,d5x0,h.q.he.1,h.pay.floor,wax1,h.q.hX,wax2,d3x0,wax0]
         ·exfalso;linarith only[d0x0,d5x4]
       ·rcases step53 k (853) with d4x0|d4x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·exfalso;linarith only[h.q.hv.1,d4x0,d2x0,ay,high.eq,g0x0,lm,d5x0,ie,wax0]
         ·rcases step53 r (684) with d6x0|d6x0
          ·exfalso;linarith only[h.q.hv.1,ie,d2x0,lm,d6x0,hg,d5x0,ya]
          ·linarith only[h.q.hv.1,cm,d4x0,high.w5,h.pay.floor,high.eq,g0x0,d1x1,d6x0,um,wax1,h.q.hX,wax2,ie,wax0]
        ·rcases step53 r (684) with d5x0|d5x0
         ·exfalso;linarith only[d4x0,d3x2,high.eq,d5x0,wax0,hg]
         ·rcases splitGap53 h.q.hp (by decide) (342) with d6x0|d6x0
          ·linarith only[h.pay.floor,d6x0,wax0,cm,uv,h.q.hi,d1x1,g0x0,d4x0,d3x0,wax1,h.q.hX,wax2,d5x0,high.eq]
          ·linarith only[h.pay.floor,d4x0,wax0,h.q.he.1,high.eq,d6x0,uv,d1x1,g0x0,d3x0,wax1,h.q.hX,wax2,h.q.hi,cm]
    ·rcases splitGap53 h.q.hp (by decide) (341) with d1x0|d1x0
     ·rcases step53 r (682) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d0x1,d2x0,lm,hg,high.eq,h.q.ha]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[d0x3,high.eq,d2x0,d0x2,ie,cm,g0x0,d3x0,d0x0,ut,wax1,h.q.hX,wax2,d1x0,wax0]
       ·exfalso;linarith only[high.eq,d3x0,d3x1,high.w2,hg,h.q.hv.2,d1x0,h.q.he.2]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exfalso;linarith only[d0x0,d3x0]
       ·linarith only[d0x3,ie,h.q.he.1,h.q.hi,high.eq,g0x0,cm,d1x0,d0x0,ut,wax1,h.q.hX,wax2,d3x0,wax0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exfalso;linarith only[d3x1,ay,d4x0]
        ·rcases step53 p (3389) with d5x0|d5x0
         ·linarith only[d3x3,ie,d2x0,d5x0,d1x0,high.eq,g0x0,d0x1,cm,d0x0,ut,wax1,h.q.hX,wax2,wax0]
         ·linarith only[d0x1,high.eq,d2x0,h.q.he.1,g0x0,d3x1,d5x0,h.q.hi,d0x0,ut,wax1,h.q.hX,wax2,cm,wax0]
       ·linarith only[d3x3,d2x0,d0x1,high.eq,cm,g0x0,h.q.hi,d3x2,d0x0,ut,wax1,h.q.hX,wax2,d1x0,wax0]
      ·linarith only[d0x3,ie,d2x0,high.eq,g0x0,h.q.hi,cm,d1x0,uv,ut,wax1,h.q.hX,wax2,d2x1,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (853) with d2x0|d2x0
      ·exfalso;linarith only[lm,d1x0,g0x0,h.q.he.2,d0x1,d2x0,high.eq,wax0]
      ·linarith only[d0x3,high.eq,d0x2,h.q.he.2,hg,h.q.hc,d2x0,d1x0,d0x0,ut,wax1,h.q.hX,wax2,h.q.hi,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·linarith only[d0x3,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,wax1,h.q.hX,wax2,ie,wax0]
    ·linarith only[d0x3,h.q.he.1,cm,d0x1,high.eq,g0x0,h.q.hv.1,lm,d0x0,ut,wax1,h.q.hX,wax2,ie,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·linarith only[h.pay.floor,cm,h.q.he.1,ie,high.eq,g0x0,h.q.hi,d1x1,high.w2,av,lm,h.q.hL,h.q.hX,y7,wax0]
     ·linarith only[d0x3,high.eq,h.q.hi,d0x1,h.q.he.1,h.q.hv.1,g0x0,cm,d0x0,ut,h.q.hL,h.q.hX,y7,high.w2,wax0]
     ·linarith only[d0x3,h.q.hi,cm,high.w5,high.w2,g0x0,ie,d0x0,lm,ut,h.q.hL,h.q.hX,y7,high.eq,wax0]
     ·linarith only[d0x3,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
     ·linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·linarith only[h.pay.floor,cm,h.q.he.1,ie,high.eq,g0x0,h.q.hi,d1x1,high.w2,av,lm,h.q.hL,h.q.hX,wax1,ge8]
     ·linarith only[d0x3,high.eq,d0x1,h.q.he.1,h.q.hv.1,g0x0,cm,h.q.hi,high.w2,d0x0,ut,h.q.hL,h.q.hX,wax1,ge8]
     ·linarith only[d0x3,ie,cm,high.w5,h.q.hi,g0x0,high.w2,d0x0,lm,ut,h.q.hL,h.q.hX,wax1,high.eq,ge8]
     ·linarith only[d0x3,lm,h.q.he.1,high.eq,d0x1,g0x0,h.q.hv.1,cm,d0x0,ut,h.q.hL,h.q.hX,wax1,ie,ge8]
     ·linarith only[d0x3,h.q.hv.1,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,wax1,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hv.1,high.eq,h.q.he.1,g0x1,h.q.ha,d0x0,h.b0,h.q.hi,h.so,h.pay.pos,av,ut,h.q.hL,h.q.hX,y,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,h.q.hv.1,h.pay.pole.1,un,d0x1,h.q.hX,y,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (682) with d3x0|d3x0
      ·linarith only[g0x1,h.q.ha,h.q.hv.1,high.w2,d3x0,h.q.hv.2,h.pay.floor,d2x1,lm,h.q.he.2,av,h.q.hL,h.q.hX,y,d0x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.modT (by decide) (170) with d5x0|d5x0
        ·rcases step53 k (1450) with d6x0|d6x0
         ·linarith only[h.q.hv.1,g0x1,d5x0,d6x0,ie,high.eq,g0x0,d3x0,d2x1,lm,d4x0,h.q.hL,h.q.hX,y,d0x0]
         ·linarith only[d5x0,g0x1,d4x0,d3x0,high.eq,h.q.hi,d2x1,h.q.he.1,ie,d6x0,h.q.hL,h.q.hX,y,lm,g0x0]
        ·rcases step53 k (1450) with d6x0|d6x0
         ·linarith only[g0x0,g0x1,h.q.hv.1,d3x0,lm,ie,d2x1,d6x0,d4x0,h.pay.floor,h.q.hL,h.q.hX,y,high.eq,d0x0]
         ·rcases step53 T (685) with d7x0|d7x0
          ·rcases step53 w (2731) with d8x0|d8x0
           ·linarith only[g0x0,g0x1,h.q.he.1,high.eq,h.q.hi,d6x0,d7x0,ie,d2x1,d3x0,d4x0,h.q.hL,h.q.hX,y,d8x0]
           ·linarith only[d6x0,g0x1,high.w2,d8x0,lm,h.q.hi,ie,d2x1,d4x0,h.pay.floor,h.q.hL,h.q.hX,y,high.eq,g0x0]
          ·rcases splitGap53 h.modT (by decide) (171) with d8x0|d8x0
           ·exfalso;linarith only[d7x0,d4x0,d8x0]
           ·rcases step53 w (2731) with d9x0|d9x0
            ·linarith only[h.q.he.1,g0x1,high.eq,g0x0,d4x0,ie,d0x0,d8x0,h.pay.floor,d3x0,h.q.hL,h.q.hX,y,h.q.hi,d9x0]
            ·linarith only[d6x0,g0x1,high.w2,d8x0,d9x0,lm,d4x0,ie,h.q.hi,h.pay.floor,high.eq,h.q.hL,h.q.hX,y,g0x0]
       ·rcases splitGap53 h.q.hp (by decide) (683) with d5x0|d5x0
        ·linarith only[high.eq,g0x1,d4x2,ie,d5x0,g0x0,h.pay.floor,d2x1,lm,d4x0,h.q.hL,h.q.hX,y,uv,d0x0]
        ·linarith only[h.pay.floor,g0x1,uv,high.w5,high.eq,g0x0,h.q.hi,d2x1,ie,h.q.he.1,h.q.hL,h.q.hX,y,d5x0,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (682) with d2x0|d2x0
     ·linarith only[d1x3,av,lm,g0x1,high.eq,d1x1,h.q.hv.2,h.q.he.2,h.pay.pole.1,un,h.q.hL,h.q.hX,y,d2x0,d0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 p (1679) with d4x0|d4x0
       ·linarith only[d1x3,ie,d3x0,g0x1,high.eq,d4x0,d1x1,g0x0,d1x0,ut,h.q.hL,h.q.hX,y,d2x0,d0x0]
       ·linarith only[d0x0,h.q.he.1,g0x1,d4x0,h.q.hi,g0x0,ie,d2x0,d1x0,ut,h.q.hL,h.q.hX,y,d1x1,high.eq]
      ·linarith only[d1x3,h.q.hi,high.w2,g0x1,high.eq,d3x0,ie,g0x0,uv,ut,h.q.hL,h.q.hX,y,d3x1,d0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[d1x3,g0x1,g0x0,h.q.ha,lm,h.q.hi,d1x1,d2x0,d1x0,ut,h.q.hL,h.q.hX,y,high.eq,d0x0]
     ·exfalso;linarith only[d1x2,h.q.hi,high.w2,h.q.he.2,d2x0,d2x1]
    ·linarith only[d1x3,h.q.hv.1,h.q.he.1,high.eq,lm,d1x1,g0x1,g0x0,d1x0,ut,h.q.hL,h.q.hX,y,ie,d0x0]
    ·linarith only[d1x3,g0x1,g0x0,d1x1,high.eq,h.q.he.1,h.q.hv.1,lm,d1x0,ut,h.q.hL,h.q.hX,y,ie,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hv.1,g0x1,h.q.he.1,d0x0,h.q.ha,high.eq,h.b0,h.q.hi,h.so,h.pay.pos,av,ut,h.q.hL,h.q.hX,y,g0x0]
   ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,h.q.hv.1,h.q.ha,h.pay.pole.1,h.so,d0x1,d0x2,y,g0x0]
   ·linarith only[d0x0,g0x0,ie,lm,high.eq,h.q.hv.1,h.pay.floor,h.q.he.1,cm,high.w2,av,ut,h.q.hL,h.q.hX,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hi,high.eq,h.q.he.1,h.q.ha,g0x1,lm,h.b0,ie,h.so,h.pay.pos,av,ut,h.q.hL,h.q.hX,y,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

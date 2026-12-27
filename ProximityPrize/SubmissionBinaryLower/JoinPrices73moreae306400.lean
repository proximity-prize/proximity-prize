import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.ZeroJoin73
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
theorem wide71PriceProofP6463x341r1gen71 {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,av,ay,ezr,z0x0,z0x1,z0x2,z0x3,d0x0,d1x0]
    ·rcases step53 k (-1) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.cz,h.pay.pos,un,yn,ezr,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pos,un,yn,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0,d3x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exfalso;linarith only[d0x0,d3x4]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.cz,h.pay.pos,ut,yn,ez,z0x0,z0x1,z0x2,z0x3,d0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 e (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,ut,yn,z0x0,z0x1,z0x2,z0x3,d0x0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,re,ut,yn,ez,erz,z0x0,z0x1,z0x2,z0x3,d0x0,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,z0x0,z0x1,z0x2,z0x3,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,yn,ez,ezr,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,erz,z0x0,z0x1,z0x2,z0x3,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,yn,ez,ezr,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,ut,yn,ez,erz,z0x0,z0x1,z0x2,z0x3,d0x0,d0x1,d0x2,d0x3]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,ut,yn,ez,ezr,z0x0,z0x1,z0x2,z0x3,d0x0,d0x1,d0x2,d0x3]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,av,ay,hmin,ezr,z0x0,z0x1,z0x2,z0x3,z0x4,d0x0,d1x0]
    ·rcases step53 k (-1) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,un,yn,hmin,ezr,z0x0,z0x1,z0x2,z0x3,z0x4,d1x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hc,h.bi,h.pay.pos,un,yn,hmin,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4,d1x0,d2x0,d3x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exfalso;linarith only[d0x0,d3x4]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,ut,yn,hmin,ez,z0x0,z0x1,z0x2,z0x3,z0x4,d0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 e (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hr,h.bi,h.so,h.pay.pos,ut,yn,hmin,z0x0,z0x1,z0x2,z0x3,z0x4,d0x0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,re,ut,yn,hmin,ez,erz,z0x0,z0x1,z0x2,z0x3,z0x4,d0x0,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,hmin,z0x0,z0x1,z0x2,z0x3,z0x4,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,hmin,ez,ezr,z0x0,z0x1,z0x2,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pos,ut,av,yn,hmin,erz,z0x0,z0x1,z0x2,z0x3,z0x4,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,hmin,ez,ezr,z0x0,z0x1,z0x2,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,ut,yn,hmin,ez,erz,z0x0,z0x1,z0x2,z0x3,z0x4,d0x0,d0x1,d0x2,d0x3]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,ut,yn,hmin,ez,ezr,z0x0,z0x1,z0x2,z0x3,z0x4,d0x0,d0x1,d0x2,d0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,un,yn,hmin,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,un,yn,hmin,ezr,erz,az,hz.hw,z0x0,z0x1,d1x0,d2x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ay,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,yn,hmin,ezr,erz,hz.hw,z0x0,z0x1,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,ez,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,yn,hmin,erz,z0x0,z0x1,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ay,hmin,ezr,erz,z0x0,z0x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,yn,ay,hmin,erz,z0x0,z0x1,d1x0,d2x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,yn,hmin,ezr,erz,hz.hw,z0x0,z0x1,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,ez,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,hmin,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ay,hmin,ezr,erz,z0x0,z0x1,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,yn,hmin,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,yn,hmin,ez,ezr,erz,z0x0,z0x1,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ay,hmin,ezr,erz,hz.hw,z0x0,z0x1,d3x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,re,un,yn,hmin,ezr,erz,z0x0,z0x1,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,hz.hw,z0x0,z0x1,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,hmin,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,re,un,yn,hmin,ezr,hz.hw,z0x0,z0x1,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,hz.hw,z0x0,z0x1,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ay,hmin,ezr,erz,hz.hw,z0x0,z0x1,d1x3,d2x0]
    ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d2x0,alignedPay⟩|⟨⟨d2x0,d2x1⟩,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩|⟨d2x0,alignedPay⟩
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,re,ut,yn,hmin,ez,ezr,erz,z0x0,z0x1,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,z0x0,z0x1,d1x0,d3x0]
     ·rcases alignedPay with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,re,un,yn,hmin,ezr,hz.hw,z0x0,z0x1,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,hz.hw,z0x0,z0x1,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,hmin,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·rcases alignedPay with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,re,ut,yn,hmin,ezr,erz,z0x0,z0x1,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,hmin,erz,hz.hw,z0x0,z0x1,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ay,hmin,ezr,erz,hz.hw,z0x0,z0x1,d1x3,d2x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.pay.floor,un,yn,rb,hmin,ezr,erz,az,hz.hw,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,av,yn,rb,hmin,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uk,yn,hmin,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.pay.pos,ut,uk,yn,hmin,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·rcases splitMultiple53 hwke (by decide) (-1) with d0x0|d0x0
   ·exfalso;linarith only[h.q.hv.1,ez,kwz,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,av,ay,hmin,kz,z0x0,z0x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,yn,hmin,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hmin,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,av,ay,hmin,hg,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hmin,hg,z0x1,z0x2,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,av,ay,hmin,hg,z0x0,z0x1,z0x2,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,ut,av,yn,cm,hmin,ef,gr,her,hw,z0x0,z0x1,z0x2,d0x0,d1x0]
    ·rcases step53 r (129) with d2x0|d2x0
     ·exfalso;linarith only[hmin,hg,z0x0,d0x0,d1x1,d1x3,d2x0]
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,z0x0,z0x1,z0x2,d1x0,d1x5,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hmin,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d4x0,d4x1]
       ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hmin,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d4x0,d4x1]
       ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hmin,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d4x0,d4x1]
      ·rcases step53 r (145) with d4x0|d4x0
       ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d3x0,d4x0]
       ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
        ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,z0x0,z0x1,z0x2,d1x0,d1x5,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d6x0,d6x1]
         ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d6x0,d6x1]
         ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d6x0,d6x1]
        ·rcases step53 r (161) with d6x0|d6x0
         ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d5x0,d6x0]
         ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
          ·rcases h.bucket hg with d8x0|⟨d8x0,d8x1⟩|⟨d8x0,d8x1⟩|⟨d8x0,d8x1⟩
           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,z0x0,z0x1,z0x2,d1x0,d1x5,d6x0,d7x0,d8x0]
           ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d5x0,d8x0,d8x1]
           ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d5x0,d8x0,d8x1]
           ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d5x0,d8x0,d8x1]
          ·rcases step53 r (177) with d8x0|d8x0
           ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d7x0,d8x0]
           ·rcases splitMultiple53 h.hd (by decide) (11) with d9x0|d9x0
            ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d8x0,d9x0]
            ·rcases step53 r (193) with d10x0|d10x0
             ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d9x0,d10x0]
             ·rcases splitMultiple53 h.hd (by decide) (12) with d11x0|d11x0
              ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d10x0,d11x0]
              ·rcases step53 r (209) with d12x0|d12x0
               ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d11x0,d12x0]
               ·rcases splitMultiple53 h.hd (by decide) (13) with d13x0|d13x0
                ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d12x0,d13x0]
                ·rcases step53 r (225) with d14x0|d14x0
                 ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d13x0,d14x0]
                 ·rcases splitMultiple53 h.hd (by decide) (14) with d15x0|d15x0
                  ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d14x0,d15x0]
                  ·rcases step53 r (241) with d16x0|d16x0
                   ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d15x0,d16x0]
                   ·rcases splitMultiple53 h.hd (by decide) (15) with d17x0|d17x0
                    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d16x0,d17x0]
                    ·rcases step53 r (257) with d18x0|d18x0
                     ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d17x0,d18x0]
                     ·rcases splitMultiple53 h.hd (by decide) (16) with d19x0|d19x0
                      ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d18x0,d19x0]
                      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d19x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,yn,cm,hmin,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hmin,hg,hk,hX,lmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,av,ay,hmin,hg,hk,hL,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hmin,hg,hk,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,av,ay,hmin,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hmin,hg,hk,lmu,wax0,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,av,ay,hmin,hg,hk,lmu,xmu,wax0,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 w (1) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uk,yn,hmin,ie,hs,g0x0,wax0,wax1,wax2,d0x0,d3x0]
       ·linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,yn,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hmin,hk,g0x0,wax0,wax1,wax2,d1x0,d2x0]
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exfalso;linarith only[d1x1,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,uk,ue,ay,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x2,d2x1]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hmin,ie,hk,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,cm,hmin,hk,hX,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,re,ut,av,ue,ay,cm,hmin,hk,rv,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 b (0) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitMultiple53 hgre (by decide) (-62) with d3x0|d3x0
       ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ie,la,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,la,high.eq,wax0,wax1,wax2,d0x0,d1x0,d2x0,d4x0]
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,high.eq,wax0,d3x0]
      ·exfalso;linarith only[hg,hw,high.eq,wax0,d2x1,d2x3]
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.so,hg,ie,la,hw,high.eq,wax0,d1x0]
    ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,hmin,hg,la,high.eq,wax0,wax1]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitMultiple53 hgre (by decide) (-25) with d1x0|d1x0
     ·rcases splitMultiple53 hgap (by decide) (13) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,hg,ie,high.eq,wax0,wax1,wax2,wax3,d0x0,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hmin,hg,high.eq,wax0,wax1,wax2,wax3,d0x0,d3x0,d3x1]
      ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
       ·exfalso;linarith only[high.eq,g0x0,d1x0,d2x0,d3x0]
       ·rcases splitMultiple53 hgre (by decide) (-28) with d4x0|d4x0
        ·rcases splitMultiple53 hkpe (by decide) (22) with d5x0|d5x0
         ·linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,d0x0,d3x0,d4x0,d5x0]
         ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,ay,high.eq,g0x0,wax0,wax1,wax2,wax3,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,d0x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x0,d3x0,d4x0]
     ·rcases splitMultiple53 hrp (by decide) (-14) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x0,d1x0,d2x0]
      ·exfalso;linarith only[hmin,hg,high.eq,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ay,hmin,hg,high.eq,wax0,wax1,wax2,wax3,d0x1,d0x2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitMultiple53 hrp (by decide) (-20) with d1x0|d1x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,yn,la,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,ie,la,high.eq,wax0,wax1,wax2,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,yn,hmin,hg,high.eq,wax0,wax1,wax2,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ay,hmin,hg,high.eq,wax0,wax1,wax2,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,ay,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,uv,ay,hmin,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,wax1,d0x0,d1x1]
     ·rcases step53 p (1013) with d1x0|d1x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,hmin,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3,d1x0]
      ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x2,d1x0,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3,d2x0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,yn,hmin,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ay,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ay,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,ay,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,hmin,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,hmin,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,ay,hmin,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,cm,hmin,la,high.eq,g0x0,y,d0x0]
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitMultiple53 hkpe (by decide) (64) with d3x0|d3x0
      ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,hmin,ie,high.eq,high.w2,g0x0,y,d0x1,d0x2,d1x0,d2x0,d3x0]
      ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d4x0,d5x0]
        ·exfalso;linarith only[d2x0,d5x4]
       ·rcases splitMultiple53 hkpe (by decide) (72) with d5x0|d5x0
        ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,d0x1,d0x2,d1x0,d2x0,d4x0,d5x0]
        ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
         ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
          ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d5x0,d6x0,d7x0]
          ·exfalso;linarith only[d2x0,d7x4]
         ·rcases splitMultiple53 hkpe (by decide) (80) with d7x0|d7x0
          ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,d0x1,d0x2,d1x0,d2x0,d6x0,d7x0]
          ·rcases splitMultiple53 h.hd (by decide) (10) with d8x0|d8x0
           ·rcases h.vCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4,d9x5⟩
            ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d7x0,d8x0,d9x0]
            ·exfalso;linarith only[d2x0,d9x4]
           ·rcases splitMultiple53 hkpe (by decide) (88) with d9x0|d9x0
            ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,d0x1,d0x2,d1x0,d2x0,d8x0,d9x0]
            ·rcases splitMultiple53 h.hd (by decide) (11) with d10x0|d10x0
             ·rcases h.vCases with d11x0|⟨d11x0,d11x1,d11x2,d11x3,d11x4,d11x5⟩
              ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d9x0,d10x0,d11x0]
              ·exfalso;linarith only[d2x0,d11x4]
             ·rcases splitMultiple53 hkpe (by decide) (96) with d11x0|d11x0
              ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,d0x1,d0x2,d1x0,d2x0,d10x0,d11x0]
              ·rcases splitMultiple53 h.hd (by decide) (12) with d12x0|d12x0
               ·rcases h.vCases with d13x0|⟨d13x0,d13x1,d13x2,d13x3,d13x4,d13x5⟩
                ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d11x0,d12x0,d13x0]
                ·exfalso;linarith only[d2x0,d13x4]
               ·rcases splitMultiple53 hkpe (by decide) (104) with d13x0|d13x0
                ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,d0x1,d0x2,d1x0,d2x0,d12x0,d13x0]
                ·rcases splitMultiple53 h.hd (by decide) (13) with d14x0|d14x0
                 ·rcases h.vCases with d15x0|⟨d15x0,d15x1,d15x2,d15x3,d15x4,d15x5⟩
                  ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d13x0,d14x0,d15x0]
                  ·exfalso;linarith only[d2x0,d15x4]
                 ·rcases splitMultiple53 hkpe (by decide) (112) with d15x0|d15x0
                  ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,d0x1,d0x2,d1x0,d2x0,d14x0,d15x0]
                  ·rcases splitMultiple53 h.hd (by decide) (14) with d16x0|d16x0
                   ·rcases h.vCases with d17x0|⟨d17x0,d17x1,d17x2,d17x3,d17x4,d17x5⟩
                    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d15x0,d16x0,d17x0]
                    ·exfalso;linarith only[d2x0,d17x4]
                   ·rcases splitMultiple53 hkpe (by decide) (120) with d17x0|d17x0
                    ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,d0x1,d0x2,d1x0,d2x0,d16x0,d17x0]
                    ·rcases splitMultiple53 h.hd (by decide) (15) with d18x0|d18x0
                     ·rcases h.vCases with d19x0|⟨d19x0,d19x1,d19x2,d19x3,d19x4,d19x5⟩
                      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d17x0,d18x0,d19x0]
                      ·exfalso;linarith only[d2x0,d19x4]
                     ·rcases splitMultiple53 hkpe (by decide) (128) with d19x0|d19x0
                      ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,d0x1,d0x2,d1x0,d2x0,d18x0,d19x0]
                      ·rcases splitMultiple53 h.hd (by decide) (16) with d20x0|d20x0
                       ·rcases h.vCases with d21x0|⟨d21x0,d21x1,d21x2,d21x3,d21x4,d21x5⟩
                        ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d19x0,d20x0,d21x0]
                        ·exfalso;linarith only[d2x0,d21x4]
                       ·rcases splitMultiple53 hkpe (by decide) (136) with d21x0|d21x0
                        ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,d0x1,d0x2,d1x0,d2x0,d20x0,d21x0]
                        ·rcases splitMultiple53 h.hd (by decide) (17) with d22x0|d22x0
                         ·rcases h.vCases with d23x0|⟨d23x0,d23x1,d23x2,d23x3,d23x4,d23x5⟩
                          ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d21x0,d22x0,d23x0]
                          ·exfalso;linarith only[d2x0,d23x4]
                         ·rcases splitMultiple53 hkpe (by decide) (144) with d23x0|d23x0
                          ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,d0x1,d0x2,d1x0,d2x0,d22x0,d23x0]
                          ·rcases splitMultiple53 h.hd (by decide) (18) with d24x0|d24x0
                           ·rcases h.vCases with d25x0|⟨d25x0,d25x1,d25x2,d25x3,d25x4,d25x5⟩
                            ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d23x0,d24x0,d25x0]
                            ·exfalso;linarith only[d2x0,d25x4]
                           ·rcases splitMultiple53 hkpe (by decide) (152) with d25x0|d25x0
                            ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,d0x1,d0x2,d1x0,d2x0,d24x0,d25x0]
                            ·rcases splitMultiple53 h.hd (by decide) (19) with d26x0|d26x0
                             ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x1,d25x0,d26x0]
                             ·rcases splitMultiple53 hkpe (by decide) (160) with d27x0|d27x0
                              ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,d0x1,d0x2,d1x0,d2x0,d26x0,d27x0]
                              ·rcases splitMultiple53 h.hd (by decide) (20) with d28x0|d28x0
                               ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x1,d27x0,d28x0]
                               ·rcases splitMultiple53 hkpe (by decide) (168) with d29x0|d29x0
                                ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,d0x1,d0x2,d1x0,d2x0,d28x0,d29x0]
                                ·rcases splitMultiple53 h.hd (by decide) (21) with d30x0|d30x0
                                 ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x1,d29x0,d30x0]
                                 ·rcases splitMultiple53 hkpe (by decide) (176) with d31x0|d31x0
                                  ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,d0x1,d0x2,d1x0,d2x0,d30x0,d31x0]
                                  ·rcases splitMultiple53 h.hd (by decide) (22) with d32x0|d32x0
                                   ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x1,d31x0,d32x0]
                                   ·rcases splitMultiple53 hkpe (by decide) (184) with d33x0|d33x0
                                    ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,d0x1,d0x2,d1x0,d2x0,d32x0,d33x0]
                                    ·rcases splitMultiple53 h.hd (by decide) (23) with d34x0|d34x0
                                     ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ay,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x1,d33x0,d34x0]
                                     ·rcases splitMultiple53 hkpe (by decide) (192) with d35x0|d35x0
                                      ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,high.eq,high.w2,g0x0,y,d0x1,d0x2,d1x0,d2x0,d34x0,d35x0]
                                      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,yn,cm,ie,la,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d2x0,d35x0]
     ·rcases splitMultiple53 hgap (by decide) (64) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,cm,hmin,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ay,cm,hmin,high.eq,high.w2,g0x0,y,d0x0,d0x1,d0x2,d1x0,d4x0,d4x1]
      ·rcases splitMultiple53 htri (by decide) (-1) with d4x0|d4x0
       ·rcases splitMultiple53 h.hd (by decide) (8) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,d2x1,d3x0,d5x0]
        ·rcases step53 b (0) with d6x0|d6x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,high.eq,high.w2,g0x0,y,d0x0,d0x1,d0x2,d1x0,d4x0,d5x0,d6x0]
         ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,la,high.eq,g0x0,d0x0,d4x0,d6x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases splitMultiple53 h.hd (by decide) (8) with d6x0|d6x0
         ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d3x0,d4x0,d6x0]
         ·rcases splitMultiple53 hgap (by decide) (72) with d7x0|d7x0
          ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d2x1,d5x0,d6x0,d7x0]
          ·rcases splitMultiple53 h.hd (by decide) (9) with d8x0|d8x0
           ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d4x0,d7x0,d8x0]
           ·rcases splitMultiple53 hgap (by decide) (80) with d9x0|d9x0
            ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d2x1,d5x0,d8x0,d9x0]
            ·rcases splitMultiple53 h.hd (by decide) (10) with d10x0|d10x0
             ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d4x0,d9x0,d10x0]
             ·rcases splitMultiple53 hgap (by decide) (88) with d11x0|d11x0
              ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d2x1,d5x0,d10x0,d11x0]
              ·rcases splitMultiple53 h.hd (by decide) (11) with d12x0|d12x0
               ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d4x0,d11x0,d12x0]
               ·rcases splitMultiple53 hgap (by decide) (96) with d13x0|d13x0
                ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d2x1,d5x0,d12x0,d13x0]
                ·rcases splitMultiple53 h.hd (by decide) (12) with d14x0|d14x0
                 ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d4x0,d13x0,d14x0]
                 ·rcases splitMultiple53 hgap (by decide) (104) with d15x0|d15x0
                  ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d2x1,d5x0,d14x0,d15x0]
                  ·rcases splitMultiple53 h.hd (by decide) (13) with d16x0|d16x0
                   ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d4x0,d15x0,d16x0]
                   ·rcases splitMultiple53 hgap (by decide) (112) with d17x0|d17x0
                    ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d2x1,d5x0,d16x0,d17x0]
                    ·rcases splitMultiple53 h.hd (by decide) (14) with d18x0|d18x0
                     ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d4x0,d17x0,d18x0]
                     ·rcases splitMultiple53 hgap (by decide) (120) with d19x0|d19x0
                      ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d2x1,d5x0,d18x0,d19x0]
                      ·rcases splitMultiple53 h.hd (by decide) (15) with d20x0|d20x0
                       ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d4x0,d19x0,d20x0]
                       ·rcases splitMultiple53 hgap (by decide) (128) with d21x0|d21x0
                        ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d2x1,d5x0,d20x0,d21x0]
                        ·rcases splitMultiple53 h.hd (by decide) (16) with d22x0|d22x0
                         ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d4x0,d21x0,d22x0]
                         ·rcases splitMultiple53 hrp (by decide) (-137) with d23x0|d23x0
                          ·rcases splitMultiple53 h.hd (by decide) (17) with d24x0|d24x0
                           ·exfalso;linarith only[h.q.he.2,g0x0,d4x0,d23x0,d24x0]
                           ·linarith only[h.q.he.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d2x1,d2x2,d4x0,d5x0,d24x0]
                          ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,ay,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d2x1,d5x0,d22x0,d23x0]
        ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,high.eq,high.w2,g0x0,y,d0x0,d0x1,d0x2,d1x0,d3x0,d5x0,d5x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 b (0) with d4x0|d4x0
       ·linarith only[h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,hmin,lm,la,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d2x1,d3x0,d4x0]
       ·exfalso;linarith only[h.q.he.2,h.bi,d2x1,d3x0,d4x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d2x2,d3x0,d3x1]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,cm,hmin,ie,lm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d2x1]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,cm,hmin,ie,lm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d2x1]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases splitMultiple53 htri (by decide) (1) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,d1x2,d3x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,um,uv,ay,cm,hmin,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x1,d2x1,d3x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,ay,cm,hmin,lm,high.eq,high.w2,g0x0,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,cm,hmin,lm,la,high.eq,high.w2,g0x1,y]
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
theorem SB73P32x1018n0:Rules53 .p 32 ⟨48595782181440,48595782181440,-81784100749184,13465480935724,27426569438868,-40892050374592,-12067777119508,0,4561084674908,81784100749184,743952391168,1096001290560,-13132816848238,0,855670904869,751417289778,1242646893238⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,z0x1,z0x2,z0x3]
  ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,z0x1,z0x2,z0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[ezr,h.q.hr,h.q.he.1,az,d0x0,h.q.hc,hz.hw,d2x1,erz,h.q.hL,h.q.hX,z0x1,h.pay.pos,z0x0]
    ·linarith only[h.q.hv.1,h.so,h.limit,h.q.hv.2,h.q.hc,h.b0,d1x1,h.pay.pos,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x0,z0x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d2x0,d1x1]
     ·linarith only[d1x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d2x0,z0x0]
     ·linarith only[d2x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.he.1,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
     ·linarith only[h.limit,h.q.hv.1,h.q.hv.2,h.q.hc,ezr,erz,d2x1,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
     ·linarith only[d2x0,h.q.hv.2,ezr,erz,h.q.hc,h.q.he.1,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·linarith only[d2x0,erz,ezr,h.limit,h.q.hc,h.q.he.1,un,h.pay.pole.1,h.q.hv.2,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
     ·linarith only[d2x0,erz,ezr,h.limit,h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x3,h.q.hr,h.q.he.1,d0x0,h.q.hc,ezr,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d5x0,z0x0]
        ·linarith only[d5x0,hz.hw,h.limit,h.q.hr,ut,h.q.hc,h.q.hv.2,d1x0,erz,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d1x3,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d0x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d5x0,z0x0]
        ·linarith only[h.limit,d5x1,h.q.hv.2,h.q.he.1,h.q.hc,ezr,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
       ·linarith only[d1x3,d4x0,h.q.he.1,h.q.hr,h.q.hc,d2x0,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[erz,h.q.hr,h.q.he.1,d0x0,h.q.hc,ezr,d1x3,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d5x0,z0x0]
        ·linarith only[d5x0,h.q.he.1,erz,h.q.hr,h.q.hc,d2x0,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[erz,h.q.he.1,d1x3,h.q.hr,h.q.hc,ezr,d0x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d5x0,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.limit,h.q.hr,h.q.hc,ezr,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
      ·linarith only[d1x3,d3x0,ez,d0x0,h.q.hc,d1x2,d2x0,d1x0,ut,h.q.hL,h.q.hX,z0x1,erz,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exfalso;linarith only[vr,h.q.he.1,d0x0,d1x2,d2x0,h.q.hv.2,vw,z0x0]
    ·linarith only[d1x3,h.q.hv.2,ezr,h.q.hc,erz,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x3,erz,re,d5x0,h.q.hc,ezr,d2x0,d0x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
        ·linarith only[h.q.hr,d5x0,h.q.he.1,h.q.hv.1,h.limit,h.q.hc,d1x0,erz,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d1x3,d5x0,d0x0,erz,h.q.he.1,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
        ·linarith only[erz,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,ezr,d5x1,h.q.hr,h.q.hv.1,h.q.hL,h.q.hX,z0x1,ut,z0x0]
       ·linarith only[d1x3,d4x0,h.q.he.1,ezr,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x3,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d0x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d5x0,z0x0]
        ·linarith only[d5x0,ezr,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x3,erz,h.pay.pole.1,un,h.q.hc,h.q.he.1,d0x0,ezr,h.q.hr,h.q.hL,h.q.hX,z0x1,d5x0,z0x0]
        ·linarith only[d5x0,ezr,h.q.hv.2,h.q.hc,erz,h.limit,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
      ·linarith only[d1x3,ez,erz,d0x0,h.q.hc,d2x0,d3x0,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exfalso;linarith only[vw,h.q.he.1,d0x0,d2x0,vr,d1x2,h.q.hv.2,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x3,erz,d5x0,d2x0,h.q.hc,ut,re,d0x0,ezr,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
        ·linarith only[h.q.hr,d5x0,ut,h.limit,h.q.hc,d1x0,erz,h.q.hv.1,h.q.he.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d1x3,erz,h.q.hr,h.q.he.1,h.q.hc,ezr,d0x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d5x0,z0x0]
        ·linarith only[d5x1,ut,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hv.2,h.q.hr,h.q.hv.1,h.q.hL,h.q.hX,z0x1,erz,z0x0]
       ·linarith only[d1x3,d4x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x3,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d0x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d5x0,z0x0]
        ·linarith only[h.limit,d5x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x3,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d0x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d5x0,z0x0]
        ·linarith only[h.limit,d5x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
      ·linarith only[d1x3,ez,erz,d0x0,h.q.hc,d2x0,d3x0,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exfalso;linarith only[h.q.he.1,d0x0,d2x0,vr,vw,d1x2,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[h.pay.floor,h.q.hr,h.q.he.1,ezr,h.q.hc,hz.hw,d1x1,erz,h.pay.pos,h.q.hL,h.q.hX,z0x1,av,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·linarith only[d0x0,ezr,h.q.hv.1,az,h.q.hc,hz.hw,d2x1,erz,h.q.hv.2,h.q.hL,h.q.hX,z0x1,av,z0x0]
    ·linarith only[d0x0,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d1x1,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.q.hi,z0x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[d1x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d2x0,z0x0]
     ·linarith only[d2x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.he.1,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
     ·linarith only[h.q.hr,erz,h.q.hv.2,h.q.hc,h.pay.pole.1,h.q.hv.1,d2x1,ezr,h.limit,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
     ·linarith only[d2x0,h.q.hv.2,ezr,erz,h.q.hc,h.q.he.1,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.pay.pole.1,h.q.hc,h.q.he.1,h.q.hv.1,erz,ezr,un,h.q.hL,h.q.hX,z0x1,h.limit,z0x0]
     ·linarith only[d2x0,h.q.hv.2,ezr,h.pay.pole.1,h.q.hc,h.q.he.1,h.q.hv.1,h.limit,un,h.q.hL,h.q.hX,z0x1,erz,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d4x0,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d5x0,z0x0]
        ·linarith only[d5x0,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d4x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d5x0,z0x0]
        ·linarith only[h.limit,d5x1,erz,h.q.he.1,h.q.hc,ezr,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
       ·linarith only[d1x3,d4x0,h.q.he.1,erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d1x3,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d5x0,z0x0]
        ·linarith only[d5x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,ezr,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.he.1,d1x3,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d5x0,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.limit,erz,h.q.hc,ezr,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d4x0,d1x1]
       ·linarith only[h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d3x0,d4x0,d1x0,ut,h.q.hL,h.q.hX,z0x1,erz,z0x0]
       ·linarith only[re,h.q.he.1,h.q.hi,d3x0,erz,h.q.hc,d2x0,d4x0,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
       ·linarith only[d1x3,d4x0,h.q.he.1,re,h.q.hc,d2x0,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
       ·linarith only[d4x0,d3x0,erz,h.q.he.1,h.q.hc,d2x0,d1x3,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
       ·linarith only[d4x0,d3x0,h.q.hi,h.q.hr,h.q.hc,d2x0,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,erz,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[d1x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,uv,ut,h.q.hL,h.q.hX,z0x1,d2x1,z0x0]
    ·linarith only[d1x3,h.q.hv.2,ezr,h.q.hc,erz,d1x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[hz.hw,ut,h.q.he.1,h.q.hc,d3x0,h.q.hr,d1x0,erz,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[h.q.hr,d4x0,h.limit,ez,h.q.he.1,h.q.hc,h.q.hv.1,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[d4x0,d3x1,h.q.hr,erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
       ·linarith only[h.q.hv.2,d4x1,h.limit,h.q.hr,erz,h.q.hc,ezr,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
      ·linarith only[d1x3,d3x0,h.q.he.1,ezr,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d1x3,d3x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[d4x0,ezr,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d1x3,d3x0,h.pay.pole.1,un,h.q.hc,h.q.he.1,erz,ezr,h.q.hr,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[d4x0,ezr,h.q.hv.2,h.q.hc,erz,h.limit,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[d1x3,erz,ez,h.q.hv.2,h.q.hc,h.q.hi,vr,uv,ut,h.q.hL,h.q.hX,z0x1,d2x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[hz.hw,ut,h.q.he.1,h.q.hc,d3x0,h.q.hr,d1x0,erz,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[h.q.hr,d4x0,h.limit,ez,h.q.he.1,h.q.hc,h.q.hv.1,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[d3x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[d4x1,h.limit,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,z0x0]
      ·linarith only[d1x3,d3x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d1x3,d3x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[h.limit,d4x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
      ·rcases alignedPay with d4x0|d4x0
       ·linarith only[d1x3,d3x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,d4x0,z0x0]
       ·linarith only[h.limit,d4x0,h.q.he.1,h.q.hc,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,ezr,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[d1x3,erz,ez,h.q.hv.2,h.q.hc,h.q.hi,vr,uv,ut,h.q.hL,h.q.hX,z0x1,d2x1,z0x0]
  ·linarith only[h.q.hr,h.q.he.1,erz,h.pay.floor,h.q.hc,av,ezr,h.pay.pole.1,un,h.pay.pos,h.q.hL,h.q.hX,z0x2,z0x0]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hv.1,ez,az,hz.hw,h.q.hc,d1x0,h.q.hv.2,h.pay.pos,d0x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[d1x0,h.q.hr,h.q.ha,az,ez,h.q.hc,erz,h.q.hv.2,d0x0,ut,h.q.hL,h.q.hX,z0x1,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,h.q.he.1,ezr,h.q.hv.2,h.q.hc,erz,d1x1,av,hz.hw,h.q.hL,h.q.hX,z0x1,h.q.hr,z0x0]
  ·linarith only[kz,kwz,ez,h.q.hc,h.q.hi,h.pay.pos,uk,ut,h.q.hL,z0x1,z0x2,uv,z0x0]
  ·linarith only[kz,kwz,ez,h.q.hc,h.q.hi,h.pay.pos,uk,ut,h.q.hL,h.q.hX,z0x2,uv,z0x0]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·linarith only[h.q.hK,h.q.he.2,kwz,ut,h.q.hc,h.q.hi,uk,h.pay.pos,d0x0,h.q.hL,h.q.hX,z0x1,z0x0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    linarith only[ut,ez,kwz,h.q.hi,h.q.hc,kz,h.pay.pos,d0x0,h.q.hL,h.q.hX,z0x1,uv,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hi,d0x0,ie,uk,h.so,h.q.hc,h.b0,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x1,h.q.he.2,hg]
   ·linarith only[z0x0,d0x0,ie,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hi,h.pay.pos,av,ut,h.q.hL,h.q.hX,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x1,ie,h.q.hi,h.q.hc,h.b0,d0x0,h.pay.pos,uv,ut,h.q.hL,h.q.hX,z0x2,h.q.he.1,hg]
   ·linarith only[h.so,z0x1,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x2,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.pay.pos,h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,hg,uv,ut,z0x1,h.q.hX,z0x2,h.q.he.1,z0x0]
   ·linarith only[h.pay.pos,h.so,d0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,hg,un,h.pay.pole.1,z0x1,h.q.hX,z0x2,z0x0]
  ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,gr,av,cm,h.q.hi,uv,ut,h.q.hL,h.q.hX,z0x1,z0x0]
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
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,wax0,hX,wax1,lmu,hg]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,wax0,hX,wax1,lmu,h.q.he.1,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax3,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,hg,wax0,d0x0,xmu,wax1]
    ·linarith only[h.so,hk,h.q.hi,wax3,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,hg,wax0,d0x0,xmu,h.q.he.1,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,ut,hg,d0x0,xmu,lmu,wax3]
    ·linarith only[h.so,hk,h.q.hi,wax0,h.q.hc,h.b0,ie,h.pay.pos,uv,ut,hg,d0x0,xmu,lmu,h.q.he.1,wax3]
   ·linarith only[h.b0,re,ur,ie,g0x0,hk,h.so,h.q.hi,h.pay.pos,uk,ut,wax1,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,ut,y,hX,xmu,lmu,g0x0]
   ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,h.q.he.1,cm,h.pay.pos,ut,y,rv,xmu,lmu,ur,g0x0]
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
   ·exfalso;linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·linarith only[hw,high.eq,ut,h.q.hv.1,h.q.ha,h.so,h.q.hc,h.b0,av,hg,ie,h.pay.pos,wax1,h.q.hX,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·linarith only[h.so,high.eq,h.q.ha,ie,av,h.q.hc,h.b0,d0x0,hg,h.pay.pos,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,wax1,wax0]
    ·linarith only[d0x0,h.q.hc,av,h.q.hi,cm,high.eq,h.b0,wax0,h.pay.pos,h.q.he.1,ut,h.q.hL,h.q.hX,wax1,h.so,ie]
   ·rcases step53 r (25) with d0x0|d0x0
    ·linarith only[d0x0,high.eq,h.b0,h.q.hv.1,h.q.ha,h.q.hc,h.so,h.pay.pos,hg,ie,av,ut,wax1,wax2,wax3,wax0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (19) with d3x0|d3x0
       ·linarith only[h.pay.pos,h.q.hv.1,h.so,d1x0,d3x0,d0x0,g0x0,h.b0,ie,cm,ut,wax1,wax2,wax3,wax0]
       ·linarith only[h.q.he.1,d0x0,h.q.hi,d3x0,d1x0,g0x0,d2x0,cm,h.pay.pos,ut,wax1,wax2,wax3,wax0]
      ·linarith only[ie,h.so,h.q.hi,d1x0,d2x1,h.pay.pos,h.q.hc,d2x0,h.b0,hg,high.eq,ut,wax1,wax2,wax3,wax0]
     ·linarith only[h.q.hi,h.so,wax0,d1x1,d1x2,h.q.hc,h.q.he.1,uv,hg,h.b0,high.eq,d1x0,wax1,wax2,wax3,h.pay.pos]
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,d1x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
     ·exfalso;linarith only[ie,high.eq,h.q.hv.1,d0x0,h.q.ha,h.so,h.b0,hg,d1x0,wax0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·linarith only[h.q.hi,h.pay.pos,h.so,cm,g0x0,h.b0,d2x0,d3x0,d0x0,d1x0,ut,h.q.hL,wax1,wax2,wax0]
       ·rcases step53 k (21) with d4x0|d4x0
        ·linarith only[cm,d1x0,h.pay.pos,ie,g0x0,h.so,d3x0,h.b0,d4x0,ut,h.q.hL,wax1,wax2,h.q.hv.1,wax0]
        ·linarith only[cm,d3x0,h.pay.pos,h.q.hi,g0x0,d2x0,h.q.he.1,d1x0,ut,h.q.hL,wax1,wax2,d4x0,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·exfalso;linarith only[high.eq,d2x1,h.q.he.2,d2x3,hg,d3x0,wax0]
       ·linarith only[high.eq,h.pay.floor,d2x0,uv,cm,h.q.hi,g0x0,d3x0,ie,ut,h.q.hL,wax1,wax2,d2x1,wax0]
     ·rcases step53 k (21) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exfalso;linarith only[high.eq,d3x0,d2x0,h.q.hv.1,h.so,h.b0,hg,d1x2,ie,wax0]
       ·linarith only[high.eq,d3x0,d2x0,uv,h.pay.pos,h.b0,h.q.hc,h.so,hg,d1x2,d1x1,d1x0,h.q.hL,wax1,wax2,wax0]
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·exfalso;linarith only[d1x1,d3x0]
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·exfalso;linarith only[d1x1,d4x0]
        ·rcases step53 r (24) with d5x0|d5x0
         ·exfalso;linarith only[high.eq,d2x0,d1x2,hg,d5x0,wax0]
         ·linarith only[h.pay.pos,d5x0,h.q.he.1,high.eq,d1x0,g0x0,uv,d4x1,d2x0,h.q.hi,h.q.hL,wax1,wax2,cm,wax0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exfalso;linarith only[d1x0,d2x0]
      ·linarith only[h.pay.floor,cm,d0x0,ie,high.eq,g0x0,lm,d2x1,h.q.hi,high.w2,av,wax1,h.q.hX,wax2,wax0]
     ·linarith only[d1x3,d0x0,h.q.he.1,d1x1,lm,high.eq,g0x0,cm,h.q.ha,d1x0,ut,wax1,h.q.hX,wax2,wax0]
     ·linarith only[d1x3,high.eq,cm,h.q.ha,g0x0,h.q.hi,d1x1,lm,d1x0,ut,wax1,h.q.hX,wax2,d0x0,wax0]
     ·linarith only[d1x3,h.q.hi,d1x1,high.eq,ie,g0x0,lm,cm,h.q.he.1,d1x0,ut,wax1,h.q.hX,wax2,wax0]
     ·linarith only[d1x3,h.q.hi,cm,h.q.he.1,high.eq,g0x0,ie,d1x1,lm,d1x0,ut,wax1,h.q.hX,wax2,wax0]
    ·linarith only[d0x0,h.pay.floor,h.q.hi,high.eq,g0x0,ie,cm,high.w2,uv,ut,wax1,h.q.hX,wax2,d0x1,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
        ·linarith only[h.q.hv.1,d3x0,h.q.he.2,h.pay.floor,lm,h.q.hc,h.q.ha,d1x1,high.w2,h.q.hv.2,av,h.q.hL,h.q.hX,wax1,wax0]
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases splitGap53 h.modT (by decide) (26) with d5x0|d5x0
          ·rcases step53 k (34) with d6x0|d6x0
           ·linarith only[h.q.hv.1,cm,high.eq,d6x0,ie,d3x0,g0x0,lm,d1x1,d5x0,d4x0,h.q.hL,h.q.hX,wax1,wax0]
           ·linarith only[d5x0,h.q.hi,h.q.he.1,eq7,d3x0,high.eq,g0x0,d2x0,d1x1,d6x0,d4x0,h.q.hL,h.q.hX,wax1,cm]
          ·rcases step53 k (34) with d6x0|d6x0
           ·linarith only[lm,d4x0,high.eq,d1x1,g0x0,cm,d6x0,ie,h.pay.floor,d3x0,h.q.hL,h.q.hX,wax1,h.q.hv.1,wax0]
           ·rcases step53 T (110) with d7x0|d7x0
            ·rcases splitGap53 h.modT (by decide) (27) with d8x0|d8x0
             ·linarith only[h.q.he.1,d4x0,d6x0,d8x0,d2x0,d1x1,g0x0,cm,h.q.hi,high.eq,d3x0,h.q.hL,h.q.hX,wax1,eq7]
             ·exfalso;linarith only[d8x0,un,d7x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
             ·rcases splitGap53 h.modT (by decide) (27) with d9x0|d9x0
              ·exfalso;linarith only[d7x0,d9x0,d4x0]
              ·linarith only[d2x0,h.pay.floor,h.q.he.1,cm,high.eq,g0x0,d4x0,d9x0,d3x0,ay,h.q.hi,h.q.hL,h.q.hX,wax1,d8x0,wax0]
             ·linarith only[d2x0,h.pay.floor,d6x0,d7x0,d8x0,h.q.hc,d4x0,ya,h.q.hi,h.q.he.1,cm,h.q.hL,h.q.hX,wax1,high.eq,eq7]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
          ·linarith only[high.eq,cm,ie,d5x0,lm,g0x0,d4x2,d1x1,h.pay.floor,um,h.q.hL,h.q.hX,wax1,d2x0,wax0]
          ·rcases splitGap53 h.modT (by decide) (26) with d6x0|d6x0
           ·linarith only[d6x0,cm,high.eq,high.w5,h.q.hi,ie,g0x0,d1x1,h.q.he.1,um,h.q.hL,h.q.hX,wax1,d5x0,wax0]
           ·linarith only[um,h.q.he.1,d6x0,d2x0,high.w5,g0x0,ie,high.eq,h.pay.floor,d5x0,h.q.hL,h.q.hX,wax1,cm,wax0]
       ·exfalso;linarith only[d0x0,d2x4]
     ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
      ·linarith only[d0x3,av,h.q.hv.2,lm,d0x1,h.q.hc,hg,h.q.he.2,h.pay.pole.1,un,h.q.hL,h.q.hX,wax1,d1x0,wax0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 p (239) with d3x0|d3x0
        ·linarith only[d0x3,d3x0,d2x0,high.eq,ie,g0x0,d0x1,cm,d0x0,ut,h.q.hL,h.q.hX,wax1,d1x0,wax0]
        ·linarith only[high.eq,h.q.he.1,d2x0,d1x0,g0x0,cm,h.q.hi,wax0,d0x0,ut,h.q.hL,h.q.hX,wax1,d0x1,d3x0]
       ·linarith only[d0x3,high.eq,high.w2,h.q.hi,d2x0,g0x0,ie,cm,uv,ut,h.q.hL,h.q.hX,wax1,d2x1,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.q.hi,d0x1,d1x0,d0x0,ut,h.q.hL,h.q.hX,wax1,high.eq,wax0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·linarith only[d0x3,h.q.hi,cm,high.eq,ie,d0x1,g0x0,h.q.he.1,lm,d0x0,ut,h.q.hL,h.q.hX,wax1,wax0]
     ·linarith only[d0x3,cm,h.q.he.1,d0x1,high.eq,g0x0,h.q.hi,lm,d0x0,ut,h.q.hL,h.q.hX,wax1,ie,wax0]
    ·linarith only[ge8,h.pay.floor,high.eq,lm,h.q.hi,ie,g0x0,cm,high.w2,av,ut,h.q.hL,h.q.hX,wax1,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hi,lm,h.b0,ie,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hi,g0x1,h.q.he.1,d0x0,h.q.ha,high.eq,h.b0,ie,h.so,h.pay.pos,av,ut,h.q.hL,h.q.hX,y,g0x0]
   ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,ie,g0x0,h.pay.pole.1,h.so,d0x1,d0x2,y,h.q.ha]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,high.eq,ie,h.pay.floor,cm,high.w2,av,ut,h.q.hL,h.q.hX,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.b0,ie,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,y,cm]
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
theorem unitG128x130p2:MixRules62 .psi 128 ⟨9604580669,9789476684,-9507014544,2132809977,5586488669,-7719298246,-1540188945,0,210620035,9507017664,140350882,50000000200,-3029866705,10,300356677,0,53538136⟩ 224432829:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=rootZero73 (by decide) z0x0 mix (by decide)
   obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixZ
   linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,z0x3,d0x3]
  ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨d0x0,d0x1⟩:=mixZ
   rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,un,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x1,d1x0,d1x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,ut,uv,rb,ez,ezr,z0x0,z0x1,d0x1,d1x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d1x3]
   ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
    ·exfalso;linarith only[d1x0,d2x0]
    ·exfalso;linarith only[d1x1,d2x0]
    ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
     ·exfalso;linarith only[d1x0,d3x0]
     ·exfalso;linarith only[d1x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,z0x0,z0x1,d0x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d2x0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d1x3,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d3x0]
    ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
     ·exfalso;linarith only[d1x0,d3x0]
     ·exfalso;linarith only[d1x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x1,d2x0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x1,d1x3,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d2x0,d3x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,re,ut,ue,erz,z0x0,z0x1,d0x1,d1x2,d1x3]
   ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
    ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d2x0]
    ·exfalso;linarith only[d1x0,d2x0]
    ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
     ·exfalso;linarith only[d1x0,d3x0]
     ·exfalso;linarith only[d1x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,z0x0,z0x1,d0x1,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d1x3,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d0x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d3x0]
   ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
    ·exfalso;linarith only[d1x0,d2x0]
    ·exfalso;linarith only[d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d0x1,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,z0x0,z0x1,d0x1,d2x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x1,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,z0x0,z0x1,d0x1,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d2x0]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.b0,h.cz,re,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d0x1,d1x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,rb,ez,z0x0,z0x1,d0x1,d1x0,d2x1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,rb,z0x0,z0x1,d0x1,d1x0,d1x1,d1x5,ve,vr,d2x1]
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x3,d1x1]
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x3,d1x1]
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,re,ut,ue,erz,z0x0,z0x1,d0x2,d0x3,d1x1]
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,z0x0,z0x1,d0x3,d1x1]
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x3,d1x1]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.b0,h.cz,re,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d0x1,d1x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,rb,ez,z0x0,z0x1,d0x1,d1x0,d2x1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,rb,z0x0,z0x1,d0x1,d1x0,d1x1,d1x5,ve,vr,d2x1]
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d0x3,d1x1]
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x3,d1x1]
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d0x2,d0x3,d1x1]
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,z0x0,z0x1,d0x3,d1x1]
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x3,d1x1]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,z0x0,z0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,z0x1,d0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1⟩:=jointFarLeft73 mix z0x0
    linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,cm,hg,ie,z0x1,d0x0,d1x1]
   ·obtain ⟨d1x0,d1x1⟩:=jointFarLeft73 mix z0x0
    linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,z0x0,z0x1,d0x0,d1x1]
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,z0x0,z0x1,d0x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,ie,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,ie,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,z0x0,z0x1,d0x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,gr,her,z0x0,z0x2,d0x1,d1x2]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,z0x2,d0x0,d1x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,cm,ie,gr,her,hw,z0x0,z0x2,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,z0x0,z0x1,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hs,hL,wax1,d0x0,d2x0,d2x1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hs,hL,wax1,d0x0,d3x0,d3x1]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hs,wax1,wax3,d0x0,d3x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,hs,g0x0,wax1,wax3,d0x0,d1x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hs,rv,lmu,g0x0,wax2,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,ur,hs,rv,g0x0,wax0,wax2,d2x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,hs,hL,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,hs,lmu2,lmu,g0x0,y2,y,d0x0,d1x0]
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,ie,hs,lmu,g0x0,y2,y,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,hs,lmu2,g0x0,y2,y,d0x0,d1x0,d2x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hs,rv,lmu,g0x0,y2,y,d0x0,d2x0]
     ·linarith only[h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hs,rv,g0x0,y2,y,d0x0,d1x0,d2x0]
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
  ·have paired:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hw,high.eq,wax0,wax1,wax2,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (57) with d1x0|d1x0
    ·rcases step53 k (69) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
     ·rcases step53 i (0) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pos,un,ut,hg,ie,high.eq,wax0,wax1,d0x1,d2x0,d3x0]
    ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,ie,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,high.eq,wax0,wax1,d0x1,d2x1]
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,d2x2]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,high.eq,wax0,wax1,wax3,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases step53 r (89) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,high.eq,wax0,wax2,d0x2,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 a (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d3x0]
      ·rcases step53 k (83) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,un,ut,ie,g0x0,wax0,wax2,d0x2,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,high.eq,wax0,wax2,d0x2,d2x0,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax2,d0x2,d2x0,d2x1,d2x5]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
     ·rcases step53 p (373) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,d0x1,d0x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,hg,lm,high.eq,high.w2,wax0,wax1,wax2,d0x2,d1x2,d2x0,d3x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 p (399) with d4x0|d4x0
       ·linarith only[h.q.hc,h.b0,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3,d1x2,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x2,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x3,d1x2,d2x0,d3x0,d3x1,d3x5]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.ha,hg,lm,d0x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3,d1x2,d2x0,d3x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d2x0,d2x1]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3,d1x2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3,d1x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax0,y7,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x1,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax1,ge8,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,g0x1,y,y2,d0x0,d1x3]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,lm,high.w2,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2]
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
theorem unitG128x132p2:MixRules62 .psi 128 ⟨9789476684,9789476684,-9507014544,2167802950,5551495696,-7719298246,-1479741330,0,134337364,120,140350882,50000000200,-3033658513,10,299044001,0,42458810⟩ 242558904:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=rootZero73 (by decide) z0x0 mix (by decide)
   obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixZ
   linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,ezr,erz,z0x0,z0x1,z0x3,d0x3]
  ·have mixZ:=rootOne73 (by decide) z0x0 mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨d0x0,d0x1⟩:=mixZ
   rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,re,av,ezr,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d1x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.limit,h.pay.pole.1,ut,uv,rb,ez,ezr,z0x0,z0x1,d0x1,d1x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d1x3]
   ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
    ·exfalso;linarith only[d1x0,d2x0]
    ·exfalso;linarith only[d1x1,d2x0]
    ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
     ·exfalso;linarith only[d1x0,d3x0]
     ·exfalso;linarith only[d1x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,z0x0,z0x1,d0x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d2x0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d1x3,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d3x0]
    ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
     ·exfalso;linarith only[d1x0,d3x0]
     ·exfalso;linarith only[d1x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x1,d2x0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x1,d1x3,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d2x0,d3x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d0x1,d1x2,d1x3]
   ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
    ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d2x0]
    ·exfalso;linarith only[d1x0,d2x0]
    ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
     ·exfalso;linarith only[d1x0,d3x0]
     ·exfalso;linarith only[d1x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,z0x0,z0x1,d0x1,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d1x3,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d0x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d3x0]
   ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
    ·exfalso;linarith only[d1x0,d2x0]
    ·exfalso;linarith only[d1x1,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d0x1,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,z0x0,z0x1,d0x1,d2x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x1,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,z0x0,z0x1,d0x1,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x1,d2x0]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,re,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d0x1,d1x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.cz,h.limit,h.pay.pole.1,re,ut,rb,ez,z0x0,z0x1,d0x1,d1x0,d2x1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,rb,z0x0,z0x1,d0x1,d1x0,d1x1,d1x5,ve,vr,d2x1]
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x3,d1x1]
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x3,d1x1]
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d0x2,d0x3,d1x1]
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,z0x0,z0x1,d0x3,d1x1]
   ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x3,d1x1]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,re,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d0x1,d1x1]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.cz,h.limit,h.pay.pole.1,re,ut,rb,ez,z0x0,z0x1,d0x1,d1x0,d2x1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,rb,z0x0,z0x1,d0x1,d1x0,d1x1,d1x5,ve,vr,d2x1]
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d0x3,d1x1]
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x3,d1x1]
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d0x2,d0x3,d1x1]
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,z0x0,z0x1,d0x3,d1x1]
   ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x3,d1x1]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,z0x0,z0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,z0x1,d0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1⟩:=jointFarLeft73 mix z0x0
    linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,z0x1,d0x0,d1x1,lf]
   ·obtain ⟨d1x0,d1x1⟩:=jointFarLeft73 mix z0x0
    linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,z0x0,z0x1,d0x0,d1x1]
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,z0x0,z0x1,d0x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=jointFarOne73 mix z0x0 (by decide)
     linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,z0x0,z0x1,d0x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=jointFarOne73 mix z0x0 (by decide)
      linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,gr,her,z0x0,z0x2,d0x1,d1x2]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases jointFarTwo73 mix z0x0 hp (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,gr,her,hw,z0x2,d0x0,d1x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,cm,gr,her,hw,z0x0,z0x2,d0x1]
  ·obtain ⟨d0x0,d0x1⟩:=jointFarRest73 mix z0x0 (by decide) (by decide)
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,gr,her,hw,z0x0,z0x1,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,hs,hL,wax1,d0x0,d2x0,d2x1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,hs,hL,wax1,d0x0,d3x0,d3x1]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,hs,wax1,wax3,d0x0,d3x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hs,g0x0,wax1,wax3,d0x0,d1x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,ut,av,hs,rv,lmu,g0x0,wax2,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 w (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,re,ut,uk,hk,g0x0,wax0,wax2,d2x2,d3x0,d4x0]
      ·rcases step53 i (0) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hk,g0x0,wax0,wax2,d2x2,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,ut,hk,g0x0,wax0,wax2,d2x2,d3x0,d5x0]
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
    ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hs,hL,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hs,lmu2,lmu,g0x0,y2,y,d0x0,d1x0]
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hs,lmu,g0x0,y2,y,d0x0,d1x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hs,lmu2,g0x0,y2,y,d0x0,d1x0,d2x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,un,av,cm,hs,rv,lmu,g0x0,y2,y,d1x1,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,ut,cm,hs,rv,g0x0,y2,y,d1x0,d1x1,d2x0]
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
  ·have paired:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,la,hw,high.eq,wax0,wax1,wax2,d0x2]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases step53 r (115) with d1x0|d1x0
    ·rcases step53 i (0) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,d2x0]
     ·rcases step53 r (114) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d3x0]
      ·rcases step53 a (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,wax1,d0x0,d0x1,d2x0,d3x0,d4x0]
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d1x0,d4x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (57) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0,d4x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[ay,d3x1,d4x0]
       ·rcases step53 r (116) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ya,hg,high.eq,wax0,wax1,d0x1,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,d0x1,d2x0,d5x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,d3x2]
     ·rcases step53 r (116) with d3x0|d3x0
      ·exfalso;linarith only[hg,high.eq,wax0,d2x1,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,d0x1,d2x0,d2x1,d2x5,d3x0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax3,d0x3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (44) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax2,d0x2,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax2,d0x2,d1x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.cz,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases step53 p (373) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d0x3,d1x2,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 i (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d0x3,d1x2,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x2,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d1x2,d3x0,d3x1,d3x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      rcases step53 r (85) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.ha,hg,lm,d0x1,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x3,d1x0,d2x2,d3x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3,d1x2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3,d1x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.cz,uv,av,lm,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax0,y7,d0x2,d0x3,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,y7,d0x3,d1x0,d2x1]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.cz,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x1,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.cz,h.pay.pole.1,un,av,ie,high.eq,g0x0,wax1,ge8,d0x2,d0x3,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax1,ge8,d0x3,d1x0,d2x1]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x1,d0x3,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.cz,uv,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1]
    ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (181) with d4x0|d4x0
       ·rcases step53 i (0) with d5x0|d5x0
        ·exfalso;linarith only[h.q.ha,lm,high.eq,g0x0,d0x0,d1x1,d4x0,d5x0]
        ·linarith only[h.q.hL,h.q.he.2,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,y2,d0x0,d1x1,d1x3,d2x0,d3x0,d5x0]
       ·rcases step53 p (194) with d5x0|d5x0
        ·linarith only[h.q.hL,h.q.he.2,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,y2,d0x0,d1x2,d1x3,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,y2,d1x2,d3x0,d4x0,d5x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d1x3,d3x0,d3x1,d3x5]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (181) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,d0x0,d1x1,d2x0,d3x0]
      ·rcases step53 p (192) with d4x0|d4x0
       ·rcases step53 w (341) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d0x0,d1x2,d1x3,d2x0,d3x0,d4x0,d5x0]
        ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
         ·exfalso;linarith only[d1x0,d6x0]
         ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,d1x1,d2x0,d5x0,d6x0]
         ·linarith only[h.q.hL,h.q.he.2,h.cz,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,y2,d0x0,d2x0,d3x0,d6x1,d6x2,d6x3]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,y2,d2x0,d3x0,d6x1,d6x3]
       ·rcases step53 r (170) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,g0x0,d1x1,d5x0]
        ·rcases step53 w (341) with d6x0|d6x0
         ·rcases step53 p (194) with d7x0|d7x0
          ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d0x0,d1x2,d1x3,d2x0,d3x0,d6x0,d7x0]
          ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,ut,g0x0,g0x1,y,y2,d2x0,d3x0,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,y2,d2x0,d3x0,d4x0,d6x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,h.pay.pole.1,h.pay.floor,ut,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

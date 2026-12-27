import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
section ProofsLocalPay72PriceProofA6463x266gen71br14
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
theorem pay72PriceProofA6463x266gen71br14 {P:ℤ} (hp0:64≤P):Rules53 .a P ⟨7169639453,3000,-13478694416,3074580926,3664768182,-3131466363,-357860259,495001128,2304739433,120,52339180,200,-3480388627,1106274938,178675377,0,184379155⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,uv,av,uk,ay,ezr,z0x1,z0x3,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,un,yn,ezr,z0x0,z0x1,z0x3,d1x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.cz,h.pay.pos,ut,yn,ez,z0x0,z0x1,z0x3,d0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hr,h.bi,h.cz,h.pay.pos,re,ut,ue,yn,z0x0,z0x1,z0x3,d0x0,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,z0x0,z0x1,z0x3,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,ezr,z0x0,z0x1,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,erz,z0x0,z0x1,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,yn,ezr,z0x0,z0x1,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.cz,ut,av,yn,erz,z0x0,z0x1,z0x3,d0x0,d0x1,d0x2,d0x3]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,ut,yn,erz,z0x0,z0x1,z0x3,d0x0,d0x1,d0x2,d0x3]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pos,uv,av,uk,ay,hmin,ezr,z0x1,z0x3,z0x4,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,yn,hmin,ezr,z0x0,z0x1,z0x3,z0x4,d1x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,ut,yn,hmin,ez,z0x0,z0x1,z0x3,z0x4,d0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hr,h.bi,h.pay.pos,re,ut,ue,yn,hmin,z0x0,z0x1,z0x3,z0x4,d0x0,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,hmin,z0x0,z0x1,z0x3,z0x4,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,av,yn,hmin,ezr,z0x0,z0x1,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.pay.pos,h.pay.pole.1,ut,av,yn,hmin,erz,z0x0,z0x1,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,hmin,ezr,z0x0,z0x1,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,ut,av,yn,hmin,erz,z0x0,z0x1,z0x3,z0x4,d0x0,d0x1,d0x2,d0x3]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,ut,yn,hmin,erz,z0x0,z0x1,z0x3,z0x4,d0x0,d0x1,d0x2,d0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,um,ut,ay,hmin,erz,az,hz.hw,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,un,av,yn,hmin,ezr,erz,hz.hw,z0x0,z0x1,d0x0,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,un,av,yn,hmin,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ay,hmin,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,yn,ay,hmin,erz,z0x0,z0x1,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ay,hmin,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,yn,hmin,erz,hz.hw,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,hmin,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,hmin,ezr,erz,z0x0,z0x1,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,hmin,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,hmin,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,hmin,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,hmin,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,hmin,ezr,erz,z0x0,z0x1,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,hmin,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,hmin,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ay,hmin,ezr,erz,hz.hw,z0x0,z0x1,d1x3,d2x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,yn,rb,hmin,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,yn,rb,hmin,ezr,erz,hz.hw,z0x0,z0x1]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with d1x0|d1x0
    ·exfalso;linarith only[h.q.hv.1,ez,kwz,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,yn,hmin,z0x0,z0x2,d0x0,d1x0,d2x0,d4x0]
      ·rcases step53 k (-1) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hmin,z0x0,z0x2,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,hmin,kwz,z0x0,z0x2,d0x0,d1x0,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,hmin,ez,z0x0,z0x2,d0x0,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,hmin,ez,z0x0,z0x2,d0x0,d2x0,d3x1,d3x2,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,hmin,ez,z0x0,z0x2,d0x0,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ay,hmin,ez,z0x0,z0x2,d0x0,d2x0,d3x1,d3x2,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ay,hmin,ez,z0x0,z0x2,d0x0,d2x0,d3x1,d3x2,d3x3]
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,uk,ay,hmin,ez,z0x0,z0x2,d0x0,d1x0,d2x0,d2x1,d2x2,d3x1]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,hmin,z0x0,z0x2,d0x0,d0x3,d0x5,ve,d1x0]
    ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
     ·exfalso;linarith only[d0x0,ve,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,hmin,z0x0,z0x2,d0x0,d0x5,d1x0,d2x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.pay.pos,ut,uv,av,uk,ay,hmin,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,uv,av,uk,ay,hmin,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,yn,hmin,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hmin,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,av,yn,ay,hmin,hg,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,hmin,hg,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,av,ay,cm,hmin,ie,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,ay,cm,hmin,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hmin,hg,hk,lmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,av,yn,ay,hmin,hg,hk,lmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hmin,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,av,yn,ay,hmin,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hmin,hg,hk,lmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,av,yn,ay,hmin,hg,hk,lmu,wax0,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 w (1) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,uk,yn,hmin,ie,g0x0,wax0,wax2,d0x0,d1x0,d3x0]
       ·linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,yn,hmin,hk,g0x0,wax0,wax2,d0x0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hmin,hk,g0x0,wax0,wax2,d1x0,d2x0]
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exfalso;linarith only[d1x1,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,uk,ur,ay,hmin,hk,g0x0,wax0,wax2,d0x0,d1x0,d1x1,d1x2,d2x1]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hmin,ie,hk,g0x0,wax0,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,un,av,yn,cm,hmin,hk,rv,lmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,av,yn,ay,cm,hmin,hk,lmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[hmin,g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,re,ut,av,ue,ay,hmin,hk,rv,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases step53 w (1) with d5x0|d5x0
        ·rcases step53 e (0) with d6x0|d6x0
         ·linarith only[h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,uk,yn,cm,hmin,ie,y,d1x0,d1x1,d2x0,d3x0,d4x0,d6x0]
         ·linarith only[h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,yn,cm,hmin,hk,y,d1x0,d1x1,d2x0,d3x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,hmin,hk,y,d1x0,d1x1,d2x0,d4x0,d5x0]
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exfalso;linarith only[d4x1,d5x0]
        ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.cz,uk,ur,ay,cm,hmin,hk,y,d1x0,d1x1,d2x0,d3x0,d4x0,d4x1,d4x2,d5x1]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,vr,d4x0]
       ·linarith only[h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,hmin,ie,hk,y,d1x0,d1x1,d2x0,d3x0,d3x5,d4x0]
     ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,re,ut,av,ue,ay,cm,hmin,hk,rv,y,d1x0,d1x1,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,ut,av,yn,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,hmin,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases splitMultiple53 hkpe (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitMultiple53 htri (by decide) (2) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,yn,hmin,hg,la,high.eq,wax0,wax2,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,la,g0x0,wax0,wax2,d0x0,d1x0,d2x0,d3x0]
      ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,hmin,hg,ie,high.eq,wax0,d0x0,d2x2]
     ·exfalso;linarith only[h.q.hi,hmin,hg,ie,high.eq,wax0,d0x0,d1x0,d1x1,d1x3]
    ·rcases splitMultiple53 h.hd (by decide) (4) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,ay,high.eq,g0x0,wax0,wax2,d0x0,d1x0]
     ·rcases splitMultiple53 htri (by decide) (5) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,hg,la,high.eq,wax0,wax2,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,hg,high.eq,wax0,wax2,d2x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,uv,av,ay,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1]
    ·rcases splitMultiple53 hgap (by decide) (11) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.bi,h.cz,ut,yn,hmin,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2,d0x3,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,yn,ay,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d2x0,d2x5]
     ·rcases splitMultiple53 hkpe (by decide) (14) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.ha,high.eq,g0x0,wax0,d0x1,d1x0,d2x0]
      ·rcases splitMultiple53 h.hd (by decide) (4) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,wax0,d1x0,d2x0,d3x0]
       ·rcases step53 p (213) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d3x0,d4x0]
        ·rcases splitMultiple53 h.hd (by decide) (5) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x2,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d5x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.bi,h.cz,ut,yn,hmin,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ay,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ay,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,yn,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,yn,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,cm,hmin,lm,la,high.eq,high.w2,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofA6463x266gen71br14

section ProofsLocalPay72PriceProofA6463x265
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
theorem pay72PriceProofA6463x265 {P:ℤ} (hp0:2048≤P):Rules53 .a P ⟨30000003000,3000,-29999997000,4154545576,18670232468,-22824762044,0,0,1608989591,30000005000,1054983481,1359852959,-13968809825,30000000100,1443237485,1838072189,178776621⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ez,ezr,z0x0,z0x1,z0x2,z0x3,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,un,ez,ezr,z0x0,z0x1,z0x2,z0x3,d1x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.cz,h.pay.pos,ut,ez,z0x0,z0x1,z0x2,z0x3,d0x0,d1x0]
    ·rcases step53 e (0) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,kz,z0x1,z0x2,z0x3,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,re,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,d0x0,d2x0]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,d0x0,d0x1,d0x2,d0x3]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,z0x0,z0x1,z0x2,z0x3,d0x0,d0x1,d0x2,d0x3]
  ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,un,hmin,ez,ezr,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases splitGap53 h.modT (by decide) (1026) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,hmin,ezr,erz,az,z0x0,z0x1,d1x1,d2x0]
     ·rcases splitMultiple53 h.hd (by decide) (128) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,z0x0,z0x1,d2x0,d3x0]
      ·rcases splitGap53 h.modT (by decide) (1034) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,ezr,erz,az,z0x0,z0x1,d1x1,d3x0,d4x0]
       ·rcases splitMultiple53 h.hd (by decide) (129) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,z0x0,z0x1,d4x0,d5x0]
        ·rcases splitGap53 h.modT (by decide) (1042) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,ezr,erz,az,z0x0,z0x1,d1x1,d5x0,d6x0]
         ·rcases splitMultiple53 h.hd (by decide) (130) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,z0x0,z0x1,d6x0,d7x0]
          ·rcases splitGap53 h.modT (by decide) (1050) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,ezr,erz,az,z0x0,z0x1,d1x1,d7x0,d8x0]
           ·rcases splitMultiple53 h.hd (by decide) (131) with d9x0|d9x0
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,z0x0,z0x1,d8x0,d9x0]
            ·rcases splitGap53 h.modT (by decide) (1058) with d10x0|d10x0
             ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,ezr,erz,az,z0x0,z0x1,d1x1,d9x0,d10x0]
             ·rcases splitMultiple53 h.hd (by decide) (132) with d11x0|d11x0
              ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,z0x0,z0x1,d10x0,d11x0]
              ·rcases splitGap53 h.modT (by decide) (1066) with d12x0|d12x0
               ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,ezr,erz,az,z0x0,z0x1,d1x1,d11x0,d12x0]
               ·rcases splitMultiple53 h.hd (by decide) (133) with d13x0|d13x0
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,z0x0,z0x1,d12x0,d13x0]
                ·rcases splitGap53 h.modT (by decide) (1074) with d14x0|d14x0
                 ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,ezr,erz,az,z0x0,z0x1,d1x1,d13x0,d14x0]
                 ·rcases splitMultiple53 h.hd (by decide) (134) with d15x0|d15x0
                  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,z0x0,z0x1,d14x0,d15x0]
                  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,d1x1,d15x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,hmin,ezr,erz,az,z0x0,z0x1,d0x0,d2x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,hmin,ez,hz.hw,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,ez,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hmin,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,hmin,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,ez,z0x0,z0x1,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hmin,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,erz,z0x0,z0x1,d1x0,d2x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d1x0,d2x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,hmin,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,ez,z0x0,z0x1,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hmin,erz,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,erz,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,erz,z0x0,z0x1,d1x0,d2x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.pay.floor,rb,hmin,ez,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,rb,hmin,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.pos,um,ut,uv,uk,hmin,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.pay.pos,um,ut,uv,uk,hmin,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pos,um,ut,uv,uk,hmin,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pos,um,ut,uv,uk,hmin,hg,ie,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,ie,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hmin,hg,ie,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,ie,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,um,ut,uv,hmin,ie,ef,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,ie,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,ie,hk,hX,lmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hmin,hg,ie,hk,lmu,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,ie,hk,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hmin,hg,ie,hk,xmu,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hmin,hg,ie,hk,lmu,xmu,wax0,wax3,d0x0]
   ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ut,ur,hmin,ie,hk,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,ie,hk,hL,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hmin,ie,hk,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[hmin,g0x0,d2x0]
     ·linarith only[h.bi,h.cz,h.pay.pos,re,ut,ur,hmin,ie,hk,hs,rv,xmu,g0x0,y,d0x0,d1x0,d1x1,d2x1]
     ·linarith only[h.bi,h.cz,h.pay.pos,re,ut,ur,cm,hmin,ie,hk,hs,rv,xmu,y,d0x0,d1x0,d1x1,d2x0]
     ·linarith only[h.bi,h.so,h.cz,h.pay.pos,re,ut,ur,hmin,ie,hk,rv,xmu,y,d0x0,d1x0,d1x1,d2x0,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,ie,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,ie,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,ie,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,ie,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,ie,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,hmin,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,ie,la,high.eq,high.w2,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,ie,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofA6463x265

import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem JointG256Price72Z:JRules72 .z .psi 256 ⟨150000003000,150000003000,-149999997000,57377584240,150000000200,-92622415960,-341332721,0,150000000000,150000000120,5212103543,11727233161,-127321321778,150000000010,15133337158,11840606080,111053421⟩ 0 150000000000:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,zSpec72] at jetCost
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases jetCost with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.cz,h.pay.pos,h.pay.pole.1,un,uk,ue,ezr,erz,z0x1,z0x2,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.pay.pos,h.pay.pole.1,un,uk,ue,ezr,erz,z0x1,z0x2,z0x3,d0x3,d0x4]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ez,ezr,erz,z0x0,z0x1,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.pay.floor,av,ez,ezr,erz,z0x0,z0x1,d1x1,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,av,ezr,erz,z0x0,z0x1,d0x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,av,ezr,erz,z0x0,z0x1,d0x0,d2x1,d3x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,z0x0,z0x1,d0x0,d1x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.limit,ut,ez,ezr,z0x0,z0x1,d0x0,d1x0,d1x1,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,hz.hw,z0x0,z0x1,d1x2,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x2,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.limit,ut,ez,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,hz.hw,z0x0,z0x1,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,hz.hw,z0x0,z0x1,d1x3,d2x1,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,hz.hw,z0x0,z0x1,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,hz.hw,z0x0,z0x1,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,h.pay.pole.1,un,ezr,z0x0,z0x1,d0x0,d1x3,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,hz.hw,z0x0,z0x1,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,hz.hw,z0x0,z0x1,d1x3,d2x1,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,hz.hw,z0x0,z0x1,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ezr,hz.hw,z0x0,z0x1,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,h.pay.pole.1,un,ezr,z0x0,z0x1,d0x0,d1x3,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,d1x1,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,av,ez,ezr,erz,z0x0,z0x1,d0x0,d2x1,d3x1]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,z0x0,z0x1,d0x0,d1x0,d1x1,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,d1x1,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases jetCost with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,av,ez,ezr,erz,z0x0,z0x1,d0x0,d2x1,d3x1]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,z0x0,z0x1,d0x0,d1x0,d1x1,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
  ·rcases jetCost with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,um,ut,uv,uk,ez,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.pay.pos,um,ut,uv,uk,ez,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,um,ut,uv,uk,ez,kwz,z0x1,d0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,uk,cm,hg,ie,jetCost,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,jetCost,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,gr,jetCost,z0x0,z0x1]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,um,ut,uv,cm,hg,ef,gr,jetCost,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,gr,hw,jetCost,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,gr,hw,jetCost,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[JSpec72,zSpec72] at eqn3
   have jlz : L<0 ∨ (2*256≤L ∧ L<4*256) ∨ 6*256≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,hL,hX,wax1,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,d1x0,d3x0,d4x1,d4x2,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,d1x0,d3x0,d4x1,d4x2,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,d1x0,d3x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,d0x0,d3x1,d3x2,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,d2x0,d3x1,d3x2,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,d2x0,d3x1,d4x2,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,d2x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,d0x0,d3x1,d3x2,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,d2x0,d3x1,d3x2,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,d2x0,d3x1,d3x2,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,d2x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,d0x0,d3x0,d3x1,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,d2x0,d3x0,d3x1,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,d2x0,d3x0,d3x1,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,d2x0,d3x0,d3x1,d4x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,hL,hX,wax0,wax1,d2x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d4x1,d4x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d4x1,d4x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d3x1,d3x2,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d3x1,d3x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d3x1,d4x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d3x1,d3x2,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d3x1,d3x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d3x1,d3x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d3x0,d3x1,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d3x0,d3x1,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d3x0,d3x1,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d3x0,d3x1,d4x2]
     ·rcases nu with d2x0|d2x0
      ·rcases jlz with d3x0|⟨d3x0,d3x1⟩|d3x0
       ·linarith only[hL,d3x0]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,hX,wax1,d1x0,d3x0,d4x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d1x0,d3x0,d4x0,d5x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d1x0,d3x0,d4x0,d5x2,d5x3]
         ·linarith only[d3x1,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,d0x0,d3x0,d4x2,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d2x0,d3x0,d4x2,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d2x0,d3x0,d5x2,d5x3]
         ·linarith only[d3x1,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,d0x0,d3x0,d4x2,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d2x0,d3x0,d4x2,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d2x0,d3x0,d4x2,d5x3]
         ·linarith only[d3x1,d5x0]
        ·linarith only[d3x1,d4x0]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,hX,wax1,d1x0,d3x0,d4x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d1x0,d3x0,d4x0,d5x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d1x0,d3x0,d4x0,d5x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d1x0,d3x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,d0x0,d3x0,d4x2,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d2x0,d3x0,d4x2,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d2x0,d3x0,d5x2,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,d2x0,d3x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,d0x0,d3x0,d4x2,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d2x0,d3x0,d4x2,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d2x0,d3x0,d4x2,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax1,d2x0,d3x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,d0x0,d3x0,d4x1,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,d2x0,d3x0,d4x1,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,d2x0,d3x0,d4x1,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,d2x0,d3x0,d4x1,d5x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,hL,hX,wax1,d1x0,d3x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d1x0,d3x0,d4x1,d4x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d1x0,d3x0,d4x1,d4x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d1x0,d3x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d3x1,d3x2,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d3x1,d3x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d3x1,d4x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d3x1,d3x2,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d3x1,d3x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d3x1,d3x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d3x0,d3x1,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d3x0,d3x1,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d3x0,d3x1,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d2x0,d3x0,d3x1,d4x2]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases jlz with d4x0|⟨d4x0,d4x1⟩|d4x0
        ·linarith only[hL,d4x0]
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,hX,wax1,d0x0,d4x0,d6x0,d6x1]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,d2x0,d4x0,d5x0,d6x2,d6x3]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,d2x0,d4x0,d5x0,d6x2,d6x3]
          ·linarith only[d4x1,d6x0]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d0x0,d4x0,d5x2,d6x0,d6x1]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d5x2,d6x3]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d6x2,d6x3]
          ·linarith only[d4x1,d6x0]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d0x0,d4x0,d5x2,d6x0,d6x1]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d5x2,d6x3]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d5x2,d6x3]
          ·linarith only[d4x1,d6x0]
         ·linarith only[d4x1,d5x0]
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,hX,wax1,d0x0,d4x0,d6x0,d6x1]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,d2x0,d4x0,d5x0,d6x2,d6x3]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,d2x0,d4x0,d5x0,d6x2,d6x3]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,d2x0,d4x0,d5x0,d6x1,d6x2]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d0x0,d4x0,d5x2,d6x0,d6x1]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d5x2,d6x3]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d6x2,d6x3]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d6x1,d6x2]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d0x0,d4x0,d5x2,d6x0,d6x1]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d5x2,d6x3]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d5x2,d6x3]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d6x1,d6x2]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d0x0,d4x0,d5x1,d6x0,d6x1]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d5x1,d6x3]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax1,d3x0,d4x0,d5x1,d6x3]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax1,d3x0,d4x0,d5x1,d6x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,hL,hX,wax1,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d5x1,d5x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d5x1,d5x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d0x0,d4x1,d4x2,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d4x1,d4x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d4x1,d5x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d0x0,d4x1,d4x2,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d4x1,d4x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d4x1,d4x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d0x0,d4x0,d4x1,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d4x0,d4x1,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d4x0,d4x1,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d4x0,d4x1,d5x2]
      ·rcases nu with d3x0|d3x0
       ·rcases jlz with d4x0|⟨d4x0,d4x1⟩|d4x0
        ·linarith only[hL,d4x0]
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,hX,wax1,d0x0,d4x0,d6x0,d6x1]
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d2x0,d4x0,d5x0,d6x2,d6x3]
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d2x0,d4x0,d5x0,d6x2,d6x3]
          ·linarith only[d4x1,d6x0]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d0x0,d4x0,d5x2,d6x0,d6x1]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d5x2,d6x3]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d6x2,d6x3]
          ·linarith only[d4x1,d6x0]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d0x0,d4x0,d5x2,d6x0,d6x1]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d5x2,d6x3]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d5x2,d6x3]
          ·linarith only[d4x1,d6x0]
         ·linarith only[d4x1,d5x0]
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,hX,wax1,d0x0,d4x0,d6x0,d6x1]
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d2x0,d4x0,d5x0,d6x2,d6x3]
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d2x0,d4x0,d5x0,d6x2,d6x3]
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d2x0,d4x0,d5x0,d6x1,d6x2]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d0x0,d4x0,d5x2,d6x0,d6x1]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d5x2,d6x3]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d6x2,d6x3]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d6x1,d6x2]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d0x0,d4x0,d5x2,d6x0,d6x1]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d5x2,d6x3]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d5x2,d6x3]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d6x1,d6x2]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d0x0,d4x0,d5x1,d6x0,d6x1]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d5x1,d6x3]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d5x1,d6x3]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d3x0,d4x0,d5x1,d6x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,hL,hX,wax1,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d2x0,d4x0,d5x1,d5x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d2x0,d4x0,d5x1,d5x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d2x0,d4x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d0x0,d4x1,d4x2,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d4x1,d4x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d4x1,d5x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d0x0,d4x1,d4x2,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d4x1,d4x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d4x1,d4x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d0x0,d4x0,d4x1,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d4x0,d4x1,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d4x0,d4x1,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d3x0,d4x0,d4x1,d5x2]
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,d1x0,d3x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,d1x0,d3x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,d1x0,d3x0,d4x1,d5x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d1x0,d3x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d1x0,d3x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d1x0,d3x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d1x0,d3x0,d4x1,d5x2]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d1x0,d3x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,d1x0,d3x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,d1x0,d3x0,d4x1,d5x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d1x0,d3x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d1x0,d3x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,d1x0,d3x0,d4x1,d5x2]
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax3,d1x0,d3x0,d4x2,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d1x0,d3x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax3,d1x0,d3x0,d4x2,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d1x0,d3x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax3,d0x0,d3x2,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax3,d0x0,d3x2,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax3,d2x0,d3x2,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d2x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d0x0,d3x0,d3x1,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d0x0,d3x0,d3x1,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d2x0,d3x0,d3x1,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d2x0,d3x0,d3x1,d4x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax3,d1x0,d3x0,d4x2,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d1x0,d3x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,wax3,d2x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax3,d2x0,d4x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d2x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax3,d0x0,d3x2,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax3,d2x0,d3x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax3,d2x0,d3x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d2x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d0x0,d3x0,d3x1,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d2x0,d3x0,d3x1,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d2x0,d3x0,d3x1,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d2x0,d3x0,d3x1,d4x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax3,d1x0,d3x0,d4x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d1x0,d3x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax3,d1x0,d3x0,d4x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d1x0,d3x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax3,d0x0,d3x2,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax3,d0x0,d3x2,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,wax3,d2x0,d3x2,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d2x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d0x0,d3x0,d3x1,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d0x0,d3x0,d3x1,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d2x0,d3x0,d3x1,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d2x0,d3x0,d3x1,d4x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax3,d1x0,d3x0,d4x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d1x0,d3x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax3,d1x0,d3x0,d4x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d1x0,d3x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax3,d0x0,d3x2,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax3,d2x0,d3x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax3,d2x0,d3x2,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d2x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax3,d0x0,d3x0,d3x1,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d2x0,d3x0,d3x1,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d2x0,d3x0,d3x1,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d2x0,d3x0,d3x1,d4x2]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d2x0,d4x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax3,d2x0,d4x0,d5x2,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax3,d2x0,d4x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax3,d2x0,d4x0,d5x2,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax3,d2x0,d4x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax3,d0x0,d4x2,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax3,d0x0,d4x2,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,wax3,d3x0,d4x2,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax3,d3x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d0x0,d4x0,d4x1,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d0x0,d4x0,d4x1,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d3x0,d4x0,d4x1,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d3x0,d4x0,d4x1,d5x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d2x0,d4x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax3,d2x0,d4x0,d5x2,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax3,d2x0,d4x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax3,d3x0,d5x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d3x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax3,d0x0,d4x2,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax3,d0x0,d4x2,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax3,d3x0,d4x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d3x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d0x0,d4x0,d4x1,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d0x0,d4x0,d4x1,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d3x0,d4x0,d4x1,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d3x0,d4x0,d4x1,d5x2]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d2x0,d4x0,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax3,d2x0,d4x0,d5x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d2x0,d4x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax3,d2x0,d4x0,d5x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d2x0,d4x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax3,d0x0,d4x2,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax3,d0x0,d4x2,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,wax3,d3x0,d4x2,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax3,d3x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d0x0,d4x0,d4x1,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d0x0,d4x0,d4x1,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax3,d3x0,d4x0,d4x1,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax3,d3x0,d4x0,d4x1,d5x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d2x0,d4x0,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax3,d2x0,d4x0,d5x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d2x0,d4x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax3,d2x0,d4x0,d5x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d2x0,d4x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax3,d0x0,d4x2,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax3,d0x0,d4x2,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax3,d3x0,d4x2,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d3x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d0x0,d4x0,d4x1,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d0x0,d4x0,d4x1,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d3x0,d4x0,d4x1,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d3x0,d4x0,d4x1,d5x2]
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d1x0,d3x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d1x0,d3x0,d4x1,d5x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax3,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d1x0,d3x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d1x0,d3x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d1x0,d3x0,d4x1,d5x2]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax3,d1x0,d3x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d1x0,d3x0,d4x1,d5x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d1x0,d3x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d1x0,d3x0,d4x1,d5x2]
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d1x0,d3x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d1x0,d3x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d1x0,d3x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d0x0,d3x0,d3x1,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d0x0,d3x0,d3x1,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d0x0,d3x0,d3x1,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d2x0,d3x0,d3x1,d4x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax3,d1x0,d3x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d1x0,d3x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d1x0,d3x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax3,d0x0,d3x0,d3x1,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d0x0,d3x0,d3x1,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d0x0,d3x0,d3x1,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d2x0,d3x0,d3x1,d4x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d1x0,d3x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d1x0,d3x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d2x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d0x0,d3x0,d3x1,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d0x0,d3x0,d3x1,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax3,d0x0,d3x0,d3x1,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d2x0,d3x0,d3x1,d4x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d1x0,d3x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d1x0,d3x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax2,wax3,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d1x0,d3x0,d4x0,d4x1,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax3,d0x0,d3x0,d3x1,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax3,d0x0,d3x0,d3x1,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d0x0,d3x0,d3x1,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d2x0,d3x0,d3x1,d4x2]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d2x0,d4x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d2x0,d4x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax3,d2x0,d4x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d2x0,d4x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax3,d2x0,d4x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax2,wax3,d2x0,d4x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d2x0,d4x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d0x0,d4x0,d4x1,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d0x0,d4x0,d4x1,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d3x0,d4x0,d4x1,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d3x0,d4x0,d4x1,d5x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d2x0,d4x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d2x0,d4x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax3,d2x0,d4x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax1,wax2,wax3,d2x0,d4x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax3,d2x0,d4x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax2,wax3,d2x0,d4x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d2x0,d4x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d0x0,d4x0,d4x1,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d0x0,d4x0,d4x1,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,hk,g0x0,wax3,d0x0,d1x0,d4x0,d4x1,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,hk,g0x0,wax3,d0x0,d1x0,d4x0,d4x1,d5x2]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d2x0,d4x0,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d2x0,d4x0,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d2x0,d4x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d2x0,d4x0,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d2x0,d4x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,wax3,d3x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d3x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d0x0,d4x0,d4x1,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d0x0,d4x0,d4x1,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d3x0,d4x0,d4x1,d5x3]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d3x0,d4x0,d4x1,d5x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d2x0,d4x0,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d2x0,d4x0,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d2x0,d4x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d2x0,d4x0,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d2x0,d4x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,wax3,d0x0,d5x0,d5x3]
         ·rcases step53 k (41) with d6x0|d6x0
          ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hk,d0x0,d1x0,d6x0]
          ·rcases splitGap53 h.q.hp (by decide) (63) with d7x0|d7x0
           ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
            ·linarith only[h.q.hc,h.q.he.2,h.cz,h.pay.pos,ut,ie,hk,g0x0,wax1,wax2,wax3,d0x0,d1x0,d5x3,d6x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.he.2,h.cz,h.pay.pos,uv,av,ie,hk,g0x0,wax1,wax2,wax3,d0x0,d1x0,d5x3,d6x0,d7x0,d8x1]
           ·rcases step53 k (42) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,hk,g0x0,wax1,wax2,wax3,d5x3,d7x0,d8x0]
            ·rcases h.fix with d9x0|⟨d9x0,d9x1,d9x2⟩
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,ie,hk,g0x0,wax1,wax2,wax3,d5x3,d7x0,d8x0,d9x0]
             ·rcases h.cash67 with d10x0|⟨d10x0,d10x1⟩
              ·linarith only[d9x0,d10x0]
              ·rcases splitGap53 h.modT (by decide) (0) with d11x0|d11x0
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,um,av,hk,g0x0,wax1,wax2,wax3,d5x3,d7x0,d8x0,d9x1,d9x2,d11x0]
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,um,hk,g0x0,wax1,wax2,wax3,d5x3,d7x0,d8x0,d9x1,d11x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,hk,g0x0,wax3,d0x0,d1x0,d5x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d0x0,d4x0,d4x1,d5x0,d5x1]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d0x0,d4x0,d4x1,d5x0,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,hk,g0x0,wax3,d0x0,d1x0,d4x0,d4x1,d5x3]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,hk,g0x0,wax3,d0x0,d1x0,d4x0,d4x1,d5x2]
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax3,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d1x0,d3x0,d4x1,d5x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax3,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax3,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax3,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d1x0,d3x0,d4x1,d5x2]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax3,d1x0,d3x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax3,d1x0,d3x0,d4x1,d5x2]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax3,d1x0,d2x0,d4x0,d5x1,d5x2]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[hg,d1x1,d5x0]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax3,d1x0,d3x0,d4x1,d5x2]
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,lmu3,xmu3,wax1,wax2,d0x0,d4x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,lmu3,xmu3,wax1,wax2,d0x0,d4x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,lmu3,xmu3,wax1,wax2,d0x0,d4x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,lmu3,xmu3,wax1,wax2,d0x0,d4x2]
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,lmu2,xmu2,wax1,wax2,d1x0,d4x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,lmu2,xmu2,wax1,wax2,d1x0,d4x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,lmu,xmu,wax1,wax2,d2x0,d4x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d1x0,d3x0,d4x2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x1]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax0,wax1,wax2,d0x0,d4x0,d4x3]
        ·rcases jlz with d5x0|⟨d5x0,d5x1⟩|d5x0
         ·linarith only[wax0,d5x0]
         ·linarith only[wax0,d5x1]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,uk,ur,rv,g0x0,wax1,wax2,d4x2,d5x0]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,ie,hk,hL,lmu3,xmu3,g0x0,y3,y,d0x0,d2x0]
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,hk,lmu3,xmu3,xmu,g0x0,y3,y,d0x0,d2x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,hk,lmu3,xmu3,xmu2,g0x0,y3,y,d0x0,d1x0,d2x0]
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,hk,lmu3,xmu3,xmu2,g0x0,y3,y,d0x0,d1x0,d2x0]
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,hk,lmu3,lmu2,xmu2,g0x0,y3,y,d0x0,d2x0,d3x0]
      ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,hk,xmu3,lmu2,xmu2,g0x0,y3,y,d0x0,d2x0,d3x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,hk,lmu3,lmu,xmu,g0x0,y3,y,d0x0,d3x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,ie,hk,lmu3,xmu3,g0x0,y3,y,d0x0,d1x0,d3x0]
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,hk,lmu2,xmu2,g0x0,y3,y,d1x0,d2x0,d3x0]
      ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,hk,lmu2,xmu2,g0x0,y3,y,d1x0,d2x0,d3x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,hk,lmu,xmu,g0x0,y3,y,d1x0,d3x0]
      ·linarith only[h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,uk,ur,cm,rv,xmu3,g0x0,y3,y,d1x0,d1x1,d3x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have jlz : L<0 ∨ (2*256≤L ∧ L<4*256) ∨ 6*256≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,zSpec72] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases extraJ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2,d0x2]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extraJ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases step53 r (230) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d0x1,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,d0x1,d2x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,ie,high.eq,wax0,wax1,d0x1,d2x1,d2x2]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extraJ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,d0x3]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extraJ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
     ·rcases step53 k (165) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·rcases step53 i (0) with d3x0|d3x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,ut,av,hg,ie,high.eq,wax0,wax1,wax2,d0x2,d2x0,d3x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ie,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,wax2,d0x2,d2x0,d3x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax1,wax2,d0x2,d2x0,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,ie,high.eq,wax0,wax1,wax2,d0x2,d2x1,d2x2]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[d0x0,d1x0]
     ·rcases extraJ with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
      ·linarith only[wax0,d2x0]
      ·linarith only[wax0,d2x0]
      ·linarith only[wax0,d2x0]
      ·linarith only[wax0,d2x0]
      ·linarith only[wax0,d2x0]
      ·linarith only[wax0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.cz,h.pay.floor,un,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1,d2x2]
      ·linarith only[wax0,d2x0]
    ·rcases extraJ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x2]
     ·linarith only[wax0,d1x0]
    ·rcases extraJ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2]
     ·linarith only[wax0,d1x0]
    ·rcases extraJ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2]
     ·linarith only[wax0,d1x0]
    ·rcases extraJ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2]
     ·linarith only[wax0,d1x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·rcases extraJ with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.floor,un,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d1x1,d2x1]
     ·rcases extraJ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x2,d0x3,d1x1]
     ·rcases extraJ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
     ·rcases extraJ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
     ·rcases extraJ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·rcases extraJ with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.floor,un,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d1x1,d2x1]
     ·rcases extraJ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x2,d0x3,d1x1]
     ·rcases extraJ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,ut,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases extraJ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases extraJ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,la,high.eq,g0x0,g0x1,y,y3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,la,high.eq,g0x0,g0x1,y,y3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,la,high.eq,g0x0,g0x1,y,y3]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

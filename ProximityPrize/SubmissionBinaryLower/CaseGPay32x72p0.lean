import ProximityPrize.SubmissionBinaryLower.PriceLive1x93q0N70
import ProximityPrize.SubmissionBinaryLower.PriceLive1x89q3N70
import ProximityPrize.SubmissionBinaryLower.PriceLive1x80q0N70
import ProximityPrize.SubmissionBinaryLower.PriceLive1x105q0N70
import ProximityPrize.SubmissionBinaryLower.AffineLocal1x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.LocalG32At32x65
import ProximityPrize.SubmissionBinaryLower.PointG32Aux63
import ProximityPrize.SubmissionBinaryLower.PointG32Psi63
import ProximityPrize.SubmissionBinaryLower.PointG32Skip63
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG32y60
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem pay71PriceCaseG32y60x102q0:MixRules62 .psi 32 ⟨28032529409,21392090487,-29999997000,6489782725,17647609610,-24137376335,-4641297136,0,911403346,27961902516,650315724,776771406,-9891485494,100,1079450622,0,350945083⟩ 402530543:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,d0x3,d0x4]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d2x0,d3x0]
      ·rcases splitGap53 h.modT (by decide) (17) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,ezr,erz,az,z0x0,z0x1,d0x1,d1x0,d3x1,d4x0]
       ·rcases step53 w (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pos,av,ez,ezr,z0x0,z0x1,d0x1,d1x0,d3x1,d5x0]
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,ez,erz,z0x0,z0x1,d0x1,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,ezr,erz,az,z0x0,z0x1,d0x1,d1x0,d4x0,d6x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.limit,h.pay.pos,ut,ez,z0x0,z0x1,d0x1,d1x0,d2x0,d2x1]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d2x0,d3x0]
      ·linarith only[d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d2x2,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pos,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x2,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d2x0,d3x0]
      ·linarith only[d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,z0x0,z0x1,d0x1,d1x0,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x1,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,z0x0,z0x1,d0x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d2x2,d2x3]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d2x0,d3x0]
      ·linarith only[d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,z0x0,z0x1,d0x1,d1x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,z0x0,z0x1,d0x1,d1x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d0x1,d2x0,d2x3,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,z0x0,z0x1,d0x1,d1x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,z0x0,z0x1,d0x1,d1x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d2x0,d3x0]
      ·linarith only[d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,z0x0,z0x1,d0x1,d1x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,z0x0,z0x1,d0x1,d1x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d0x1,d2x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,z0x0,z0x1,d0x1,d1x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d0x1,d2x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,z0x0,z0x1,d0x1,d1x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases splitGap53 h.modT (by decide) (17) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,az,z0x0,z0x1,d0x1,d2x1,d3x0]
      ·rcases step53 w (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,un,ezr,erz,z0x0,z0x1,d0x1,d3x0,d4x0]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,ez,erz,z0x0,z0x1,d0x1,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.floor,ezr,erz,az,z0x0,z0x1,d0x1,d3x0,d5x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,ezr,erz,az,z0x0,z0x1,d0x1,d1x0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,z0x0,z0x1,d0x1,d1x0,d2x1]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d2x0,d3x0]
      ·linarith only[d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d2x2,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pos,ut,erz,z0x0,z0x1,d0x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x2,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d2x0,d3x0]
      ·linarith only[d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x1,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x1,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,z0x0,z0x1,d0x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d2x2,d2x3]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d2x0,d3x0]
      ·linarith only[d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x1,d3x0,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d0x1,d2x0,d2x3,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,z0x0,z0x1,d0x1,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,z0x0,z0x1,d0x1,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d2x0,d3x0]
      ·linarith only[d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,z0x0,z0x1,d0x1,d2x3,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,z0x0,z0x1,d0x1,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d0x1,d2x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,z0x0,z0x1,d0x1,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d2x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d2x0,d4x0]
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.pay.pos,ezr,erz,z0x0,z0x1,d0x1,d0x2,d1x0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.so,h.limit,h.pay.pos,ut,ez,z0x0,z0x1,d0x1,d0x2,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.limit,h.pay.pos,ut,ez,erz,z0x0,z0x1,d0x1,d0x2,d2x0,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x1,d0x2,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ut,ez,erz,z0x0,z0x1,d0x1,d0x2,d2x0,d2x2,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,z0x0,z0x1,d0x1,d0x2,d1x0,d2x0,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,ezr,z0x0,z0x1,d0x1,d0x2,d1x0,d2x0,d2x3]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.pay.pos,h.pay.floor,ezr,erz,z0x0,z0x1,d0x1,d0x2,d2x1]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,ez,ezr,erz,az,z0x0,z0x1,d0x1,d0x2,d1x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.limit,h.pay.pole.1,ut,ez,ezr,z0x0,z0x1,d0x1,d0x2,d1x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.limit,h.pay.pos,ut,ez,erz,z0x0,z0x1,d0x1,d0x2,d2x0,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x1,d0x2,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ut,ez,erz,z0x0,z0x1,d0x1,d0x2,d2x0,d2x2,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.bi,h.limit,re,ut,ez,ezr,erz,z0x0,z0x1,d0x1,d0x2,d1x0,d2x0,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.bi,h.limit,h.pay.pole.1,re,ut,ez,ezr,erz,z0x0,z0x1,d0x1,d0x2,d1x0,d2x3]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,erz,az,z0x0,z0x1,d0x1,d1x0,d2x0]
     ·linarith only[d1x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,z0x0,z0x1,d0x1,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d2x0,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,z0x1,d0x1,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d3x2,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,z0x0,z0x1,d0x1,d2x0,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,z0x0,z0x1,d0x1,d2x0,d3x3]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,d0x1,d2x1]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases mix with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,rb,erz,az,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,d1x1,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x1,d0x0,d0x1]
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
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,uk,cm,hg,ie,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,z0x1,d0x0,d1x0,d1x2]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x2]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,z0x0,z0x1,d1x2,d2x0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d1x2,d2x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d0x0,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,ie,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,ie,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,ie,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d0x0,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x1]
   ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,her,z0x0,z0x2,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,z0x2,d0x0,d0x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x1]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,z0x0,z0x2,d0x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x1]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,z0x0,z0x1,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,hL,wax0,wax1,d1x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,hL,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,hL,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x0,d2x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax3,d1x0,d2x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax3,d1x0,d2x0,d2x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,av,hg,ie,hs,lmu2,wax0,wax3,d0x0,d1x0,d2x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax3,d1x0,d2x0,d2x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ur,hs,rv,lmu2,g0x0,wax2,d0x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ur,hs,rv,lmu2,g0x0,wax2,d0x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,av,hg,ie,hs,lmu,wax0,wax2,d0x0,d1x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ur,hs,rv,lmu,g0x0,wax2,d1x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,hs,rv,g0x0,wax0,wax2,d2x2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ur,cm,ie,hs,lmu2,g0x0,y2,y,d0x0,d1x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ur,cm,ie,hs,lmu,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,ur,cm,ie,hs,rv,lmu2,g0x0,y2,y,d0x0,d1x0]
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2,d0x2]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (14) with d1x0|d1x0
     ·rcases step53 r (28) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·linarith only[h.q.hc,h.q.hL,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,la,high.eq,wax0,wax1,d0x1,d1x0,d2x0,d3x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d1x0,d3x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,d0x1,d1x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,wax3,d0x3]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases step53 r (22) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax2,d0x2,d1x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax2,d0x2,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax2,d0x2,d2x0,d3x1,d3x2]
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·linarith only[h.q.he.2,hg,high.eq,wax0,d2x1,d2x3,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax2,d0x2,d2x0,d2x1,d2x5,d3x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[d1x0,d3x0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pos,un,av,hg,high.eq,high.w2,wax0,wax1,wax2,d0x2,d3x1,d4x0]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases splitGap53 h.modT (by decide) (10) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x0,d3x1,d4x0,d5x0,d6x0]
          ·rcases step53 k (26) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d3x1,d4x0,d5x0,d7x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x0,d3x1,d4x0,d5x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
          ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pos,um,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x0,d3x1,d5x2,d6x0]
          ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d2x0,d3x1,d6x0]
      ·linarith only[d1x0,d2x4]
     ·rcases step53 p (53) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x3,d2x0]
      ·rcases step53 e (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x3,d3x0]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·linarith only[h.q.hc,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x2,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2,d1x3,d4x0,d4x1,d4x5]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x3]
    ·linarith only[wax0,d0x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d1x1,d2x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d0x2,d0x3,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x0,d2x1]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d1x1,d2x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x1,d0x2,d0x3,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x0,d2x1]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d1x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
       ·linarith only[h.q.hL,h.q.ha,h.bi,h.cz,h.pay.pos,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d2x0,d3x1,d4x0]
       ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,av,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d2x0,d3x1,d4x0]
     ·linarith only[d1x0,d2x4]
    ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d2x0]
     ·rcases step53 r (42) with d3x0|d3x0
      ·linarith only[h.q.ha,high.eq,g0x0,d1x1,d2x0,d3x0]
      ·linarith only[h.q.hL,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x2,d1x3,d3x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,ut,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x1]
   ·linarith only[h.q.hL,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,high.w2,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem pay71PriceCaseG32y60x44q0:Rules53 .g 32 ⟨3042049818,2657061153,-2556555489,916938091,1175308079,-2092230170,-573584606,0,40516876,1326370706,0,6000,-613732856,100,55980389,0,43313034⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,re,ut,ezr,erz,z0x0,z0x1,z0x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,re,ut,ur,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,uk,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,ut,uv,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,uk,cm,hg,z0x1,d0x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,um,ut,uv,cm,hg,z0x0,z0x1,d1x0]
    ·rcases step53 k (14) with d2x0|d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,z0x0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,cm,hg,z0x0,z0x1,d1x0,d3x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,av,cm,hg,z0x0,z0x1,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,cm,hg,z0x0,z0x1,d1x0,d3x0,d3x1,d3x5]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,um,ut,uv,cm,gr,z0x0,z0x1,d0x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uv,cm,ef,gr,her,z0x0,z0x2,d0x1]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,z0x2,d0x0]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,ut,uv,cm,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,ut,uv,cm,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,hk,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,um,ut,uv,hg,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,um,ut,uv,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,um,ut,uv,hg,hk,wax0,wax1,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,re,ut,ur,ue,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,cm,hk,hL,lmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uv,ue,cm,hs,rv,lmu,g0x0,y,d0x0]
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
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (29) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hg,high.eq,wax0,wax1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hg,high.eq,wax0,wax2,d0x1,d0x2]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,av,lm,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[d1x0,d3x0]
       ·rcases step53 r (21) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,av,hg,lm,high.w2,wax0,wax1,wax2,d2x0,d4x0]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d2x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,um,lm,high.w5,g0x0,wax0,wax1,wax2,d0x0,d2x0,d5x2]
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,hg,lm,wax0,wax1,wax2,d1x0,d1x2,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x2,d2x0]
     ·rcases step53 r (21) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.ha,hg,lm,d0x0,d1x1,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,av,lm,high.w5,g0x0,wax0,y7,d0x0,d1x0,d2x0]
       ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
        ·linarith only[d1x0,d3x0]
        ·rcases step53 r (21) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,av,hg,lm,high.w2,wax0,y7,d2x0,d4x0]
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d0x0,d2x0,d4x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,um,lm,high.w5,g0x0,wax0,y7,d0x0,d2x0,d5x2]
      ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,hg,lm,wax0,y7,d1x0,d1x2,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,y7,d0x0,d1x0,d1x1,d1x2,d2x0]
      ·rcases step53 r (21) with d2x0|d2x0
       ·linarith only[h.q.he.2,h.q.ha,hg,lm,d0x0,d1x1,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d1x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d0x5]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases hb2 g0x0 with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,la,high.eq,g0x0,g0x1,y,d1x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,la,high.eq,g0x0,g0x1,y,d1x0,d2x0,d2x1]
     ·rcases h.mains60 high with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·linarith only[d1x0,d3x0,d4x0]
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d3x0,d5x0]
        ·rcases step53 k (45) with d6x0|d6x0
         ·linarith only[h.q.hL,h.q.ha,h.bi,h.cz,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d2x0,d4x0,d6x0]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d4x0,d6x0]
      ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d3x2]
      ·rcases step53 k (45) with d4x0|d4x0
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,d0x0,d2x0,d3x1,d4x0]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d4x0]
      ·linarith only[h.q.hL,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d3x1]
      ·linarith only[h.q.hL,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d3x1]
    ·rcases hb2 g0x0 with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,high.eq,g0x0,g0x1,y,d1x1,d1x2,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,high.eq,g0x0,g0x1,y,d1x1,d1x2,d2x0,d2x1]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,um,lm,high.w5,g0x0,g0x1,y,d0x0,d1x1,d1x2,d2x0]
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,la,high.eq,g0x0,g0x1,y,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d3x0]
      ·linarith only[h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,lm,g0x0,g0x1,y,d0x0,d0x1,d1x0,d2x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,high.eq,g0x0,g0x1,y,d0x0,d0x1,d2x1,d2x2]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d1x0,d1x1,d1x5]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
theorem pay71Shared32x56072:Rules53 .g 32 ⟨608215414,1844367135,-1220481922,216390695,393867767,-610242461,-142633130,0,31894997,1031540051,8038600,5000000006000,-224666588,100,26374673,6218932,11168567⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x2,z0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,re,av,ezr,erz,z0x0,z0x1,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pos,h.pay.pole.1,ut,ez,z0x0,z0x1,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,z0x0,z0x1,d2x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x0,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x0,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x0,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x0,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d0x0,d1x2,d1x3,d2x0,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.he.1,h.q.hv.2,z0x0,d0x0,d1x2,d2x0,vr,vw]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,ez,ezr,erz,z0x0,z0x1,d1x2,d1x3]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x0,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x0,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x0,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x0,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d0x0,d1x2,d1x3,d2x0,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.he.1,h.q.hv.2,z0x0,d0x0,d1x2,d2x0,vr,vw]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x0,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x0,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x0,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x0,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d0x0,d1x2,d1x3,d2x0,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.he.1,h.q.hv.2,z0x0,d0x0,d1x2,d2x0,vr,vw]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,re,av,ezr,erz,z0x0,z0x1,d0x0,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,re,av,ezr,erz,z0x0,z0x1,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,z0x0,z0x1,d2x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d4x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0,d5x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d1x2,d2x0,d3x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d1x2,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d1x2,d2x0,d3x0,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,z0x0,z0x1,d1x3,d2x0,d2x1,d2x5,ve,vr,vw]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,ez,ezr,erz,z0x0,z0x1,d1x2,d1x3]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,ez,erz,z0x0,z0x1,d2x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d2x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d2x0,d3x0,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,ez,erz,z0x0,z0x1,d2x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d2x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d2x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,ez,erz,z0x0,z0x1,d2x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d2x0,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,z0x0,z0x1,d1x3,d2x0,d2x1,d2x5,ve,vr,vw]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,ez,erz,z0x0,z0x1,d2x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d2x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,ez,erz,z0x0,z0x1,d2x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d2x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d2x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,d1x3,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,ez,erz,z0x0,z0x1,d2x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,z0x0,z0x1,d2x0,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,z0x0,z0x1,d1x3,d2x0,d2x1,d2x5,ve,vr,vw]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,rb,ez,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,rb,ez,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,ie,z0x0,z0x1,d0x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,z0x0,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,ie,z0x0,z0x1,d0x0,d1x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,gr,z0x0,z0x1,d0x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,gr,her,z0x0,z0x2,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,z0x2,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,ie,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hs,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,ie,hs,hL,hX,lmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,hs,rv,lmu,xmu,g0x0,y,d0x0]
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
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases step53 r (28) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.cz,h.pay.pos,un,ut,hg,la,high.eq,wax0,wax1,d0x0,d1x0,d2x0]
      ·linarith only[h.q.he.2,hg,high.eq,wax0,d0x0,d2x1,d2x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,g0x0,wax0,wax1,d0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,un,ut,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·rcases step53 w (42) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,g0x0,wax0,wax1,wax2,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·linarith only[h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x5,d2x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1]
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,yn,ya,ie,high.w2,g0x0,wax0,wax1,wax2,d0x3,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 p (79) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x3,d1x0,d2x0,d2x1,d2x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3,d1x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,high.eq,high.w2,g0x0,wax0,y7,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax0,y7,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x3]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,high.eq,high.w2,g0x0,wax1,ge8,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax1,ge8,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x1,d0x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,ie,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,ie,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x1,d1x3]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x1,d1x3,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,ie,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,ie,la,high.eq,high.w2,g0x0,g0x1,y,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,ie,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option Elab.async false

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payCase72x32x130r3:MixRules62 .psi 32 ⟨30438450427,30438450427,-32104143378,7166552869,19053318788,-26219871258,-5273189846,0,1453037005,40000000120,689006442,990446953,-10741994980,10,1165195095,0,0⟩ 1013535800:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,d0x3,d0x4]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.cz,h.pay.pos,ezr,erz,z0x0,d0x1,d1x0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pos,ut,ez,z0x0,d0x1,d1x0,d2x0,d2x1]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d2x0,d3x0]
      ·linarith only[d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d2x0,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d2x0,d2x2,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d3x0]
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·linarith only[d2x0,d3x0]
      ·linarith only[d2x1,d3x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d2x0,d5x0]
        ·linarith only[d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,d0x1,d1x0,d2x3,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d2x0,d2x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d2x0,d5x0]
        ·linarith only[d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,d0x1,d1x0,d2x3,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d2x0,d2x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d2x0,d2x3,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d2x0,d5x0]
        ·linarith only[d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,d0x1,d1x0,d2x3,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d2x0,d2x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d2x0,d5x0]
        ·linarith only[d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,d0x1,d1x0,d2x3,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d2x0,d2x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.cz,ut,ez,erz,z0x0,d0x1,d1x0,d2x0,d2x2,d2x3,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,z0x0,d0x1,d2x0,d2x2,d2x3]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d2x0,d3x0]
      ·linarith only[d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.pay.pole.1,re,un,ezr,z0x0,d0x1,d1x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d0x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d0x1,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d0x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d0x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.pay.pole.1,re,un,ezr,z0x0,d0x1,d1x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,z0x0,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,z0x0,d0x1,d2x0,d2x3,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.pay.pole.1,re,un,ezr,z0x0,d0x1,d1x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,z0x0,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.pay.pole.1,re,un,ezr,z0x0,d0x1,d1x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·linarith only[d2x0,d3x0]
      ·linarith only[d2x1,d3x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d2x0,d5x0]
        ·linarith only[d2x1,d5x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·linarith only[d2x0,d6x0]
         ·linarith only[d2x1,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d1x0,d2x0,d2x3,d3x0,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d3x0,d4x0,d6x0,d6x1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,z0x0,d0x1,d2x0,d2x3,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d6x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·linarith only[d2x0,d6x0]
         ·linarith only[d2x1,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d1x0,d2x0,d2x3,d3x0,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d6x1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,z0x0,d0x1,d2x0,d2x3,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d6x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,z0x0,d0x1,d2x0,d2x3,d5x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·linarith only[d2x0,d6x0]
         ·linarith only[d2x1,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d1x0,d2x0,d2x3,d3x0,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d6x1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,z0x0,d0x1,d2x0,d2x3,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d6x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·linarith only[d2x0,d6x0]
         ·linarith only[d2x1,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d1x0,d2x0,d2x3,d3x0,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d6x1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,z0x0,d0x1,d2x0,d2x3,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d6x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[h.q.he.1,h.q.hv.2,z0x0,d1x0,d2x2,d4x0,vr,vw]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.cz,ut,ez,erz,z0x0,d0x1,d1x0,d2x0,d2x2,d2x3,d3x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.cz,h.pay.pos,h.pay.floor,ezr,erz,z0x0,d0x1,d2x1]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,av,ez,ezr,erz,az,z0x0,d0x1,d1x0,d3x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,z0x0,d0x1,d1x0,d2x1]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d2x0,d3x0]
      ·linarith only[d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d2x0,d2x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d2x0,d2x2,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d3x0]
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·linarith only[d2x0,d3x0]
      ·linarith only[d2x1,d3x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d2x0,d5x0]
        ·linarith only[d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.cz,ut,erz,hz.hw,z0x0,d0x1,d2x0,d2x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d2x0,d2x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d2x0,d5x0]
        ·linarith only[d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,ut,ezr,erz,z0x0,d0x1,d2x0,d2x3,d3x0,d4x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d2x0,d2x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d2x0,d2x3,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d2x0,d5x0]
        ·linarith only[d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,ut,ezr,erz,z0x0,d0x1,d2x0,d2x3,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d2x0,d2x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d2x0,d5x0]
        ·linarith only[d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,ut,ezr,erz,z0x0,d0x1,d2x0,d2x3,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d2x0,d2x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,d0x1,d2x3,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,z0x0,d0x1,d2x0,d2x2,d2x3]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d2x0,d3x0]
      ·linarith only[d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d2x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d0x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d0x1,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d0x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d0x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.cz,ut,ezr,erz,z0x0,d0x1,d2x0,d3x0,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,z0x0,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,z0x0,d0x1,d2x0,d2x3,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,re,ut,ezr,erz,z0x0,d0x1,d2x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,z0x0,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,re,ut,ezr,erz,z0x0,d0x1,d2x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d2x0,d3x0]
      ·linarith only[d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d2x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d0x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d0x1,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d0x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d0x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,re,ut,ezr,erz,z0x0,d0x1,d2x0,d2x3,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,z0x0,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,z0x0,d0x1,d2x0,d2x3,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,re,ut,ezr,erz,z0x0,d0x1,d2x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,z0x0,d0x1,d2x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,z0x0,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d2x0,d4x0]
       ·linarith only[d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,re,ut,ezr,erz,z0x0,d0x1,d2x0,d2x3,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d0x1,d2x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d0x1,d2x0,d2x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d2x0,d4x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.q.ha,h.pay.pos,h.pay.pole.1,h.pay.floor,re,ezr,erz,z0x0,d0x1,d0x2]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,ut,erz,az,z0x0,d0x1,d1x0,d2x0]
     ·linarith only[d1x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,z0x0,d0x1,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d0x1,d1x0,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,d0x1,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ez,erz,z0x0,d0x1,d1x0,d3x2,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,d0x1,d2x0,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,z0x0,d0x1,d2x0,d3x3]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,z0x0,d0x1,d2x1]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases mix with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,re,ut,rb,erz,hz.hw,z0x0,d0x0,d1x1]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.cz,h.pay.floor,un,ez,ezr,erz,hz.hw,z0x0,d1x1,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,d0x1,d0x2]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
     ·linarith only[h.q.hv.1,ez,kwz,d0x0,d2x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitMultiple53 hb0 (by decide) (-3) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,kwz,d0x1,d1x0,d3x0,d4x0]
       ·rcases h.zeros60 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,d0x1,d1x0,d2x0,d3x0,d4x0,d5x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,d0x1,d1x0,d2x0,d3x0,d4x0,d5x1,d6x0]
         ·rcases step53 w (0) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.cz,h.pay.pos,h.pay.pole.1,d0x1,d1x0,d2x0,d3x0,d4x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ez,d0x0,d0x1,d3x0,d7x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,d0x0,d0x1,d1x0,d3x0,d5x1,d5x2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,d0x0,d0x1,d1x0,d3x0,d5x1,d5x2,d5x3]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,d0x0,d0x1,d1x0,d3x0,d5x1,d5x2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,ez,d0x0,d0x1,d1x0,d3x0,d5x1,d5x2,d5x3]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ez,d0x0,d0x1,d3x0,d5x1,d5x2,d5x3]
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d3x1,d4x0]
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d3x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,uk,d0x0,d0x1,d1x0,d2x0,d3x0,d3x2,d5x1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,kz,kwz,d0x0,d0x1,d1x0,d1x5,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,uk,cm,hg,ie,d0x1,d1x0]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,d0x1,d1x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,z0x0,d0x2,d1x0]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,d0x2,d1x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·rcases hf with d2x0|d2x0
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,z0x0,d1x2,d2x0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,d1x2,d2x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d0x0,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,z0x0,d0x0,d1x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,z0x0,d1x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,z0x0,d1x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d0x0,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,d0x0,d1x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,d1x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,d1x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x1]
   ·linarith only[h.q.hi,h.b0,h.cz,h.pay.pos,um,ut,cm,hg,ie,ef,gr,her,z0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,d0x0,d0x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x1]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,z0x0,d0x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x1]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,z0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,hL,wax0,d1x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,d1x0,d2x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,hL,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,hs,wax0,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,hL,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,d1x0,d2x0,d2x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,hs,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,d1x0,d2x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,d1x0,d2x0,d2x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hs,lmu2,wax0,d0x0,d1x0,d2x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,d1x0,d2x0,d2x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,hs,rv,lmu2,g0x0,d0x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,hs,rv,lmu2,g0x0,d0x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hs,lmu,wax0,d0x0,d1x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,hs,rv,lmu,g0x0,d1x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ue,ie,hs,g0x0,wax0,d2x2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu2,g0x0,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,cm,ie,hs,rv,lmu2,g0x0,y2,d0x0]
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hw,high.eq,wax0,wax1,d0x2]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (14) with d1x0|d1x0
     ·rcases step53 r (28) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,d0x1,d1x0,d2x0,d3x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d1x0,d3x2]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,d0x1,d1x0,d2x0]
      ·rcases step53 r (30) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x2,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,g0x0,wax0,d0x1,d2x0,d2x1,d3x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d0x3]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases step53 r (22) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,d0x2,d1x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,d0x2,d2x0,d3x0,d4x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
        ·linarith only[h.q.he.2,hg,high.eq,wax0,d3x1,d3x3,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,d0x2,d2x0,d3x0,d3x1,d4x0]
      ·rcases step53 k (21) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,ie,high.eq,wax0,d0x2,d2x1,d2x2,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,uv,hg,high.eq,wax0,d0x2,d2x0,d2x1,d2x2,d3x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[d1x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,h.pay.pos,av,hg,lm,high.w2,wax0,wax1,d0x2,d2x1,d3x0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases splitGap53 h.modT (by decide) (10) with d5x0|d5x0
         ·rcases step53 p (18) with d6x0|d6x0
          ·rcases step53 a (1) with d7x0|d7x0
           ·linarith only[h.q.he.1,h.q.hi,un,high.eq,g0x0,wax0,d2x1,d3x0,d5x0,d6x0,d7x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
            ·linarith only[ay,d7x0,d8x0]
            ·rcases step53 k (26) with d9x0|d9x0
             ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,d2x1,d5x0,d6x0,d9x0]
             ·linarith only[h.q.hc,h.q.hi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,d0x2,d2x1,d4x0,d5x0,d6x0,d9x0]
          ·rcases step53 k (26) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hv.1,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,d0x2,d2x1,d3x0,d4x0,d5x0,d7x0]
           ·linarith only[h.q.hc,h.q.hi,h.cz,ie,high.eq,high.w2,g0x0,wax0,wax1,d0x2,d2x1,d3x0,d4x0,d5x0,d7x0]
         ·rcases step53 k (26) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hv.1,h.cz,h.pay.pos,ie,high.eq,high.w5,g0x0,wax0,wax1,d0x2,d2x1,d3x0,d4x0,d6x0]
          ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
           ·rcases step53 T (46) with d8x0|d8x0
            ·rcases splitGap53 h.modT (by decide) (11) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,high.eq,g0x0,wax0,wax1,d0x2,d2x1,d3x0,d4x0,d6x0,d7x0,d9x0]
             ·linarith only[un,d8x0,d9x0]
            ·rcases splitGap53 h.modT (by decide) (11) with d9x0|d9x0
             ·linarith only[d4x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,d0x2,d3x0,d4x0,d6x0,d7x0,d9x0]
           ·linarith only[un,d5x0,d7x4]
        ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
         ·linarith only[h.q.hc,h.cz,h.pay.pos,uv,ie,lm,high.eq,g0x0,wax0,wax1,d0x2,d2x1,d4x0,d4x2,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.cz,h.pay.floor,uv,ie,high.eq,high.w5,g0x0,wax0,wax1,d0x2,d2x1,d4x0,d5x0]
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·rcases step53 p (53) with d3x0|d3x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,d1x1,d1x3,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.cz,ut,hg,lm,high.w2,wax0,wax1,d0x2,d1x0,d1x2,d2x0,d3x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (79) with d4x0|d4x0
        ·linarith only[h.q.hc,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x2,d1x0,d1x1,d1x3,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x2,d1x0,d1x1,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,d0x2,d1x3,d2x0,d3x0,d3x1,d3x5]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x2,d1x0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x2,d1x0,d1x1,d1x3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x2,d1x0,d1x1,d1x3]
    ·linarith only[wax0,d0x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·linarith only[wax0,d0x0]
     ·linarith only[wax0,d0x0]
     ·linarith only[wax0,d0x0]
     ·linarith only[wax0,d0x0]
     ·linarith only[wax0,d0x0]
     ·linarith only[wax0,d0x0]
     ·linarith only[wax0,d0x0]
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
       ·linarith only[d1x0,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,d0x1,d2x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,wax0,d0x1,d1x0,d1x1,d1x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax0,d0x1,d1x0,d1x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x1,d1x0,d1x1,d1x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x1,d1x0,d1x1,d1x3]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,ge8,d1x1,d2x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.cz,ut,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x0,d2x1]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y2,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y2,d0x0,d2x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,lm,high.eq,high.w2,g0x0,g0x1,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y2,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.w2,g0x0,g0x1,y2,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.he.1,h.cz,h.pay.pole.1,h.pay.floor,un,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,la,high.eq,high.w2,g0x1,y2]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

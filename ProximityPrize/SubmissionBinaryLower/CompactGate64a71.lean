import ProximityPrize.SubmissionBinaryLower.PriceLive0x92q4N70
import ProximityPrize.SubmissionBinaryLower.PriceLive0x130q3N70
import ProximityPrize.SubmissionBinaryLower.PriceLive0x129q3N70
import ProximityPrize.SubmissionBinaryLower.PriceLive0x120q3N70
import ProximityPrize.SubmissionBinaryLower.Pay69PriceCaseG64y60N0
import ProximityPrize.SubmissionBinaryLower.Pay69PriceCaseG64y60N1
import ProximityPrize.SubmissionBinaryLower.AffineLocal0x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal2x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal3x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal4x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.LocalG64At64x65
import ProximityPrize.SubmissionBinaryLower.PointG64Aux63
import ProximityPrize.SubmissionBinaryLower.PointG64Psi63
import ProximityPrize.SubmissionBinaryLower.PointG64Skip63
import ProximityPrize.SubmissionBinaryLower.PriceSiteG64y60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem pay71PriceCaseG64y60x148q3:MixRules62 .psi 64 ⟨1564585041,1434544679,-1602427622,319345296,987828369,-1307157665,-267812325,0,59839437,2027170709,29211267,41920142,-518598570,100,49452745,0,8991655⟩ 39978116:=by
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
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,d0x3,d0x4]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,erz,az,z0x0,z0x1,d0x1,d1x0,d2x0]
     ·linarith only[d1x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x1,d2x0,d3x1]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x2,d3x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x1,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x2,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d4x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d3x1,d4x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d3x1,d5x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·linarith only[d1x0,d6x0]
         ·linarith only[d3x1,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d3x3,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·linarith only[d1x0,d6x0]
         ·linarith only[d3x1,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d5x1,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d4x0,d6x0,d6x1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d5x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·linarith only[d1x0,d6x0]
         ·linarith only[d3x1,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d4x0,d6x0,d6x1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·linarith only[d1x0,d6x0]
         ·linarith only[d3x1,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x1,d3x3,d4x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,z0x0,z0x1,d0x1,d3x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x1,d3x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x2,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d3x2,d3x3]
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·linarith only[d1x0,d6x0]
         ·linarith only[d3x1,d6x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·linarith only[d1x0,d7x0]
          ·linarith only[d3x1,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0,d7x1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·linarith only[d1x0,d7x0]
          ·linarith only[d3x1,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0,d6x1,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d7x0,d7x1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d3x3,d5x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d5x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d3x3,d5x0,d6x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·linarith only[d1x0,d7x0]
          ·linarith only[d3x1,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d5x0,d7x1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d3x3,d5x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d5x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·linarith only[d1x0,d7x0]
          ·linarith only[d3x1,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0,d7x1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x1,d0x0,d0x1,d3x3,d4x0,d5x0,d5x1,d5x5,ve,vr]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,z0x0,z0x1,d0x1,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,z0x0,z0x1,d0x1,d4x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,av,ezr,z0x0,z0x1,d0x1,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,z0x0,z0x1,d0x1,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,z0x0,z0x1,d0x1,d4x0,d5x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d3x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x1,d5x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d3x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d3x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,d0x1,d2x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,rb,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases mix with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,ut,uv,rb,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d0x0,d1x1,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x1,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,z0x0,z0x1,d0x0,d1x1,d2x2,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,rb,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x1,d2x3]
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
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d1x1,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
   ·rcases mix with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,av,ez,ezr,erz,hz.hw,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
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
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,cm,hg,ie,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,z0x1,d0x0,d1x0,d1x2]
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
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,z0x0,z0x1,d1x2,d2x0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d1x2,d2x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d0x0,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2]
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
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[z0x0,d0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x1]
    ·linarith only[h.q.hi,h.b0,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,ef,gr,z0x0,z0x2,d0x1,d1x2]
    ·linarith only[d0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[d0x0,d1x1]
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,z0x2,d0x0,d1x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x1]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,z0x0,z0x2,d0x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x1]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,z0x0,z0x1,d0x1]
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
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,hL,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,hL,wax0,wax1,d1x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x0,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,hL,wax1,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax1,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,hL,wax1,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,d2x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax1,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax3,d1x0,d2x0,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax1,wax3,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax3,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax1,wax3,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax3,d2x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax3,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax3,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax3,d1x0,d2x0,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax1,wax3,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax3,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,hs,g0x0,wax1,wax3,d0x0,d1x0,d3x3]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,hs,g0x0,wax3,d0x0,d1x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax3,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax3,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,uk,ur,hs,rv,lmu2,g0x0,wax2,d0x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,uk,ur,hs,rv,lmu2,g0x0,wax2,d0x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,uk,ur,hs,rv,lmu,g0x0,wax2,d1x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ie,hs,g0x0,wax0,wax2,d2x2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,lmu2,lmu,g0x0,y2,y,d0x0,d1x0]
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,hs,lmu,g0x0,y2,y,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,ie,hs,lmu2,g0x0,y2,y,d0x0,d1x0,d2x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ur,cm,ie,hs,lmu,g0x0,y2,y,d0x0,d2x0]
     ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,ie,hs,g0x0,y2,y,d0x0,d1x0,d2x0]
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
    ·rcases step53 r (57) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1,d0x1,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 k (35) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,d0x1,d2x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,d0x1,d2x1,d2x2]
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
    ·rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
     ·rcases step53 r (44) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·linarith only[h.q.hc,h.q.hL,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,la,high.eq,wax0,wax2,d0x2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d1x0,d3x2]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,d0x2,d1x0,d2x0]
      ·rcases step53 r (46) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x2,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,g0x0,wax0,wax2,d0x2,d2x0,d2x1,d3x0]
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
      ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
       ·rcases splitGap53 h.modT (by decide) (23) with d4x0|d4x0
        ·rcases step53 r (42) with d5x0|d5x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d5x0]
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases step53 a (0) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,high.eq,g0x0,wax1,wax2,d0x0,d0x2,d2x1,d3x0,d4x0,d5x0,d6x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d3x0,d4x0,d5x0,d6x0,d7x0,d8x0]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d3x0,d7x2]
          ·linarith only[d1x0,d6x4]
        ·rcases step53 r (42) with d5x0|d5x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d5x0]
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases step53 T (99) with d8x0|d8x0
            ·rcases splitGap53 h.modT (by decide) (24) with d9x0|d9x0
             ·rcases step53 p (30) with d10x0|d10x0
              ·rcases step53 b (0) with d11x0|d11x0
               ·rcases step53 i (0) with d12x0|d12x0
                ·linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,d3x0,d5x0,d10x0,d12x0]
                ·linarith only[h.q.hc,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d5x0,d6x0,d7x0,d9x0,d11x0,d12x0]
               ·rcases step53 p (27) with d12x0|d12x0
                ·linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,d2x1,d3x0,d5x0,d9x0,d12x0]
                ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d3x0,d4x0,d5x0,d6x0,d7x0,d11x0,d12x0]
              ·rcases step53 b (0) with d11x0|d11x0
               ·rcases step53 i (0) with d12x0|d12x0
                ·rcases step53 k (53) with d13x0|d13x0
                 ·linarith only[lm,high.eq,g0x0,wax0,d3x0,d5x0,d12x0,d13x0]
                 ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.cz,h.pay.floor,g0x0,wax1,wax2,d0x0,d0x2,d3x0,d4x0,d5x0,d6x0,d7x0,d11x0,d13x0]
                ·linarith only[h.q.hc,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d4x0,d5x0,d6x0,d7x0,d10x0,d11x0,d12x0]
               ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d3x0,d4x0,d5x0,d6x0,d7x0,d10x0,d11x0]
             ·linarith only[un,d8x0,d9x0]
            ·rcases step53 k (52) with d9x0|d9x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d9x0]
             ·rcases step53 p (27) with d10x0|d10x0
              ·rcases step53 b (0) with d11x0|d11x0
               ·rcases step53 i (0) with d12x0|d12x0
                ·linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,d3x0,d9x0,d10x0,d12x0]
                ·linarith only[h.q.hc,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d5x0,d6x0,d7x0,d9x0,d11x0,d12x0]
               ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d3x0,d5x0,d6x0,d7x0,d9x0,d11x0]
              ·rcases step53 b (0) with d11x0|d11x0
               ·rcases step53 i (0) with d12x0|d12x0
                ·linarith only[h.q.hc,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d3x0,d5x0,d6x0,d7x0,d8x0,d11x0,d12x0]
                ·linarith only[h.q.hc,h.cz,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d5x0,d6x0,d7x0,d9x0,d10x0,d11x0,d12x0]
               ·linarith only[h.q.hc,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d3x0,d5x0,d6x0,d7x0,d9x0,d10x0,d11x0]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d3x0,d7x2]
          ·linarith only[un,d4x0,d6x4]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 p (48) with d5x0|d5x0
         ·rcases step53 T (84) with d6x0|d6x0
          ·rcases step53 k (53) with d7x0|d7x0
           ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,d2x1,d5x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d2x1,d4x0,d5x0,d6x0,d7x0]
          ·rcases step53 k (53) with d7x0|d7x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
            ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d3x0,d7x0,d8x0]
            ·rcases splitGap53 h.modT (by decide) (22) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,ya,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d2x1,d4x0,d7x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,ya,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d3x0,d4x0,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d3x0,d4x0,d5x0,d7x0]
         ·rcases step53 k (53) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d2x1,d3x0,d4x0,d5x0,d6x0]
          ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ay,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d3x0,d4x0,d7x0,d8x0]
            ·rcases step53 T (91) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d3x0,d4x0,d6x0,d7x0,d9x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,d0x2,d3x0,d4x0,d6x0,d7x0,d9x0]
           ·linarith only[d1x0,d7x4]
        ·rcases step53 k (53) with d5x0|d5x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
          ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d3x0,d5x0,d6x0]
          ·rcases step53 r (44) with d7x0|d7x0
           ·linarith only[h.q.hv.1,ya,hg,ie,lm,d3x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d2x1,d5x0,d7x0]
         ·rcases step53 r (44) with d6x0|d6x0
          ·linarith only[hg,high.eq,wax0,d4x2,d5x0,d6x0]
          ·rcases splitGap53 h.q.hp (by decide) (22) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d4x0,d5x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d4x0,d5x0,d7x0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·rcases step53 r (42) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d1x1,d3x0]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 p (158) with d5x0|d5x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,d1x1,d1x3,d2x0,d5x0]
         ·rcases step53 k (53) with d6x0|d6x0
          ·linarith only[h.q.hc,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x2,d2x0,d3x0,d4x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d1x3,d2x0,d3x0,d4x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d2x0,d4x0,d4x1]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·linarith only[d1x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x3,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d2x0,d3x0,d4x3]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d2x0,d3x0,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x3,d2x0,d3x0,d3x1,d3x5]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (53) with d3x0|d3x0
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d1x1,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x2,d1x3,d2x0,d3x0]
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
       ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
        ·rcases splitGap53 h.modT (by decide) (55) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d1x1,d2x1,d3x0,d4x0]
         ·rcases step53 r (42) with d5x0|d5x0
          ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7,d1x1,d2x1,d3x0,d5x0]
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,y7,d1x1,d2x1,d3x0,d4x0]
         ·rcases step53 k (69) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,y7,d1x1,d2x1,d3x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,g0x0,eq7,y7,d1x1,d2x1,d4x0,d4x2,d5x0]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x2,d0x3,d1x1,d2x0]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1,d2x0]
       ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d2x0,d2x1]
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
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d1x1,d2x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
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
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d2x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.he.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,high.eq,high.w2,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem pay71PriceCaseG64y60x746q0:MixRules62 .skip 64 ⟨65139364,63775727,-61212909,13077904,36938096,-50000000,-16088039,0,5399506,66301602,909591,60427028,-13928056,100,0,1513831,1043618⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x2,z0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,erz,az,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,av,ezr,erz,z0x0,z0x1,d0x0,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,av,ez,ezr,erz,z0x0,z0x1,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,z0x0,z0x1,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d3x1]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d3x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x1]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,re,ut,ue,erz,z0x0,z0x1,d1x2,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,av,ezr,erz,z0x0,z0x1,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,uv,rb,ez,ezr,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x3]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x3]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,re,ut,ue,erz,z0x0,z0x1,d0x2,d0x3]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x3]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x3]
  ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,rb,ez,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,cm,hg,ie,z0x1,d0x0]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,z0x0,z0x1,d0x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,gr,her,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,gr,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,ef,gr,her,z0x0,z0x2]
  ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,hs,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hs,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hs,wax0,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,hs,wax0,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,hs,rv,g0x0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hs,hX,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hs,rv,xmu,g0x0,y,d0x0]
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
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax2]
   ·rcases step53 r (57) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,high.eq,wax0,wax1,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (35) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.b0,h.so,ie,wax0,d0x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,un,ut,g0x0,wax0,wax1,d0x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,d1x0,d1x1,d1x5]
   ·rcases splitGap53 h.q.hp (by decide) (25) with d0x0|d0x0
    ·rcases step53 k (37) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax2,wax3,d0x0,d1x0]
    ·rcases h.highCash64 high with ⟨d1x0,d1x1⟩|d1x0|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,ie,high.eq,g0x0,wax0,wax2,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,high.eq,g0x0,wax0,wax2,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,high.eq,wax0,wax2,wax3,d1x1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,ut,hg,high.eq,wax0,wax2,wax3,d1x2]
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pos,un,ut,yn,ya,hg,la,high.eq,wax0,wax1,wax2,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,g0x0,wax0,wax1,wax2,d0x0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
      ·rcases step53 r (42) with d2x0|d2x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d0x1,d2x0]
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,av,high.eq,g0x0,wax0,y7,d0x2,d0x3,d1x0,d2x0,d3x0]
        ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d1x0,d3x0,d3x1]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
        ·linarith only[d0x0,d3x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,y7,d0x3,d1x0,d2x0,d3x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,y7,d0x1,d1x0,d2x0,d3x1,d3x3]
        ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,y7,d0x1,d1x0,d2x0,d3x2,d3x3]
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,y7,d0x3,d1x0,d2x0,d2x1,d2x5]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,eq7,y7,d0x3,d1x0,d2x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x1,d0x3]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax1,ge8,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax1,ge8,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x1,d0x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,g0x0,g0x1,y,d0x0,d0x2]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,lm,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem pay71Shared64x74163:MixRules62 .psi 64 ⟨8200989720,7668656405,-8181173787,1695929472,4983229839,-6679143311,-1327955414,0,246197170,8080828429,149831501,209329420,-2663031107,100,253448289,0,11200867⟩ 258072692:=by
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
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,d0x3,d0x4]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,erz,az,z0x0,z0x1,d0x1,d1x0,d2x0]
     ·linarith only[d1x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x1,d2x0,d3x1]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x2,d3x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d0x1,d1x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x2,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d4x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d3x1,d4x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d3x1,d5x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·linarith only[d1x0,d6x0]
         ·linarith only[d3x1,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d3x3,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d0x1,d1x0,d4x0,d6x0,d6x1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·linarith only[d1x0,d6x0]
         ·linarith only[d3x1,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d5x1,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d4x0,d6x0,d6x1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d5x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·linarith only[d1x0,d6x0]
         ·linarith only[d3x1,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d4x0,d6x0,d6x1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·linarith only[d1x0,d6x0]
         ·linarith only[d3x1,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d6x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x1,d4x0,d5x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x1,d3x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x2,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d3x2,d3x3]
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·linarith only[d1x0,d6x0]
         ·linarith only[d3x1,d6x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·linarith only[d1x0,d7x0]
          ·linarith only[d3x1,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d7x0,d7x1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·linarith only[d1x0,d7x0]
          ·linarith only[d3x1,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d3x3,d6x1,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d7x0,d7x1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d3x3,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d5x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d3x3,d5x0,d6x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·linarith only[d1x0,d7x0]
          ·linarith only[d3x1,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d5x0,d7x1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d3x3,d5x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,z0x0,z0x1,d0x1,d1x0,d5x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0]
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·linarith only[d1x0,d7x0]
          ·linarith only[d3x1,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0,d7x1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x1,d1x0,d7x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x1,d0x0,d0x1,d3x3,d4x0,d5x0,d5x1,d5x5,ve,vr]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,z0x0,z0x1,d0x1,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,z0x0,z0x1,d0x1,d4x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,d0x1,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,z0x0,z0x1,d0x1,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,z0x0,z0x1,d0x1,d4x0,d5x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d3x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d3x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d3x3,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d0x1,d1x0,d5x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases splitGap53 h.modT (by decide) (34) with d3x0|d3x0
      ·rcases step53 k (15) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,av,ezr,erz,z0x0,z0x1,d0x1,d2x1,d3x0,d4x0]
       ·rcases step53 T (129) with d5x0|d5x0
        ·rcases splitGap53 h.modT (by decide) (32) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,ur,ue,erz,az,z0x0,z0x1,d0x1,d2x1,d4x0,d6x0]
         ·linarith only[un,d5x0,d6x0]
        ·rcases splitGap53 h.modT (by decide) (32) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.floor,ezr,erz,az,z0x0,z0x1,d0x1,d2x1,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.floor,re,av,ezr,erz,z0x0,z0x1,d0x1,d2x1,d4x0,d6x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,un,ezr,erz,z0x0,z0x1,d0x1,d3x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,rb,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases mix with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,ut,uv,rb,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d0x0,d1x1,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x1,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,z0x0,z0x1,d0x0,d1x1,d2x2,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,rb,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x1,d2x3]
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
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d1x1,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
   ·rcases mix with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,av,ez,ezr,erz,hz.hw,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,d0x1,d0x2]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,ut,kwz,z0x1,d0x0,d0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,av,uk,kwz,z0x1,d0x0,d0x1,d1x0,d2x0,d2x2]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,kwz,z0x1,d0x0,d0x1,d1x0,d1x5,ve]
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
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,cm,hg,ie,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,z0x0,z0x1,d0x0,d1x2]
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
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,z0x0,z0x1,d1x2,d2x0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d1x2,d2x0]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d0x0,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,z0x0,z0x1,d1x0,d2x0,d2x1,d3x2]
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
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[z0x0,d0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x1]
    ·linarith only[h.q.hi,h.b0,h.cz,h.pay.pos,um,ut,uv,cm,ie,ef,gr,her,z0x0,z0x2,d0x1,d1x2]
    ·linarith only[d0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[d0x0,d1x1]
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,z0x2,d0x0,d1x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x1]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,z0x0,z0x2,d0x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x1]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,z0x0,z0x1,d0x1]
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
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,hL,wax0,wax1,d1x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x0,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,hL,wax1,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,hL,wax1,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,d2x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax3,d1x0,d2x0,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,wax3,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax3,d2x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax3,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax3,d1x0,d2x0,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,hs,g0x0,wax1,wax3,d0x0,d1x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,hs,g0x0,wax3,d0x0,d1x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax3,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,uk,ur,hs,rv,lmu2,g0x0,wax2,d0x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,uk,ur,hs,rv,lmu2,g0x0,wax2,d0x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,uk,ur,hs,rv,lmu,g0x0,wax2,d1x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,ur,hs,rv,g0x0,wax0,wax2,d2x2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,lmu2,lmu,g0x0,y2,y,d0x0,d1x0]
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,av,cm,ie,hk,lmu,g0x0,y2,y,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,ie,hs,lmu2,g0x0,y2,y,d0x0,d1x0,d2x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.q.hs,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ur,cm,hs,rv,lmu,g0x0,y2,y,d0x0,d2x0]
     ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uk,ue,cm,ie,hs,g0x0,y2,y,d0x0,d1x0,d2x0]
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
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,d0x2]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases step53 w (70) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,d0x1,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,d0x1,d2x1,d2x2]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax3,d0x3]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
     ·rcases step53 r (44) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,yn,ya,hg,la,high.eq,wax0,wax2,d0x2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d1x0,d3x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax2,d0x2,d1x0]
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
      ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
       ·rcases splitGap53 h.modT (by decide) (23) with d4x0|d4x0
        ·rcases step53 r (42) with d5x0|d5x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d5x0]
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases splitGap53 h.modT (by decide) (22) with d8x0|d8x0
            ·rcases step53 p (66) with d9x0|d9x0
             ·rcases step53 k (53) with d10x0|d10x0
              ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d3x0,d5x0,d6x0,d7x0,d8x0,d10x0]
              ·linarith only[h.q.he.2,h.q.hi,un,high.eq,g0x0,wax0,d2x1,d3x0,d8x0,d9x0,d10x0]
             ·rcases step53 k (53) with d10x0|d10x0
              ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d3x0,d5x0,d6x0,d7x0,d9x0,d10x0]
              ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,g0x0,wax1,wax2,d0x0,d0x2,d2x1,d3x0,d5x0,d6x0,d7x0,d8x0,d10x0]
            ·rcases step53 a (0) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,high.eq,g0x0,wax1,wax2,d0x0,d0x2,d2x1,d3x0,d4x0,d5x0,d6x0,d7x0,d9x0]
             ·rcases step53 b (0) with d10x0|d10x0
              ·linarith only[h.q.hc,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d3x0,d4x0,d5x0,d6x0,d7x0,d9x0,d10x0]
              ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d3x0,d4x0,d5x0,d6x0,d7x0,d10x0]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d3x0,d7x2]
          ·linarith only[d1x0,d6x4]
        ·rcases step53 r (42) with d5x0|d5x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d5x0]
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases step53 p (30) with d8x0|d8x0
            ·rcases step53 b (0) with d9x0|d9x0
             ·rcases step53 i (0) with d10x0|d10x0
              ·linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,d3x0,d5x0,d8x0,d10x0]
              ·rcases step53 T (99) with d11x0|d11x0
               ·rcases step53 p (15) with d12x0|d12x0
                ·linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,d2x1,d3x0,d5x0,d11x0,d12x0]
                ·rcases step53 k (52) with d13x0|d13x0
                 ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d13x0]
                 ·linarith only[h.q.he.2,un,high.eq,g0x0,wax0,d2x1,d3x0,d8x0,d10x0,d11x0,d13x0]
               ·rcases step53 k (52) with d12x0|d12x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d12x0]
                ·linarith only[h.q.hc,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d5x0,d6x0,d7x0,d9x0,d10x0,d12x0]
             ·rcases step53 T (99) with d10x0|d10x0
              ·rcases step53 p (15) with d11x0|d11x0
               ·linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,d2x1,d3x0,d5x0,d10x0,d11x0]
               ·rcases step53 k (52) with d12x0|d12x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d12x0]
                ·linarith only[h.q.he.2,h.bi,un,high.eq,g0x0,wax0,d2x1,d3x0,d8x0,d9x0,d10x0,d12x0]
              ·rcases step53 k (52) with d11x0|d11x0
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d11x0]
               ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d3x0,d5x0,d6x0,d7x0,d9x0,d11x0]
            ·rcases step53 b (0) with d9x0|d9x0
             ·rcases step53 i (0) with d10x0|d10x0
              ·rcases step53 k (53) with d11x0|d11x0
               ·linarith only[lm,high.eq,g0x0,wax0,d3x0,d5x0,d10x0,d11x0]
               ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.cz,h.pay.floor,g0x0,wax1,wax2,d0x0,d0x2,d3x0,d4x0,d5x0,d6x0,d7x0,d9x0,d11x0]
              ·linarith only[h.q.hc,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d4x0,d5x0,d6x0,d7x0,d8x0,d9x0,d10x0]
             ·rcases step53 k (52) with d10x0|d10x0
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d10x0]
              ·linarith only[h.q.hc,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d3x0,d5x0,d6x0,d7x0,d8x0,d9x0,d10x0]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d3x0,d7x2]
          ·linarith only[un,d4x0,d6x4]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 p (48) with d6x0|d6x0
          ·rcases step53 T (84) with d7x0|d7x0
           ·rcases step53 k (53) with d8x0|d8x0
            ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,d2x1,d6x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d4x0,d5x0,d6x0,d7x0,d8x0]
           ·rcases step53 k (53) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d2x1,d3x0,d5x0,d8x0]
            ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d3x0,d4x0,d5x0,d6x0,d8x0]
          ·rcases step53 k (53) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d2x1,d3x0,d5x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d3x0,d4x0,d5x0,d7x0]
         ·rcases step53 k (53) with d6x0|d6x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
           ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d3x0,d6x0,d7x0]
           ·rcases step53 r (44) with d8x0|d8x0
            ·linarith only[h.q.hv.1,ya,hg,ie,lm,d3x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x2,d2x1,d4x0,d6x0,d8x0]
          ·rcases step53 r (44) with d7x0|d7x0
           ·linarith only[hg,high.eq,wax0,d5x2,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,um,high.eq,g0x0,wax0,wax1,wax2,d0x2,d2x1,d4x0,d6x0,d7x0]
        ·linarith only[d1x0,d4x4]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·rcases step53 r (42) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d1x1,d3x0]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 p (158) with d5x0|d5x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,d1x1,d1x3,d2x0,d5x0]
         ·rcases step53 k (53) with d6x0|d6x0
          ·linarith only[h.q.hc,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x2,d2x0,d3x0,d4x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,g0x0,wax1,wax2,d0x0,d0x2,d1x0,d1x3,d2x0,d3x0,d4x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x1,d1x2,d1x3,d2x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 b (0) with d3x0|d3x0
       ·rcases step53 k (53) with d4x0|d4x0
        ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d1x1,d2x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x2,d1x0,d1x3,d2x0,d3x0,d4x0]
       ·linarith only[h.q.he.2,h.bi,d1x1,d2x0,d3x0]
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
       ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
        ·rcases splitGap53 h.modT (by decide) (55) with d4x0|d4x0
         ·rcases step53 r (42) with d5x0|d5x0
          ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7,d1x1,d2x1,d3x0,d4x0,d5x0]
         ·rcases step53 r (42) with d5x0|d5x0
          ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7,d1x1,d2x1,d3x0,d5x0]
        ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,y7,d1x1,d2x1,d3x0,d4x0,d5x0]
          ·rcases step53 k (69) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,y7,d1x1,d2x1,d3x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,um,high.eq,g0x0,eq7,y7,d1x1,d2x1,d4x0,d5x2,d6x0]
         ·linarith only[d0x0,d4x4]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x0,d2x1]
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
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d1x1,d2x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x0,d2x1]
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
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d2x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,g0x1,y,y2,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.he.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,high.w2,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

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
set_option linter.all false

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
  rcases cost with ⟨q1,q8,f5,g5⟩|⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8⟩
  ·rcases mix with ⟨q3,q4,j3,j7⟩|⟨q3,q4,j3,j7,f3⟩|⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q1,q8,g5,j7]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q1,q8,g5,j7,f3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
  ·rcases mix with ⟨q3,q4,j3,j7⟩|⟨q3,q4,j3,j7,f3⟩|⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·rcases h.noGPay with q5|⟨q5,j1⟩|q5
    ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩
     ·rcases h.cash67 with q6|⟨q6,j6⟩
      ·linarith only[q0,q6]
      ·rcases splitGap53 h.modT (by decide) (17) with q2|q2
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,ezr,erz,az,q1,q8,q4,q5,j6,q2]
       ·rcases step53 w (0) with q9|q9
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pos,av,ez,ezr,q1,q8,q4,q5,j6,q9]
        ·rcases h.uCases with j8|⟨j8,g3,y6,y8,y9⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,ez,erz,q1,q8,q4,q2,q9,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,ezr,erz,az,q1,q8,q4,q5,q2,j8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.limit,h.pay.pos,ut,ez,q1,q8,q4,q5,q0,q7]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j6⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q7,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q8,q4,q0,j2,j0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pos,ut,ez,erz,q1,q8,q4,q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,j6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q8,q4,q0,j2,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,q6]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j6⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q7,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,q1,q8,q4,q5,j0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,j0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q1,q8,q4,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,q1,q8,q4,j0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,q1,q8,q4,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q8,q4,q0,j2,j0]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j6⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q7,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,q1,q8,q4,q5,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q8,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,q1,q8,q4,q5,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q2,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q8,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q1,q8,q4,q0,j0,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,q1,q8,q4,q5,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q2,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q1,q8,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q1,q8,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,q1,q8,q4,q5,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q2,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q8,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,q2]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j6⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q7,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,q1,q8,q4,q5,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q8,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,q1,q8,q4,q5,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q1,q8,q4,q0,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q8,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q1,q8,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q8,q4,q0,j0,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,q1,q8,q4,q5,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q1,q8,q4,q0,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q8,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q1,q8,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,q1,q8,q4,q5,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q2,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q8,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,q2]
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·linarith only[q5,q0]
     ·rcases splitGap53 h.modT (by decide) (17) with q6|q6
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,az,q1,q8,q4,q7,q6]
      ·rcases step53 w (0) with q2|q2
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,un,ezr,erz,q1,q8,q4,q6,q2]
       ·rcases h.uCases with q9|⟨q9,f0,f9,g0,y0⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,ez,erz,q1,q8,q4,q6,q2,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.floor,ezr,erz,az,q1,q8,q4,q6,q9]
    ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩
     ·rcases h.cash67 with q6|⟨q6,j6⟩
      ·linarith only[q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,ezr,erz,az,q1,q8,q4,q5,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q1,q8,q4,q5,q7]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j6⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q7,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q8,q4,q0,j2,j0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pos,ut,erz,q1,q8,q4,q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,j6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q8,q4,q0,j2,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,q6]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j6⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q7,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q1,q8,q4,j0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,j0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q1,q8,q4,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,q1,q8,q4,j0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,q1,q8,q4,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q8,q4,q0,j2,j0]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j6⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q7,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,q1,q8,q4,q0,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q8,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q1,q8,q4,q6,j6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q2,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q8,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q1,q8,q4,q0,j0,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,q1,q8,q4,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q2,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q1,q8,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q1,q8,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,q1,q8,q4,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q2,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q8,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,q2]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j6⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q7,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,q1,q8,q4,q0,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q8,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,q1,q8,q4,j0,j6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q8,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q1,q8,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q8,q4,q0,j0,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,q1,q8,q4,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q1,q8,q4,q0,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q8,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q1,q8,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,un,ezr,erz,q1,q8,q4,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q1,q8,q4,q0,q2,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q1,q8,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q0,q2]
   ·rcases h.noGPay with q5|⟨q5,j1⟩|q5
    ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩
     ·rcases h.cash67 with q6|⟨q6,j6⟩
      ·linarith only[q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.pay.pos,ezr,erz,q1,q8,q4,j3,q5,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.so,h.limit,h.pay.pos,ut,ez,q1,q8,q4,j3,q5,q0,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.limit,h.pay.pos,ut,ez,erz,q1,q8,q4,j3,q0,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,erz,q1,q8,q4,j3,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ut,ez,erz,q1,q8,q4,j3,q0,j2,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,q1,q8,q4,j3,q5,q0,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,ezr,q1,q8,q4,j3,q5,q0,j0]
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·linarith only[q5,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.pay.pos,h.pay.floor,ezr,erz,q1,q8,q4,j3,q7]
    ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,ez,ezr,erz,az,q1,q8,q4,j3,q5,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.limit,h.pay.pole.1,ut,ez,ezr,q1,q8,q4,j3,q5,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.limit,h.pay.pos,ut,ez,erz,q1,q8,q4,j3,q0,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,erz,q1,q8,q4,j3,j0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ut,ez,erz,q1,q8,q4,j3,q0,j2,j0]
     ·linarith only[h.q.hc,h.q.hL,h.bi,h.limit,re,ut,ez,ezr,erz,q1,q8,q4,j3,q5,q0,j0]
     ·linarith only[h.q.hc,h.q.hL,h.bi,h.limit,h.pay.pole.1,re,ut,ez,ezr,erz,q1,q8,q4,j3,q5,j0]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
  ·rcases mix with ⟨q3,q4,j3,j7⟩|⟨q3,q4,j3,j7,f3⟩|⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·rcases h.fix with q5|⟨q5,j1,j5⟩
    ·rcases h.noGPay with q0|⟨q0,q7⟩|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,erz,az,q1,q8,q4,q5,q0]
     ·linarith only[q5,q0]
     ·rcases h.zeros60 with ⟨q6,j6⟩|⟨q6,j6⟩|⟨q6,j6,f1,f2⟩|⟨q6,j6,f1,f2⟩|⟨q6,j6,f1,f2⟩|⟨q6,j6,f1,f2⟩|⟨q6,j6,f1,f2⟩
      ·linarith only[q5,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q1,q8,q4,q0,j6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,q1,q8,q4,q5,q0,f2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q1,q8,q4,f2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,q1,q8,q4,q5,f1,f2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,q1,q8,q4,q0,f2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q1,q8,q4,q0,f2]
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·linarith only[q5,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q1,q8,q4,q7]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
  ·rcases h.fix with q3|⟨q3,q4,j3⟩
   ·rcases mix with ⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4,f4⟩|⟨q5,j1⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩
    ·linarith only[q1,q5]
    ·linarith only[q1,q5]
    ·linarith only[q1,q5]
    ·linarith only[q1,q5]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,rb,erz,az,q1,q8,q3,j1]
    ·linarith only[q1,q5]
    ·linarith only[q1,q5]
    ·linarith only[q1,q5]
   ·rcases h.cash67 with q5|⟨q5,j1⟩
    ·linarith only[q3,q5]
    ·rcases mix with ⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0,f6⟩|⟨q0,q7⟩|⟨q0,q7,j2⟩|⟨q0,q7⟩|⟨q0,q7,j2⟩|⟨q0,q7,j2⟩|⟨q0,q7⟩
     ·linarith only[q1,q0]
     ·linarith only[q1,q0]
     ·linarith only[q1,q0]
     ·linarith only[q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q1,q8,j1,q7]
     ·linarith only[q1,q0]
     ·linarith only[q1,q0]
     ·linarith only[q1,q0]
  ·rcases mix with ⟨q3,q4,j3,j7⟩|⟨q3,q4,j3,j7,f3⟩|⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q1,q8,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q1,q8,q4,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q8,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,f5⟩|⟨q1,q8,f5⟩|⟨q1,q8⟩
  ·rcases hf with q3|q3
   ·rcases costs53 mix hp with ⟨q5,j1⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,uk,cm,hg,ie,q8,q3,j1]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q8,q3,q5,j5]
    ·linarith only[q1,q5]
    ·linarith only[q1,q5]
   ·rcases costs53 mix hp with ⟨q5,j1⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q1,q8,q3,j1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q1,q8,q3,j5]
    ·linarith only[q1,q5]
    ·linarith only[q1,q5]
  ·rcases h.far1 hg more q1 with q3|q3
   ·rcases costs53 mix hp with ⟨q5,j1⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩
    ·linarith only[q1,q5]
    ·rcases hf with q0|q0
     ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q1,q8,j5,q0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q1,q8,j5,q0]
    ·linarith only[q1,q5]
    ·linarith only[q1,q5]
   ·rcases hf with q5|q5
    ·rcases h.bucket hg with q0|⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7⟩
     ·linarith only[q3,q0]
     ·rcases costs53 mix hp with ⟨q6,j6⟩|⟨q6,j6,f1⟩|⟨q6,j6,f1⟩|⟨q6,j6⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q1,q8,q3,q5,q7,f1]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
     ·rcases costs53 mix hp with ⟨q6,j6⟩|⟨q6,j6,f1⟩|⟨q6,j6,f1⟩|⟨q6,j6⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q1,q8,q5,q0,q7,f1]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
     ·rcases costs53 mix hp with ⟨q6,j6⟩|⟨q6,j6,f1⟩|⟨q6,j6,f1⟩|⟨q6,j6⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q1,q8,q5,q0,q7,f1]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
    ·rcases h.bucket hg with q0|⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7⟩
     ·linarith only[q3,q0]
     ·rcases costs53 mix hp with ⟨q6,j6⟩|⟨q6,j6,f1⟩|⟨q6,j6,f1⟩|⟨q6,j6⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q1,q8,q3,q5,q7,f1]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
     ·rcases costs53 mix hp with ⟨q6,j6⟩|⟨q6,j6,f1⟩|⟨q6,j6,f1⟩|⟨q6,j6⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q1,q8,q5,q0,q7,f1]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
     ·rcases costs53 mix hp with ⟨q6,j6⟩|⟨q6,j6,f1⟩|⟨q6,j6,f1⟩|⟨q6,j6⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q1,q8,q5,q0,q7,f1]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
  ·rcases costs53 mix hp with ⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩
   ·linarith only[q1,q3]
   ·linarith only[q1,q4]
   ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,her,q1,f5,q4,j3]
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,f5,q3,q4]
  ·rcases costs53 mix hp with ⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩
   ·linarith only[q1,q3]
   ·linarith only[q1,q4]
   ·linarith only[q1,q3]
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,q1,f5,q4]
  ·rcases costs53 mix hp with ⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩
   ·linarith only[q1,q3]
   ·linarith only[q1,q4]
   ·linarith only[q1,q3]
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,q1,q8,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o7:=h.pay.pos;have o8:=h.q.he.1;have t0:=h.q.hv.1;have t2:=h.q.hc;have t4:=h.q.hi;have t6:=h.q.ha;have t9:=h.cz;have w0:=h.bi;have w3:=h.so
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
   ·rcases nu2 with q3|q3
    ·rcases nu with q5|q5
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,hL,wax1,q3,q0,q7]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax0,wax1,q5,q7,j0]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax0,wax1,q5,q7,j0]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax0,wax1,q5,q0,j2]
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,hL,wax0,wax1,q5,q7]
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,wax1,q5,q7,j0]
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,wax1,q5,q7,j0]
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,wax1,q5,q0,j2]
    ·rcases nu with q5|q5
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,hL,wax1,q3,q0,q7]
      ·linarith only[t2,o8,t4,t0,w0,w3,t9,o7,o4,un,av,hg,hs,wax0,wax1,q5,q7,j0]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax0,wax1,q5,q7,j0]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax0,wax1,q5,q0,j2]
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,hL,wax1,q3,q0,q7]
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,wax1,q5,q7,j0]
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,wax1,q5,q7,j0]
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,wax1,q5,q0,j2]
   ·rcases nu2 with q3|q3
    ·rcases nu with q5|q5
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax1,wax3,q3,q0,q7]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax1,wax3,q3,q0,j0]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax0,wax1,wax3,q5,j0]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax0,wax3,q5,q0,j2]
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,o8,t4,t0,w0,w3,t9,o7,o4,un,av,hg,hs,wax1,wax3,q3,q0,q7]
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,wax1,wax3,q5,j0]
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,wax1,wax3,q5,j0]
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,wax3,q5,q0,j2]
    ·rcases nu with q5|q5
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax1,wax3,q3,q0,q7]
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax1,wax3,q3,q0,j0]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax0,wax1,wax3,q5,j0]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax0,wax3,q5,q0,j2]
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax1,wax3,q3,q0,q7]
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax1,wax3,q3,q0,j0]
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,wax1,wax3,q5,j0]
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,wax3,q5,q0,j2]
   ·rcases nu2 with q3|q3
    ·rcases nu with q5|q5
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax1,wax3,q3,q0,q7]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax1,wax3,q3,q0,j0]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax1,wax3,q3,q0,j0]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax0,wax3,q5,q0,j2]
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax1,wax3,q3,q0,q7]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax1,wax3,q3,q0,j0]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax1,wax3,q3,q0,j0]
      ·linarith only[t2,t4,w0,w3,t9,o7,ut,uv,av,hg,ie,hs,lmu2,wax0,wax3,q3,q5,q0,j2]
    ·rcases nu with q5|q5
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax1,wax3,q3,q0,q7]
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax1,wax3,q3,q0,j0]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax0,wax1,wax3,q5,j0]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax0,wax3,q5,q0,j2]
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax1,wax3,q3,q0,q7]
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax1,wax3,q3,q0,j0]
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax1,wax3,q3,q0,j0]
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,wax3,q5,q0,j2]
   ·rcases nu2 with q3|q3
    ·rcases nu with q5|q5
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax0,wax2,q3,q0,q7]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax0,wax2,q3,q0,j0]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax0,wax2,q3,q0,j0]
      ·linarith only[t2,o8,t4,h.q.hr,w0,w3,t9,o7,o4,av,ur,hs,rv,lmu2,g0x0,wax2,q3,j2]
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax0,wax2,q3,q0,q7]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax0,wax2,q3,q0,j0]
      ·linarith only[t2,o8,t4,t0,t6,w0,w3,t9,o7,o4,av,hg,hs,wax0,wax2,q3,q0,j0]
      ·linarith only[t2,o8,t4,h.q.hr,w0,w3,t9,o7,o4,av,ur,hs,rv,lmu2,g0x0,wax2,q3,j2]
    ·rcases nu with q5|q5
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,wax2,q3,q0,q7]
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,wax2,q3,q0,j0]
      ·linarith only[t2,t4,w0,w3,t9,o7,ut,uv,av,hg,ie,hs,lmu,wax0,wax2,q3,q5,q0,j0]
      ·linarith only[t2,o8,t4,h.q.hr,w0,w3,t9,o7,o4,av,ur,hs,rv,lmu,g0x0,wax2,q5,j2]
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,wax2,q3,q0,q7]
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,wax2,q3,q0,j0]
      ·linarith only[t2,t4,w0,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,wax2,q3,q0,j0]
      ·linarith only[t2,o8,t4,w0,w3,t9,o7,o4,un,ur,hs,rv,g0x0,wax0,wax2,j2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·rcases nu with q5|q5
    ·linarith only[o8,t4,t0,t6,w0,w3,t9,o7,o4,av,cm,hs,hL,lmu2,g0x0,y2,y,q3,q5]
    ·linarith only[o8,t4,t6,w0,w3,t9,o7,o4,av,ur,cm,ie,hs,lmu2,g0x0,y2,y,q3,q5]
   ·rcases nu with q5|q5
    ·linarith only[o8,t4,t6,w0,w3,t9,o7,o4,av,ur,cm,ie,hs,lmu,g0x0,y2,y,q3,q5]
    ·linarith only[t4,w0,w3,t9,o7,ut,uv,ur,cm,ie,hs,rv,lmu2,g0x0,y2,y,q3,q5]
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
   ·rcases extra with ⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3,_⟩|⟨q3,q4⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2,j3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases extra with ⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3,_⟩|⟨q3,q4⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·rcases splitGap53 h.q.hp (by decide) (14) with q5|q5
     ·rcases step53 r (28) with q0|q0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
      ·rcases h.uCases with q6|⟨q6,j6,f1,f2,g4⟩
       ·linarith only[h.q.hc,h.q.hL,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,la,high.eq,wax0,wax1,q4,q5,q0,q6]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,q5,f1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,q4,q5]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases extra with ⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3,_⟩|⟨q3,q4⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,wax3,j7]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases extra with ⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3,_⟩|⟨q3,q4⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·rcases step53 r (22) with q5|q5
     ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q5,q0]
     ·rcases h.vCases with q0|⟨q0,q7,j2,j0,f6,f7⟩
      ·rcases h.uCases with q6|⟨q6,j6,f1,f2,g4⟩
       ·rcases splitGap53 h.q.hp (by decide) (11) with q2|q2
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax2,j3,q5,q0,q6,q2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax2,j3,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax2,j3,q0,j6,f1]
      ·rcases splitGap53 h.q.hp (by decide) (11) with q6|q6
       ·linarith only[h.q.he.2,hg,high.eq,wax0,q7,j0,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax2,j3,q0,q7,f7,q6]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases extra with ⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3,_⟩|⟨q3,q4⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·rcases h.mains60 high with ⟨q5,j1⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4,f4⟩|⟨q5,j1,j5,j4,f4⟩
     ·rcases h.vCases with q0|⟨q0,q7,j2,j0,f6,f7⟩
      ·rcases h.cash67 with q6|⟨q6,j6⟩
       ·linarith only[q5,q6]
       ·rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pos,un,av,hg,high.eq,high.w2,wax0,wax1,wax2,j3,j6,q2]
        ·rcases h.uCases with q9|⟨q9,f0,f9,g0,y0⟩
         ·rcases splitGap53 h.modT (by decide) (10) with j8|j8
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q0,j6,q2,q9,j8]
          ·rcases step53 k (26) with f8|f8
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,j3,j6,q2,q9,f8]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,j3,q0,j6,q2,q9,f8]
         ·rcases splitGap53 h.q.hp (by decide) (11) with j8|j8
          ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pos,um,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q0,j6,f9,j8]
          ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,j3,q0,j6,j8]
      ·linarith only[q5,f6]
     ·rcases step53 p (53) with q0|q0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,j3,q5,j1,j4,q0]
      ·rcases step53 e (0) with q6|q6
       ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,j3,q5,j1,j4,q6]
       ·rcases h.vCases with q2|⟨q2,j9,g8,y1,y3,y4⟩
        ·linarith only[h.q.hc,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q5,j5,q0,q6,q2]
        ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,j3,j4,q2,j9,y4]
     ·rcases h.vCases with q0|⟨q0,q7,j2,j0,f6,f7⟩
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,j3,q5,j1,j4,q0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q0,q7]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q5,j1,j4]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j3,q5,j1,j4]
    ·linarith only[wax0,q3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,q4⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3,j7,f3⟩|⟨q3,q4,j3,j7,f3⟩
     ·rcases h.cash67 with q5|⟨q5,j1⟩
      ·linarith only[q3,q5]
      ·rcases extra with ⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩|⟨q0,q7,j2⟩|⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩|⟨q0,q7,j2,_⟩|⟨q0,q7⟩
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,j1,q7]
     ·rcases extra with ⟨q5,j1,j5,j4⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5,_⟩|⟨q5,j1⟩
      ·linarith only[wax0,q5]
      ·linarith only[wax0,q5]
      ·linarith only[wax0,q5]
      ·linarith only[wax0,q5]
      ·linarith only[wax0,q5]
      ·linarith only[wax0,q5]
      ·linarith only[wax0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,y7,q3,q4,j3,j7,j1]
     ·rcases h.vCases with q5|⟨q5,j1,j5,j4,f4,g2⟩
      ·rcases extra with ⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩|⟨q0,q7,j2⟩|⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩|⟨q0,q7,j2,_⟩|⟨q0,q7⟩
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[wax0,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,y7,q3,q4,j7,q5,q7]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q5,j1]
     ·rcases extra with ⟨q5,j1,j5,j4⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5,_⟩|⟨q5,j1⟩
      ·linarith only[wax0,q5]
      ·linarith only[wax0,q5]
      ·linarith only[wax0,q5]
      ·linarith only[wax0,q5]
      ·linarith only[wax0,q5]
      ·linarith only[wax0,q5]
      ·linarith only[wax0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q3,q4,j7,j1]
     ·rcases extra with ⟨q5,j1,j5,j4⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5,_⟩|⟨q5,j1⟩
      ·linarith only[wax0,q5]
      ·linarith only[wax0,q5]
      ·linarith only[wax0,q5]
      ·linarith only[wax0,q5]
      ·linarith only[wax0,q5]
      ·linarith only[wax0,q5]
      ·linarith only[wax0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q3,q4,j7,j1]
    ·rcases h.mains60 high with ⟨q3,q4⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3,j7,f3⟩|⟨q3,q4,j3,j7,f3⟩
     ·rcases h.cash67 with q5|⟨q5,j1⟩
      ·linarith only[q3,q5]
      ·rcases extra with ⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩|⟨q0,q7,j2⟩|⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩|⟨q0,q7,j2,_⟩|⟨q0,q7⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,j1,q7]
     ·rcases extra with ⟨q5,j1,j5,j4⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5,_⟩|⟨q5,j1⟩
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax1,ge8,q3,q4,j3,j7,j1]
     ·rcases h.vCases with q5|⟨q5,j1,j5,j4,f4,g2⟩
      ·rcases extra with ⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩|⟨q0,q7,j2⟩|⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩|⟨q0,q7,j2,_⟩|⟨q0,q7⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax1,ge8,q3,q4,j7,q5,q7]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q5,j1]
     ·rcases extra with ⟨q5,j1,j5,j4⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5,_⟩|⟨q5,j1⟩
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q3,q4,j7,j1]
     ·rcases extra with ⟨q5,j1,j5,j4⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5,_⟩|⟨q5,j1⟩
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q3,q4,j7,j1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with q3|⟨q3,q4⟩|q3
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,y2,q3]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,y2,q3,q4]
   ·rcases h.mains60 high with ⟨q5,j1⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4,f4⟩|⟨q5,j1,j5,j4,f4⟩
    ·rcases h.vCases with q0|⟨q0,q7,j2,j0,f6,f7⟩
     ·rcases h.cash67 with q6|⟨q6,j6⟩
      ·linarith only[q5,q6]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
       ·linarith only[h.q.hL,h.q.ha,h.bi,h.cz,h.pay.pos,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q3,q0,j6,q2]
       ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,av,lm,high.eq,g0x0,g0x1,y,y2,q3,q0,j6,q2]
     ·linarith only[q5,f6]
    ·rcases splitGap53 h.q.hp (by decide) (20) with q0|q0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q0]
     ·rcases step53 r (42) with q6|q6
      ·linarith only[h.q.ha,high.eq,g0x0,j1,q0,q6]
      ·linarith only[h.q.hL,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,g0x1,y,y2,q3,q5,j1,j5,j4,q6]
    ·rcases h.vCases with q0|⟨q0,q7,j2,j0,f6,f7⟩
     ·linarith only[h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,ut,lm,high.eq,g0x0,g0x1,y,y2,q3,q5,j1,j4,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q0,q7]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q3,q5,j1,j4]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q3,q5,j1,j4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with q3|⟨q3,q4,j3⟩|q3
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,y2,q3]
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q4]
   ·linarith only[h.q.hL,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q3]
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
  rcases cost with ⟨q1,q8,f5,g5⟩|⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,re,ut,ezr,erz,q1,q8,g5]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,hz.hw,q1,q8]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,hz.hw,q1,q8]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,re,ut,ur,ezr,erz,q1,q8]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,uk,ez,kwz,q1,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,f5⟩|⟨q1,q8,f5⟩|⟨q1,q8⟩
  ·rcases hf with q3|q3
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,ut,uv,cm,hg,q8,q3]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,uk,cm,hg,q8,q3]
  ·rcases h.far1 hg more q1 with q3|q3
   ·rcases hf with q5|q5
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,um,ut,uv,cm,hg,q1,q8,q5]
    ·rcases step53 k (14) with q0|q0
     ·rcases step53 i (0) with q6|q6
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,q1,q5,q0,q6]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,cm,hg,q1,q8,q5,q6]
     ·rcases h.vCases with q6|⟨q6,j6,f1,f2,g4,g9⟩
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,av,cm,hg,q1,q8,q5,q0,q6]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,cm,hg,q1,q8,q5,q6,j6,g9]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,um,ut,uv,cm,gr,q1,q8,q3]
  ·rcases id hp with q3|⟨q3,q4⟩|q3
   ·linarith only[q1,q3]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uv,cm,ef,gr,her,q1,f5,q4]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,f5,q3]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,ut,uv,cm,gr,her,hw,q1,f5]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,ut,uv,cm,gr,her,hw,q1,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o9:=h.q.he.2;have t0:=h.q.hv.1;have t2:=h.q.hc;have t4:=h.q.hi;have t9:=h.cz;have w1:=h.b0;have w3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[t2,o9,t4,t0,h.q.ha,w1,w3,t9,ut,av,hg,hk,hL,wax0,wax1,q3]
    ·linarith only[t2,o9,t4,w1,w3,t9,um,ut,uv,hg,hk,hL,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[t2,o9,t4,t0,h.q.ha,w1,w3,t9,ut,av,hg,hk,wax0,wax1,wax3,q3]
    ·linarith only[t2,o9,t4,w1,w3,t9,um,ut,uv,hg,hk,wax0,wax1,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[t2,o9,t4,t0,h.q.ha,w1,w3,t9,ut,av,hg,hk,wax0,wax1,wax3,q3]
    ·linarith only[t2,o9,t4,w1,w3,t9,um,ut,uv,hg,hk,wax0,wax1,wax3,q3]
   ·linarith only[t2,t4,w1,w3,t9,re,ut,ur,ue,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[o9,t4,t0,h.q.ha,w1,w3,t9,ut,av,cm,hk,hL,lmu,g0x0,y,q3]
   ·linarith only[o9,t4,w1,w3,t9,ut,uv,ue,cm,hs,rv,lmu,g0x0,y,q3]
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
   ·rcases h.uCases with q3|⟨q3,q4,j3,j7,f3⟩
    ·rcases step53 r (29) with q5|q5
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,q3,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,q3,q5]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hg,high.eq,wax0,wax1,q4,j3]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases h.uCases with q3|⟨q3,q4,j3,j7,f3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax2,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hg,high.eq,wax0,wax2,q4,j3]
   ·rcases h.vCases with q3|⟨q3,q4,j3,j7,f3,g6⟩
    ·rcases h.mains60 high with ⟨q5,j1⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4,f4⟩|⟨q5,j1,j5,j4,f4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,av,lm,high.w5,g0x0,wax0,wax1,wax2,q3,q5,q0]
      ·rcases h.cash67 with q6|⟨q6,j6⟩
       ·linarith only[q5,q6]
       ·rcases step53 r (21) with q2|q2
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,av,hg,lm,high.w2,wax0,wax1,wax2,q0,q2]
        ·rcases h.uCases with q9|⟨q9,f0,f9,g0,y0⟩
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q0,q2,q9]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,um,lm,high.w5,g0x0,wax0,wax1,wax2,q3,q0,f9]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,hg,lm,wax0,wax1,wax2,q5,j5,q0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q3,q5,j1,j5,q0]
     ·rcases step53 r (21) with q0|q0
      ·linarith only[h.q.he.2,h.q.ha,hg,lm,q3,j1,q0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q5,q0]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q5,j1]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q3,q5,j1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,q3,q4,g6]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q3|⟨q3,q4,j3,j7,f3,g6⟩
     ·rcases h.mains60 high with ⟨q5,j1⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4,f4⟩|⟨q5,j1,j5,j4,f4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,av,lm,high.w5,g0x0,wax0,y7,q3,q5,q0]
       ·rcases h.cash67 with q6|⟨q6,j6⟩
        ·linarith only[q5,q6]
        ·rcases step53 r (21) with q2|q2
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,av,hg,lm,high.w2,wax0,y7,q0,q2]
         ·rcases h.uCases with q9|⟨q9,f0,f9,g0,y0⟩
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,q3,q0,q2,q9]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,um,lm,high.w5,g0x0,wax0,y7,q3,q0,f9]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,hg,lm,wax0,y7,q5,j5,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,y7,q3,q5,j1,j5,q0]
      ·rcases step53 r (21) with q0|q0
       ·linarith only[h.q.he.2,h.q.ha,hg,lm,q3,j1,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q3,q5,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q3,q5,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q3,q5,j1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,y7,q3,q4,g6]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q3|⟨q3,q4,j3,j7,f3,g6⟩
   ·rcases h.uCases with q5|⟨q5,j1,j5,j4,f4⟩
    ·rcases hb2 g0x0 with q0|⟨q0,q7⟩|q0
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,la,high.eq,g0x0,g0x1,y,q5,q0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,la,high.eq,g0x0,g0x1,y,q5,q0,q7]
     ·rcases h.mains60 high with ⟨q6,j6⟩|⟨q6,j6,f1,f2⟩|⟨q6,j6,f1,f2⟩|⟨q6,j6,f1,f2,g4⟩|⟨q6,j6,f1,f2,g4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
       ·linarith only[q5,q6,q2]
       ·rcases h.cash67 with q9|⟨q9,f0⟩
        ·linarith only[q6,q9]
        ·rcases step53 k (45) with j8|j8
         ·linarith only[h.q.hL,h.q.ha,h.bi,h.cz,lm,high.eq,high.w2,g0x0,g0x1,y,q3,q5,q0,q2,j8]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,q3,q5,q2,j8]
      ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,lm,high.eq,g0x0,g0x1,y,q3,q5,q0,f1]
      ·rcases step53 k (45) with q2|q2
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,q3,q0,j6,q2]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,lm,high.eq,g0x0,g0x1,y,q3,q5,q2]
      ·linarith only[h.q.hL,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ie,lm,high.eq,g0x0,g0x1,y,q3,q5,q0,j6]
      ·linarith only[h.q.hL,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ie,lm,high.eq,g0x0,g0x1,y,q3,q5,q0,j6]
    ·rcases hb2 g0x0 with q0|⟨q0,q7⟩|q0
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,high.eq,g0x0,g0x1,y,j1,j5,q0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,high.eq,g0x0,g0x1,y,j1,j5,q0,q7]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,um,lm,high.w5,g0x0,g0x1,y,q3,j1,j5,q0]
   ·rcases hb2 g0x0 with q5|⟨q5,j1⟩|q5
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,high.eq,g0x0,g0x1,y,q3,q4,g6,q5]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,high.eq,g0x0,g0x1,y,q3,q4,g6,q5,j1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,q3,q4,g6,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q3|⟨q3,q4,j3⟩|q3
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,la,high.eq,g0x0,g0x1,y,q3]
   ·rcases h.vCases with q5|⟨q5,j1,j5,j4,f4,g2⟩
    ·rcases h.uCases with q0|⟨q0,q7,j2,j0,f6⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with q6|q6
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q6]
      ·linarith only[h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,lm,g0x0,g0x1,y,q3,q4,q5,q0,q6]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,high.eq,g0x0,g0x1,y,q3,q4,q7,j2]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,q3,q4,q5,j1,g2]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,lm,high.eq,high.w2,g0x0,g0x1,y,q3]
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
  rcases cost with ⟨q1,q8,f5,g5⟩|⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8⟩
  ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,q1,q8,f5,g5]
  ·rcases h.noGPay with q3|⟨q3,q4⟩|q3
   ·rcases h.zeros60 with ⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,re,av,ezr,erz,q1,q8,q5,j1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pos,h.pay.pole.1,ut,ez,q1,q8,q3,j1]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
     ·linarith only[q5,q0]
     ·linarith only[j1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,ezr,erz,q1,q8,j4,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,q1,q8,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q1,q8,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,ezr,erz,q1,q8,j5,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q1,q8,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,q1,q8,q0]
    ·rcases h.vCases with q0|⟨q0,q7,j2,j0,f6,f7⟩
     ·rcases h.zero66 with q6|q6|q6|q6
      ·linarith only[q5,q6]
      ·linarith only[j1,q6]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q5,q2]
       ·linarith only[j1,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q5,q9]
        ·linarith only[j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,q3,j4,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q5,q9]
        ·linarith only[j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,q3,j4,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q6,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q5,q9]
        ·linarith only[j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,q3,j4,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q5,q9]
        ·linarith only[j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,q3,j4,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ez,erz,q1,q8,q3,j5,j4,q0,q6]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[h.q.he.1,h.q.hv.2,q1,q3,j5,q0,vr,vw]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,ez,ezr,erz,q1,q8,j5,j4]
    ·rcases h.vCases with q0|⟨q0,q7,j2,j0,f6,f7⟩
     ·rcases h.zero66 with q6|q6|q6|q6
      ·linarith only[q5,q6]
      ·linarith only[j1,q6]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q5,q2]
       ·linarith only[j1,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q5,q9]
        ·linarith only[j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,q3,j4,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q5,q9]
        ·linarith only[j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,q3,j4,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q5,q9]
        ·linarith only[j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,q3,j4,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q5,q9]
        ·linarith only[j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,q3,j4,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ez,erz,q1,q8,q3,j5,j4,q0,q6]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[h.q.he.1,h.q.hv.2,q1,q3,j5,q0,vr,vw]
    ·rcases h.vCases with q0|⟨q0,q7,j2,j0,f6,f7⟩
     ·rcases h.zero66 with q6|q6|q6|q6
      ·linarith only[q5,q6]
      ·linarith only[j1,q6]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q5,q2]
       ·linarith only[j1,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q5,q9]
        ·linarith only[j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,q3,j4,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q5,q9]
        ·linarith only[j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,q3,j4,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q5,q9]
        ·linarith only[j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,q3,j4,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q5,q9]
        ·linarith only[j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,q3,j4,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ez,erz,q1,q8,q3,j5,j4,q0,q6]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[h.q.he.1,h.q.hv.2,q1,q3,j5,q0,vr,vw]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,re,av,ezr,erz,q1,q8,q3,q4]
   ·rcases h.zeros60 with ⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,re,av,ezr,erz,q1,q8,q5,j1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,q1,q8,q3,j1]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,q7⟩|q0|q0|q0
     ·linarith only[q5,q0]
     ·linarith only[j1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,ezr,erz,q1,q8,j4,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,q1,q8,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q1,q8,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,ezr,erz,q1,q8,j5,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q1,q8,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,q1,q8,q0]
    ·rcases h.vCases with q0|⟨q0,q7,j2,j0,f6,f7⟩
     ·rcases h.zero66 with q6|q6|q6|q6
      ·linarith only[q5,q6]
      ·linarith only[j1,q6]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q5,q2]
       ·linarith only[j1,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q5,q9]
        ·linarith only[j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q2,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q5,q9]
        ·linarith only[j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q6,j9,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q6,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q5,q9]
        ·linarith only[j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q6,q2,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q5,q9]
        ·linarith only[j1,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q6,q2,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,erz,q1,q8,q0,q6,q9]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q5,q2]
       ·linarith only[j1,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,re,ut,erz,q1,q8,j5,q0,q6,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,re,ut,erz,q1,q8,j4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,re,ut,erz,q1,q8,j5,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,re,ut,erz,q1,q8,j5,q0,q6,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,q1,q8,j4,q0,q7,f7,ve,vr,vw]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,ez,ezr,erz,q1,q8,j5,j4]
    ·rcases h.vCases with q0|⟨q0,q7,j2,j0,f6,f7⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j6⟩|q6|q6|q6
      ·linarith only[q5,q6]
      ·linarith only[j1,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q5,q2]
       ·linarith only[j1,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q1,q8,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,ez,erz,q1,q8,q0,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q1,q8,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q1,q8,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q5,q2]
       ·linarith only[j1,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,re,ut,erz,q1,q8,q0,q6,j6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q1,q8,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,ez,erz,q1,q8,q0,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,erz,q1,q8,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q1,q8,q0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q5,q2]
       ·linarith only[j1,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,re,ut,erz,q1,q8,j4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q1,q8,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,erz,q1,q8,q0,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,erz,q1,q8,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q1,q8,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q5,q2]
       ·linarith only[j1,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,re,ut,erz,q1,q8,j4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q1,q8,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,ez,erz,q1,q8,q0,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q1,q8,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q1,q8,q0,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,q1,q8,j4,q0,q7,f7,ve,vr,vw]
    ·rcases h.vCases with q0|⟨q0,q7,j2,j0,f6,f7⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j6⟩|q6|q6|q6
      ·linarith only[q5,q6]
      ·linarith only[j1,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q5,q2]
       ·linarith only[j1,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q1,q8,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,ez,erz,q1,q8,q0,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q1,q8,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q1,q8,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q5,q2]
       ·linarith only[j1,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,re,ut,erz,q1,q8,j4,q0,j6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q1,q8,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,ez,erz,q1,q8,q0,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,erz,q1,q8,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q1,q8,q0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q5,q2]
       ·linarith only[j1,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,re,ut,erz,q1,q8,j4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q1,q8,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,erz,q1,q8,q0,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,erz,q1,q8,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q1,q8,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q5,q2]
       ·linarith only[j1,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.pay.pole.1,re,ut,erz,q1,q8,j4,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q1,q8,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,re,ut,ez,erz,q1,q8,q0,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,erz,q1,q8,j4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q1,q8,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,h.pay.pole.1,ut,ez,erz,q1,q8,q0,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,q1,q8,j4,q0,q7,f7,ve,vr,vw]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,rb,ez,erz,q1,q8]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.pole.1,ut,rb,ez,erz,q1,q8]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q1,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,f5⟩|⟨q1,q8,f5⟩|⟨q1,q8⟩
  ·rcases hf with q3|q3
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,q8,q3]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,ie,q1,q8,q3]
  ·rcases h.far1 hg more q1 with q3|q3
   ·rcases hf with q5|q5
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,q1,q8,q3,q5]
    ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,ie,q1,q8,q3,q5]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,gr,q1,q8,q3]
  ·rcases id hp with q3|⟨q3,q4⟩|q3
   ·linarith only[q1,q3]
   ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,gr,her,q1,f5,q4]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,f5,q3]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,q1,f5]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,q1,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o7:=h.pay.pos;have t2:=h.q.hc;have t4:=h.q.hi;have t9:=h.cz;have w1:=h.b0;have w3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[t2,t4,h.q.ha,w1,w3,t9,o7,o4,ut,av,hg,ie,hs,hL,hX,wax0,wax1,q3]
    ·linarith only[t2,t4,h.q.hv.2,w1,w3,t9,o7,o4,ut,hg,ie,hs,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[t2,t4,h.q.ha,w1,w3,t9,o7,o4,ut,av,hg,ie,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t2,t4,h.q.hv.2,w1,w3,t9,o7,o4,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[t2,t4,h.q.ha,w1,w3,t9,o7,o4,ut,av,hg,ie,hs,wax0,wax1,wax2,wax3,q3]
    ·linarith only[t2,t4,h.q.hv.2,w1,w3,t9,o7,o4,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q3]
   ·linarith only[t2,h.q.he.1,t4,h.q.hr,w1,w3,t9,o7,o4,ut,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[t4,h.q.ha,w1,w3,t9,o7,o4,ut,av,cm,ie,hs,hL,hX,lmu,g0x0,y,q3]
   ·linarith only[h.q.he.1,t4,w1,w3,t9,o7,o4,ut,cm,ie,hs,rv,lmu,xmu,g0x0,y,q3]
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
   ·rcases splitGap53 h.q.hp (by decide) (14) with q3|q3
    ·rcases step53 r (28) with q5|q5
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q5]
     ·rcases h.vCases with q0|⟨q0,q7,j2,j0,f6,f7⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.cz,h.pay.pos,un,ut,hg,la,high.eq,wax0,wax1,q3,q5,q0]
      ·linarith only[h.q.he.2,hg,high.eq,wax0,q3,q7,j0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,g0x0,wax0,wax1,q3]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (22) with q3|q3
    ·rcases splitGap53 h.q.hp (by decide) (10) with q5|q5
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q5]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q3,q5]
    ·rcases h.vCases with q5|⟨q5,j1,j5,j4,f4,g2⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with q0|q0
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,un,ut,g0x0,wax0,wax1,wax2,q3,q5,q0]
      ·rcases step53 w (42) with q6|q6
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,wax2,q5,q0,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,g0x0,wax0,wax1,wax2,q6]
     ·rcases splitGap53 h.q.hp (by decide) (11) with q0|q0
      ·linarith only[h.q.he.2,hg,high.eq,wax0,j1,j4,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q5,j1,g2,q0]
   ·rcases h.mains60 high with ⟨q3,q4⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3,j7,f3⟩|⟨q3,q4,j3,j7,f3⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q3,q4]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q5|q5
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,yn,ya,ie,high.w2,g0x0,wax0,wax1,wax2,j7,q5]
     ·rcases h.vCases with q0|⟨q0,q7,j2,j0,f6,f7⟩
      ·rcases step53 p (79) with q6|q6
       ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q4,j7,q5,q0,q6]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,q4,q5,q0,q6]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,j7,q5,q0,q7,f7]
    ·rcases h.vCases with q5|⟨q5,j1,j5,j4,f4,g2⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q4,j7,q5]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q5,j1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q4,j7]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q4,j7]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,q4⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3,j7,f3⟩|⟨q3,q4,j3,j7,f3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q3,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,high.eq,high.w2,g0x0,wax0,y7,q4,j7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax0,y7,j7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q4,j7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q4,j7]
    ·rcases h.mains60 high with ⟨q3,q4⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3,j7,f3⟩|⟨q3,q4,j3,j7,f3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q3,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,high.eq,high.w2,g0x0,wax1,ge8,q4,j7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax1,ge8,j7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,q4,j7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,q4,j7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q3|⟨q3,q4⟩|q3
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,ie,la,high.eq,g0x0,g0x1,y,q3]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,ie,la,high.eq,g0x0,g0x1,y,q3,q4]
   ·rcases h.mains60 high with ⟨q5,j1⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4,f4⟩|⟨q5,j1,j5,j4,f4⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q3,q5,j1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,high.eq,high.w2,g0x0,g0x1,y,q3,j1,j4]
    ·rcases h.vCases with q0|⟨q0,q7,j2,j0,f6,f7⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,g0x1,y,q3,j1,j4,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q0,q7]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q3,j1,j4]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q3,j1,j4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q3|⟨q3,q4,j3⟩|q3
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,ie,la,high.eq,g0x0,g0x1,y,q3]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,ie,la,high.eq,high.w2,g0x0,g0x1,y,q4,j3]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ut,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,ie,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end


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
  rcases cost with ⟨q1,q8,f5,g5⟩|⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8⟩
  ·rcases mix with ⟨q3,q4,j3,j7⟩|⟨q3,q4,j3,j7,f3⟩|⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q1,q8,j7]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q1,q8,j7,f3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
  ·rcases mix with ⟨q3,q4,j3,j7⟩|⟨q3,q4,j3,j7,f3⟩|⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·rcases h.noGPay with q5|⟨q5,j1⟩|q5
    ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩
     ·rcases h.cash67 with q6|⟨q6,j6⟩
      ·linarith only[q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.cz,h.pay.pos,ezr,erz,q1,q4,q5,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pos,ut,ez,q1,q4,q5,q0,q7]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j6⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q7,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q1,q4,q0,j0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,j6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q1,q4,q0,j2,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q6]
     ·rcases h.zero66 with q6|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q7,q6]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.pay.pole.1,un,ezr,erz,q1,q4,q5,j0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q1,q4,q0,j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.pay.pole.1,un,ezr,erz,q1,q4,q5,j0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q1,q4,q0,j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q1,q4,q0,j0,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.pay.pole.1,un,ezr,erz,q1,q4,q5,j0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q1,q4,q0,j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.pay.pole.1,un,ezr,erz,q1,q4,q5,j0,q6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q1,q4,q0,j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.cz,ut,ez,erz,q1,q4,q5,q0,j2,j0,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q1,q4,q0,j2,j0]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j6⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q7,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.pay.pole.1,re,un,ezr,q1,q4,q5,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q1,q4,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q1,q4,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q1,q4,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q1,q4,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.pay.pole.1,re,un,ezr,q1,q4,q5,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q2,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,q1,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q1,q4,q0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,q1,q4,q0,j0,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.pay.pole.1,re,un,ezr,q1,q4,q5,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q2,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,q1,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q1,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.pay.pole.1,re,un,ezr,q1,q4,q5,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q2,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q1,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q1,q4,q0,q2]
     ·rcases h.zero66 with q6|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q7,q6]
      ·rcases h.vCases with q2|⟨q2,j9,g8,y1,y3,y4⟩
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q7,q9]
        ·rcases h.zero67plus with j8|j8|j8|j8|⟨j8,g3⟩|j8|j8|j8
         ·linarith only[q0,j8]
         ·linarith only[q7,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,ut,erz,q1,q4,q5,q0,j0,q6,q2,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q6,q2,j8,g3]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q1,q4,q0,j0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,j8]
        ·rcases h.zero67plus with j8|j8|j8|j8|⟨j8,g3⟩|j8|j8|j8
         ·linarith only[q0,j8]
         ·linarith only[q7,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,ut,erz,q1,q4,q5,q0,j0,q6,q2,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,g3]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q1,q4,q0,j0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,j8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q1,q4,q0,j0,q9]
        ·rcases h.zero67plus with j8|j8|j8|j8|⟨j8,g3⟩|j8|j8|j8
         ·linarith only[q0,j8]
         ·linarith only[q7,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,ut,erz,q1,q4,q5,q0,j0,q6,q2,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,g3]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q1,q4,q0,j0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,j8]
        ·rcases h.zero67plus with j8|j8|j8|j8|⟨j8,g3⟩|j8|j8|j8
         ·linarith only[q0,j8]
         ·linarith only[q7,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,ut,erz,q1,q4,q5,q0,j0,q6,q2,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,g3]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q1,q4,q0,j0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,j8]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,j8]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
        linarith only[h.q.he.1,h.q.hv.2,q1,q5,j2,q2,vr,vw]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.cz,ut,ez,erz,q1,q4,q5,q0,j2,j0,q6]
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·linarith only[q5,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.cz,h.pay.pos,h.pay.floor,ezr,erz,q1,q4,q7]
    ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩
     ·rcases h.cash67 with q6|⟨q6,j6⟩
      ·linarith only[q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,av,ez,ezr,erz,az,q1,q4,q5,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,q1,q4,q5,q7]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j6⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q7,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q1,q4,q0,j0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,j6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q1,q4,q0,j2,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q6]
     ·rcases h.zero66 with q6|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q7,q6]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.cz,ut,erz,hz.hw,q1,q4,q0,j0,q2,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q1,q4,q0,j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,ut,ezr,erz,q1,q4,q0,j0,q6,j9,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q1,q4,q0,j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q1,q4,q0,j0,q2]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,ut,ezr,erz,q1,q4,q0,j0,q6,q2,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q1,q4,q0,j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[q7,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,ut,ezr,erz,q1,q4,q0,j0,q6,q2,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,f0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q1,q4,q0,j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q9]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,q1,q4,j0,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q1,q4,q0,j2,j0]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j6⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q7,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q1,q4,q0,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q1,q4,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q1,q4,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q1,q4,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q1,q4,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.cz,ut,ezr,erz,q1,q4,q0,q6,j6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,q2,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q1,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,q1,q4,q0,j0,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,re,ut,ezr,erz,q1,q4,q0,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,q2,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,q1,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q1,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,re,ut,ezr,erz,q1,q4,q0,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,q2,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q1,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q1,q4,q0,q2]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j6⟩|q6|q6|q6
      ·linarith only[q0,q6]
      ·linarith only[q7,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q1,q4,q0,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q1,q4,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q1,q4,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q1,q4,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,q1,q4,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,re,ut,ezr,erz,q1,q4,q0,j0,j6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,q1,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,q1,q4,q0,j0,q6]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,re,ut,ezr,erz,q1,q4,q0,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q1,q4,q0,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,q1,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q2]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j9⟩|q2|q2|q2
       ·linarith only[q0,q2]
       ·linarith only[q7,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,re,ut,ezr,erz,q1,q4,q0,j0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q1,q4,q0,q2,j9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q1,q4,q0,j0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q0,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.q.ha,h.pay.pos,h.pay.pole.1,h.pay.floor,re,ezr,erz,q1,q4,j3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
  ·rcases mix with ⟨q3,q4,j3,j7⟩|⟨q3,q4,j3,j7,f3⟩|⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·rcases h.fix with q5|⟨q5,j1,j5⟩
    ·rcases h.noGPay with q0|⟨q0,q7⟩|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,ut,erz,az,q1,q4,q5,q0]
     ·linarith only[q5,q0]
     ·rcases h.zeros60 with ⟨q6,j6⟩|⟨q6,j6⟩|⟨q6,j6,f1,f2⟩|⟨q6,j6,f1,f2⟩|⟨q6,j6,f1,f2⟩|⟨q6,j6,f1,f2⟩|⟨q6,j6,f1,f2⟩
      ·linarith only[q5,q6]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,q1,q4,q0,j6]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q1,q4,q5,f2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q1,q4,f2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ez,erz,q1,q4,q5,f1,f2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q1,q4,q0,f2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,q1,q4,q0,f2]
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·linarith only[q5,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,q1,q4,q7]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
  ·rcases h.fix with q3|⟨q3,q4,j3⟩
   ·rcases mix with ⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4,f4⟩|⟨q5,j1⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩
    ·linarith only[q1,q5]
    ·linarith only[q1,q5]
    ·linarith only[q1,q5]
    ·linarith only[q1,q5]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,re,ut,rb,erz,hz.hw,q1,q3,j1]
    ·linarith only[q1,q5]
    ·linarith only[q1,q5]
    ·linarith only[q1,q5]
   ·rcases h.cash67 with q5|⟨q5,j1⟩
    ·linarith only[q3,q5]
    ·rcases mix with ⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0,f6⟩|⟨q0,q7⟩|⟨q0,q7,j2⟩|⟨q0,q7⟩|⟨q0,q7,j2⟩|⟨q0,q7,j2⟩|⟨q0,q7⟩
     ·linarith only[q1,q0]
     ·linarith only[q1,q0]
     ·linarith only[q1,q0]
     ·linarith only[q1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.cz,h.pay.floor,un,ez,ezr,erz,hz.hw,q1,j1,q7]
     ·linarith only[q1,q0]
     ·linarith only[q1,q0]
     ·linarith only[q1,q0]
  ·rcases mix with ⟨q3,q4,j3,j7⟩|⟨q3,q4,j3,j7,f3⟩|⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q1,j3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q1,q4,j3]
   ·rcases h.vCases with q5|⟨q5,j1,j5,j4,f4,g2⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
     ·linarith only[h.q.hv.1,ez,kwz,q3,q0]
     ·rcases h.uCases with q6|⟨q6,j6,f1,f2,g4⟩
      ·rcases splitMultiple53 hb0 (by decide) (-3) with q2|q2
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,kwz,q4,q5,q6,q2]
       ·rcases h.zeros60 with ⟨q9,f0⟩|⟨q9,f0⟩|⟨q9,f0,f9,g0⟩|⟨q9,f0,f9,g0⟩|⟨q9,f0,f9,g0⟩|⟨q9,f0,f9,g0⟩|⟨q9,f0,f9,g0⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,q4,q5,q0,q6,q2,q9]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j8|j8
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,q4,q5,q0,q6,q2,f0,j8]
         ·rcases step53 w (0) with f8|f8
          ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.cz,h.pay.pos,h.pay.pole.1,q4,q5,q0,q6,q2,f8]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ez,q3,q4,q6,f8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,q3,q4,q5,q6,f0,f9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,q3,q4,q5,q6,f0,f9,g0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,q3,q4,q5,q6,f0,f9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,ez,q3,q4,q5,q6,f0,f9,g0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ez,q3,q4,q6,f0,f9,g0]
      ·rcases h.fix with q2|⟨q2,j9,g8⟩
       ·linarith only[j6,q2]
       ·rcases h.cash67 with q9|⟨q9,f0⟩
        ·linarith only[j6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,uk,q3,q4,q5,q0,q6,f1,f0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,kz,kwz,q3,q4,q5,g2,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,f5⟩|⟨q1,q8,f5⟩|⟨q1,q8⟩
  ·rcases costs53 mix hp with ⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩
   ·rcases hf with q5|q5
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,uk,cm,hg,ie,q4,q5]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q1,q4,q5]
   ·rcases hf with q5|q5
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q1,j3,q5]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q1,j3,q5]
   ·linarith only[q1,q3]
   ·linarith only[q1,q3]
  ·rcases h.far1 hg more q1 with q3|q3
   ·rcases costs53 mix hp with ⟨q5,j1⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩
    ·linarith only[q1,q5]
    ·rcases hf with q0|q0
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q1,j5,q0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q1,j5,q0]
    ·linarith only[q1,q5]
    ·linarith only[q1,q5]
   ·rcases hf with q5|q5
    ·rcases h.bucket hg with q0|⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7⟩
     ·linarith only[q3,q0]
     ·rcases costs53 mix hp with ⟨q6,j6⟩|⟨q6,j6,f1⟩|⟨q6,j6,f1⟩|⟨q6,j6⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q1,q3,q5,q7,f1]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
     ·rcases costs53 mix hp with ⟨q6,j6⟩|⟨q6,j6,f1⟩|⟨q6,j6,f1⟩|⟨q6,j6⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q1,q5,q0,q7,f1]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
     ·rcases costs53 mix hp with ⟨q6,j6⟩|⟨q6,j6,f1⟩|⟨q6,j6,f1⟩|⟨q6,j6⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q1,q5,q0,q7,f1]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
    ·rcases h.bucket hg with q0|⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7⟩
     ·linarith only[q3,q0]
     ·rcases costs53 mix hp with ⟨q6,j6⟩|⟨q6,j6,f1⟩|⟨q6,j6,f1⟩|⟨q6,j6⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q1,q3,q5,q7,f1]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
     ·rcases costs53 mix hp with ⟨q6,j6⟩|⟨q6,j6,f1⟩|⟨q6,j6,f1⟩|⟨q6,j6⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q1,q5,q0,q7,f1]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
     ·rcases costs53 mix hp with ⟨q6,j6⟩|⟨q6,j6,f1⟩|⟨q6,j6,f1⟩|⟨q6,j6⟩
      ·linarith only[q1,q6]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q1,q5,q0,q7,f1]
      ·linarith only[q1,q6]
      ·linarith only[q1,q6]
  ·rcases costs53 mix hp with ⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩
   ·linarith only[q1,q3]
   ·linarith only[q1,q4]
   ·linarith only[h.q.hi,h.b0,h.cz,h.pay.pos,um,ut,cm,hg,ie,ef,gr,her,q1,q4,j3]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q3,q4]
  ·rcases costs53 mix hp with ⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩
   ·linarith only[q1,q3]
   ·linarith only[q1,q4]
   ·linarith only[q1,q3]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q1,q4]
  ·rcases costs53 mix hp with ⟨q3,q4⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩
   ·linarith only[q1,q3]
   ·linarith only[q1,q4]
   ·linarith only[q1,q3]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q1,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o7:=h.pay.pos;have o8:=h.q.he.1;have t0:=h.q.hv.1;have t2:=h.q.hc;have t4:=h.q.hi;have t6:=h.q.ha;have t9:=h.cz;have w1:=h.b0;have w3:=h.so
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
   ·rcases nu2 with q3|q3
    ·rcases nu with q5|q5
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,hL,q3,q0,q7]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,q5,q7,j0]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,q5,q7,j0]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,q5,q0,j2]
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,hL,wax0,q5,q7]
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,q5,q7,j0]
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,q5,q7,j0]
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,q5,q0,j2]
    ·rcases nu with q5|q5
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,hL,q3,q0,q7]
      ·linarith only[t2,o8,t4,t0,w1,w3,t9,o7,o4,un,av,hg,hs,wax0,q5,q7,j0]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,q5,q7,j0]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,q5,q0,j2]
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,hL,q3,q0,q7]
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,q5,q7,j0]
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,q5,q7,j0]
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,q5,q0,j2]
   ·rcases nu2 with q3|q3
    ·rcases nu with q5|q5
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax1,q3,q0,q7]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax1,q3,q0,j0]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax1,q5,j0]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,q5,q0,j2]
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,o8,t4,t0,w1,w3,t9,o7,o4,un,av,hg,hs,wax1,q3,q0,q7]
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,wax1,q5,j0]
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,wax1,q5,j0]
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,q5,q0,j2]
    ·rcases nu with q5|q5
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax1,q3,q0,q7]
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax1,q3,q0,j0]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax1,q5,j0]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,q5,q0,j2]
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax1,q3,q0,q7]
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax1,q3,q0,j0]
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,wax1,q5,j0]
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,q5,q0,j2]
   ·rcases nu2 with q3|q3
    ·rcases nu with q5|q5
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax1,q3,q0,q7]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax1,q3,q0,j0]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax1,q3,q0,j0]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,q5,q0,j2]
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax1,q3,q0,q7]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax1,q3,q0,j0]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax1,q3,q0,j0]
      ·linarith only[t2,o8,t4,w1,w3,t9,o7,ut,av,hg,ie,hs,lmu2,wax0,q3,q5,q0,j2]
    ·rcases nu with q5|q5
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax1,q3,q0,q7]
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax1,q3,q0,j0]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,wax1,q5,j0]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,q5,q0,j2]
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax1,q3,q0,q7]
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax1,q3,q0,j0]
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax1,q3,q0,j0]
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,q5,q0,j2]
   ·rcases nu2 with q3|q3
    ·rcases nu with q5|q5
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,q3,q0,q7]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,q3,q0,j0]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,q3,q0,j0]
      ·linarith only[t2,o8,t4,w1,w3,t9,o7,o4,un,av,ue,hs,rv,lmu2,g0x0,q3,j2]
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,q3,q0,q7]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,q3,q0,j0]
      ·linarith only[t2,o8,t4,t0,t6,w1,w3,t9,o7,o4,av,hg,hs,wax0,q3,q0,j0]
      ·linarith only[t2,o8,t4,w1,w3,t9,o7,o4,un,av,ue,hs,rv,lmu2,g0x0,q3,j2]
    ·rcases nu with q5|q5
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,q3,q0,q7]
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,q3,q0,j0]
      ·linarith only[t2,o8,t4,w1,w3,t9,o7,ut,av,hg,ie,hs,lmu,wax0,q3,q5,q0,j0]
      ·linarith only[t2,o8,t4,w1,w3,t9,o7,o4,un,av,ue,hs,rv,lmu,g0x0,q5,j2]
     ·rcases eqn2 with ⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,q3,q0,q7]
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,q3,q0,j0]
      ·linarith only[t2,t4,w1,w3,t9,o7,um,ut,uv,hg,ie,hs,wax0,q3,q0,j0]
      ·linarith only[t2,o8,t4,h.q.hr,w1,w3,t9,o7,o4,ue,ie,hs,g0x0,wax0,j2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·linarith only[o8,t4,t0,t6,w1,w3,t9,o7,o4,av,cm,hs,hL,lmu2,g0x0,y2,q3]
   ·linarith only[o8,t4,w1,w3,t9,o7,o4,ur,cm,ie,hs,rv,lmu2,g0x0,y2,q3]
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
   ·rcases extra with ⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3,_⟩|⟨q3,q4⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hw,high.eq,wax0,wax1,j3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases extra with ⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3,_⟩|⟨q3,q4⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·rcases splitGap53 h.q.hp (by decide) (14) with q5|q5
     ·rcases step53 r (28) with q0|q0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
      ·rcases h.uCases with q6|⟨q6,j6,f1,f2,g4⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,q4,q5,q0,q6]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,q5,f1]
     ·rcases h.uCases with q0|⟨q0,q7,j2,j0,f6⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,q4,q5,q0]
      ·rcases step53 r (30) with q6|q6
       ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,q5,j2,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,g0x0,wax0,q4,q0,q7,q6]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases extra with ⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3,_⟩|⟨q3,q4⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,j7]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases extra with ⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3,_⟩|⟨q3,q4⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·rcases step53 r (22) with q5|q5
     ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q5,q0]
     ·rcases h.uCases with q0|⟨q0,q7,j2,j0,f6⟩
      ·rcases h.vCases with q6|⟨q6,j6,f1,f2,g4,g9⟩
       ·rcases splitGap53 h.q.hp (by decide) (11) with q2|q2
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,j3,q5,q0,q6,q2]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,j3,q0,q6,q2]
       ·rcases splitGap53 h.q.hp (by decide) (11) with q2|q2
        ·linarith only[h.q.he.2,hg,high.eq,wax0,j6,f2,q2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,j3,q0,q6,j6,q2]
      ·rcases step53 k (21) with q6|q6
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,ie,high.eq,wax0,j3,q7,j2,q6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,uv,hg,high.eq,wax0,j3,q0,q7,j2,q6]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases extra with ⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3,_⟩|⟨q3,q4⟩
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·rcases h.mains60 high with ⟨q5,j1⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4,f4⟩|⟨q5,j1,j5,j4,f4⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·linarith only[q5,q0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q6|q6
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,h.pay.pos,av,hg,lm,high.w2,wax0,wax1,j3,q7,q6]
       ·rcases h.uCases with q2|⟨q2,j9,g8,y1,y3⟩
        ·rcases splitGap53 h.modT (by decide) (10) with q9|q9
         ·rcases step53 p (18) with j8|j8
          ·rcases step53 a (1) with f8|f8
           ·linarith only[h.q.he.1,h.q.hi,un,high.eq,g0x0,wax0,q7,q6,q9,j8,f8]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with g7|g7
            ·linarith only[ay,f8,g7]
            ·rcases step53 k (26) with g1|g1
             ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,q7,q9,j8,g1]
             ·linarith only[h.q.hc,h.q.hi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,j3,q7,q2,q9,j8,g1]
          ·rcases step53 k (26) with f8|f8
           ·linarith only[h.q.hc,h.q.hv.1,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,j3,q7,q6,q2,q9,f8]
           ·linarith only[h.q.hc,h.q.hi,h.cz,ie,high.eq,high.w2,g0x0,wax0,wax1,j3,q7,q6,q2,q9,f8]
         ·rcases step53 k (26) with j8|j8
          ·linarith only[h.q.hc,h.q.hv.1,h.cz,h.pay.pos,ie,high.eq,high.w5,g0x0,wax0,wax1,j3,q7,q6,q2,j8]
          ·rcases h.vCases with f8|⟨f8,o0,o1,o2,y5,o3⟩
           ·rcases step53 T (46) with g7|g7
            ·rcases splitGap53 h.modT (by decide) (11) with g1|g1
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,high.eq,g0x0,wax0,wax1,j3,q7,q6,q2,j8,f8,g1]
             ·linarith only[un,g7,g1]
            ·rcases splitGap53 h.modT (by decide) (11) with g1|g1
             ·linarith only[q2,g7,g1]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,j3,q6,q2,j8,f8,g1]
           ·linarith only[un,q9,y5]
        ·rcases splitGap53 h.q.hp (by decide) (11) with q9|q9
         ·linarith only[h.q.hc,h.cz,h.pay.pos,uv,ie,lm,high.eq,g0x0,wax0,wax1,j3,q7,q2,g8,q9]
         ·linarith only[h.q.hc,h.q.he.1,h.cz,h.pay.floor,uv,ie,high.eq,high.w5,g0x0,wax0,wax1,j3,q7,q2,q9]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
      ·rcases step53 p (53) with q6|q6
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,j1,j4,q0,q6]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.cz,ut,hg,lm,high.w2,wax0,wax1,j3,q5,j5,q0,q6]
      ·rcases h.vCases with q6|⟨q6,j6,f1,f2,g4,g9⟩
       ·rcases step53 p (79) with q2|q2
        ·linarith only[h.q.hc,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,j3,q5,j1,j4,q0,q6,q2]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,j3,q5,j1,q0,q6,q2]
       ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,j3,j4,q0,q6,j6,g9]
     ·rcases h.vCases with q0|⟨q0,q7,j2,j0,f6,f7⟩
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,j3,q5,j1,j4,q0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q0,q7]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,j3,q5,j1,j4]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,j3,q5,j1,j4]
    ·linarith only[wax0,q3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3⟩|⟨q3,q4⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3⟩|⟨q3,q4,j3,_⟩|⟨q3,q4⟩
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·linarith only[wax0,q3]
     ·rcases h.mains60 high with ⟨q5,j1⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4,f4⟩|⟨q5,j1,j5,j4,f4⟩
      ·rcases h.cash67 with q0|⟨q0,q7⟩
       ·linarith only[q5,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,q4,q7]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,wax0,q4,q5,j1,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax0,q4,q5,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,q4,q5,j1,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,q4,q5,j1,j4]
    ·rcases h.mains60 high with ⟨q3,q4⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3,j7⟩|⟨q3,q4,j3,j7,f3⟩|⟨q3,q4,j3,j7,f3⟩
     ·rcases h.cash67 with q5|⟨q5,j1⟩
      ·linarith only[q3,q5]
      ·rcases extra with ⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩|⟨q0,q7,j2⟩|⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩|⟨q0,q7,j2,_⟩|⟨q0,q7⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,ge8,j1,q7]
     ·rcases extra with ⟨q5,j1,j5,j4⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5,_⟩|⟨q5,j1⟩
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,ge8,q3,q4,j7,j1]
     ·rcases h.vCases with q5|⟨q5,j1,j5,j4,f4,g2⟩
      ·rcases extra with ⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩|⟨q0,q7,j2⟩|⟨q0,q7⟩|⟨q0,q7,j2,j0⟩|⟨q0,q7,j2⟩|⟨q0,q7,j2,_⟩|⟨q0,q7⟩
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[ge8,q0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.cz,ut,lm,high.eq,g0x0,ge8,q3,q4,j7,q5,q7]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j3,q5,j1]
     ·rcases extra with ⟨q5,j1,j5,j4⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5,_⟩|⟨q5,j1⟩
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,ge8,q3,q4,j7,j1]
     ·rcases extra with ⟨q5,j1,j5,j4⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5⟩|⟨q5,j1⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5⟩|⟨q5,j1,j5,_⟩|⟨q5,j1⟩
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[ge8,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,ge8,q3,q4,j7,j1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with q3|⟨q3,q4⟩|q3
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y2,q3]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y2,q3,q4]
   ·rcases h.mains60 high with ⟨q5,j1⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4⟩|⟨q5,j1,j5,j4,f4⟩|⟨q5,j1,j5,j4,f4⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·linarith only[q5,q0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y2,q3,q7]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y2,q3,q5,j1,j4]
    ·linarith only[h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,lm,high.eq,high.w2,g0x0,g0x1,y2,q3,q5,j1,j4]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y2,q3,q5,j1,j4]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y2,q3,q5,j1,j4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with q3|⟨q3,q4,j3⟩|q3
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y2,q3]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.w2,g0x0,g0x1,y2,q3,q4]
   ·linarith only[h.q.hL,h.q.he.1,h.cz,h.pay.pole.1,h.pay.floor,un,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y2,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,la,high.eq,high.w2,g0x1,y2]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

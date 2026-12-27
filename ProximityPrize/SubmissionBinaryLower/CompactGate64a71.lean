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
set_option linter.all false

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
  rcases cost with ⟨q3,q7,f9,g5⟩|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
  ·rcases mix with ⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f8⟩|⟨q1,q4⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q7,g5,f0]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q7,g5,f0,f8]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
  ·rcases mix with ⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f8⟩|⟨q1,q4⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·rcases h.fix with q0|⟨q0,q6,j5⟩
    ·rcases h.noGPay with q2|⟨q2,q8⟩|q2
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,erz,az,q3,q7,q4,q0,q2]
     ·linarith only[q0,q2]
     ·rcases h.zeros60 with ⟨q5,j0⟩|⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩
      ·linarith only[q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q7,q4,q2,j0]
      ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f6⟩|j4|j4|j4
       ·linarith only[q0,j4]
       ·linarith only[j0,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j6,j8,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q7,q4,j4,f6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j6,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j4]
      ·rcases h.zero66 with j4|j4|j4|j4
       ·linarith only[q0,j4]
       ·linarith only[j0,j4]
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f4⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f5⟩|j1|j1|j1
         ·linarith only[q0,j1]
         ·linarith only[j0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q7,q4,q0,j8,q9,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,f5]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j4,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f5⟩|j1|j1|j1
         ·linarith only[q0,j1]
         ·linarith only[j0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j4,f4,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j4,j1,f5]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j4,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j4,q9]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f5⟩|j1|j1|j1
         ·linarith only[q0,j1]
         ·linarith only[j0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q7,q4,q0,j8,j4,q9,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j4,j1,f5]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j4,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f5⟩|j1|j1|j1
         ·linarith only[q0,j1]
         ·linarith only[j0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j4,q9,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,f5]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j4,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f4⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q7,q4,j8,j4,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q7,q4,j8,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q7,q4,j8,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j6,j4,q9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q7,q4,q0,j6,j8]
      ·rcases h.neg hz with j4|⟨j4,f6⟩
       ·rcases h.vCases with q9|⟨q9,f4,g9,y5,y6,y8⟩
        ·rcases h.zero67 with j1|j1|j1|⟨j1,f5⟩|j1|j1|j1
         ·linarith only[q0,j1]
         ·linarith only[j0,j1]
         ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,f7⟩|j3|j3|j3
          ·linarith only[q0,j3]
          ·linarith only[j0,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j1,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3,f7]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3]
         ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,f7⟩|j3|j3|j3
          ·linarith only[q0,j3]
          ·linarith only[j0,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q7,q4,q0,j1,f5,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,j3,f7]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,q3,q7,q4,q0,j8,q9,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q7,q4,q0,q9,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,q3,q7,q4,q0,j8,q9,j1]
         ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,f7⟩|j3|j3|j3
          ·linarith only[q0,j3]
          ·linarith only[j0,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q7,q4,q0,j8,q9,j1,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q7,q4,q0,q9,f7]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,q3,q7,q4,q0,j8,q9,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q7,q4,q0,q9,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3]
         ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,f7⟩|j3|j3|j3
          ·linarith only[q0,j3]
          ·linarith only[j0,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q7,q4,q0,j8,j1,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3,f7]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q9
         linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,q7,q1,q4,j8,j4,q9,f4,y8,ve,vr]
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f4⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q7,q4,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,q7,q4,j4,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,av,ezr,q3,q7,q4,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,q7,q4,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,q7,q4,j4,q9]
      ·rcases h.zero67 with j4|j4|j4|⟨j4,f6⟩|j4|j4|j4
       ·linarith only[q0,j4]
       ·linarith only[j0,j4]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f4⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q7,q4,q9,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q7,q4,q0,j8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f4⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q7,q4,q0,j8,f6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q7,q4,q0,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q7,q4,q0,j8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q7,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q7,q4,q0,j8,j4]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f4⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,q3,q7,q4,q0,j8,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q7,q4,q0,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q7,q4,q0,j8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q7,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f4⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q7,q4,q0,j8,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q7,q4,q0,q9,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q7,q4,q0,j8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
    ·rcases h.cash67 with q2|⟨q2,q8⟩
     ·linarith only[q0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q3,q7,q4,q8]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,rb,ez,ezr,erz,az,hz.hw,q3,q7,q4,j2]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
  ·rcases h.fix with q1|⟨q1,q4,j2⟩
   ·rcases mix with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1,g0⟩|⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·rcases h.zeros60 with ⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩
     ·linarith only[q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,ut,uv,rb,ez,ezr,q3,q7,q1,q6,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ezr,erz,q3,q7,q1,q6,j9]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q7,q6,j9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,q3,q7,q1,q6,j7,j9]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,rb,ez,ezr,q3,q7,q1,q6,j9]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,q7,q6,j9]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·linarith only[q1,q0]
    ·rcases mix with ⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9,g1⟩|⟨q2,q8⟩|⟨q2,q8,j7⟩|⟨q2,q8⟩|⟨q2,q8,j7⟩|⟨q2,q8,j7⟩|⟨q2,q8⟩
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q3,q7,q6,q8]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
  ·rcases h.noGPay with q1|⟨q1,q4⟩|q1
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q1]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·linarith only[q1,q0]
    ·rcases mix with ⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9,g1⟩|⟨q2,q8⟩|⟨q2,q8,j7⟩|⟨q2,q8⟩|⟨q2,q8,j7⟩|⟨q2,q8,j7⟩|⟨q2,q8⟩
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,q3,q7,q6,q8]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
   ·rcases mix with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1,g0⟩|⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,av,ez,ezr,erz,hz.hw,q3,q7,q1,q6]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases mix with ⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f8⟩|⟨q1,q4⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q7,j2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q7,q4,j2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q7,q1,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7,f9⟩|⟨q3,q7,f9⟩|⟨q3,q7⟩
  ·rcases hf with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,cm,hg,ie,q7,q1,q6]
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q7,q1,q0,j5]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q7,q1,q6]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q7,q1,j5]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases h.far1 hg more q3 with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·rcases hf with q2|q2
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q3,q7,j5,q2]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q7,j5,q2]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
     ·linarith only[q1,q2]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j6⟩|⟨q5,j0,j6⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q3,q7,q1,q0,q8,j6]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j6⟩|⟨q5,j0,j6⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q3,q7,q0,q2,q8,j6]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j6⟩|⟨q5,j0,j6⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q3,q7,q0,q2,q8,j6]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
     ·linarith only[q1,q2]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j6⟩|⟨q5,j0,j6⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q7,q1,q0,q8,j6]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j6⟩|⟨q5,j0,j6⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q7,q0,q2,q8,j6]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j6⟩|⟨q5,j0,j6⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q7,q0,q2,q8,j6]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
  ·rcases id hp with q1|⟨q1,q4⟩|q1
   ·linarith only[q3,q1]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q6]
    ·linarith only[h.q.hi,h.b0,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,ef,gr,q3,f9,q4,j5]
    ·linarith only[q1,q0]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q1,q0]
    ·linarith only[q1,q6]
    ·linarith only[q1,q0]
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,f9,q1,q6]
  ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩
   ·linarith only[q3,q1]
   ·linarith only[q3,q4]
   ·linarith only[q3,q1]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,q3,f9,q4]
  ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩
   ·linarith only[q3,q1]
   ·linarith only[q3,q4]
   ·linarith only[q3,q1]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,q3,q7,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t1:=h.q.hv.1;have t3:=h.q.hc;have t5:=h.q.hi;have t7:=h.q.ha;have w0:=h.cz;have w3:=h.b0;have w4:=h.so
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
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩
      ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,hL,wax1,q1,q2,q8]
      ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax0,wax1,q0,q8,j9]
      ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax0,wax1,q0,q8,j9]
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax1,q0,q2,j7]
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩
      ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,hL,wax0,wax1,q0,q8]
      ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax1,q0,q8,j9]
      ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax1,q0,q8,j9]
      ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax1,q0,q2,j7]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,hL,wax1,q1,q5,j0]
       ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax1,q2,j0,j8]
       ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax0,wax1,q2,j0,j8]
       ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax0,wax1,q2,q5,j6]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,hL,wax1,q1,q5,j0]
       ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax1,q2,j0,j8]
       ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax1,q2,j0,j8]
       ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax1,q2,q5,j6]
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax0,wax1,q0,q2,j6]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax1,q0,q2,j6]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩
      ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax1,wax3,q1,q2,q8]
      ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax1,wax3,q1,q2,j9]
      ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax0,wax1,wax3,q0,j9]
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax3,q0,q2,j7]
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax1,wax3,q1,q2,q8]
      ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax1,wax3,q0,j9]
      ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax1,wax3,q0,j9]
      ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax3,q0,q2,j7]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax1,wax3,q1,q5,j0]
       ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax1,wax3,q1,q5,j8]
       ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax0,wax1,wax3,q2,j8]
       ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax0,wax3,q2,q5,j6]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax1,wax3,q1,q5,j0]
       ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax1,wax3,q1,q5,j8]
       ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax1,wax3,q2,j8]
       ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax3,q2,q5,j6]
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax0,wax3,q0,q2,j6]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax3,q0,q2,j6]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩
      ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax1,wax3,q1,q2,q8]
      ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax1,wax3,q1,q2,j9]
      ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax1,wax3,q1,q2,j9]
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax3,q0,q2,j7]
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩
      ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax1,wax3,q1,q2,q8]
      ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax1,wax3,q1,q2,j9]
      ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax1,wax3,q1,q2,j9]
      ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax3,q0,q2,j7]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax1,wax3,q1,q5,j0]
       ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax1,wax3,q1,q5,j8]
       ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax0,wax1,wax3,q2,j8]
       ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax0,wax3,q2,q5,j6]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax1,wax3,q1,q5,j0]
       ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax1,wax3,q1,q5,j8]
       ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,ie,hs,g0x0,wax1,wax3,q1,q0,j8]
       ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,ie,hs,g0x0,wax3,q1,q0,q5,j6]
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax0,wax3,q0,q2,j6]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax3,q0,q2,j6]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax2,q1,q2,q8]
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax2,q1,q2,j9]
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax2,q1,q2,j9]
      ·linarith only[t3,o9,t5,h.q.hs,h.bi,w0,o8,o5,av,uk,ur,hs,rv,lmu2,g0x0,wax2,q1,j7]
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩
      ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax0,wax2,q1,q2,q8]
      ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax0,wax2,q1,q2,j9]
      ·linarith only[t3,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,ie,hs,wax0,wax2,q1,q2,j9]
      ·linarith only[t3,o9,t5,h.q.hs,h.bi,w0,o8,o5,av,uk,ur,hs,rv,lmu2,g0x0,wax2,q1,j7]
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩
      ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax2,q1,q2,q8]
      ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax2,q1,q2,j9]
      ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax2,q1,q2,j9]
      ·linarith only[t3,o9,t5,h.q.hs,h.bi,w0,o8,o5,av,uk,ur,hs,rv,lmu,g0x0,wax2,q0,j7]
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩
      ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax2,q1,q2,q8]
      ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax2,q1,q2,j9]
      ·linarith only[t3,t5,w3,w4,w0,o8,um,ut,uv,hg,ie,hs,wax0,wax2,q1,q2,j9]
      ·linarith only[t3,t5,h.q.hr,h.q.hs,h.bi,w0,o8,o5,un,ue,ie,hs,g0x0,wax0,wax2,j7]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith only[o9,t5,t1,t7,w3,w4,w0,o8,o5,av,cm,hs,hL,lmu2,g0x0,y2,y,q1,q0]
    ·linarith only[o9,t5,t1,t7,w3,w4,w0,o8,o5,av,cm,hs,lmu2,lmu,g0x0,y2,y,q1,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
    ·rcases nu with q2|q2
     ·linarith only[o9,t5,t7,w3,w4,w0,o8,o5,av,cm,ie,hs,lmu,g0x0,y2,y,q1,q0,q2]
     ·linarith only[t5,w3,w4,w0,o8,um,ut,uv,cm,ie,hs,lmu2,g0x0,y2,y,q1,q0,q2]
    ·rcases nu with q2|q2
     ·linarith only[o9,t5,t7,w3,w4,w0,o8,o5,av,ur,cm,ie,hs,lmu,g0x0,y2,y,q1,q2]
     ·linarith only[o9,t5,w3,w4,w0,o8,o5,ut,ue,cm,ie,hs,g0x0,y2,y,q1,q0,q2]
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
   ·rcases extra with ⟨q1,q4,j2,f0⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2,_⟩|⟨q1,q4⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2,j2]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,q4,j2,f0⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2,_⟩|⟨q1,q4⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·rcases step53 r (57) with q0|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1,q4,q0]
     ·rcases h.uCases with q2|⟨q2,q8,j7,j9,g1⟩
      ·rcases h.vCases with q5|⟨q5,j0,j6,j8,y1,y9⟩
       ·rcases step53 k (35) with j4|j4
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,q4,q0,q2,j4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,q4,q0,q2,q5,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,q4,q2,q5,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,q4,q8,j7]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,q4,j2,f0⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2,_⟩|⟨q1,q4⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,wax3,f0]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,q4,j2,f0⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2,_⟩|⟨q1,q4⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
     ·rcases step53 r (44) with q2|q2
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q2]
      ·rcases h.uCases with q5|⟨q5,j0,j6,j8,y1⟩
       ·linarith only[h.q.hc,h.q.hL,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,la,high.eq,wax0,wax2,j2,q0,q2,q5]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,q0,j6]
     ·rcases h.uCases with q2|⟨q2,q8,j7,j9,g1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,j2,q0,q2]
      ·rcases step53 r (46) with q5|q5
       ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,q0,j7,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,g0x0,wax0,wax2,j2,q2,q8,q5]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,q4,j2,f0⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2,_⟩|⟨q1,q4⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1,g0⟩|⟨q0,q6,j5,f1,g0⟩
     ·rcases h.cash67 with q2|⟨q2,q8⟩
      ·linarith only[q0,q2]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
       ·rcases splitGap53 h.modT (by decide) (23) with j4|j4
        ·rcases step53 r (42) with q9|q9
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,q9]
         ·rcases h.vCases with j1|⟨j1,f5,o0,o1,g6,o2⟩
          ·rcases h.uCases with j3|⟨j3,f7,g4,y3,y0⟩
           ·rcases step53 a (0) with f2|f2
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,high.eq,g0x0,wax1,wax2,q1,j2,q8,q5,j4,q9,j1,j3,f2]
            ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q8,q5,j4,q9,j1,j3,f2]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q5,g4]
          ·linarith only[q0,g6]
        ·rcases step53 r (42) with q9|q9
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,q9]
         ·rcases h.vCases with j1|⟨j1,f5,o0,o1,g6,o2⟩
          ·rcases h.uCases with j3|⟨j3,f7,g4,y3,y0⟩
           ·rcases step53 T (99) with f2|f2
            ·rcases splitGap53 h.modT (by decide) (24) with f3|f3
             ·rcases step53 p (30) with d10x0|d10x0
              ·rcases step53 b (0) with d11x0|d11x0
               ·rcases step53 i (0) with d12x0|d12x0
                ·linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,q5,q9,d10x0,d12x0]
                ·linarith only[h.q.hc,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q8,q9,j1,j3,f3,d11x0,d12x0]
               ·rcases step53 p (27) with d12x0|d12x0
                ·linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,q8,q5,q9,f3,d12x0]
                ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q5,j4,q9,j1,j3,d11x0,d12x0]
              ·rcases step53 b (0) with d11x0|d11x0
               ·rcases step53 i (0) with d12x0|d12x0
                ·rcases step53 k (53) with d13x0|d13x0
                 ·linarith only[lm,high.eq,g0x0,wax0,q5,q9,d12x0,d13x0]
                 ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.cz,h.pay.floor,g0x0,wax1,wax2,q1,j2,q5,j4,q9,j1,j3,d11x0,d13x0]
                ·linarith only[h.q.hc,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j2,j4,q9,j1,j3,d10x0,d11x0,d12x0]
               ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q5,j4,q9,j1,j3,d10x0,d11x0]
             ·linarith only[un,f2,f3]
            ·rcases step53 k (52) with f3|f3
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,f3]
             ·rcases step53 p (27) with d10x0|d10x0
              ·rcases step53 b (0) with d11x0|d11x0
               ·rcases step53 i (0) with d12x0|d12x0
                ·linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,q5,f3,d10x0,d12x0]
                ·linarith only[h.q.hc,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,j2,q8,q9,j1,j3,f3,d11x0,d12x0]
               ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,j2,q8,q5,q9,j1,j3,f3,d11x0]
              ·rcases step53 b (0) with d11x0|d11x0
               ·rcases step53 i (0) with d12x0|d12x0
                ·linarith only[h.q.hc,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q5,q9,j1,j3,f2,d11x0,d12x0]
                ·linarith only[h.q.hc,h.cz,ie,high.eq,g0x0,wax0,wax1,wax2,j2,q8,q9,j1,j3,f3,d10x0,d11x0,d12x0]
               ·linarith only[h.q.hc,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,j2,q8,q5,q9,j1,j3,f3,d10x0,d11x0]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q5,g4]
          ·linarith only[un,j4,g6]
       ·rcases h.uCases with j4|⟨j4,f6,g2,g3,g7⟩
        ·rcases step53 p (48) with q9|q9
         ·rcases step53 T (84) with j1|j1
          ·rcases step53 k (53) with j3|j3
           ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,q8,q9,j1,j3]
           ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,j2,q8,j4,q9,j1,j3]
          ·rcases step53 k (53) with j3|j3
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with f2|f2
            ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,q5,j3,f2]
            ·rcases splitGap53 h.modT (by decide) (22) with f3|f3
             ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,ya,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,j2,q8,j4,j3,f2,f3]
             ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,ya,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,j2,q5,j4,j3,f2,f3]
           ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,j2,q8,q5,j4,q9,j3]
         ·rcases step53 k (53) with j1|j1
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,j2,q8,q5,j4,q9,j1]
          ·rcases h.vCases with j3|⟨j3,f7,g4,y3,y0,o4⟩
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f2|f2
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ay,high.eq,g0x0,wax0,wax1,wax2,j2,q8,q5,j4,j3,f2]
            ·rcases step53 T (91) with f3|f3
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,j2,q8,q5,j4,j1,j3,f3]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,j2,q5,j4,j1,j3,f3]
           ·linarith only[q0,y0]
        ·rcases step53 k (53) with q9|q9
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j1|j1
          ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,q5,q9,j1]
          ·rcases step53 r (44) with j3|j3
           ·linarith only[h.q.hv.1,ya,hg,ie,lm,q5,j1,j3]
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,j2,q8,q9,j3]
         ·rcases step53 r (44) with j1|j1
          ·linarith only[hg,high.eq,wax0,g2,q9,j1]
          ·rcases splitGap53 h.q.hp (by decide) (22) with j3|j3
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,wax2,j2,q8,j4,q9,j1,j3]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,wax2,j2,q8,j4,q9,j3]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
      ·rcases step53 r (42) with q5|q5
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q6,q5]
       ·rcases h.vCases with j4|⟨j4,f6,g2,g3,g7,o3⟩
        ·rcases step53 p (158) with q9|q9
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,q6,f1,q2,q9]
         ·rcases step53 k (53) with j1|j1
          ·linarith only[h.q.hc,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j2,q0,j5,q2,q5,j4,q9,j1]
          ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,g0x0,wax1,wax2,q1,j2,q0,f1,q2,q5,j4,j1]
        ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q2,j4,f6]
      ·rcases h.vCases with q5|⟨q5,j0,j6,j8,y1,y9⟩
       ·rcases h.highCash64 high with ⟨j4,f6⟩|j4|⟨j4,f6,g2,g3⟩|⟨j4,f6,g2,g3⟩
        ·linarith only[q0,j4]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j2,q0,f1,q2,q5,j4]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j2,q0,q6,q2,q5,g3]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j2,q0,q6,q2,q5,g2,g3]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,j2,f1,q2,q5,j0,y9]
     ·rcases h.vCases with q2|⟨q2,q8,j7,j9,g1,y4⟩
      ·rcases step53 k (53) with q5|q5
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q6,q2,q5]
       ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j2,q0,j5,f1,q2,q5]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q2,q8]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q0,q6,f1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q0,q6,f1]
    ·linarith only[wax0,q1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f8⟩|⟨q1,q4,j2,f0,f8⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·linarith only[q1,q0]
      ·rcases extra with ⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩|⟨q2,q8,j7⟩|⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩|⟨q2,q8,j7,_⟩|⟨q2,q8⟩
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
        ·rcases splitGap53 h.modT (by decide) (55) with j4|j4
         ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q6,q8,q5,j4]
         ·rcases step53 r (42) with q9|q9
          ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,q9]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7,q6,q8,q5,q9]
        ·rcases h.uCases with j4|⟨j4,f6,g2,g3,g7⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,y7,q6,q8,q5,j4]
         ·rcases step53 k (69) with q9|q9
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,y7,q6,q8,q5,q9]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,g0x0,eq7,y7,q6,q8,j4,g2,q9]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,y7,q1,q4,f0,q6,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,y7,q1,q4,j2,f0,q6,q2]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·rcases h.vCases with q2|⟨q2,q8,j7,j9,g1,y4⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q1,q4,f0,q6,q2]
       ·linarith only[h.q.he.2,h.q.hi,high.w2,j2,q2,q8]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q1,q4,f0,q6]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q1,q4,f0,q6]
    ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f8⟩|⟨q1,q4,j2,f0,f8⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·linarith only[q1,q0]
      ·rcases extra with ⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩|⟨q2,q8,j7⟩|⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩|⟨q2,q8,j7,_⟩|⟨q2,q8⟩
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q6,q8]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q1,q4,f0,q6]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,wax1,ge8,q1,q4,f0,q6]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q1,q4,f0,q6]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q1,q4,f0,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with q1|⟨q1,q4⟩|q1
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,y2,q1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,y2,q1,q4]
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1,g0⟩|⟨q0,q6,j5,f1,g0⟩
    ·rcases h.cash67 with q2|⟨q2,q8⟩
     ·linarith only[q0,q2]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q1,q8]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,y2,q1,q0,q6,f1]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,g0x1,y,y2,q1,q0,q6,f1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q1,q0,q6,f1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q1,q0,q6,f1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with q1|⟨q1,q4,j2⟩|q1
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,y2,q1]
   ·linarith only[h.q.he.1,h.q.hi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q1,q4]
   ·linarith only[h.q.hL,h.q.he.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q1]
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
  rcases cost with ⟨q3,q7,f9,g5⟩|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,q3,f9,g5]
  ·rcases h.noGPay with q1|⟨q1,q4⟩|q1
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,erz,az,q3,q7,q1]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,av,ezr,erz,q3,q7,q1,q4]
   ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,av,ez,ezr,erz,q3,q7,q0,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,q3,q7,q1,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q7,f1]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q6,q2]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j0⟩|q5|q5|q5
      ·linarith only[q0,q5]
      ·linarith only[q6,q5]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,q3,q7,q5]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q7,j0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q7,f1,q5]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q7,q5]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q7,q5]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j0⟩|q5|q5|q5
      ·linarith only[q0,q5]
      ·linarith only[q6,q5]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q7,q2,q5]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q7,q2,j0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q7,f1,q5]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q7,q2,q5]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q7,q2,q5]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,re,ut,ue,erz,q3,q7,j5,f1]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q8⟩|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q6,q2]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q7,q2]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q7,q8]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q7,f1,q2]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q7,q2]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q7,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q8⟩|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q6,q2]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q7,q2]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q7,q8]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,q3,q7,f1,q2]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q7,q2]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q7,q2]
  ·rcases h.zeros60 with ⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0⟩
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,av,ezr,erz,q3,q7,q1,q4]
   ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,uv,rb,ez,ezr,q3,q7,q4]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q7,f0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q7,f0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,re,ut,ue,erz,q3,q7,j2,f0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,q7,f0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,q7,f0]
  ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,rb,ez,erz,q3,q7]
  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q3,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7,f9⟩|⟨q3,q7,f9⟩|⟨q3,q7⟩
  ·rcases hf with q1|q1
   ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,cm,hg,ie,q7,q1]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,q3,q7,q1]
  ·rcases h.far1 hg more q3 with q1|q1
   ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,gr,her,q3,q7,q1]
   ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,gr,q3,q7,q1]
  ·linarith only[h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,ef,gr,her,q3,f9]
  ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,q3,f9]
  ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,q3,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t1:=h.q.hv.1;have t3:=h.q.hc;have t5:=h.q.hi;have w0:=h.cz;have w3:=h.b0;have w4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[t3,o9,t5,t1,h.q.ha,w3,w4,w0,o8,o5,ut,hg,hs,hX,wax0,wax1,q1]
    ·linarith only[t3,t5,h.q.hv.2,w3,w4,w0,o8,o5,ut,hg,ie,hs,hX,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[t3,o9,t5,t1,h.q.ha,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax2,wax3,q1]
    ·linarith only[t3,t5,h.q.hv.2,w3,w4,w0,o8,o5,ut,hg,ie,hs,wax0,wax2,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[t3,o9,t5,t1,h.q.ha,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax2,wax3,q1]
    ·linarith only[t3,t5,h.q.hv.2,w3,w4,w0,o8,o5,ut,hg,ie,hs,wax0,wax2,wax3,q1]
   ·linarith only[t3,o9,t5,h.q.hr,h.q.hs,h.bi,w0,o8,o5,ut,hs,rv,g0x0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[o9,t5,t1,h.q.ha,w3,w4,w0,o8,o5,ut,cm,hs,hX,xmu,g0x0,y,q1]
   ·linarith only[o9,t5,h.q.hs,w3,w4,w0,o8,o5,ut,cm,hs,rv,xmu,g0x0,y,q1]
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
   ·rcases step53 r (57) with q1|q1
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,ie,high.eq,wax0,wax1,q1]
    ·rcases h.vCases with q0|⟨q0,q6,j5,f1,g0,g8⟩
     ·rcases step53 k (35) with q2|q2
      ·rcases step53 e (0) with q5|q5
       ·linarith only[h.q.hv.1,h.b0,h.so,ie,wax0,q1,q2,q5]
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,un,ut,g0x0,wax0,wax1,q1,q2,q5]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,q1,q0,q2]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,q0,q6,g8]
   ·rcases splitGap53 h.q.hp (by decide) (25) with q1|q1
    ·rcases step53 k (37) with q0|q0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
     ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax2,wax3,q1,q0]
    ·rcases h.highCash64 high with ⟨q0,q6⟩|q0|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,ie,high.eq,g0x0,wax0,wax2,wax3,q1,q0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,high.eq,g0x0,wax0,wax2,wax3,q1,q0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,high.eq,wax0,wax2,wax3,q6]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,ut,hg,high.eq,wax0,wax2,wax3,j5]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q1|q1
    ·rcases step53 r (44) with q0|q0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pos,un,ut,yn,ya,hg,la,high.eq,wax0,wax1,wax2,q1,q0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,g0x0,wax0,wax1,wax2,q1]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f8⟩|⟨q1,q4,j2,f0,f8⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q1,q4]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q0|q0
      ·rcases step53 r (42) with q2|q2
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q4,q2]
       ·rcases h.vCases with q5|⟨q5,j0,j6,j8,y1,y9⟩
        ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,av,high.eq,g0x0,wax0,y7,j2,f0,q0,q2,q5]
        ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q0,q5,j0]
      ·rcases h.vCases with q2|⟨q2,q8,j7,j9,g1,y4⟩
       ·rcases h.highCash64 high with ⟨q5,j0⟩|q5|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩
        ·linarith only[q1,q5]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,y7,f0,q0,q2,q5]
        ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,y7,q4,q0,q2,j0,j8]
        ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,y7,q4,q0,q2,j6,j8]
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,y7,f0,q0,q2,q8,y4]
     ·rcases h.vCases with q0|⟨q0,q6,j5,f1,g0,g8⟩
      ·rcases step53 k (69) with q2|q2
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q4,q0,q2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,eq7,y7,f0,q0,q2]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j2,q0,q6]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q4,f0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q4,f0]
    ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f8⟩|⟨q1,q4,j2,f0,f8⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q1,q4]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax1,ge8,q4,f0]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax1,ge8,f0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,q4,f0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,q4,f0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q1|⟨q1,q4,j2⟩|q1
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,high.eq,g0x0,g0x1,y,q1]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,g0x0,g0x1,y,q1,j2]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q1]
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
  rcases cost with ⟨q3,q7,f9,g5⟩|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
  ·rcases mix with ⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f8⟩|⟨q1,q4⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q7,g5,f0]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q7,g5,f0,f8]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
  ·rcases mix with ⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f8⟩|⟨q1,q4⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·rcases h.fix with q0|⟨q0,q6,j5⟩
    ·rcases h.noGPay with q2|⟨q2,q8⟩|q2
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,erz,az,q3,q7,q4,q0,q2]
     ·linarith only[q0,q2]
     ·rcases h.zeros60 with ⟨q5,j0⟩|⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩
      ·linarith only[q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q7,q4,q2,j0]
      ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,f6⟩|j4|j4|j4
       ·linarith only[q0,j4]
       ·linarith only[j0,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j6,j8,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,q3,q7,q4,q0,j4,f6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j6,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j4]
      ·rcases h.zero66 with j4|j4|j4|j4
       ·linarith only[q0,j4]
       ·linarith only[j0,j4]
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f4⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f5⟩|j1|j1|j1
         ·linarith only[q0,j1]
         ·linarith only[j0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q7,q4,q0,j8,q9,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q7,q4,q0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,q3,q7,q4,q0,j4,j1,f5]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j4,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f5⟩|j1|j1|j1
         ·linarith only[q0,j1]
         ·linarith only[j0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,f4,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q7,q4,q0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j4,j1,f5]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j4,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j4,q9]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f5⟩|j1|j1|j1
         ·linarith only[q0,j1]
         ·linarith only[j0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j4,q9,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q7,q4,q0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j4,j1,f5]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j4,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,f5⟩|j1|j1|j1
         ·linarith only[q0,j1]
         ·linarith only[j0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,q9,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,f5]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j4,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j1]
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f4⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q7,q4,j4,q9,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q7,q4,q0,j8,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q7,q4,j8,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j6,j4,q9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q7,q4,q0,j6,j8]
      ·rcases h.neg hz with j4|⟨j4,f6⟩
       ·rcases h.vCases with q9|⟨q9,f4,g9,y5,y6,y8⟩
        ·rcases h.zero67 with j1|j1|j1|⟨j1,f5⟩|j1|j1|j1
         ·linarith only[q0,j1]
         ·linarith only[j0,j1]
         ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,f7⟩|j3|j3|j3
          ·linarith only[q0,j3]
          ·linarith only[j0,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j1,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,j3,f7]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3]
         ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,f7⟩|j3|j3|j3
          ·linarith only[q0,j3]
          ·linarith only[j0,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q7,q4,q0,j8,f5,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,j3,f7]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q7,q4,q0,j8,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q7,q4,q0,q9,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,q3,q7,q4,q0,j8,q9,j1]
         ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,f7⟩|j3|j3|j3
          ·linarith only[q0,j3]
          ·linarith only[j0,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j1,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q7,q4,q0,q9,f7]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,q3,q7,q4,q0,j8,q9,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q7,q4,q0,q9,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3]
         ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,f7⟩|j3|j3|j3
          ·linarith only[q0,j3]
          ·linarith only[j0,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j1,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3,f7]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q7,q4,q0,j3]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q9
         linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,q7,q1,q4,j8,j4,q9,f4,y8,ve,vr]
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f4⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q7,q4,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,q7,q4,j4,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pole.1,un,ezr,q3,q7,q4,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,q7,q4,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,q7,q4,j4,q9]
      ·rcases h.zero67 with j4|j4|j4|⟨j4,f6⟩|j4|j4|j4
       ·linarith only[q0,j4]
       ·linarith only[j0,j4]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f4⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q7,q4,q0,j8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f4⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,f6,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q7,q4,q0,j8,j4]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f4⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q7,q4,q0,j8,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q7,q4,q0,j8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f4⟩|q9|q9|q9
        ·linarith only[q0,q9]
        ·linarith only[j0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,q4,q0,j8,j4,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q7,q4,q0,j8,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q7,q4,q0,q9]
    ·rcases h.cash67 with q2|⟨q2,q8⟩
     ·linarith only[q0,q2]
     ·rcases splitGap53 h.modT (by decide) (34) with q5|q5
      ·rcases step53 k (15) with j4|j4
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,av,ezr,erz,q3,q7,q4,q8,q5,j4]
       ·rcases step53 T (129) with q9|q9
        ·rcases splitGap53 h.modT (by decide) (32) with j1|j1
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,ur,ue,erz,az,q3,q7,q4,q8,j4,j1]
         ·linarith only[un,q9,j1]
        ·rcases splitGap53 h.modT (by decide) (32) with j1|j1
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.floor,ezr,erz,az,q3,q7,q4,q8,j4,q9,j1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.floor,re,av,ezr,erz,q3,q7,q4,q8,j4,j1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,un,ezr,erz,q3,q7,q4,q5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,rb,ez,ezr,erz,az,hz.hw,q3,q7,q4,j2]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
  ·rcases h.fix with q1|⟨q1,q4,j2⟩
   ·rcases mix with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1,g0⟩|⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·rcases h.zeros60 with ⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩
     ·linarith only[q1,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,ut,uv,rb,ez,ezr,q3,q7,q1,q6,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ezr,erz,q3,q7,q1,q6,j9]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q7,q6,j9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,q3,q7,q1,q6,j7,j9]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,rb,ez,ezr,q3,q7,q1,q6,j9]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q3,q7,q6,j9]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·linarith only[q1,q0]
    ·rcases mix with ⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9,g1⟩|⟨q2,q8⟩|⟨q2,q8,j7⟩|⟨q2,q8⟩|⟨q2,q8,j7⟩|⟨q2,q8,j7⟩|⟨q2,q8⟩
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q3,q7,q6,q8]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
  ·rcases h.noGPay with q1|⟨q1,q4⟩|q1
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q1]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·linarith only[q1,q0]
    ·rcases mix with ⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9,g1⟩|⟨q2,q8⟩|⟨q2,q8,j7⟩|⟨q2,q8⟩|⟨q2,q8,j7⟩|⟨q2,q8,j7⟩|⟨q2,q8⟩
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,q3,q7,q6,q8]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
     ·linarith only[q3,q2]
   ·rcases mix with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1,g0⟩|⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,av,ez,ezr,erz,hz.hw,q3,q7,q1,q6]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases mix with ⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f8⟩|⟨q1,q4⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[q3,q1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q7,j2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q7,q4,j2]
   ·rcases h.vCases with q0|⟨q0,q6,j5,f1,g0,g8⟩
    ·rcases h.fix with q2|⟨q2,q8,j7⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,ut,kwz,q7,q1,q4,q0,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,av,uk,kwz,q7,q1,q4,q0,q2,j7]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,kwz,q7,q1,q4,q0,g8,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7,f9⟩|⟨q3,q7,f9⟩|⟨q3,q7⟩
  ·rcases hf with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,cm,hg,ie,q7,q1,q6]
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q3,q7,q1,j5]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q7,q1,q6]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q7,q1,j5]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases h.far1 hg more q3 with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·rcases hf with q2|q2
     ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,q3,q7,j5,q2]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q7,j5,q2]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
     ·linarith only[q1,q2]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j6⟩|⟨q5,j0,j6⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q3,q7,q1,q0,q8,j6]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j6⟩|⟨q5,j0,j6⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q3,q7,q0,q2,q8,j6]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j6⟩|⟨q5,j0,j6⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ie,q3,q7,q0,q2,q8,j6]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
     ·linarith only[q1,q2]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j6⟩|⟨q5,j0,j6⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q7,q1,q0,q8,j6]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j6⟩|⟨q5,j0,j6⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q7,q0,q2,q8,j6]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j0⟩|⟨q5,j0,j6⟩|⟨q5,j0,j6⟩|⟨q5,j0⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q7,q0,q2,q8,j6]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
  ·rcases id hp with q1|⟨q1,q4⟩|q1
   ·linarith only[q3,q1]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q6]
    ·linarith only[h.q.hi,h.b0,h.cz,h.pay.pos,um,ut,uv,cm,ie,ef,gr,her,q3,f9,q4,j5]
    ·linarith only[q1,q0]
   ·rcases costs53 mix hp with ⟨q0,q6⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩
    ·linarith only[q1,q0]
    ·linarith only[q1,q6]
    ·linarith only[q1,q0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,f9,q1,q6]
  ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩
   ·linarith only[q3,q1]
   ·linarith only[q3,q4]
   ·linarith only[q3,q1]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,q3,f9,q4]
  ·rcases costs53 mix hp with ⟨q1,q4⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩
   ·linarith only[q3,q1]
   ·linarith only[q3,q4]
   ·linarith only[q3,q1]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,q3,q7,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t1:=h.q.hv.1;have t3:=h.q.hc;have t5:=h.q.hi;have t7:=h.q.ha;have w0:=h.cz;have w3:=h.b0;have w4:=h.so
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
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,hL,wax1,q1,q2,q8]
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax1,q0,q8,j9]
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax1,q0,q8,j9]
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax1,q0,q2,j7]
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,hL,wax0,wax1,q0,q8]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax1,q0,q8,j9]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax1,q0,q8,j9]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax1,q0,q2,j7]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,hL,wax1,q1,q5,j0]
       ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax1,q2,j0,j8]
       ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax1,q2,j0,j8]
       ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax1,q2,q5,j6]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,hL,wax1,q1,q5,j0]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax1,q2,j0,j8]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax1,q2,j0,j8]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax1,q2,q5,j6]
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax1,q0,q2,j6]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax1,q0,q2,j6]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax1,wax3,q1,q2,q8]
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax1,wax3,q1,q2,j9]
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax1,wax3,q0,j9]
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax3,q0,q2,j7]
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax1,wax3,q1,q2,q8]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax1,wax3,q0,j9]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax1,wax3,q0,j9]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax3,q0,q2,j7]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax1,wax3,q1,q5,j0]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax1,wax3,q1,q5,j8]
       ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax1,wax3,q2,j8]
       ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax3,q2,q5,j6]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax1,wax3,q1,q5,j0]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax1,wax3,q1,q5,j8]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax1,wax3,q2,j8]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax3,q2,q5,j6]
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax3,q0,q2,j6]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax3,q0,q2,j6]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax1,wax3,q1,q2,q8]
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax1,wax3,q1,q2,j9]
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax1,wax3,q1,q2,j9]
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax3,q0,q2,j7]
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax1,wax3,q1,q2,q8]
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax1,wax3,q1,q2,j9]
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax1,wax3,q1,q2,j9]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax3,q0,q2,j7]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax1,wax3,q1,q5,j0]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax1,wax3,q1,q5,j8]
       ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax1,wax3,q2,j8]
       ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax3,q2,q5,j6]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax1,wax3,q1,q5,j0]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax1,wax3,q1,q5,j8]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,ie,hs,g0x0,wax1,wax3,q1,q0,j8]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,ie,hs,g0x0,wax3,q1,q0,q5,j6]
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax3,q0,q2,j6]
      ·rcases eqn2 with ⟨q5,j0⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6,j8⟩|⟨q5,j0,j6⟩
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[hg,q6,q5]
       ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax3,q0,q2,j6]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax2,q1,q2,q8]
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax2,q1,q2,j9]
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax2,q1,q2,j9]
      ·linarith only[t3,o9,t5,h.q.hs,h.bi,w0,o8,o5,av,uk,ur,hs,rv,lmu2,g0x0,wax2,q1,j7]
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax2,q1,q2,q8]
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax2,q1,q2,j9]
      ·linarith only[t3,o9,t5,t1,t7,w3,w4,w0,o8,o5,av,hg,hs,wax0,wax2,q1,q2,j9]
      ·linarith only[t3,o9,t5,h.q.hs,h.bi,w0,o8,o5,av,uk,ur,hs,rv,lmu2,g0x0,wax2,q1,j7]
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax2,q1,q2,q8]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax2,q1,q2,j9]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax2,q1,q2,j9]
      ·linarith only[t3,o9,t5,h.q.hs,h.bi,w0,o8,o5,av,uk,ur,hs,rv,lmu,g0x0,wax2,q0,j7]
     ·rcases eqn2 with ⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax2,q1,q2,q8]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax2,q1,q2,j9]
      ·linarith only[t3,o9,t5,w3,w4,w0,o8,ut,uv,hg,ie,hs,wax0,wax2,q1,q2,j9]
      ·linarith only[t3,o9,t5,h.bi,w0,o8,o5,ut,uk,ur,hs,rv,g0x0,wax0,wax2,j7]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith only[o9,t5,t1,t7,w3,w4,w0,o8,o5,av,cm,hs,hL,lmu2,g0x0,y2,y,q1,q0]
    ·linarith only[o9,t5,t1,t7,w3,w4,w0,o8,o5,av,cm,hs,lmu2,lmu,g0x0,y2,y,q1,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
    ·rcases nu with q2|q2
     ·linarith only[t5,w3,w4,w0,o8,o5,ut,uv,av,cm,ie,hk,lmu,g0x0,y2,y,q1,q0,q2]
     ·linarith only[t5,w3,w4,w0,o8,um,ut,uv,cm,ie,hs,lmu2,g0x0,y2,y,q1,q0,q2]
    ·rcases nu with q2|q2
     ·linarith only[o9,t5,t7,h.q.hs,w4,w0,o8,o5,av,ur,cm,hs,rv,lmu,g0x0,y2,y,q1,q2]
     ·linarith only[t5,w3,w4,w0,o8,o5,un,uk,ue,cm,ie,hs,g0x0,y2,y,q1,q0,q2]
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
   ·rcases extra with ⟨q1,q4,j2,f0⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2,_⟩|⟨q1,q4⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,j2]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,q4,j2,f0⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2,_⟩|⟨q1,q4⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·rcases step53 w (70) with q0|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,q4,q0]
     ·rcases h.uCases with q2|⟨q2,q8,j7,j9,g1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,q4,q0,q2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,q4,q8,j7]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,q4,j2,f0⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2,_⟩|⟨q1,q4⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax3,f0]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,q4,j2,f0⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2,_⟩|⟨q1,q4⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
     ·rcases step53 r (44) with q2|q2
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q2]
      ·rcases h.uCases with q5|⟨q5,j0,j6,j8,y1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,yn,ya,hg,la,high.eq,wax0,wax2,j2,q0,q2,q5]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,q0,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax2,j2,q0]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
   ·rcases extra with ⟨q1,q4,j2,f0⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2⟩|⟨q1,q4,j2,_⟩|⟨q1,q4⟩
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·linarith only[wax0,q1]
    ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1,g0⟩|⟨q0,q6,j5,f1,g0⟩
     ·rcases h.cash67 with q2|⟨q2,q8⟩
      ·linarith only[q0,q2]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
       ·rcases splitGap53 h.modT (by decide) (23) with j4|j4
        ·rcases step53 r (42) with q9|q9
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,q9]
         ·rcases h.vCases with j1|⟨j1,f5,o0,o1,g6,o2⟩
          ·rcases h.uCases with j3|⟨j3,f7,g4,y3,y0⟩
           ·rcases splitGap53 h.modT (by decide) (22) with f2|f2
            ·rcases step53 p (66) with f3|f3
             ·rcases step53 k (53) with d10x0|d10x0
              ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q8,q5,q9,j1,j3,f2,d10x0]
              ·linarith only[h.q.he.2,h.q.hi,un,high.eq,g0x0,wax0,q8,q5,f2,f3,d10x0]
             ·rcases step53 k (53) with d10x0|d10x0
              ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q8,q5,q9,j1,j3,f3,d10x0]
              ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,g0x0,wax1,wax2,q1,j2,q8,q5,q9,j1,j3,f2,d10x0]
            ·rcases step53 a (0) with f3|f3
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,high.eq,g0x0,wax1,wax2,q1,j2,q8,q5,j4,q9,j1,j3,f3]
             ·rcases step53 b (0) with d10x0|d10x0
              ·linarith only[h.q.hc,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q8,q5,j4,q9,j1,j3,f3,d10x0]
              ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q8,q5,j4,q9,j1,j3,d10x0]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q5,g4]
          ·linarith only[q0,g6]
        ·rcases step53 r (42) with q9|q9
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,q9]
         ·rcases h.vCases with j1|⟨j1,f5,o0,o1,g6,o2⟩
          ·rcases h.uCases with j3|⟨j3,f7,g4,y3,y0⟩
           ·rcases step53 p (30) with f2|f2
            ·rcases step53 b (0) with f3|f3
             ·rcases step53 i (0) with d10x0|d10x0
              ·linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,q5,q9,f2,d10x0]
              ·rcases step53 T (99) with d11x0|d11x0
               ·rcases step53 p (15) with d12x0|d12x0
                ·linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,q8,q5,q9,d11x0,d12x0]
                ·rcases step53 k (52) with d13x0|d13x0
                 ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d13x0]
                 ·linarith only[h.q.he.2,un,high.eq,g0x0,wax0,q8,q5,f2,d10x0,d11x0,d13x0]
               ·rcases step53 k (52) with d12x0|d12x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d12x0]
                ·linarith only[h.q.hc,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,j2,q8,q9,j1,j3,f3,d10x0,d12x0]
             ·rcases step53 T (99) with d10x0|d10x0
              ·rcases step53 p (15) with d11x0|d11x0
               ·linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,q8,q5,q9,d10x0,d11x0]
               ·rcases step53 k (52) with d12x0|d12x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d12x0]
                ·linarith only[h.q.he.2,h.bi,un,high.eq,g0x0,wax0,q8,q5,f2,f3,d10x0,d12x0]
              ·rcases step53 k (52) with d11x0|d11x0
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d11x0]
               ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,j2,q8,q5,q9,j1,j3,f3,d11x0]
            ·rcases step53 b (0) with f3|f3
             ·rcases step53 i (0) with d10x0|d10x0
              ·rcases step53 k (53) with d11x0|d11x0
               ·linarith only[lm,high.eq,g0x0,wax0,q5,q9,d10x0,d11x0]
               ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.cz,h.pay.floor,g0x0,wax1,wax2,q1,j2,q5,j4,q9,j1,j3,f3,d11x0]
              ·linarith only[h.q.hc,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j2,j4,q9,j1,j3,f2,f3,d10x0]
             ·rcases step53 k (52) with d10x0|d10x0
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d10x0]
              ·linarith only[h.q.hc,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,j2,q8,q5,q9,j1,j3,f2,f3,d10x0]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q5,g4]
          ·linarith only[un,j4,g6]
       ·rcases h.vCases with j4|⟨j4,f6,g2,g3,g7,o3⟩
        ·rcases h.uCases with q9|⟨q9,f4,g9,y5,y6⟩
         ·rcases step53 p (48) with j1|j1
          ·rcases step53 T (84) with j3|j3
           ·rcases step53 k (53) with f2|f2
            ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,q8,j1,j3,f2]
            ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,j2,q8,j4,q9,j1,j3,f2]
           ·rcases step53 k (53) with f2|f2
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,j2,q8,q5,q9,f2]
            ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,j2,q8,q5,j4,q9,j1,f2]
          ·rcases step53 k (53) with j3|j3
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,j2,q8,q5,q9,j1,j3]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,j2,q8,q5,j4,q9,j3]
         ·rcases step53 k (53) with j1|j1
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j3|j3
           ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,q5,j1,j3]
           ·rcases step53 r (44) with f2|f2
            ·linarith only[h.q.hv.1,ya,hg,ie,lm,q5,j3,f2]
            ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,j2,q8,j4,j1,f2]
          ·rcases step53 r (44) with j3|j3
           ·linarith only[hg,high.eq,wax0,g9,j1,j3]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,um,high.eq,g0x0,wax0,wax1,wax2,j2,q8,j4,j1,j3]
        ·linarith only[q0,g7]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
      ·rcases step53 r (42) with q5|q5
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q6,q5]
       ·rcases h.vCases with j4|⟨j4,f6,g2,g3,g7,o3⟩
        ·rcases step53 p (158) with q9|q9
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,q6,f1,q2,q9]
         ·rcases step53 k (53) with j1|j1
          ·linarith only[h.q.hc,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j2,q0,j5,q2,q5,j4,q9,j1]
          ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,g0x0,wax1,wax2,q1,j2,q0,f1,q2,q5,j4,j1]
        ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q2,j4,f6]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,j2,q0,q6,j5,f1,q2]
     ·rcases h.vCases with q2|⟨q2,q8,j7,j9,g1,y4⟩
      ·rcases step53 b (0) with q5|q5
       ·rcases step53 k (53) with j4|j4
        ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q6,q2,j4]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j2,q0,f1,q2,q5,j4]
       ·linarith only[h.q.he.2,h.bi,q6,q2,q5]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q2,q8]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q0,q6,f1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j2,q0,q6,f1]
    ·linarith only[wax0,q1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f8⟩|⟨q1,q4,j2,f0,f8⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·linarith only[q1,q0]
      ·rcases extra with ⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩|⟨q2,q8,j7⟩|⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩|⟨q2,q8,j7,_⟩|⟨q2,q8⟩
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
        ·rcases splitGap53 h.modT (by decide) (55) with j4|j4
         ·rcases step53 r (42) with q9|q9
          ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,q9]
          ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7,q6,q8,q5,j4,q9]
         ·rcases step53 r (42) with q9|q9
          ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,q9]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7,q6,q8,q5,q9]
        ·rcases h.vCases with j4|⟨j4,f6,g2,g3,g7,o3⟩
         ·rcases h.uCases with q9|⟨q9,f4,g9,y5,y6⟩
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,y7,q6,q8,q5,j4,q9]
          ·rcases step53 k (69) with j1|j1
           ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,y7,q6,q8,q5,j1]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,um,high.eq,g0x0,eq7,y7,q6,q8,j4,g9,j1]
         ·linarith only[q1,g7]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q1,q4,f0,q6]
     ·rcases h.vCases with q0|⟨q0,q6,j5,f1,g0,g8⟩
      ·rcases extra with ⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩|⟨q2,q8,j7⟩|⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩|⟨q2,q8,j7,_⟩|⟨q2,q8⟩
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[wax0,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q1,q4,f0,q0,q8]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j2,q0,q6]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q1,q4,f0,q6]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q1,q4,f0,q6]
    ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f8⟩|⟨q1,q4,j2,f0,f8⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·linarith only[q1,q0]
      ·rcases extra with ⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩|⟨q2,q8,j7⟩|⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩|⟨q2,q8,j7,_⟩|⟨q2,q8⟩
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q6,q8]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,q1,q4,f0,q6]
     ·rcases h.vCases with q0|⟨q0,q6,j5,f1,g0,g8⟩
      ·rcases extra with ⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩|⟨q2,q8,j7⟩|⟨q2,q8⟩|⟨q2,q8,j7,j9⟩|⟨q2,q8,j7⟩|⟨q2,q8,j7,_⟩|⟨q2,q8⟩
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[ge8,q2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax1,ge8,q1,q4,f0,q0,q8]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j2,q0,q6]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q1,q4,f0,q6]
     ·rcases extra with ⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5⟩|⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5⟩|⟨q0,q6,j5,_⟩|⟨q0,q6⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q1,q4,f0,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with q1|⟨q1,q4⟩|q1
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,q1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,q1,q4]
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1⟩|⟨q0,q6,j5,f1,g0⟩|⟨q0,q6,j5,f1,g0⟩
    ·rcases h.cash67 with q2|⟨q2,q8⟩
     ·linarith only[q0,q2]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q1,q8]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,y2,q1,q0,q6,f1]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,g0x1,y,y2,q1,q0,f1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q1,q0,q6,f1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q1,q0,q6,f1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with q1|⟨q1,q4,j2⟩|q1
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,q1]
   ·linarith only[h.q.he.1,h.q.hi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q1,q4]
   ·linarith only[h.q.hL,h.q.he.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,high.w2,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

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
theorem pay71PriceCaseG64y60x114q3:MixRules62 .psi 64 ⟨1565644215,1434191433,-1602093439,302491824,1004406845,-1306882668,-251488494,0,44983099,1259321427,29206268,40808175,-528897930,100,48926654,0,27782618⟩ 13858958:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q6,f5,f9⟩|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
  ·rcases mix with ⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0,f3⟩|⟨q2,q4⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q6,f9,f0]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q6,f9,f0,f3]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases mix with ⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0,f3⟩|⟨q2,q4⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·rcases h.fix with q0|⟨q0,q7,j5⟩
    ·rcases h.noGPay with q1|⟨q1,q8⟩|q1
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,erz,az,q3,q6,q4,q0,q1]
     ·linarith only[q0,q1]
     ·rcases h.zeros60 with ⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩
      ·linarith only[q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q6,q4,q1,j2]
      ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
       ·linarith only[q0,q9]
       ·linarith only[j2,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q6,q4,q0,j7,j9,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q0,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,q3,q6,q4,q9,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q6,q4,q0,j7,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,q9]
      ·rcases h.zero66 with q9|q9|q9|q9
       ·linarith only[q0,q9]
       ·linarith only[j2,q9]
       ·rcases h.zero67 with j0|j0|j0|⟨j0,f4⟩|j0|j0|j0
        ·linarith only[q0,j0]
        ·linarith only[j2,j0]
        ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,g3⟩|j3|j3|j3
         ·linarith only[q0,j3]
         ·linarith only[j2,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q6,q4,q0,j9,j0,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,q9,g3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q6,q4,q0,j9,q9,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,j3]
        ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,g3⟩|j3|j3|j3
         ·linarith only[q0,j3]
         ·linarith only[j2,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q6,q4,q0,j9,q9,f4,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,q9,j3,g3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q6,q4,q0,j9,q9,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,j3]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q6,q4,q0,j9,q9,j0]
        ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,g3⟩|j3|j3|j3
         ·linarith only[q0,j3]
         ·linarith only[j2,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,q3,q6,q4,q0,j9,q9,j0,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,q9,j3,g3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q6,q4,q0,j9,q9,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,j3]
        ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,g3⟩|j3|j3|j3
         ·linarith only[q0,j3]
         ·linarith only[j2,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q6,q4,q0,j9,q9,j0,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,q9,g3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q6,q4,q0,j9,q9,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,j3]
       ·rcases h.zero67 with j0|j0|j0|⟨j0,f4⟩|j0|j0|j0
        ·linarith only[q0,j0]
        ·linarith only[j2,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q6,q4,q0,j9,q9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q6,q4,j9,q9,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,q3,q6,q4,j9,q9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,q3,q6,q4,j9,q9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q6,q4,q0,j7,q9,j0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q6,q4,q0,j7,j9]
      ·rcases h.neg hz with q9|⟨q9,f2⟩
       ·rcases h.vCases with j0|⟨j0,f4,y1,y8,y9,o0⟩
        ·rcases h.zero67 with j3|j3|j3|⟨j3,g3⟩|j3|j3|j3
         ·linarith only[q0,j3]
         ·linarith only[j2,j3]
         ·rcases h.zero67plus with f1|f1|f1|f1|⟨f1,g7⟩|f1|f1|f1
          ·linarith only[q0,f1]
          ·linarith only[j2,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q6,q4,q0,j9,j3,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q0,g7]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q6,q4,q0,j9,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,f1]
         ·rcases h.zero67plus with f1|f1|f1|f1|⟨f1,g7⟩|f1|f1|f1
          ·linarith only[q0,f1]
          ·linarith only[j2,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q6,q4,q0,j3,g3,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q0,f1,g7]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,q3,q6,q4,q0,j9,j0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q6,q4,q0,j0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,f1]
         ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,q3,q6,q4,q0,j9,j0,j3]
         ·rcases h.zero67plus with f1|f1|f1|f1|⟨f1,g7⟩|f1|f1|f1
          ·linarith only[q0,f1]
          ·linarith only[j2,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q6,q4,q0,j9,j0,j3,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q6,q4,q0,j0,g7]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,q3,q6,q4,q0,j9,j0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,q3,q6,q4,q0,j0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,f1]
         ·rcases h.zero67plus with f1|f1|f1|f1|⟨f1,g7⟩|f1|f1|f1
          ·linarith only[q0,f1]
          ·linarith only[j2,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q6,q4,q0,j9,j3,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q0,g7]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,q3,q6,q4,q0,j9,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,f1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,f1]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j0
         linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,q6,q2,q4,j9,q9,j0,f4,o0,ve,vr]
       ·rcases h.zero67 with j0|j0|j0|⟨j0,f4⟩|j0|j0|j0
        ·linarith only[q0,j0]
        ·linarith only[j2,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q6,q4,q9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,q6,q4,q9,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,av,ezr,q3,q6,q4,q9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,q6,q4,q9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,q6,q4,q9,j0]
      ·rcases h.zero67 with q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
       ·linarith only[q0,q9]
       ·linarith only[j2,q9]
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f4⟩|j0|j0|j0
        ·linarith only[q0,j0]
        ·linarith only[j2,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,q3,q6,q4,q0,j9,q9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,q3,q6,q4,j0,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q6,q4,q0,j9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q0,j0]
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f4⟩|j0|j0|j0
        ·linarith only[q0,j0]
        ·linarith only[j2,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q6,q4,q0,j9,f2,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q4,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q0,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q6,q4,q0,j9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q6,q4,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q0,j0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q6,q4,q0,j9,q9]
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f4⟩|j0|j0|j0
        ·linarith only[q0,j0]
        ·linarith only[j2,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,q3,q6,q4,q0,j9,q9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q0,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,q3,q6,q4,q0,j9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,q3,q6,q4,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q0,j0]
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f4⟩|j0|j0|j0
        ·linarith only[q0,j0]
        ·linarith only[j2,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,q3,q6,q4,q0,j9,q9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,q3,q6,q4,q0,j0,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,q3,q6,q4,q0,j9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q0,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q0,j0]
    ·rcases h.cash67 with q1|⟨q1,q8⟩
     ·linarith only[q0,q1]
     ·rcases splitGap53 h.modT (by decide) (34) with q5|q5
      ·rcases step53 k (15) with q9|q9
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,av,ezr,erz,q3,q6,q4,q8,q5,q9]
       ·rcases step53 T (129) with j0|j0
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,av,ue,erz,q3,q6,q4,q8,q9,j0]
        ·rcases splitGap53 h.modT (by decide) (32) with j3|j3
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.floor,ezr,erz,az,q3,q6,q4,q8,q9,j0,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.floor,re,av,ezr,erz,q3,q6,q4,q8,q9,j3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,un,ezr,erz,q3,q6,q4,q5]
   ·rcases h.fix with q0|⟨q0,q7,j5⟩
    ·rcases h.noGPay with q1|⟨q1,q8⟩|q1
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,ut,erz,az,q3,q6,q4,j1,q0,q1]
     ·linarith only[q0,q1]
     ·rcases h.zeros60 with ⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩
      ·linarith only[q0,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,q3,q6,q4,j1,q1,j2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,q3,q6,q4,j1,q0,j9]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ezr,erz,q3,q6,q4,j1,j9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,re,ut,ez,erz,q3,q6,q4,j1,q0,j7,j9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ue,ez,ezr,q3,q6,q4,j1,q1,j9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ue,ez,ezr,q3,q6,q4,j1,q1,j9]
    ·rcases h.cash67 with q1|⟨q1,q8⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.pay.floor,av,ezr,erz,q3,q6,q4,j1,q8]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases h.fix with q2|⟨q2,q4,j1⟩
   ·rcases mix with ⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8,f7⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·rcases h.zeros60 with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩
     ·linarith only[q2,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,ut,uv,rb,ez,ezr,q3,q6,q2,q7,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q3,q6,q2,q7,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q3,q6,q7,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,q3,q6,q2,q7,j4,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,un,rb,ez,ezr,q3,q6,q2,q7,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,q3,q6,q7,j6]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·linarith only[q2,q0]
    ·rcases mix with ⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6,g1⟩|⟨q1,q8⟩|⟨q1,q8,j4⟩|⟨q1,q8⟩|⟨q1,q8,j4⟩|⟨q1,q8,j4⟩|⟨q1,q8⟩
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q3,q6,q7,q8]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
  ·rcases h.noGPay with q2|⟨q2,q4⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q2]
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·linarith only[q2,q0]
    ·rcases mix with ⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6,g1⟩|⟨q1,q8⟩|⟨q1,q8,j4⟩|⟨q1,q8⟩|⟨q1,q8,j4⟩|⟨q1,q8,j4⟩|⟨q1,q8⟩
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q3,q6,q7,q8]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
   ·rcases mix with ⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8,f7⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ez,ezr,erz,az,hz.hw,q3,q6,q2,q7]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases mix with ⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0,f3⟩|⟨q2,q4⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q6,j1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,q3,q6,q4,j1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,q6,q2,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,f5⟩|⟨q3,q6,f5⟩|⟨q3,q6⟩
  ·rcases hf with q2|q2
   ·rcases costs53 mix hp with ⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
    ·rcases h.fix with q1|⟨q1,q8,j4⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with q5|q5
      ·rcases step53 p (2509) with q9|q9
       ·rcases splitMultiple53 hb0 (by decide) (-49) with j0|j0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.pay.floor,q5,q9,j0]
        ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.floor,ut,av,cm,hg,q6,q2,q7,q1,q5,j0]
       ·rcases step53 w (-646) with j0|j0
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j3|j3
         ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.cz,ut,cm,hg,lf,q6,q2,q7,q1,q5,j3]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,cm,hg,lf,q6,q2,q7,q1,q5,j0,j3]
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j3|j3
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,q5,j0,j3]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.cz,ut,cm,hg,q6,q2,q7,q1,q5,q9,j3]
      ·rcases h.bucket hg with q9|⟨q9,f2⟩|⟨q9,f2⟩|⟨q9,f2⟩
       ·rcases splitMultiple53 hb0 (by decide) (-49) with j0|j0
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hK,h.bi,h.cz,ut,uv,ie,lf,q6,q7,q1,q5,q9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,ie,q6,q7,q5,q9,j0]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.floor,ut,uv,av,lf,q6,q2,q7,q1,q9,f2]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.floor,ut,uv,av,lf,q6,q2,q7,q1,q9,f2]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.floor,ut,uv,av,lf,q6,q2,q7,q1,q9,f2]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.floor,av,uk,cm,hg,q6,q2,q7,q8,j4]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,q6,q2,q0,j5]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases costs53 mix hp with ⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q6,q2,q7]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q6,q2,j5]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases h.far1 hg more q3 with q2|q2
   ·rcases costs53 mix hp with ⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
    ·linarith only[q3,q0]
    ·rcases hf with q1|q1
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,q3,q6,j5,q1]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q6,j5,q1]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q1|⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8⟩
     ·linarith only[q2,q1]
     ·rcases costs53 mix hp with ⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,q3,q6,q2,q0,q8,j7]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,q3,q6,q0,q1,q8,j7]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,q3,q6,q0,q1,q8,j7]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases h.bucket hg with q1|⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8⟩
     ·linarith only[q2,q1]
     ·rcases costs53 mix hp with ⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q6,q2,q0,q8,j7]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q6,q0,q1,q8,j7]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q6,q0,q1,q8,j7]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
  ·rcases id hp with q2|⟨q2,q4⟩|q2
   ·linarith only[q3,q2]
   ·rcases costs53 mix hp with ⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q7]
    ·linarith only[h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,her,q3,f5,q4,j5]
    ·linarith only[q2,q0]
   ·rcases costs53 mix hp with ⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q7]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,f5,q2,q7]
  ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q4]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,q3,f5,q4]
  ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q4]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,q3,q6,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t6:=h.pay.pos;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w0:=h.q.hv.2;have w1:=h.q.hc;have w4:=h.q.hi;have w7:=h.q.ha;have m0:=h.cz;have m2:=h.b0;have m3:=h.so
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
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,hL,wax1,q2,q1,q8]
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax1,q0,q8,j6]
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax1,q0,q8,j6]
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax1,q0,q1,j4]
     ·rcases eqn2 with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩
      ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,hL,wax0,wax1,q0,q8]
      ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax1,q0,q8,j6]
      ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax1,q0,q8,j6]
      ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax1,q0,q1,j4]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q7⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,hL,wax1,q2,q5,j2]
       ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax1,q1,j2,j9]
       ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax1,q1,j2,j9]
       ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax1,q1,q5,j7]
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,hL,wax1,q2,q5,j2]
       ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax1,q1,j2,j9]
       ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax1,q1,j2,j9]
       ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax1,q1,q5,j7]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax1,q0,q1,j7]
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax1,q0,q1,j7]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax1,wax3,q2,q1,q8]
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax1,wax3,q2,q1,j6]
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax1,wax3,q0,j6]
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax3,q0,q1,j4]
     ·rcases eqn2 with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax1,wax3,q2,q1,q8]
      ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax1,wax3,q0,j6]
      ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax1,wax3,q0,j6]
      ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax3,q0,q1,j4]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q7⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax1,wax3,q2,q5,j2]
       ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax1,wax3,q2,q5,j9]
       ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax1,wax3,q1,j9]
       ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax3,q1,q5,j7]
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax1,wax3,q2,q5,j2]
       ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax1,wax3,q2,q5,j9]
       ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax1,wax3,q1,j9]
       ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax3,q1,q5,j7]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax3,q0,q1,j7]
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax3,q0,q1,j7]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax1,wax3,q2,q1,q8]
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax1,wax3,q2,q1,j6]
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax1,wax3,q2,q1,j6]
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax3,q0,q1,j4]
     ·rcases eqn2 with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax1,wax3,q2,q1,q8]
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax1,wax3,q2,q1,j6]
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax1,wax3,q2,q1,j6]
      ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax3,q0,q1,j4]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q7⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax1,wax3,q2,q5,j2]
       ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax1,wax3,q2,q5,j9]
       ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax1,wax3,q1,j9]
       ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax3,q1,q5,j7]
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax1,wax3,q2,q5,j2]
       ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax1,wax3,q2,q5,j9]
       ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hs,g0x0,wax1,wax3,q2,q0,j9]
       ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hs,g0x0,wax3,q2,q0,q5,j7]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax3,q0,q1,j7]
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax3,q0,q1,j7]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax2,q2,q1,q8]
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[w1,w4,h.q.hs,h.bi,m0,t6,t3,av,uk,ur,ue,hs,rv,lmu2,g0x0,wax2,q2,j4]
     ·rcases eqn2 with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax2,q2,q1,q8]
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[w1,t8,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[w1,w4,h.q.hs,h.bi,m0,t6,t3,av,uk,ur,ue,hs,rv,lmu2,g0x0,wax2,q2,j4]
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩
      ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax2,q2,q1,q8]
      ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[w1,w4,h.q.hs,h.bi,m0,t6,t3,av,uk,ur,ue,hs,rv,lmu,g0x0,wax2,q0,j4]
     ·rcases eqn2 with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩
      ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax2,q2,q1,q8]
      ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[w1,t8,w4,w0,m2,m3,m0,t6,t3,uv,hg,hs,wax0,wax2,q2,q1,j6]
      ·linarith only[w1,w4,h.bi,m3,m0,t6,t3,uk,ur,ue,hs,rv,g0x0,wax0,wax2,j4]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·rcases nu with q0|q0
    ·linarith only[t8,w4,t9,w7,m2,m3,m0,t6,t3,av,cm,hs,hL,lmu2,g0x0,y2,y,q2,q0]
    ·linarith only[h.q.he.1,w4,m2,m3,m0,t6,t3,un,av,ue,cm,hs,rv,lmu2,g0x0,y2,y,q2,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q7⟩
    ·rcases nu with q1|q1
     ·linarith only[t8,w4,t9,w7,m2,m3,m0,t6,t3,av,cm,hs,lmu,g0x0,y2,y,q2,q0,q1]
     ·linarith only[t8,w4,m2,m3,m0,t6,t3,un,uv,cm,hs,lmu2,g0x0,y2,y,q2,q0,q1]
    ·rcases nu with q1|q1
     ·linarith only[w4,t9,w7,m2,m3,m0,t6,t3,av,ur,ue,cm,hs,lmu,g0x0,y2,y,q7,q1]
     ·linarith only[w4,m2,m3,m0,t6,ut,uv,ur,ue,cm,hs,rv,g0x0,y2,y,q0,q7,q1]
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
   ·rcases extra with ⟨q2,q4,j1,f0⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,j1]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j1,f0⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases step53 w (70) with q0|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,la,high.eq,wax1,q4,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,wax0,wax1,q4,q0]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j1,f0⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax3,f0]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j1,f0⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
     ·rcases step53 r (44) with q1|q1
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax2,j1,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax2,j1,q0]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j1,f0⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8,f7⟩|⟨q0,q7,j5,j8,f7⟩
     ·rcases h.cash67 with q1|⟨q1,q8⟩
      ·linarith only[q0,q1]
      ·rcases h.vCases with q5|⟨q5,j2,j7,j9,g8,y0⟩
       ·rcases splitGap53 h.q.hp (by decide) (21) with q9|q9
        ·rcases splitGap53 h.modT (by decide) (23) with j0|j0
         ·rcases step53 r (42) with j3|j3
          ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,j3]
          ·rcases h.uCases with f1|⟨f1,g7,y3,o5,o6⟩
           ·rcases splitGap53 h.modT (by decide) (22) with f6|f6
            ·rcases step53 p (66) with g0|g0
             ·rcases step53 k (53) with d10x0|d10x0
              ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,j1,q8,q5,q9,j3,f1,f6,d10x0]
              ·linarith only[h.q.he.2,h.q.hi,un,high.eq,g0x0,wax0,q8,q9,f6,g0,d10x0]
             ·rcases step53 k (53) with d10x0|d10x0
              ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,j1,q8,q5,q9,j3,f1,g0,d10x0]
              ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,g0x0,wax1,wax2,q2,j1,q8,q5,q9,j3,f1,f6,d10x0]
            ·rcases step53 a (0) with g0|g0
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,high.eq,g0x0,wax1,wax2,q2,j1,q8,q5,q9,j0,j3,f1,g0]
             ·rcases step53 b (0) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.he.2,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,j1,q8,q5,q9,j0,f1,g0,d10x0]
              ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,j1,q8,q5,q9,j0,j3,f1,d10x0]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q9,y3]
         ·rcases step53 p (27) with j3|j3
          ·rcases step53 r (42) with f1|f1
           ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,f1]
           ·rcases h.uCases with f6|⟨f6,y4,y5,o1,o2⟩
            ·rcases step53 b (0) with g0|g0
             ·rcases step53 i (0) with d10x0|d10x0
              ·linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,q9,j3,f1,d10x0]
              ·rcases step53 T (99) with d11x0|d11x0
               ·rcases step53 p (15) with d12x0|d12x0
                ·linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,q8,q9,f1,d11x0,d12x0]
                ·rcases step53 k (52) with d13x0|d13x0
                 ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d13x0]
                 ·linarith only[h.q.he.2,un,high.eq,g0x0,wax0,q8,q9,j3,d10x0,d11x0,d13x0]
               ·rcases step53 k (52) with d12x0|d12x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d12x0]
                ·linarith only[h.q.hc,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,j1,q8,q5,f1,f6,g0,d10x0,d12x0]
             ·rcases step53 T (99) with d10x0|d10x0
              ·rcases step53 p (15) with d11x0|d11x0
               ·linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,q8,q9,f1,d10x0,d11x0]
               ·rcases step53 k (52) with d12x0|d12x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d12x0]
                ·linarith only[h.q.he.2,h.bi,un,high.eq,g0x0,wax0,q8,q9,j3,g0,d10x0,d12x0]
              ·rcases step53 k (52) with d11x0|d11x0
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d11x0]
               ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,j1,q8,q5,q9,f1,f6,g0,d11x0]
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q9,y5]
          ·rcases step53 w (85) with f1|f1
           ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.floor,av,hg,high.eq,wax0,wax1,wax2,j1,q5,j0,f1]
           ·rcases h.uCases with f6|⟨f6,y4,y5,o1,o2⟩
            ·rcases step53 k (52) with g0|g0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,g0]
             ·rcases step53 T (96) with d10x0|d10x0
              ·rcases step53 b (0) with d11x0|d11x0
               ·rcases step53 i (0) with d12x0|d12x0
                ·linarith only[h.q.he.2,lm,high.eq,g0x0,q9,f1,d12x0]
                ·linarith only[h.q.hc,h.cz,ie,high.eq,g0x0,wax1,wax2,q2,j1,q8,q5,f1,f6,g0,d10x0,d11x0,d12x0]
               ·linarith only[h.q.hc,h.bi,h.cz,ie,high.eq,g0x0,wax1,wax2,q2,j1,q8,q5,f1,f6,g0,d10x0,d11x0]
              ·rcases step53 b (0) with d11x0|d11x0
               ·rcases step53 i (0) with d12x0|d12x0
                ·linarith only[h.q.he.2,lm,high.eq,g0x0,q9,f1,d12x0]
                ·linarith only[h.q.hc,h.cz,ie,high.eq,g0x0,wax1,wax2,q2,j1,q8,q5,j3,f1,f6,g0,d11x0,d12x0]
               ·linarith only[h.q.hc,h.bi,h.cz,ie,high.eq,g0x0,wax1,wax2,q2,j1,q8,q5,j3,f1,f6,g0,d11x0]
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q9,y5]
        ·rcases h.uCases with j0|⟨j0,f4,y1,y8,y9⟩
         ·rcases step53 p (48) with j3|j3
          ·rcases step53 T (84) with f1|f1
           ·rcases step53 k (53) with f6|f6
            ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,q8,j3,f1,f6]
            ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,j1,q8,q5,j0,j3,f1,f6]
           ·rcases step53 k (53) with f6|f6
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,j1,q8,q9,j0,f6]
            ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,j1,q8,q5,q9,j0,j3,f6]
          ·rcases step53 k (53) with f1|f1
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,j1,q8,q9,j0,j3,f1]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,j1,q8,q5,q9,j0,f1]
         ·rcases step53 k (53) with j3|j3
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with f1|f1
           ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,q9,j3,f1]
           ·rcases step53 r (44) with f6|f6
            ·linarith only[h.q.hv.1,ya,hg,ie,lm,q9,f1,f6]
            ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,j1,q8,q5,j3,f6]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,um,high.eq,g0x0,wax0,wax1,wax2,j1,q8,q5,y1,j3]
       ·linarith only[q0,g8]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q1|q1
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q1]
      ·rcases step53 r (42) with q5|q5
       ·linarith only[h.q.ha,hg,high.eq,q7,q1,q5]
       ·rcases h.vCases with q9|⟨q9,f2,f8,g2,y6,g9⟩
        ·rcases step53 p (185) with j0|j0
         ·rcases splitGap53 h.q.hp (by decide) (21) with j3|j3
          ·rcases step53 p (158) with f1|f1
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,q7,j8,j3,f1]
           ·rcases step53 k (53) with f6|f6
            ·linarith only[h.q.hc,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j1,q0,j5,q5,q9,j3,f1,f6]
            ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.bi,h.cz,ut,g0x0,wax1,wax2,q2,j1,q0,j8,q9,j0,j3,f6]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j1,q0,q7,j8,q9,j3]
         ·rcases splitGap53 h.q.hp (by decide) (21) with j3|j3
          ·linarith only[h.q.hc,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j1,q0,j5,j8,q5,q9,j0,j3]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j1,q0,q7,q9,j0,j3]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,j1,j8,q9,f2,g9]
     ·rcases h.vCases with q1|⟨q1,q8,j4,j6,g1,g5⟩
      ·rcases step53 b (0) with q5|q5
       ·rcases step53 i (0) with q9|q9
        ·rcases step53 k (53) with j0|j0
         ·linarith only[lm,high.eq,g0x0,wax0,q7,q1,q9,j0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j1,q0,j8,q1,q5,j0]
        ·linarith only[h.q.he.2,q7,q1,q9]
       ·linarith only[h.q.he.2,h.bi,q7,q1,q5]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q1,q8]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j1,q0,q7,j8]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j1,q0,q7,j8]
    ·linarith only[wax0,q2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0,f3⟩|⟨q2,q4,j1,f0,f3⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·linarith only[q2,q0]
      ·rcases extra with ⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩|⟨q1,q8,j4⟩|⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩|⟨q1,q8,j4,_⟩|⟨q1,q8⟩
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·rcases h.vCases with q5|⟨q5,j2,j7,j9,g8,y0⟩
        ·rcases splitGap53 h.q.hp (by decide) (21) with q9|q9
         ·rcases splitGap53 h.modT (by decide) (55) with j0|j0
          ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.bi,h.cz,av,lm,high.eq,high.w2,g0x0,wax0,y7,q7,q8,q5,q9,j0]
          ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q7,q8,q5,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,y7,q7,q8,q5,q9]
        ·linarith only[q2,g8]
     ·rcases extra with ⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5,_⟩|⟨q0,q7⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,y7,q2,q4,j1,f0,q7]
     ·rcases h.vCases with q0|⟨q0,q7,j5,j8,f7,g6⟩
      ·rcases extra with ⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩|⟨q1,q8,j4⟩|⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩|⟨q1,q8,j4,_⟩|⟨q1,q8⟩
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q2,q4,f0,q0,q8]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j1,q0,q7]
     ·rcases extra with ⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5,_⟩|⟨q0,q7⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q4,f0,q7]
     ·rcases extra with ⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5,_⟩|⟨q0,q7⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q4,f0,q7]
    ·rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0,f3⟩|⟨q2,q4,j1,f0,f3⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·linarith only[q2,q0]
      ·rcases extra with ⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩|⟨q1,q8,j4⟩|⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩|⟨q1,q8,j4,_⟩|⟨q1,q8⟩
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q7,q8]
     ·rcases extra with ⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5,_⟩|⟨q0,q7⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax1,ge8,q2,q4,j1,f0,q7]
     ·rcases h.vCases with q0|⟨q0,q7,j5,j8,f7,g6⟩
      ·rcases extra with ⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩|⟨q1,q8,j4⟩|⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩|⟨q1,q8,j4,_⟩|⟨q1,q8⟩
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax1,ge8,q2,q4,f0,q0,q8]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j1,q0,q7]
     ·rcases extra with ⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5,_⟩|⟨q0,q7⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,q4,f0,q7]
     ·rcases extra with ⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5,_⟩|⟨q0,q7⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,q4,f0,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with q2|⟨q2,q4⟩|q2
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,q2]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,q2,q4]
   ·rcases h.vCases with q0|⟨q0,q7,j5,j8,f7,g6⟩
    ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6,g1⟩|⟨q1,q8,j4,j6,g1⟩
     ·rcases h.cash67 with q5|⟨q5,j2⟩
      ·linarith only[q1,q5]
      ·linarith only[h.q.hL,h.q.he.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q2,q0,j2]
     ·linarith only[h.q.hL,h.q.hv.1,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q2,q1,q8,j4,j6]
     ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,y2,q2,q0,q1,q8,j6]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q2,q1,q8,j6]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,q2,q1,q8,j6]
    ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6,g1⟩|⟨q1,q8,j4,j6,g1⟩
     ·linarith only[f7,q1]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,y2,q2,q0,q7,g6,j6]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q0,q7,j4]
     ·linarith only[ie,high.w2,q0,q7,q8]
     ·linarith only[ie,high.w2,q0,q7,q8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with q2|⟨q2,q4,j1⟩|q2
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,g0x0,g0x1,y,y2,q2]
   ·linarith only[h.q.he.1,h.q.hi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.w2,g0x0,g0x1,y,y2,q2,q4]
   ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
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
theorem wide71PriceCaseG64y60x300r2:Rules53 .g 64 ⟨7251321926,3000,-13145841479,2617707940,4121636399,-2778498355,-1750205960,306264229,136827515,120,52107883,200,-2060912279,10,173522635,0,152575820⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q6,f5,f9⟩|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
  ·rcases h.zeros60 with ⟨q2,q4⟩|⟨q2,q4⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,av,ay,ezr,q3,q6,f9,q2,q0]
    ·rcases step53 k (-1) with q1|q1
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.cz,h.pay.pos,uk,yn,ez,q3,q6,f9,q0,q1]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,un,yn,ezr,q3,q6,f9,q0,q1]
   ·rcases step53 k (-1) with q0|q0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.cz,h.pay.pos,ut,yn,ez,q3,q6,f9,q2,q0]
    ·rcases h.vCases with q1|⟨q1,q8,j4,j6,g1,g5⟩
     ·rcases step53 r (0) with q5|q5
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,re,ut,yn,q3,q6,f9,q2,q0,q1,q5]
      ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pos,ut,ay,ez,erz,q3,q6,f9,q2,q4,q0,q1,q5]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,q3,q6,f9,q4,q1,q8,g5,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,yn,ez,ezr,q3,q6,f9,q4,j1]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,av,yn,erz,kz,q3,q6,f9,q2,q4,j1]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,yn,ez,ezr,q3,q6,f9,q4,j1]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,ut,yn,ez,erz,q3,q6,f9,q2,q4,j1,f0]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,ut,yn,ez,erz,q3,q6,f9,q2,q4,j1,f0]
  ·rcases h.noGPay with q2|⟨q2,q4⟩|q2
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,um,ut,ay,erz,az,q3,q6,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,yn,ezr,erz,hz.hw,q3,q6,q4]
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,yn,ezr,erz,hz.hw,q3,q6,q2,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ay,ez,ezr,q3,q6,q2,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,yn,ay,ezr,erz,hz.hw,q3,q6,j8]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,ezr,erz,q3,q6,q0,j8]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,yn,erz,q3,q6,q0,j5,j8]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q7,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,erz,q3,q6,q0,j8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,erz,q3,q6,q0,q1,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,erz,hz.hw,q3,q6,q0,j8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ay,ezr,erz,hz.hw,q3,q6,j8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ay,ezr,erz,hz.hw,q3,q6,j8,q1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q7,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ay,ez,erz,q3,q6,q0,j8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ay,erz,q3,q6,q0,q1,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,erz,hz.hw,q3,q6,q0,j8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ay,ezr,erz,hz.hw,q3,q6,j8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,un,ay,ezr,erz,hz.hw,q3,q6,j8,q1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,ay,rb,ezr,erz,az,hz.hw,q3,q6]
  ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,ut,yn,ay,rb,ez,ezr,erz,az,hz.hw,q3,q6]
  ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,av,uk,yn,ay,ez,kz,kwz,q3,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,f5⟩|⟨q3,q6,f5⟩|⟨q3,q6⟩
  ·rcases hf with q2|q2
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,un,av,uk,yn,cm,hg,q6,q2]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,uk,yn,cm,hg,q6,q2]
  ·rcases h.far1 hg more q3 with q2|q2
   ·rcases hf with q0|q0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,av,ay,cm,hg,q3,q6,q0]
    ·rcases splitGap53 h.q.hp (by decide) (34) with q1|q1
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q3,q0,q1]
     ·rcases h.vCases with q5|⟨q5,j2,j7,j9,g8,y0⟩
      ·rcases h.bucket hg with q9|⟨q9,f2⟩|⟨q9,f2⟩|⟨q9,f2⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,ay,ie,q3,q6,q0,q1,q5,q9]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,q3,q6,q0,q9,f2]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,q3,q6,q0,q9,f2]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,q3,q6,q0,q9,f2]
      ·rcases splitGap53 h.q.hp (by decide) (35) with q9|q9
       ·linarith only[h.q.he.2,hg,q3,q0,j2,j9,q9]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,q3,q6,q0,q5,j2,y0,q9]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,yn,cm,gr,q3,q6,q2]
  ·rcases id hp with q2|⟨q2,q4⟩|q2
   ·linarith only[q3,q2]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,cm,gr,her,q3,f5,q4]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,yn,cm,gr,her,hw,f5,q2]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,yn,cm,gr,her,hw,q3,f5]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,yn,cm,gr,her,hw,q3,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t6:=h.pay.pos;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w0:=h.q.hv.2;have w1:=h.q.hc;have m0:=h.cz;have m1:=h.bi;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[w1,t8,t9,w0,h.q.ha,m1,m3,m0,t6,t3,av,yn,hg,hk,hL,wax0,wax1,q2]
    ·linarith only[w1,t8,w0,m1,m3,m0,t6,um,ut,uv,av,ay,hg,hk,hL,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[w1,t8,t9,w0,h.q.ha,m1,m3,m0,t6,t3,av,yn,hg,hk,wax0,wax1,wax3,q2]
    ·linarith only[w1,t8,w0,m1,m3,m0,t6,um,ut,uv,av,ay,hg,hk,wax0,wax1,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[w1,t8,t9,w0,h.q.ha,m1,m3,m0,t6,t3,av,yn,hg,hk,wax0,wax1,wax3,q2]
    ·linarith only[w1,t8,w0,m1,m3,m0,t6,um,ut,uv,av,ay,hg,hk,wax0,wax1,wax3,q2]
   ·rcases h.vCases with q2|⟨q2,q4,j1,f0,f3,g4⟩
    ·rcases h.uCases with q0|⟨q0,q7,j5,j8,f7⟩
     ·rcases step53 w (1) with q1|q1
      ·rcases step53 k (-1) with q5|q5
       ·linarith only[t9,h.q.hs,re,ie,hk,q1,q5]
       ·linarith only[w1,t8,m1,m3,m0,t6,t3,re,yn,hk,g0x0,wax0,wax2,q2,q0,q5]
      ·linarith only[w1,t8,t9,w0,m1,m3,m0,t6,t3,yn,hk,g0x0,wax0,wax2,q0,q1]
     ·rcases h.cash67 with q1|⟨q1,q8⟩
      ·linarith only[q7,q1]
      ·linarith only[w1,t8,w0,m1,m0,uk,ue,ay,hk,g0x0,wax0,wax2,q2,q0,q7,j5,q8]
    ·have vr:=hv q2
     rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[t8,vr,q0]
     ·linarith only[w1,w0,m1,m3,m0,t6,t3,yn,ie,hk,g0x0,wax0,wax2,q2,g4,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[t8,t9,w0,h.q.ha,m1,m3,m0,t6,t3,av,yn,cm,hk,hL,lmu,g0x0,y,q2]
   ·linarith only[t8,w0,m1,m3,m0,t6,re,ut,uv,av,ay,cm,hk,rv,lmu,g0x0,y,q2]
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
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,ut,av,yn,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases h.uCases with q2|⟨q2,q4,j1,f0,f3⟩
    ·rcases step53 r (57) with q0|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,ie,la,high.eq,wax0,wax1,q2,q0]
     ·rcases h.vCases with q1|⟨q1,q8,j4,j6,g1,g5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,high.eq,g0x0,wax0,wax1,q2,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,high.eq,wax0,wax1,q2,q1,q8]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ay,hg,high.eq,wax0,wax1,q4,j1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases h.uCases with q2|⟨q2,q4,j1,f0,f3⟩
    ·rcases step53 r (44) with q0|q0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
     ·rcases h.vCases with q1|⟨q1,q8,j4,j6,g1,g5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,g0x0,wax0,wax2,q2,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,high.eq,wax0,wax2,q2,q1,q8]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ay,hg,high.eq,wax0,wax2,q4,j1]
   ·rcases h.vCases with q2|⟨q2,q4,j1,f0,f3,g4⟩
    ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8,f7⟩|⟨q0,q7,j5,j8,f7⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,yn,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q2,q7]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q1|q1
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q1]
      ·rcases step53 p (158) with q5|q5
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,wax2,q0,q7,j5,j8,q5]
       ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,ut,yn,high.eq,g0x0,wax0,wax1,wax2,q2,q0,q7,j5,q1,q5]
     ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.bi,h.cz,ut,yn,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q0,q7,j8]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q0,q7,j8]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q0,q7,j8]
    ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8,f7⟩|⟨q0,q7,j5,j8,f7⟩
     ·linarith only[f3,q0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,wax0,wax1,wax2,q2,q4,g4,j8]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q2,q4,j5]
     ·linarith only[ie,high.w2,q2,q4,q7]
     ·linarith only[ie,high.w2,q2,q4,q7]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0,f3⟩|⟨q2,q4,j1,f0,f3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,ay,lm,high.eq,high.w2,g0x0,wax0,y7,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,high.eq,high.w2,g0x0,wax0,y7,q2,j1,f0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q2,q4,f0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,y7,q2,q4,j1,f0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,y7,q2,q4,j1,f0]
    ·rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0,f3⟩|⟨q2,q4,j1,f0,f3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,ay,lm,high.eq,high.w2,g0x0,wax1,ge8,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,high.eq,high.w2,g0x0,wax1,ge8,q2,j1,f0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q2,q4,f0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax1,ge8,q2,q4,j1,f0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax1,ge8,q2,q4,j1,f0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q2|⟨q2,q4,j1,f0,f3,g4⟩
   ·rcases hb2 g0x0 with q0|⟨q0,q7⟩|q0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,la,high.eq,g0x0,g0x1,y,q0]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,la,high.eq,g0x0,g0x1,y,q0,q7]
    ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6,g1⟩|⟨q1,q8,j4,j6,g1⟩
     ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,av,yn,lm,high.eq,high.w2,g0x0,g0x1,y,q2,q0,q8]
     ·rcases step53 p (53) with q5|q5
      ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,high.eq,g0x0,g0x1,y,q0,q1,q8,j6,q5]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,high.eq,high.w2,g0x0,g0x1,y,q0,q1,q8,q5]
     ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,yn,lm,high.eq,g0x0,g0x1,y,q2,q0,q1,q8,j6]
     ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,g0x1,y,q2,q0,q1,q8,j6]
     ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,g0x1,y,q2,q0,q1,q8,j6]
   ·rcases hb2 g0x0 with q0|⟨q0,q7⟩|q0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,high.eq,g0x0,g0x1,y,q2,q4,g4,q0]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,high.eq,g0x0,g0x1,y,q2,q4,g4,q0,q7]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,yn,high.eq,high.w2,g0x0,g0x1,y,q2,q4,g4,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q2|⟨q2,q4,j1⟩|q2
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,la,high.eq,g0x0,g0x1,y,q2]
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,la,high.eq,g0x0,g0x1,y,q2,q4]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,yn,ay,lm,high.eq,high.w2,g0x0,g0x1,y,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,lm,la,high.eq,high.w2,g0x0,g0x1,y]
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
theorem payCase72x64x272r1:MixRules62 .aux 64 ⟨40000003000,40000003000,-34095855828,11492019193,19004005358,-30496024150,-1724049067,0,3884337939,35590172436,863997810,4293873037,-16695680471,2615101080,1270249949,1833483167,28010790⟩ 390808951:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q6,f5,f9⟩|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
  ·rcases mix with ⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0,f3⟩|⟨q2,q4⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q6,f5,f9,f0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q3,q6,f5,f9,f0,f3]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases mix with ⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0,f3⟩|⟨q2,q4⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·rcases h.noGPay with q0|⟨q0,q7⟩|q0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pos,um,ut,ez,az,hz.hw,q3,q6,q4,q0]
    ·rcases h.cash67 with q1|⟨q1,q8⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.cz,h.oddLimit,av,yn,erz,q3,q6,q4,q7,q8]
    ·rcases h.zeros60 with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,av,ez,ezr,erz,az,q3,q6,q4,q0,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q3,q6,q4,q0,q8]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j2⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q8,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.pay.pole.1,ut,ue,ezr,erz,hz.hw,q3,q6,q4,j6,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j4,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,q5]
     ·rcases h.zero66 with q5|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q8,q5]
      ·rcases h.zero67 with q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
       ·linarith only[q1,q9]
       ·linarith only[q8,q9]
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f4⟩|j0|j0|j0
        ·linarith only[q1,j0]
        ·linarith only[q8,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.cz,ut,erz,hz.hw,q3,q6,q4,q1,q9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,h.limit,ut,ezr,erz,q3,q6,q4,q1,q5,j0,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j4,j6,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j0]
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f4⟩|j0|j0|j0
        ·linarith only[q1,j0]
        ·linarith only[q8,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,f2,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,q3,q6,q4,q1,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j4,j6,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.oddLimit,ut,yn,erz,q3,q6,q4,q1,j6,q9]
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f4⟩|j0|j0|j0
        ·linarith only[q1,j0]
        ·linarith only[q8,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j6,q9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j4,j6,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j0]
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f4⟩|j0|j0|j0
        ·linarith only[q1,j0]
        ·linarith only[q8,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j6,q9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j4,j6,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j0]
      ·rcases h.zero67 with q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
       ·linarith only[q1,q9]
       ·linarith only[q8,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,q5,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,q5,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j6,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j6,q5,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j4,q5,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q3,q6,q4,q1,j4,j6]
     ·rcases h.neg hz with q5|⟨q5,j2⟩
      ·rcases h.vCases with q9|⟨q9,f2,f8,g2,y6,g9⟩
       ·rcases h.zero67 with j0|j0|j0|⟨j0,f4⟩|j0|j0|j0
        ·linarith only[q1,j0]
        ·linarith only[q8,j0]
        ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,g3⟩|j3|j3|j3
         ·linarith only[q1,j3]
         ·linarith only[q8,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j0,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,g3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j6,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j3]
        ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,g3⟩|j3|j3|j3
         ·linarith only[q1,j3]
         ·linarith only[q8,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,f4,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,g3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j6,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j3]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j6,j0]
        ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,g3⟩|j3|j3|j3
         ·linarith only[q1,j3]
         ·linarith only[q8,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j6,j0,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,g3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j6,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j3]
        ·rcases h.zero67plus with j3|j3|j3|j3|⟨j3,g3⟩|j3|j3|j3
         ·linarith only[q1,j3]
         ·linarith only[q8,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j6,j0,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,g3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j6,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,j3]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q9
        linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,q6,q2,q4,j6,q5,q9,f2,g9,ve,vr]
      ·rcases h.zero67 with q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
       ·linarith only[q1,q9]
       ·linarith only[q8,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q6,q4,q5,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,q3,q6,q4,q5,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.cz,h.pay.pole.1,un,ezr,q3,q6,q4,q5,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q6,q4,q5,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q6,q4,q5,q9]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j2⟩|q5|q5|q5
      ·linarith only[q1,q5]
      ·linarith only[q8,q5]
      ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
       ·linarith only[q1,q9]
       ·linarith only[q8,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,q5,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q1,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,q3,q6,q4,q1,j6,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q1,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q1,q9]
      ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
       ·linarith only[q1,q9]
       ·linarith only[q8,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j2,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q1,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j6,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,q9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j6,q5]
      ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
       ·linarith only[q1,q9]
       ·linarith only[q8,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j6,q5,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q1,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j6,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,q9]
      ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
       ·linarith only[q1,q9]
       ·linarith only[q8,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j6,q5,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,q3,q6,q4,q1,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,q3,q6,q4,q1,j6,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,q3,q6,q4,q1,q9]
   ·rcases h.noGPay with q0|⟨q0,q7⟩|q0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.pay.pos,um,ut,ez,az,hz.hw,q3,q6,q4,j1,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.pay.floor,ez,ezr,erz,q3,q6,q4,j1,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,re,ut,ez,ezr,erz,az,hz.hw,q3,q6,q4,j1,q0]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
  ·rcases h.fix with q2|⟨q2,q4,j1⟩
   ·rcases mix with ⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8,f7⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,re,ut,rb,erz,q3,q6,q2,q7]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·linarith only[q2,q0]
    ·rcases mix with ⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6,g1⟩|⟨q1,q8⟩|⟨q1,q8,j4⟩|⟨q1,q8⟩|⟨q1,q8,j4⟩|⟨q1,q8,j4⟩|⟨q1,q8⟩
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.cz,h.oddLimit,av,yn,erz,q3,q6,j1,q7,q8]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
  ·rcases h.noGPay with q2|⟨q2,q4⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q2]
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·linarith only[q2,q0]
    ·rcases mix with ⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6,g1⟩|⟨q1,q8⟩|⟨q1,q8,j4⟩|⟨q1,q8⟩|⟨q1,q8,j4⟩|⟨q1,q8,j4⟩|⟨q1,q8⟩
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.cz,h.oddLimit,av,yn,erz,hz.hw,q3,q6,q4,q7,q8]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
     ·linarith only[q3,q1]
   ·rcases mix with ⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8,f7⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,re,ut,ez,ezr,erz,az,hz.hw,q3,q6,q2,q7]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases mix with ⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0,f3⟩|⟨q2,q4⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·linarith only[q3,q2]
   ·rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
    ·linarith only[h.q.hv.1,ez,kwz,q3,q0]
    ·rcases h.vCases with q1|⟨q1,q8,j4,j6,g1,g5⟩
     ·rcases h.uCases with q5|⟨q5,j2,j7,j9,g8⟩
      ·rcases h.zeros60 with ⟨q9,f2⟩|⟨q9,f2⟩|⟨q9,f2,f8,g2⟩|⟨q9,f2,f8,g2⟩|⟨q9,f2,f8,g2⟩|⟨q9,f2,f8,g2⟩|⟨q9,f2,f8,g2⟩
       ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
        ·linarith only[q5,q9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,q6,q2,q4,j1,q0,q1,q5,j0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
        ·rcases step53 r (16) with j3|j3
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.cz,h.pay.pos,h.pay.pole.1,q3,q6,q4,j1,q0,q1,q5,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ay,q6,q2,q4,j1,q1,q5,f2,j0,j3]
        ·rcases step53 w (0) with j3|j3
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.cz,h.pay.pos,h.pay.pole.1,q6,q2,q4,j1,q0,q1,q5,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ez,q3,q6,q4,j1,q5,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,q3,q6,q4,j1,q1,q5,f2,f8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,q3,q6,q4,j1,q1,q5,f2,f8,g2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,q3,q6,q4,j1,q1,q5,f2,f8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,q3,q6,q4,j1,q1,q5,f2,f8,g2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ez,q3,q6,q4,j1,q5,f2,f8,g2]
      ·rcases h.fix with q9|⟨q9,f2,f8⟩
       ·linarith only[j2,q9]
       ·rcases h.cash67 with j0|⟨j0,f4⟩
        ·linarith only[j2,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,uk,q3,q6,q4,j1,q0,q1,q5,j2,j7,f4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases h.neg hz with q5|⟨q5,j2⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,q3,q6,q4,j1,q1,j6,g5,ve,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,kz,q3,q6,q4,j1,q1,g5,ve,j2]
   ·rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
    ·linarith only[h.q.hv.1,ez,kwz,q3,q0]
    ·rcases h.vCases with q1|⟨q1,q8,j4,j6,g1,g5⟩
     ·rcases h.uCases with q5|⟨q5,j2,j7,j9,g8⟩
      ·rcases h.zeros60 with ⟨q9,f2⟩|⟨q9,f2⟩|⟨q9,f2,f8,g2⟩|⟨q9,f2,f8,g2⟩|⟨q9,f2,f8,g2⟩|⟨q9,f2,f8,g2⟩|⟨q9,f2,f8,g2⟩
       ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
        ·linarith only[q5,q9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,q6,q2,q4,j1,q0,q1,q5,j0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
        ·rcases step53 r (16) with j3|j3
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.pay.pos,h.pay.pole.1,q3,q6,q4,j1,q0,q1,q5,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.pay.pos,h.pay.pole.1,ay,q6,q2,q4,j1,q1,q5,f2,j0,j3]
        ·rcases step53 w (0) with j3|j3
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.pay.pos,h.pay.pole.1,q6,q2,q4,j1,q0,q1,q5,j3]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ez,q3,q6,q4,j1,q5,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,q3,q6,q4,j1,q1,q5,f2,f8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,q3,q6,q4,j1,q1,q5,f2,f8,g2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,q3,q6,q4,j1,q1,q5,f2,f8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,q3,q6,q4,j1,q1,q5,f2,f8,g2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ez,q3,q6,q4,j1,q5,f2,f8,g2]
      ·rcases h.fix with q9|⟨q9,f2,f8⟩
       ·linarith only[j2,q9]
       ·rcases h.cash67 with j0|⟨j0,f4⟩
        ·linarith only[j2,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,uk,q3,q6,q4,j1,q0,q1,q5,j2,j7,f4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases h.neg hz with q5|⟨q5,j2⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.pay.pos,h.pay.pole.1,q3,q6,q4,j1,q1,j6,g5,ve,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.pay.pos,h.pay.pole.1,kz,q3,q6,q4,j1,q1,g5,ve,j2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,q6,q2,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,f5⟩|⟨q3,q6,f5⟩|⟨q3,q6⟩
  ·rcases hf with q2|q2
   ·rcases costs53 mix hp with ⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,uk,cm,hg,ie,q6,q2,q7]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,ie,q6,q2,q0,j5]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases costs53 mix hp with ⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q6,q2,q7]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q6,q2,j5]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
  ·rcases h.far1 hg more q3 with q2|q2
   ·rcases costs53 mix hp with ⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
    ·linarith only[q3,q0]
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,ie,gr,her,q3,q6,q2,j5]
    ·linarith only[q3,q0]
    ·linarith only[q3,q0]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q1|⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8⟩
     ·linarith only[q2,q1]
     ·rcases costs53 mix hp with ⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,q3,q6,q2,q0,q8,j7]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,q3,q6,q0,q1,q8,j7]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,q3,q6,q0,q1,q8,j7]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
    ·rcases h.bucket hg with q1|⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8⟩
     ·linarith only[q2,q1]
     ·rcases costs53 mix hp with ⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q6,q2,q0,q8,j7]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q6,q0,q1,q8,j7]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
     ·rcases costs53 mix hp with ⟨q5,j2⟩|⟨q5,j2,j7⟩|⟨q5,j2,j7⟩|⟨q5,j2⟩
      ·linarith only[q3,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,q3,q6,q0,q1,q8,j7]
      ·linarith only[q3,q5]
      ·linarith only[q3,q5]
  ·rcases id hp with q2|⟨q2,q4⟩|q2
   ·linarith only[q3,q2]
   ·rcases costs53 mix hp with ⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
    ·linarith only[q3,q0]
    ·linarith only[q3,q7]
    ·rcases hf with q1|q1
     ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,ie,q3,f5,q4,j5,q1]
     ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,gr,f5,q2,q4,j5,q1]
    ·linarith only[q2,q0]
   ·rcases costs53 mix hp with ⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
    ·linarith only[q2,q0]
    ·linarith only[q2,q7]
    ·linarith only[q2,q0]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,f5,q2,q7]
  ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q4]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q3,f5,q4]
  ·rcases costs53 mix hp with ⟨q2,q4⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩
   ·linarith only[q3,q2]
   ·linarith only[q3,q4]
   ·linarith only[q3,q2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q3,q6,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t6:=h.pay.pos;have t7:=h.q.he.1;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w0:=h.q.hv.2;have w1:=h.q.hc;have w4:=h.q.hi;have w7:=h.q.ha;have m0:=h.cz;have m2:=h.b0;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,hL,hX,wax1,q2,q1,q8]
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax0,wax1,q0,q8,j4,j6]
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax0,wax1,q0,q8,j4,j6]
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax0,wax1,q0,q1,q8,j4]
     ·rcases eqn2 with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩
      ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q0,q8]
      ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax1,q0,q8,j4,j6]
      ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax1,q0,q8,j4,j6]
      ·linarith only[w1,t8,w4,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax1,q0,q1,q8,j4]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q7⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,hL,hX,wax1,q2,q5,j2]
       ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax0,wax1,q1,j2,j7,j9]
       ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax0,wax1,q1,j2,j7,j9]
       ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax0,wax1,q1,q5,j2,j7]
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,hL,hX,wax1,q2,q5,j2]
       ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax1,q1,j2,j7,j9]
       ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax1,q1,j2,j7,j9]
       ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax1,q1,q5,j2,j7]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax0,wax1,q0,q1,j2,j7]
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax1,q0,q1,j2,j7]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax1,wax2,wax3,q2,q1,q8]
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax1,wax2,wax3,q2,q1,j6]
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax0,wax1,wax3,q0,j4,j6]
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax0,wax3,q0,q1,q8,j4]
     ·rcases eqn2 with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax1,wax2,wax3,q2,q1,q8]
      ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0,j6]
      ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax1,wax3,q0,j4,j6]
      ·linarith only[w1,t8,w4,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax3,q0,q1,q8,j4]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q7⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax1,wax2,wax3,q2,q5,j2]
       ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax1,wax2,wax3,q2,q5,j9]
       ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax0,wax1,wax3,q1,j7,j9]
       ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax0,wax3,q1,q5,j2,j7]
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax1,wax2,wax3,q2,q5,j2]
       ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax1,wax2,wax3,q2,q5,j9]
       ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax1,wax3,q1,j7,j9]
       ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax3,q1,q5,j2,j7]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax0,wax3,q0,q1,j2,j7]
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax3,q0,q1,j2,j7]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax1,wax2,wax3,q2,q1,q8]
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax1,wax2,wax3,q2,q1,j6]
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax1,wax2,wax3,q2,q1,j6]
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,ut,av,hg,hk,wax0,wax3,q0,q1,q8,j4]
     ·rcases eqn2 with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax1,wax2,wax3,q2,q1,q8]
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax1,wax2,wax3,q2,q1,j6]
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax1,wax2,wax3,q2,q1,j6]
      ·linarith only[w1,t8,w4,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax3,q0,q1,q8,j4]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q7⟩
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax1,wax2,wax3,q2,q5,j2]
       ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax1,wax2,wax3,q2,q5,j9]
       ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax0,wax1,wax2,wax3,q1,j9]
       ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax0,wax3,q1,q5,j2,j7]
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax1,wax2,wax3,q2,q5,j2]
       ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax1,wax2,wax3,q2,q5,j9]
       ·rcases splitGap53 h.q.hp (by decide) (15) with q9|q9
        ·rcases step53 k (9) with j0|j0
         ·linarith only[t9,w0,m2,m3,hk,q2,q0,j0]
         ·linarith only[w1,t8,w0,m0,t6,um,ut,hk,g0x0,wax1,wax2,wax3,q2,q0,j9,q9,j0]
        ·rcases step53 k (10) with j0|j0
         ·linarith only[w1,t9,m2,m3,m0,t6,um,ut,ie,hk,g0x0,wax1,wax2,wax3,j9,q9,j0]
         ·rcases h.vCases with j3|⟨j3,g3,o7,o8,o9,o3⟩
          ·rcases h.fix with f1|⟨f1,g7,y3⟩
           ·linarith only[w1,t7,w4,m0,t6,ut,hk,g0x0,wax1,wax2,wax3,j9,q9,j0,j3,f1]
           ·rcases h.cash67 with f6|⟨f6,y4⟩
            ·linarith only[f1,f6]
            ·rcases h.uCases with g0|⟨g0,t0,o4,t1,t2⟩
             ·linarith only[w1,t7,w4,m0,t6,hk,g0x0,wax1,wax2,wax3,j9,q9,j0,j3,f1,g0]
             ·linarith only[w1,t7,w4,m0,um,hk,g0x0,wax1,wax2,wax3,j9,q9,j0,j3,y3,y4,o4]
          ·have vr:=hv j3
           linarith only[w1,w4,m2,m3,m0,t6,t3,ie,hk,g0x0,wax1,wax2,wax3,j9,q9,j3,o3]
       ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,ie,hk,g0x0,wax3,q2,q0,q5,j2,j7]
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax0,wax3,q0,q1,j2,j7]
      ·rcases eqn2 with ⟨q5,j2⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7,j9⟩|⟨q5,j2,j7⟩
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[hg,q7,q5]
       ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax3,q0,q1,j2,j7]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax0,wax1,wax2,q2,q1,q8]
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax0,wax1,wax2,q2,q1,j6]
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,ut,av,hg,hk,wax0,wax1,wax2,q2,q1,j6]
      ·linarith only[w1,t7,w4,w7,h.q.hs,m2,m3,m0,t6,ut,av,ur,hg,hk,lmu2,xmu2,wax2,q2,j4]
     ·rcases eqn2 with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax0,wax1,wax2,q2,q1,q8]
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax0,wax1,wax2,q2,q1,j6]
      ·linarith only[w1,t7,w4,t9,w7,m2,m3,m0,t6,t3,av,hg,hk,wax0,wax1,wax2,q2,q1,j6]
      ·linarith only[w1,t7,w4,w7,h.q.hs,m2,m3,m0,t6,ut,av,ur,hg,hk,lmu2,xmu2,wax2,q2,j4]
    ·rcases nu with q0|q0
     ·rcases eqn2 with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩
      ·linarith only[w1,t8,w4,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax1,wax2,q2,q1,q8]
      ·linarith only[w1,t8,w4,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax1,wax2,q2,q1,j6]
      ·linarith only[w1,t8,w4,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax1,wax2,q2,q1,j6]
      ·linarith only[w1,t7,w4,w7,h.q.hs,m2,m3,m0,t6,ut,av,ur,hg,hk,lmu,xmu,wax2,q0,j4]
     ·rcases eqn2 with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩
      ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax1,wax2,q2,q1,q8]
      ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax1,wax2,q2,q1,j6]
      ·linarith only[w1,w4,w0,m2,m3,m0,t6,ut,uv,hg,ie,hk,wax0,wax1,wax2,q2,q1,j6]
      ·linarith only[w1,t7,w4,h.q.hs,m2,m3,m0,t6,t3,ur,hk,rv,g0x0,wax0,wax1,wax2,j4]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·rcases nu with q0|q0
    ·linarith only[t7,w4,t9,w7,m2,m3,m0,t6,t3,av,cm,hk,hL,lmu2,xmu2,g0x0,y2,y,q2,q0]
    ·linarith only[t7,w4,t9,w7,m2,m3,m0,t6,t3,av,cm,hk,lmu2,xmu2,xmu,g0x0,y2,y,q2,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q7⟩
    ·rcases nu with q1|q1
     ·linarith only[t7,w4,t9,w7,m2,m3,m0,t6,t3,av,cm,hs,xmu2,lmu,xmu,g0x0,y2,y,q2,q1]
     ·linarith only[w4,m2,m3,m0,t6,t3,ut,uv,cm,ie,hk,lmu2,xmu2,g0x0,y2,y,q2,q0,q1]
    ·rcases nu with q1|q1
     ·linarith only[t7,w4,t9,w7,m2,m3,m0,t6,t3,av,cm,hk,lmu,xmu,g0x0,y2,y,q2,q7,q1]
     ·rcases h.bucket hg with q5|⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2⟩
      ·linarith only[g0x0,q5]
      ·linarith only[t7,w4,h.q.hs,m2,m3,m0,t6,t3,ur,hk,rv,xmu2,g0x0,y2,y,q0,q7,q1,j2]
      ·linarith only[t7,w4,h.q.hs,m2,m3,m0,t6,t3,ur,hk,rv,xmu2,y2,y,q0,q7,q1,q5,j2]
      ·linarith only[t7,w4,m2,m3,m0,t6,t3,ut,ur,cm,hk,rv,xmu,y2,y,q2,q0,q1,j2]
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
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases extra with ⟨q2,q4,j1,f0⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2,j1]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j1,f0⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases step53 r (57) with q0|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,la,high.eq,wax0,wax1,q4,q0]
     ·rcases h.vCases with q1|⟨q1,q8,j4,j6,g1,g5⟩
      ·rcases h.uCases with q5|⟨q5,j2,j7,j9,g8⟩
       ·rcases step53 k (35) with q9|q9
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,q4,q0,q5,q9]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,q4,q0,q1,q5,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,q4,j2,j7]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,q4,q1,q8,g5]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j1,f0⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,wax2,wax3,f0]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j1,f0⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
     ·rcases step53 r (44) with q1|q1
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,j1,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax2,j1,q0]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
   ·rcases extra with ⟨q2,q4,j1,f0⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1⟩|⟨q2,q4⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1⟩|⟨q2,q4,j1,_⟩|⟨q2,q4⟩
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·linarith only[wax0,q2]
    ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8,f7⟩|⟨q0,q7,j5,j8,f7⟩
     ·rcases h.cash67 with q1|⟨q1,q8⟩
      ·linarith only[q0,q1]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,j1,q7,q8]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q1|q1
      ·rcases step53 r (42) with q5|q5
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q7,q5]
       ·rcases h.vCases with q9|⟨q9,f2,f8,g2,y6,g9⟩
        ·rcases step53 p (158) with j0|j0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,q7,j8,q1,j0]
         ·rcases step53 k (53) with j3|j3
          ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j1,q0,j5,q1,q5,q9,j0,j3]
          ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.cz,ut,g0x0,wax1,wax2,q2,j1,q0,j8,q1,q5,q9,j3]
        ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q1,q9,f2]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,j1,q0,q7,j5,j8,q1]
     ·rcases h.vCases with q1|⟨q1,q8,j4,j6,g1,g5⟩
      ·rcases step53 i (0) with q5|q5
       ·rcases step53 k (53) with q9|q9
        ·linarith only[lm,high.eq,g0x0,wax0,q7,q1,q5,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,j1,q0,j8,q1,q9]
       ·linarith only[h.q.he.2,q7,q1,q5]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j5,q1,q8]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j1,q0,q7,j8]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,j1,q0,q7,j8]
    ·linarith only[wax0,q2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0,f3⟩|⟨q2,q4,j1,f0,f3⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·linarith only[q2,q0]
      ·rcases extra with ⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩|⟨q1,q8,j4⟩|⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩|⟨q1,q8,j4,_⟩|⟨q1,q8⟩
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q4,q7,q8]
     ·rcases extra with ⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5,_⟩|⟨q0,q7⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,y7,q2,q4,f0,q7]
     ·rcases h.vCases with q0|⟨q0,q7,j5,j8,f7,g6⟩
      ·rcases extra with ⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩|⟨q1,q8,j4⟩|⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩|⟨q1,q8,j4,_⟩|⟨q1,q8⟩
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[wax0,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax0,y7,q2,q4,f0,q0,q8]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j1,q0,q7]
     ·rcases extra with ⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5,_⟩|⟨q0,q7⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q4,f0,q7]
     ·rcases extra with ⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5,_⟩|⟨q0,q7⟩
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[wax0,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q4,f0,q7]
    ·rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0,f3⟩|⟨q2,q4,j1,f0,f3⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·linarith only[q2,q0]
      ·rcases extra with ⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩|⟨q1,q8,j4⟩|⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩|⟨q1,q8,j4,_⟩|⟨q1,q8⟩
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q4,q7,q8]
     ·rcases extra with ⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5,_⟩|⟨q0,q7⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.cz,ut,lm,high.eq,high.w2,g0x0,wax1,ge8,q2,q4,f0,q7]
     ·rcases h.vCases with q0|⟨q0,q7,j5,j8,f7,g6⟩
      ·rcases extra with ⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩|⟨q1,q8,j4⟩|⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4⟩|⟨q1,q8,j4,_⟩|⟨q1,q8⟩
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[ge8,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax1,ge8,q2,q4,f0,q0,q8]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j1,q0,q7]
     ·rcases extra with ⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5,_⟩|⟨q0,q7⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,q4,f0,q7]
     ·rcases extra with ⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5,_⟩|⟨q0,q7⟩
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[ge8,q0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,q2,q4,f0,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]

theorem payCase72x64x288r9:MixRules62 .skip 64 ⟨40000003000,40000003000,-24517687453,1880243640,23138535163,-25018778403,-5433454893,0,2127584560,13646367242,907952829,10733784433,-9913761565,10,365224648,416612178,800336294⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q6,f5,f9⟩|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
  ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,h.oddLimit,un,ue,yn,ezr,erz,q3,q6,f5,f9]
  ·rcases h.noGPay with q2|⟨q2,q4⟩|q2
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,erz,az,q3,q6,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.cz,h.pay.floor,av,ez,ezr,erz,q3,q6,q4]
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,av,erz,az,q3,q6,q2,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q3,q6,q2,q7]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q7,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,q3,q6,j8,q1]
     ·rcases step53 a (23) with q5|q5
      ·rcases step53 r (10) with q9|q9
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q2,q1,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,h.pay.floor,ut,erz,q3,q6,q1,q5,q9]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,h.pay.floor,ut,ez,erz,q3,q6,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.cz,h.pay.pole.1,ut,erz,q3,q6,j5,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q7,q1]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j2⟩|q5|q5|q5
      ·linarith only[q0,q5]
      ·linarith only[q7,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,q3,q6,q1,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,j8,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,hz.hw,q3,q6,j2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,q3,q6,j5,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,q3,q6,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,hz.hw,q3,q6,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,q3,q6,j8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.pay.pole.1,h.oddLimit,re,ut,ue,yn,erz,q3,q6,j5,j8]
    ·rcases h.neg hz with q1|⟨q1,q8⟩
     ·rcases h.vCases with q5|⟨q5,j2,j7,j9,g8,y0⟩
      ·rcases h.zero67 with q9|q9|q9|⟨q9,f2⟩|q9|q9|q9
       ·linarith only[q0,q9]
       ·linarith only[q7,q9]
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f4⟩|j0|j0|j0
        ·linarith only[q0,j0]
        ·linarith only[q7,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,q3,q6,q9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,j8,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q1,f4]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,q3,q6,j8,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,q3,q6,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q1,j0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,h.pay.pole.1,ut,ue,erz,hz.hw,q3,q6,j8,q5,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,hz.hw,q3,q6,q5,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,hz.hw,q3,q6,q5,q9]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,q3,q6,j8,q1,q5,j2,y0,ve,vr]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j2⟩|q5|q5|q5
      ·linarith only[q0,q5]
      ·linarith only[q7,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q6,q1,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q6,q1,j2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.cz,h.pay.pole.1,un,ezr,q3,q6,q1,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q6,q1,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q6,q1,q5]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q7,q1]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j2⟩|q5|q5|q5
      ·linarith only[q0,q5]
      ·linarith only[q7,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,q3,q6,q1,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,h.oddLimit,ut,ay,erz,q3,q6,j8,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,hz.hw,q3,q6,j2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,q3,q6,j8,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,ut,erz,q3,q6,j8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q1]
  ·rcases h.noGPay with q2|⟨q2,q4⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.cz,h.pay.floor,av,ez,ezr,erz,q3,q6,q4]
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,av,erz,az,q3,q6,q2,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q3,q6,q2,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q2,j8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q6,q2,j8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.pay.pole.1,h.oddLimit,ut,ue,yn,ezr,erz,q3,q6,j5,j8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q3,q6,q2,j8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q3,q6,q2,j8]
  ·rcases h.noGPay with q2|⟨q2,q4⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q3,q2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ez,ezr,erz,q3,q6,q4]
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,av,erz,az,q3,q6,q2,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q3,q6,q2,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ut,erz,q3,q6,q2,j8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,q3,q6,q2,j8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.pay.pole.1,h.oddLimit,re,ut,ue,yn,erz,q3,q6,j5,j8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q3,q6,q2,j8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,q3,q6,q2,j8]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,kwz,q3,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,f5⟩|⟨q3,q6,f5⟩|⟨q3,q6⟩
  ·rcases hf with q2|q2
   ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
    ·rcases step53 p (2509) with q1|q1
     ·rcases splitMultiple53 hb0 (by decide) (-49) with q5|q5
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.pay.floor,q0,q1,q5]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.cz,h.pay.pole.1,h.pay.floor,un,uk,cm,hg,ie,q6,q2,q0,q5]
     ·rcases step53 w (-646) with q5|q5
      ·rcases splitMultiple53 hb0 (by decide) (-49) with q9|q9
       ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hK,h.cz,ut,uk,cm,ie,lf,q6,q2,q0,q9]
       ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,um,ut,cm,hg,ie,lf,q6,q2,q5,q9]
      ·rcases splitMultiple53 hb0 (by decide) (-49) with q9|q9
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,q0,q5,q9]
       ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,ut,uk,cm,hg,ie,q6,q2,q0,q1,q9]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,cm,lf,q6,q2,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q6,q2]
  ·rcases h.far1 hg more q3 with q2|q2
   ·rcases hf with q0|q0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,q3,q6,q2,q0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q3,q6,q2,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,gr,q3,q6,q2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,ie,gr,her,q3,f5]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,gr,her,hw,q3,f5]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,gr,her,hw,q3,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t6:=h.pay.pos;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w1:=h.q.hc;have w4:=h.q.hi;have m0:=h.cz;have m2:=h.b0;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[w1,t8,w4,t9,h.q.ha,m2,m3,m0,t6,t3,av,hg,hs,hL,hX,wax0,wax1,q2]
    ·linarith only[w1,t8,w4,h.q.hv.2,m2,m3,m0,t6,t3,ut,hg,hs,hL,hX,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[w1,t8,w4,t9,h.q.ha,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax1,wax2,wax3,q2]
    ·linarith only[w1,t8,w4,h.q.hv.2,m2,m3,m0,t6,t3,ut,hg,hs,wax0,wax1,wax2,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[w1,t8,w4,t9,h.q.ha,m2,m3,m0,t6,t3,av,hg,hs,wax0,wax1,wax2,wax3,q2]
    ·linarith only[w1,t8,w4,h.q.hv.2,m2,m3,m0,t6,t3,ut,hg,hs,wax0,wax1,wax2,wax3,q2]
   ·linarith only[w1,w4,m2,m3,m0,t6,t3,ut,ur,ue,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[t8,w4,t9,h.q.ha,m2,m3,m0,t6,t3,av,cm,hs,hX,lmu,xmu,g0x0,y,q2]
   ·linarith only[t8,w4,m2,m3,m0,t6,t3,ut,ue,cm,hs,rv,lmu,xmu,g0x0,y,q2]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (28) with q2|q2
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,q2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,q2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0,f3⟩|⟨q2,q4,j1,f0,f3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q4]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q0|q0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q0]
      ·rcases h.vCases with q1|⟨q1,q8,j4,j6,g1,g5⟩
       ·rcases step53 r (42) with q5|q5
        ·linarith only[h.q.ha,hg,high.eq,q4,q0,q5]
        ·rcases step53 k (69) with q9|q9
         ·rcases step53 p (478) with j0|j0
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,q4,f0,q9,j0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,y7,q4,j1,q1,q5,q9,j0]
         ·rcases step53 p (514) with j0|j0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,y7,j1,f0,q1,q9,j0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,g0x0,y7,j1,q1,q5,q9,j0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,y7,f0,q1,q8,g5]
     ·rcases h.vCases with q0|⟨q0,q7,j5,j8,f7,g6⟩
      ·rcases h.highCash64 high with ⟨q1,q8⟩|q1|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩
       ·linarith only[q2,q1]
       ·rcases step53 k (69) with q5|q5
        ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q4,q0,q5]
        ·rcases step53 r (43) with q9|q9
         ·rcases step53 p (514) with j0|j0
          ·linarith only[h.q.he.2,hg,high.eq,eq7,j1,f0,q0,q5,q9,j0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,hg,high.eq,eq7,y7,q0,q5,j0]
         ·linarith only[h.q.he.2,h.q.hi,high.eq,g0x0,j1,q0,q1,q9]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,y7,q4,q0,q8,j4,j6]
       ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
        ·linarith only[h.q.he.2,hg,lm,q4,q0,q8,q5]
        ·rcases step53 p (472) with q9|q9
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j0|j0
          ·linarith only[ay,high.eq,high.w5,g0x0,wax0,q4,q0,j6,q5,q9,j0]
          ·rcases step53 k (69) with j3|j3
           ·linarith only[h.q.he.2,high.w5,g0x0,wax0,q4,q0,q5,j3]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,ut,high.eq,high.w5,g0x0,eq7,y7,q0,j6,j3]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j0|j0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,ut,ay,high.eq,g0x0,wax0,y7,q4,q0,j6,q5,j0]
          ·rcases step53 k (69) with j3|j3
           ·linarith only[h.q.he.2,high.w5,g0x0,wax0,q4,q0,q5,j3]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,eq7,y7,q0,j6,q9,j3]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j1,q0,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q4,f0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,q4,f0]
    ·rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0,f3⟩|⟨q2,q4,j1,f0,f3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,q4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax1,ge8,j1,f0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,ut,uv,high.eq,high.w2,high.w5,g0x0,wax1,ge8,f0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,q4,f0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,q4,f0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q2|⟨q2,q4,j1,f0,f3,g4⟩
   ·rcases hb2 g0x0 with q0|⟨q0,q7⟩|q0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,la,high.eq,g0x0,g0x1,y,q0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,la,high.eq,g0x0,g0x1,y,q0,q7]
    ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6⟩|⟨q1,q8,j4,j6,g1⟩|⟨q1,q8,j4,j6,g1⟩
     ·linarith only[h.q.hL,h.q.hX,h.cz,h.pay.pos,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q2,q0,q8]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.pay.pole.1,ut,yn,ya,high.eq,high.w2,g0x0,g0x1,y,q0,j4,j6]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,ut,lm,high.eq,high.w5,g0x0,g0x1,y,q2,q0,j6]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q0,q8,j6]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,g0x1,y,q0,q8,j6]
   ·rcases hb2 g0x0 with q0|⟨q0,q7⟩|q0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,q2,q4,g4,q0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,q2,q4,g4,q0,q7]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,high.eq,high.w2,g0x0,g0x1,y,q2,q4,g4,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q2|⟨q2,q4,j1⟩|q2
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,q2]
   ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q0]
    ·linarith only[h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.w2,g0x0,g0x1,y,q2,q4,j1,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,ut,lm,high.eq,high.w2,g0x0,g0x1,y,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,lm,la,high.eq,high.w2,g0x1,y]

theorem payCase72x64x48r1:Rules53 .g 64 ⟨5363929265,4681386669,-4504313605,1623270798,2062961360,-1339835878,-1013427609,0,77711688,120,0,200,-1081771049,10,98795781,2807386,75351774⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q6,f5,f9⟩|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.so,h.cz,re,un,ut,ezr,q3,q6,f5,f9]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ezr,erz,hz.hw,q3,q6]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ezr,erz,hz.hw,q3,q6]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,ur,erz,hz.hw,q3,q6]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,ut,uk,ez,kz,kwz,q3,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,f5⟩|⟨q3,q6,f5⟩|⟨q3,q6⟩
  ·rcases hf with q2|q2
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,ut,uv,cm,hg,q6,q2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,cm,hg,q3,q6,q2]
  ·rcases h.far1 hg more q3 with q2|q2
   ·rcases hf with q0|q0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,um,ut,uv,cm,hg,q3,q6,q2,q0]
    ·rcases step53 r (70) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (34) with q5|q5
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,q3,q0,q5]
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,q3,q0,q1,q5]
     ·rcases h.bucket hg with q5|⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2⟩
      ·rcases h.vCases with q9|⟨q9,f2,f8,g2,y6,g9⟩
       ·rcases h.uCases with j0|⟨j0,f4,y1,y8,y9⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,q3,q6,q2,q1,q5,q9,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hg,q3,q6,q2,q0,f4,y1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hg,q3,q6,q2,q0,q9,f2,g9]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,q3,q6,q2,q0,q5,j2]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,q3,q6,q2,q0,q5,j2]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,q3,q6,q2,q0,q5,j2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,um,ut,uv,cm,gr,q3,q6,q2]
  ·rcases id hp with q2|⟨q2,q4⟩|q2
   ·linarith only[q3,q2]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uv,cm,ef,gr,her,q3,f5,q4]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,f5,q2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,ut,uv,cm,gr,her,hw,q3,f5]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,ut,uv,cm,gr,her,hw,q3,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.q.he.2;have t9:=h.q.hv.1;have w1:=h.q.hc;have w4:=h.q.hi;have m0:=h.cz;have m2:=h.b0;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[w1,t8,w4,t9,h.q.ha,m2,m3,m0,ut,av,hg,hk,hL,hX,wax0,wax1,q2]
    ·linarith only[w1,t8,w4,m2,m3,m0,um,ut,uv,hg,hk,hL,hX,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[w1,t8,w4,t9,h.q.ha,m2,m3,m0,ut,av,hg,hk,wax0,wax1,wax2,wax3,q2]
    ·linarith only[w1,t8,w4,m2,m3,m0,um,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[w1,t8,w4,t9,h.q.ha,m2,m3,m0,ut,av,hg,hk,wax0,wax1,wax2,wax3,q2]
    ·linarith only[w1,t8,w4,m2,m3,m0,um,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q2]
   ·linarith only[w1,w4,m2,m3,m0,re,ut,ur,ue,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[t8,w4,t9,h.q.ha,m2,m3,m0,ut,av,cm,hk,hL,hX,lmu,g0x0,y,q2]
   ·linarith only[t8,w4,m2,m3,m0,ut,uv,ue,cm,hk,rv,lmu,xmu,g0x0,y,q2]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases h.uCases with q2|⟨q2,q4,j1,f0,f3⟩
    ·rcases splitGap53 h.q.hp (by decide) (28) with q0|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,uv,av,high.eq,g0x0,wax0,wax1,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hg,high.eq,wax0,wax1,q4,j1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases h.uCases with q2|⟨q2,q4,j1,f0,f3⟩
    ·rcases step53 w (83) with q0|q0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,wax2,q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,g0x0,wax0,wax1,wax2,q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hg,high.eq,wax0,wax1,wax2,q4,j1]
   ·rcases h.vCases with q2|⟨q2,q4,j1,f0,f3,g4⟩
    ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8⟩|⟨q0,q7,j5,j8,f7⟩|⟨q0,q7,j5,j8,f7⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
      ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,av,hg,lm,q0,q1,q5]
       ·rcases step53 k (53) with q9|q9
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,um,ie,high.w5,g0x0,wax0,wax1,wax2,q0,q5,q9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,um,g0x0,wax0,wax1,wax2,q2,q0,q5,q9]
      ·rcases h.cash67 with q5|⟨q5,j2⟩
       ·linarith only[q0,q5]
       ·rcases step53 k (53) with q9|q9
        ·rcases step53 e (0) with j0|j0
         ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,q9,j0]
         ·rcases step53 r (42) with j3|j3
          ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,j3]
          ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q1,q9,j0,j3]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,av,high.eq,g0x0,wax0,wax1,wax2,q2,q1,q9]
     ·rcases step53 k (53) with q1|q1
      ·rcases step53 r (42) with q5|q5
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q7,q5]
       ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,q0,q7,j5,q1,q5]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,q0,q1]
     ·rcases step53 k (53) with q1|q1
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q2,q7,q1]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,q0,q1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q0,q7]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q0,q7]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,q2,q4,g4]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q4⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0⟩|⟨q2,q4,j1,f0,f3⟩|⟨q2,q4,j1,f0,f3⟩
     ·rcases h.vCases with q0|⟨q0,q7,j5,j8,f7,g6⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
       ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,av,hg,lm,q2,q1,q5]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,y7,q2,q0,q1,q5]
       ·rcases h.cash67 with q5|⟨q5,j2⟩
        ·linarith only[q2,q5]
        ·rcases step53 k (69) with q9|q9
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q0,q1,q9]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,av,high.eq,g0x0,eq7,y7,q0,q1,q9]
      ·linarith only[q2,f7]
     ·rcases h.vCases with q0|⟨q0,q7,j5,j8,f7,g6⟩
      ·rcases step53 k (69) with q1|q1
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,y7,q2,q0,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,q2,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,y7,q0,q7,g6]
     ·rcases h.vCases with q0|⟨q0,q7,j5,j8,f7,g6⟩
      ·rcases step53 k (69) with q1|q1
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q4,q0,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,q2,q0,q1]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j1,q0,q7]
     ·rcases h.vCases with q0|⟨q0,q7,j5,j8,f7,g6⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q4,q0]
      ·linarith only[ie,high.w2,q4,q0,q7]
     ·rcases h.vCases with q0|⟨q0,q7,j5,j8,f7,g6⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q4,q0]
      ·linarith only[ie,high.w2,q4,q0,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q2|⟨q2,q4,j1,f0,f3,g4⟩
   ·rcases hb2 g0x0 with q0|⟨q0,q7⟩|q0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,la,high.eq,g0x0,g0x1,y,q0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,la,high.eq,g0x0,g0x1,y,q0,q7]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,av,lm,high.eq,g0x0,g0x1,y,q2,q0]
   ·rcases hb2 g0x0 with q0|⟨q0,q7⟩|q0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,high.eq,g0x0,g0x1,y,q2,q4,g4,q0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,high.eq,g0x0,g0x1,y,q2,q4,g4,q0,q7]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,q2,q4,g4,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q2|⟨q2,q4,j1⟩|q2
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,la,high.eq,g0x0,g0x1,y,q2]
   ·rcases h.vCases with q0|⟨q0,q7,j5,j8,f7,g6⟩
    ·rcases h.uCases with q1|⟨q1,q8,j4,j6,g1⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with q5|q5
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q5]
      ·linarith only[h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,lm,g0x0,g0x1,y,q2,q4,j1,q0,q1,q5]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,high.eq,g0x0,g0x1,y,q2,q4,j1,q8,j4]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,q2,q4,j1,q0,q7,g6]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,lm,high.eq,high.w2,g0x0,g0x1,y,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

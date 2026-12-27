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
theorem highB128e:JRulesB72 .e .psi 128 ⟨646202789537579825967048743424,570324067408565213451261338112,-677553120676951501136597771776,131540247888180378770672627200,418326685177026403473751257600,-549866933065206782244423884800,-92481796195937383844126118400,0,20894559623767072327378018157,600113993963190401650602393600,13018143602507730030789672960,-63675734783828597284840017920,-236412149065890930526662531034,0,23504766506766579721487334874,0,3092315509145352819235649438⟩ 13843502521548287503324581286 7875307081806677811911214720:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[Zero,JSpec72,eSpec] at jetCost
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j0,f1,g3,g1⟩|⟨j0,f1⟩|⟨j0,f1⟩|⟨j0,f1⟩|⟨j0,f1⟩
  ·rcases mix with ⟨j3,j8,f4,f6⟩|⟨j3,j8,f4,f6,g0⟩|⟨j3,j8⟩|⟨j3,j8,f4⟩|⟨j3,j8⟩|⟨j3,j8,f4⟩|⟨j3,j8,f4⟩|⟨j3,j8⟩
   ·rcases jetCost with ⟨q5,q7,j9,f2⟩|⟨q5,q7,j9,f2,f7⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
     ·linarith only[j0,h.q.hv.1,re,erz,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pos,q3,f1,g1,f6,f2,bzero]
     ·linarith only[j0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,f1,g1,f6,f2,q3]
    ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
     ·linarith only[j0,h.q.hv.1,re,erz,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pos,q3,f1,g1,f6,f7,bzero]
     ·linarith only[j0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,q3,f1,g1,f6,f7]
    ·linarith only[j0,q5]
    ·linarith only[j0,q5]
    ·linarith only[j0,q5]
    ·linarith only[j0,q5]
    ·linarith only[j0,q5]
    ·linarith only[j0,q5]
   ·rcases jetCost with ⟨q5,q7,j9,f2⟩|⟨q5,q7,j9,f2,f7⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
     ·linarith only[j0,h.q.hv.1,re,erz,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pos,q3,f1,g1,g0,f2,bzero]
     ·linarith only[j0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,q3,f1,g1,g0,f2]
    ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
     ·linarith only[j0,h.q.hv.1,re,erz,h.q.hi,h.q.hc,h.bi,ezr,h.pay.pos,q3,f1,g1,g0,f7,bzero]
     ·linarith only[j0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,q3,f1,g1,g0,f7]
    ·linarith only[j0,q5]
    ·linarith only[j0,q5]
    ·linarith only[j0,q5]
    ·linarith only[j0,q5]
    ·linarith only[j0,q5]
    ·linarith only[j0,q5]
   ·linarith only[j0,j3]
   ·linarith only[j0,j3]
   ·linarith only[j0,j3]
   ·linarith only[j0,j3]
   ·linarith only[j0,j3]
   ·linarith only[j0,j3]
  ·rcases mix with ⟨j3,j8,f4,f6⟩|⟨j3,j8,f4,f6,g0⟩|⟨j3,j8⟩|⟨j3,j8,f4⟩|⟨j3,j8⟩|⟨j3,j8,f4⟩|⟨j3,j8,f4⟩|⟨j3,j8⟩
   ·linarith only[j3,j0]
   ·linarith only[j3,j0]
   ·rcases jetCost with ⟨q5,q7,j9,f2⟩|⟨q5,q7,j9,f2,f7⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[q5,j0]
    ·linarith only[q5,j0]
    ·rcases h.noGPay with q3|⟨q3,j7⟩|q3
     ·linarith only[hz.hw,h.q.he.1,az,q3,h.b0,h.q.hv.1,h.q.hv.2,h.so,j0]
     ·linarith only[j7,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,ezr,h.q.hL,f1,j8,q7,q3,j0]
     ·rcases h.zeros60 with ⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩
      ·linarith only[j1,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,un,h.q.hv.2,bone,h.q.hL,f1,j8,ezr,q7,q0,j0]
      ·linarith only[q3,h.limit,ez,ezr,q0,h.q.hc,h.bi,j1,un,re,h.q.hL,f1,j8,h.q.hi,q7,bzero,j0]
      ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,q4⟩|q2|q2|q2
       ·linarith only[q2,q0]
       ·linarith only[q2,j1]
       ·linarith only[j5,ezr,h.q.hv.1,erz,h.q.hc,h.bi,hz.hw,j6,q0,un,h.q.hL,f1,j8,q2,q7,bzero,j0]
       ·linarith only[q2,erz,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.q.hr,h.q.he.1,q0,ut,h.q.hL,f1,j8,h.limit,q7,bzero,j0]
       ·linarith only[q2,un,erz,h.q.hc,h.bi,ezr,h.limit,q4,q0,h.q.hr,h.q.hL,f1,j8,h.q.hv.1,q7,bzero,j0]
       ·linarith only[q2,h.q.hv.2,h.q.hv.1,ezr,q0,h.q.hc,h.bi,erz,h.q.he.1,j6,ut,h.q.hL,f1,j8,q7,bzero,j0]
       ·linarith only[q2,h.q.hr,q0,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,ezr,h.q.hv.2,h.q.hL,f1,j8,h.limit,q7,bzero,j0]
       ·linarith only[q2,q0,h.limit,erz,h.q.hv.2,h.q.hc,h.bi,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hL,f1,j8,ezr,q7,bzero,j0]
      ·rcases h.zero66 with q2|q2|q2|q2
       ·linarith only[q2,q0]
       ·linarith only[j1,q2]
       ·rcases h.zero67 with q1|q1|q1|⟨q1,q9⟩|q1|q1|q1
        ·linarith only[q1,q0]
        ·linarith only[j1,q1]
        ·rcases h.zero67plus with f3|f3|f3|f3|⟨f3,g2⟩|f3|f3|f3
         ·linarith only[q0,f3]
         ·linarith only[j1,f3]
         ·linarith only[j5,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,q1,q0,h.q.hv.1,h.q.hL,f1,j8,f3,q7,bzero,j0]
         ·linarith only[f3,erz,ez,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.q.hv.1,q0,ut,h.q.hL,f1,j8,h.limit,q7,bzero,j0]
         ·linarith only[f3,un,g2,q2,h.q.hc,h.bi,ezr,h.limit,q0,h.q.hr,h.q.hL,f1,j8,erz,q7,bzero,j0]
         ·linarith only[f3,h.q.hv.1,j5,ezr,h.q.hc,h.bi,h.q.he.1,erz,q0,un,h.q.hL,f1,j8,h.q.hv.2,q7,bzero,j0]
         ·linarith only[f3,h.q.he.1,ez,h.limit,h.q.hc,h.bi,erz,q0,ezr,h.q.hr,h.q.hL,f1,j8,h.q.hv.1,q7,bzero,j0]
         ·linarith only[f3,q0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.hL,f1,j8,ezr,q7,bzero,j0]
        ·rcases h.zero67plus with f3|f3|f3|f3|⟨f3,g2⟩|f3|f3|f3
         ·linarith only[f3,q0]
         ·linarith only[j1,f3]
         ·linarith only[j5,q9,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,q0,h.q.hv.1,h.q.hL,f1,j8,f3,q7,bzero,j0]
         ·linarith only[f3,h.q.hv.2,ut,h.q.hr,h.limit,h.q.hc,h.bi,q0,erz,h.q.he.1,h.q.hL,f1,j8,h.q.hv.1,q7,bzero,j0]
         ·linarith only[h.limit,g2,ut,h.q.hr,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,q0,h.q.hL,f1,j8,ez,q7,bzero,j0]
         ·linarith only[f3,re,j5,h.q.hc,h.bi,q0,h.q.hv.2,erz,h.q.hv.1,ut,h.q.hL,f1,j8,h.q.hr,q7,bzero,j0]
         ·linarith only[f3,h.q.hv.2,h.q.hr,erz,h.q.hc,h.bi,h.q.hv.1,h.limit,h.q.he.1,q0,ut,h.q.hL,f1,j8,q7,bzero,j0]
         ·linarith only[f3,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,q0,h.q.hL,f1,j8,h.q.hr,q7,bzero,j0]
        ·linarith only[j5,q1,re,h.q.hc,h.bi,q0,h.q.hv.2,erz,h.q.hv.1,ut,h.q.hL,f1,j8,h.q.hr,q7,bzero,j0]
        ·rcases h.zero67plus with f3|f3|f3|f3|⟨f3,g2⟩|f3|f3|f3
         ·linarith only[f3,q0]
         ·linarith only[j1,f3]
         ·linarith only[q1,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,j5,q0,h.q.hv.1,h.q.hL,f1,j8,f3,q7,bzero,j0]
         ·linarith only[h.q.hv.2,h.q.he.1,q0,h.limit,erz,h.q.hc,h.bi,f3,h.q.hr,h.q.hv.1,h.q.hL,f1,j8,ut,q7,bzero,j0]
         ·linarith only[erz,h.q.he.1,ut,ez,h.q.hc,h.bi,h.limit,g2,h.q.hv.1,q0,h.q.hL,f1,j8,h.q.hr,q7,bzero,j0]
         ·linarith only[ezr,h.q.hv.1,j5,h.q.hc,h.bi,erz,f3,h.q.he.1,q0,h.q.hr,h.q.hL,f1,j8,h.q.hv.2,q7,bzero,j0]
         ·linarith only[f3,erz,h.q.hv.2,h.q.hc,h.bi,h.q.hv.1,h.limit,h.q.he.1,q0,ut,h.q.hL,f1,j8,h.q.hr,q7,bzero,j0]
         ·linarith only[f3,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,q0,h.q.hL,f1,j8,h.q.hr,q7,bzero,j0]
        ·rcases h.zero67plus with f3|f3|f3|f3|⟨f3,g2⟩|f3|f3|f3
         ·linarith only[f3,q0]
         ·linarith only[j1,f3]
         ·linarith only[q1,h.q.hr,j5,h.q.he.1,h.q.hc,h.bi,ezr,erz,q0,h.q.hv.1,h.q.hL,f1,j8,f3,q7,bzero,j0]
         ·linarith only[h.q.hr,q0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,f3,h.q.hv.2,ut,h.q.hL,f1,j8,h.q.hv.1,q7,bzero,j0]
         ·linarith only[h.q.hv.1,erz,ez,h.q.hc,h.bi,un,h.q.he.1,ezr,g2,q0,h.q.hL,f1,j8,h.limit,q7,bzero,j0]
         ·linarith only[erz,f3,j5,h.q.hv.1,re,h.q.hc,h.bi,h.q.hr,q0,ut,h.q.hL,f1,j8,h.q.hv.2,q7,bzero,j0]
         ·linarith only[h.q.hv.1,erz,ezr,h.q.he.1,h.q.hc,h.bi,un,h.q.hv.2,f3,q0,h.q.hL,f1,j8,h.limit,q7,bzero,j0]
         ·linarith only[f3,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,q0,h.q.hL,f1,j8,h.q.hr,q7,bzero,j0]
       ·linarith only[j5,q2,ez,erz,h.q.hc,h.bi,h.q.hi,q0,un,re,h.q.hL,f1,j8,ezr,q7,bzero,j0]
      ·linarith only[j5,q0,ez,h.q.hr,erz,h.q.hc,h.bi,j6,h.q.hv.1,h.q.he.1,ut,h.q.hL,f1,j8,q7,bzero,j0]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,q4⟩|q2|q2|q2
       ·linarith only[q2,q0]
       ·linarith only[q2,j1]
       ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,q9⟩|q1|q1|q1
        ·linarith only[q0,q1]
        ·linarith only[q1,j1]
        ·linarith only[j5,q0,ezr,h.q.he.1,h.q.hc,h.bi,hz.hw,q2,h.q.hr,erz,h.q.hL,f1,j8,q1,q7,bzero,j0]
        ·linarith only[h.limit,q1,ez,erz,h.q.hv.1,h.q.hc,h.bi,h.q.hr,q0,ut,h.q.hL,f1,j8,h.q.he.1,q7,bzero,j0]
        ·linarith only[ezr,q9,h.q.hr,h.q.hv.1,h.q.hc,h.bi,h.limit,erz,q0,h.q.he.1,h.q.hL,f1,j8,h.q.hv.2,q7,bzero,j0]
        ·linarith only[j5,q1,ez,h.q.he.1,re,h.q.hc,h.bi,h.q.hv.1,ezr,q0,h.q.hL,f1,j8,erz,q7,bzero,j0]
        ·linarith only[q1,h.q.he.1,h.q.hr,h.limit,ez,h.q.hc,h.bi,erz,ezr,q0,h.q.hL,f1,j8,h.q.hv.1,q7,bzero,j0]
        ·linarith only[q1,q0,erz,h.limit,ez,h.q.hc,h.bi,h.q.he.1,ezr,re,h.q.hL,f1,j8,h.q.hv.1,q7,bzero,j0]
       ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,q9⟩|q1|q1|q1
        ·linarith only[q1,q0]
        ·linarith only[j1,q1]
        ·linarith only[q4,erz,q2,h.q.he.1,h.q.hc,h.bi,h.q.hr,ezr,q0,h.q.hv.1,h.q.hL,f1,j8,q1,q7,bzero,j0]
        ·linarith only[h.q.hv.2,h.limit,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,ut,q1,q0,h.q.hv.1,h.q.hL,f1,j8,q7,bzero,j0]
        ·linarith only[q9,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.limit,ezr,q0,h.q.hv.1,h.q.hL,f1,j8,h.q.hv.2,q7,bzero,j0]
        ·linarith only[j5,q1,h.q.hv.1,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,q0,ut,h.q.hL,f1,j8,hz.hw,q7,bzero,j0]
        ·linarith only[q0,h.limit,h.q.hv.1,erz,h.q.he.1,h.q.hc,h.bi,h.q.hv.2,q1,ezr,h.q.hr,h.q.hL,f1,j8,q7,bzero,j0]
        ·linarith only[q1,h.q.hr,erz,h.q.hv.1,h.q.hc,h.bi,h.limit,h.q.hv.2,q0,ut,h.q.hL,f1,j8,hz.hw,q7,bzero,j0]
       ·linarith only[j5,q2,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,q0,ut,h.q.hL,f1,j8,h.q.hv.2,q7,bzero,j0]
       ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,q9⟩|q1|q1|q1
        ·linarith only[q1,q0]
        ·linarith only[j1,q1]
        ·linarith only[q2,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,j5,q0,h.q.hv.1,h.q.hL,f1,j8,q1,q7,bzero,j0]
        ·linarith only[h.q.hr,h.q.hv.2,h.q.he.1,h.limit,erz,h.q.hc,h.bi,q1,h.q.hv.1,q0,h.q.hL,f1,j8,ut,q7,bzero,j0]
        ·linarith only[ezr,h.q.hr,erz,q9,h.q.he.1,h.q.hc,h.bi,h.limit,q0,h.q.hv.1,h.q.hL,f1,j8,h.q.hv.2,q7,bzero,j0]
        ·linarith only[h.q.hr,erz,q1,h.q.hv.2,h.q.hc,h.bi,hz.hw,j5,q0,ut,h.q.hL,f1,j8,h.q.hv.1,q7,bzero,j0]
        ·linarith only[q1,h.q.hv.2,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.limit,q0,ut,h.q.hL,f1,j8,h.q.hv.1,q7,bzero,j0]
        ·linarith only[q1,h.q.hv.2,hz.hw,erz,h.q.hc,h.bi,h.limit,h.q.hr,q0,ut,h.q.hL,f1,j8,h.q.hv.1,q7,bzero,j0]
       ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,q9⟩|q1|q1|q1
        ·linarith only[q1,q0]
        ·linarith only[j1,q1]
        ·linarith only[q2,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,j5,q0,h.q.hv.1,h.q.hL,f1,j8,q1,q7,bzero,j0]
        ·linarith only[h.q.hr,q0,h.q.hv.1,h.limit,h.q.he.1,h.q.hc,h.bi,q1,h.q.hv.2,ut,h.q.hL,f1,j8,erz,q7,bzero,j0]
        ·linarith only[h.q.he.1,re,ez,erz,h.q.hc,h.bi,h.q.hv.1,q9,q0,ut,h.q.hL,f1,j8,h.limit,q7,bzero,j0]
        ·linarith only[ezr,h.q.hv.1,h.q.he.1,h.q.hv.2,h.q.hc,h.bi,q1,j5,h.q.hr,q0,h.q.hL,f1,j8,erz,q7,bzero,j0]
        ·linarith only[erz,ezr,h.q.hv.2,q1,h.q.hc,h.bi,h.q.hv.1,h.limit,un,q0,h.q.hL,f1,j8,h.q.he.1,q7,bzero,j0]
        ·linarith only[q1,h.q.hv.2,hz.hw,erz,h.q.hc,h.bi,h.limit,h.q.hr,q0,ut,h.q.hL,f1,j8,h.q.hv.1,q7,bzero,j0]
      ·rcases h.zero67 with q2|q2|q2|⟨q2,q4⟩|q2|q2|q2
       ·linarith only[q2,q0]
       ·linarith only[q2,j1]
       ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,q9⟩|q1|q1|q1
        ·linarith only[q1,q0]
        ·linarith only[q1,j1]
        ·linarith only[j5,h.q.hr,q0,h.q.he.1,h.q.hc,h.bi,hz.hw,q2,ut,erz,h.q.hL,f1,j8,q1,q7,bzero,j0]
        ·linarith only[h.limit,q1,ez,erz,h.q.hv.1,h.q.hc,h.bi,h.q.hr,q0,ut,h.q.hL,f1,j8,h.q.he.1,q7,bzero,j0]
        ·linarith only[q9,h.q.hr,h.limit,h.q.hc,h.bi,h.q.hv.1,erz,ezr,q0,h.q.he.1,h.q.hL,f1,j8,h.q.hv.2,q7,bzero,j0]
        ·linarith only[j5,q1,erz,q0,h.q.hv.1,h.q.hc,h.bi,h.q.he.1,ez,re,h.q.hL,f1,j8,ezr,q7,bzero,j0]
        ·linarith only[q1,h.q.he.1,h.limit,ez,h.q.hc,h.bi,h.q.hr,erz,ezr,q0,h.q.hL,f1,j8,h.q.hv.1,q7,bzero,j0]
        ·linarith only[q1,q0,ez,h.limit,h.q.hv.1,h.q.hc,h.bi,h.q.he.1,ezr,re,h.q.hL,f1,j8,erz,q7,bzero,j0]
       ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,q9⟩|q1|q1|q1
        ·linarith only[q1,q0]
        ·linarith only[j1,q1]
        ·linarith only[j5,q4,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,q0,h.q.hv.1,h.q.hL,f1,j8,q1,q7,bzero,j0]
        ·linarith only[h.limit,h.q.hv.2,h.q.hr,ut,h.q.hc,h.bi,h.q.he.1,q1,q0,erz,h.q.hL,f1,j8,hz.hw,q7,bzero,j0]
        ·linarith only[q9,h.q.he.1,h.q.hr,h.limit,h.q.hc,h.bi,ezr,erz,q0,h.q.hv.1,h.q.hL,f1,j8,h.q.hv.2,q7,bzero,j0]
        ·linarith only[j5,q1,h.q.hv.1,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,q0,ut,h.q.hL,f1,j8,hz.hw,q7,bzero,j0]
        ·linarith only[q0,erz,h.q.hv.2,h.q.hr,h.q.hc,h.bi,h.q.he.1,h.limit,q1,h.q.hv.1,ut,h.q.hL,f1,j8,q7,bzero,j0]
        ·linarith only[q1,h.q.hv.2,h.q.hr,h.q.hv.1,h.q.hc,h.bi,erz,h.limit,q0,ut,h.q.hL,f1,j8,hz.hw,q7,bzero,j0]
       ·linarith only[j5,q2,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,q0,ut,h.q.hL,f1,j8,h.q.hv.2,q7,bzero,j0]
       ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,q9⟩|q1|q1|q1
        ·linarith only[q1,q0]
        ·linarith only[j1,q1]
        ·linarith only[q2,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,j5,q0,h.q.hv.1,h.q.hL,f1,j8,q1,q7,bzero,j0]
        ·linarith only[h.q.hr,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,h.bi,erz,q1,h.q.hv.1,q0,h.q.hL,f1,j8,ut,q7,bzero,j0]
        ·linarith only[erz,q9,h.q.he.1,h.q.hr,h.limit,h.q.hc,h.bi,ezr,q0,h.q.hv.1,h.q.hL,f1,j8,h.q.hv.2,q7,bzero,j0]
        ·linarith only[h.q.hv.1,q1,h.q.hr,erz,h.q.hc,h.bi,hz.hw,j5,q0,ut,h.q.hL,f1,j8,h.q.hv.2,q7,bzero,j0]
        ·linarith only[q1,h.q.hr,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.limit,q0,ut,h.q.hL,f1,j8,h.q.hv.2,q7,bzero,j0]
        ·linarith only[q1,h.q.hr,hz.hw,h.q.hv.2,h.q.hc,h.bi,erz,h.limit,q0,ut,h.q.hL,f1,j8,h.q.hv.1,q7,bzero,j0]
       ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,q9⟩|q1|q1|q1
        ·linarith only[q0,q1]
        ·linarith only[q1,j1]
        ·linarith only[q2,erz,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,j5,q0,h.q.hv.1,h.q.hL,f1,j8,q1,q7,bzero,j0]
        ·linarith only[h.q.hr,q0,h.q.he.1,h.limit,h.q.hc,h.bi,erz,q1,h.q.hv.1,ut,h.q.hL,f1,j8,h.q.hv.2,q7,bzero,j0]
        ·linarith only[h.q.he.1,h.q.hv.1,re,ez,h.q.hc,h.bi,ut,erz,q9,q0,h.q.hL,f1,j8,h.limit,q7,bzero,j0]
        ·linarith only[h.q.hr,erz,hz.hw,h.q.hv.1,h.q.hc,h.bi,q1,j5,q0,ut,h.q.hL,f1,j8,h.q.hv.2,q7,bzero,j0]
        ·linarith only[h.q.hv.1,h.q.hv.2,q1,h.q.he.1,h.q.hc,h.bi,erz,h.limit,q0,un,h.q.hL,f1,j8,ezr,q7,bzero,j0]
        ·linarith only[q1,h.q.hr,h.q.hv.2,hz.hw,h.q.hc,h.bi,erz,h.limit,q0,ut,h.q.hL,f1,j8,h.q.hv.1,q7,bzero,j0]
    ·rcases h.noGPay with q3|⟨q3,j7⟩|q3
     ·linarith only[hz.hw,h.q.he.1,az,q3,h.b0,h.q.hv.1,h.q.hv.2,h.so,j0]
     ·linarith only[hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,ezr,j7,h.q.hL,f1,j8,j9,q3,j0]
     ·rcases h.zeros60 with ⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩
      ·linarith only[hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,un,h.q.hv.2,bone,j1,h.q.hL,f1,j8,ezr,j9,q0,j0]
      ·linarith only[h.limit,ez,ezr,q0,h.q.hc,h.bi,j1,un,re,q3,h.q.hL,f1,j8,h.q.hi,j9,bzero,j0]
      ·linarith only[erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,q0,ut,j5,h.q.hL,f1,j8,h.q.hr,j9,bzero,j0]
      ·linarith only[ezr,ez,erz,h.q.hc,h.bi,h.q.hi,q0,un,re,j5,h.q.hL,f1,j8,h.limit,j9,bzero,j0]
      ·linarith only[q0,ez,h.q.hr,erz,h.q.hc,h.bi,j6,h.q.hv.1,h.q.he.1,ut,j5,h.q.hL,f1,j8,j9,bzero,j0]
      ·linarith only[q3,ez,h.q.hi,h.q.hc,h.bi,ezr,q0,un,re,j5,h.q.hL,f1,j8,h.limit,j9,bzero,j0]
      ·linarith only[q3,ez,h.q.hi,h.q.hc,h.bi,ezr,q0,un,re,j5,h.q.hL,f1,j8,h.limit,j9,bzero,j0]
    ·linarith only[j0,q5]
    ·linarith only[q5,j0]
    ·linarith only[q5,j0]
    ·linarith only[j0,q5]
   ·rcases jetCost with ⟨q5,q7,j9,f2⟩|⟨q5,q7,j9,f2,f7⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[q5,j0]
    ·linarith only[q5,j0]
    ·linarith only[hz.hw,ez,ezr,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,um,bone,rb,h.q.hL,f1,f4,q7,bzero,j0]
    ·linarith only[hz.hw,ez,ezr,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,um,bone,rb,h.q.hL,f1,f4,j9,bzero,j0]
    ·linarith only[j0,q5]
    ·linarith only[q5,j0]
    ·linarith only[q5,j0]
    ·linarith only[j0,q5]
   ·linarith only[j0,j3]
   ·linarith only[j3,j0]
   ·linarith only[j3,j0]
   ·linarith only[j0,j3]
  ·rcases h.noGPay with j3|⟨j3,j8⟩|j3
   ·linarith only[h.so,hz.hw,h.q.he.1,az,j3,h.b0,h.q.hv.1,h.q.hv.2,j0]
   ·rcases h.cash67 with q5|⟨q5,q7⟩
    ·linarith only[j3,q5]
    ·rcases mix with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0,f5,f9⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·rcases jetCost with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5,f8⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[j8,hz.hw,h.q.hr,ur,j3,h.q.hc,bone,erz,q7,h.q.hv.1,av,h.q.hL,f1,j7,j1,h.bi,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
   ·rcases h.zeros60 with ⟨q5,q7⟩|⟨q5,q7⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9,f2⟩
    ·rcases h.cash67 with q3|⟨q3,j7⟩
     ·linarith only[q5,q3]
     ·rcases mix with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5,f8⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·rcases jetCost with ⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6,g4⟩|⟨q2,q4⟩|⟨q2,q4,q8⟩|⟨q2,q4⟩|⟨q2,q4,q8⟩|⟨q2,q4,q8⟩|⟨q2,q4⟩
       ·linarith only[q2,j0]
       ·linarith only[q2,j0]
       ·linarith only[q2,j0]
       ·linarith only[q2,j0]
       ·linarith only[q7,hz.hw,bone,ur,av,h.q.hc,h.bi,j7,erz,q5,h.q.hr,h.q.hL,f1,j1,h.q.hv.1,q4,j0]
       ·linarith only[q2,j0]
       ·linarith only[q2,j0]
       ·linarith only[q2,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
    ·rcases mix with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0,f5,f9⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·rcases jetCost with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5,f8⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[j3,h.limit,ez,ezr,q5,h.q.hc,h.bi,q7,un,re,h.q.hL,f1,j7,h.q.hi,j1,bzero,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
    ·rcases mix with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0,f5,f9⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·rcases jetCost with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5,f8⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[f2,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,q5,ut,h.q.hL,f1,j7,h.q.hr,j1,bzero,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
    ·rcases mix with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0,f5,f9⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·rcases jetCost with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5,f8⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[f2,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,q5,un,re,h.q.hL,f1,j7,h.limit,j1,bzero,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
    ·rcases mix with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0,f5,f9⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·rcases jetCost with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5,f8⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[f2,q5,ez,h.q.hr,erz,h.q.hc,h.bi,j9,h.q.hv.1,h.q.he.1,ut,h.q.hL,f1,j7,j1,bzero,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
    ·rcases mix with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0,f5,f9⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·rcases jetCost with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5,f8⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[f2,j3,ez,h.q.hi,h.q.hc,h.bi,ezr,q5,un,re,h.q.hL,f1,j7,h.limit,j1,bzero,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
    ·rcases mix with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0,f5,f9⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·rcases jetCost with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5,f8⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[f2,j3,ez,h.q.hi,h.q.hc,h.bi,ezr,q5,un,re,h.q.hL,f1,j7,h.limit,j1,bzero,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
  ·rcases h.noGPay with j3|⟨j3,j8⟩|j3
   ·linarith only[h.so,hz.hw,h.q.he.1,az,j3,h.b0,h.q.hv.1,h.q.hv.2,j0]
   ·rcases h.cash67 with q5|⟨q5,q7⟩
    ·linarith only[j3,q5]
    ·rcases mix with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0,f5,f9⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·rcases jetCost with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5,f8⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[j8,hz.hw,h.q.hr,ur,j3,h.q.hc,h.bi,bone,q7,h.q.hv.1,av,h.q.hL,f1,j7,j1,erz,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
   ·rcases h.zeros60 with ⟨q5,q7⟩|⟨q5,q7⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9,f2⟩
    ·rcases h.cash67 with q3|⟨q3,j7⟩
     ·linarith only[q5,q3]
     ·rcases mix with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5,f8⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·rcases jetCost with ⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6,g4⟩|⟨q2,q4⟩|⟨q2,q4,q8⟩|⟨q2,q4⟩|⟨q2,q4,q8⟩|⟨q2,q4,q8⟩|⟨q2,q4⟩
       ·linarith only[q2,j0]
       ·linarith only[q2,j0]
       ·linarith only[q2,j0]
       ·linarith only[q2,j0]
       ·linarith only[q7,hz.hw,q5,ur,h.q.hv.1,h.q.hc,h.bi,j7,erz,h.q.hr,av,h.q.hL,f1,j1,bone,q4,j0]
       ·linarith only[q2,j0]
       ·linarith only[q2,j0]
       ·linarith only[q2,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
    ·rcases mix with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0,f5,f9⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·rcases jetCost with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5,f8⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[j3,h.limit,ez,ezr,q5,h.q.hc,h.bi,q7,un,re,h.q.hL,f1,j7,h.q.hi,j1,bzero,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
    ·rcases mix with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0,f5,f9⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·rcases jetCost with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5,f8⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[f2,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,q5,ut,h.q.hL,f1,j7,h.q.hr,j1,bzero,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
    ·rcases mix with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0,f5,f9⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·rcases jetCost with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5,f8⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[f2,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,q5,un,re,h.q.hL,f1,j7,h.limit,j1,bzero,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
    ·rcases mix with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0,f5,f9⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·rcases jetCost with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5,f8⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[f2,q5,ez,h.q.hr,erz,h.q.hc,h.bi,j9,h.q.hv.1,h.q.he.1,ut,h.q.hL,f1,j7,j1,bzero,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
    ·rcases mix with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0,f5,f9⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·rcases jetCost with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5,f8⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[f2,j3,ez,h.q.hi,h.q.hc,h.bi,ezr,q5,un,re,h.q.hL,f1,j7,h.limit,j1,bzero,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
    ·rcases mix with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0,f5,f9⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·rcases jetCost with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5,f8⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[f2,j3,ez,h.q.hi,h.q.hc,h.bi,ezr,q5,un,re,h.q.hL,f1,j7,h.limit,j1,bzero,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
      ·linarith only[q0,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
     ·linarith only[q3,j0]
  ·rcases mix with ⟨j3,j8,f4,f6⟩|⟨j3,j8,f4,f6,g0⟩|⟨j3,j8⟩|⟨j3,j8,f4⟩|⟨j3,j8⟩|⟨j3,j8,f4⟩|⟨j3,j8,f4⟩|⟨j3,j8⟩
   ·linarith only[j3,j0]
   ·linarith only[j3,j0]
   ·linarith only[j3,j0]
   ·linarith only[j3,j0]
   ·linarith only[j0,j3]
   ·rcases jetCost with ⟨q5,q7,j9,f2⟩|⟨q5,q7,j9,f2,f7⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[q5,j0]
    ·linarith only[q5,j0]
    ·linarith only[q5,j0]
    ·linarith only[q5,j0]
    ·linarith only[j0,q5]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,f1,f4,kz,j9,bzero,j0]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,f1,f4,kz,j9,bzero,j0]
    ·linarith only[j3,q5]
   ·rcases jetCost with ⟨q5,q7,j9,f2⟩|⟨q5,q7,j9,f2,f7⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[q5,j0]
    ·linarith only[q5,j0]
    ·linarith only[q5,j0]
    ·linarith only[q5,j0]
    ·linarith only[j0,q5]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,f1,f4,kz,j9,bzero,j0]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,f1,f4,kz,j9,bzero,j0]
    ·linarith only[j3,q5]
   ·rcases jetCost with ⟨q5,q7,j9,f2⟩|⟨q5,q7,j9,f2,f7⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,f1,j8,kz,q7,bzero,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j0,f1⟩|⟨j0,f1⟩|⟨j0,f1,g3⟩|⟨j0,f1,g3⟩|⟨j0,f1⟩
  ·rcases hf with j3|j3
   ·rcases costs53 mix hp with ⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[h.q.hi,j3,ie,h.q.hK,h.q.hc,h.bi,h.q.hv.2,h.pay.pos,bone,h.q.hL,f1,q7,uv,jetCost,bzero,hg]
    ·linarith only[h.so,q5,ie,h.q.hi,h.q.hv.2,h.q.hc,h.bi,j3,h.pay.pos,uv,bone,h.q.hL,f1,j9,jetCost,bzero,hg]
    ·linarith only[j0,q5]
    ·linarith only[j0,q5]
   ·rcases costs53 mix hp with ⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[j0,j3,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,av,h.pay.pos,bone,h.q.hv.1,h.q.hL,f1,q7,jetCost,bzero,hg]
    ·linarith only[h.so,j0,h.q.he.1,h.q.hv.1,h.q.hi,h.q.hc,h.b0,av,j3,h.pay.pos,bone,un,h.q.hL,f1,j9,jetCost,bzero,hg]
    ·linarith only[j0,q5]
    ·linarith only[j0,q5]
  ·rcases hf with j3|j3
   ·rcases costs53 mix hp with ⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[j0,q5]
    ·linarith only[h.so,j0,h.q.hv.2,h.q.hi,h.q.hc,h.bi,ie,j3,h.pay.pos,uv,bone,h.q.hL,f1,j9,jetCost,bzero,hg]
    ·linarith only[j0,q5]
    ·linarith only[j0,q5]
   ·rcases costs53 mix hp with ⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[j0,q5]
    ·linarith only[h.so,j0,h.q.he.1,h.q.hv.1,h.q.hi,h.q.hc,h.b0,av,j3,h.pay.pos,bone,un,h.q.hL,f1,j9,jetCost,bzero,hg]
    ·linarith only[j0,q5]
    ·linarith only[j0,q5]
  ·rcases id hp with j3|⟨j3,j8⟩|j3
   ·linarith only[j3,j0]
   ·rcases costs53 mix hp with ⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[q5,j0]
    ·linarith only[q7,j0]
    ·linarith only[h.pay.pos,h.so,ie,her,gr,h.bi,h.q.he.1,h.q.hi,uv,bone,j8,g3,j9,h.q.hc,jetCost,bzero,j0]
    ·linarith only[j3,q5]
   ·rcases costs53 mix hp with ⟨q5,q7⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩
    ·linarith only[q5,j3]
    ·linarith only[q7,j3]
    ·linarith only[q5,j3]
    ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,gr,h.bi,av,cm,h.q.hi,uv,bone,h.q.hL,g3,q7,jetCost,bzero,j3]
  ·rcases costs53 mix hp with ⟨j3,j8⟩|⟨j3,j8,f4⟩|⟨j3,j8,f4⟩|⟨j3,j8⟩
   ·linarith only[j3,j0]
   ·linarith only[j8,j0]
   ·linarith only[j3,j0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,h.bi,bone,cm,uv,h.q.hi,h.q.hL,g3,j8,jetCost,bzero,j0]
  ·rcases costs53 mix hp with ⟨j3,j8⟩|⟨j3,j8,f4⟩|⟨j3,j8,f4⟩|⟨j3,j8⟩
   ·linarith only[j3,j0]
   ·linarith only[j8,j0]
   ·linarith only[j3,j0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,h.bi,uv,cm,h.q.hi,bone,h.q.hL,f1,j8,jetCost,bzero,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pos;have y4:=h.q.he.1;have y5:=h.q.he.2;have y6:=h.q.hv.1;have y8:=h.q.hv.2;have y9:=h.q.hc;have o1:=h.q.hi;have o2:=h.q.hr;have o3:=h.q.ha;have o7:=h.bi;have o8:=h.b0;have o9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=o2;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[JSpec72,eSpec] at eqn3
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with j3|j3
    ·rcases nu2 with q5|q5
     ·rcases nu with q3|q3
      ·rcases eqn2 with ⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,y4,o9,o3,j3,y9,o8,y6,av,y1,bone,o1,wax0,wax1,j1,lmu3,q3,q4,bzero,hg]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax1,j1,wax0,q3,q6,bzero,q4]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax1,j1,wax0,q3,q6,bzero,q4]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,q8,hg,wax1,j1,wax0,q3,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax1,j5,wax0,q3,q4,bzero,j1]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax1,j5,wax0,q3,q6,bzero,j1]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax1,j5,wax0,q3,q6,bzero,j1]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,q8,hg,wax1,j5,wax0,q3,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax1,j5,wax0,q3,q4,bzero,j1]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax1,j5,wax0,q3,q6,bzero,j1]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax1,j5,wax0,q3,q6,bzero,j1]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,q8,hg,wax1,j5,wax0,q3,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax1,q0,wax0,q3,q4,bzero,j6]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax1,q0,wax0,q3,q6,bzero,j6]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax1,q0,wax0,q3,q6,bzero,j6]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,q8,hg,wax1,q0,wax0,q3,bzero,j6]
      ·rcases eqn2 with ⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,q3,y9,o7,uv,ie,lmu,bone,wax0,wax1,j1,y1,o9,q4,y5,bzero,hg]
        ·linarith only[hk,o1,q3,y9,o7,uv,ie,wax0,bone,hg,wax1,j1,y1,o9,q6,y5,bzero,q4]
        ·linarith only[hk,o1,q3,y9,o7,uv,ie,wax0,bone,hg,wax1,j1,y1,o9,q6,y5,bzero,q4]
        ·linarith only[hk,o1,q3,y9,o7,uv,ie,wax0,bone,q8,hg,wax1,j1,y1,o9,y5,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,q3,y9,o7,uv,ie,wax0,bone,hg,wax1,j5,y1,o9,q4,y5,bzero,j1]
        ·linarith only[hk,o1,q3,y9,o7,uv,ie,wax0,bone,hg,wax1,j5,y1,o9,q6,y5,bzero,j1]
        ·linarith only[hk,o1,q3,y9,o7,uv,ie,wax0,bone,hg,wax1,j5,y1,o9,q6,y5,bzero,j1]
        ·linarith only[hk,o1,q3,y9,o7,uv,ie,wax0,bone,q8,hg,wax1,j5,y1,o9,y5,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,q3,y9,o7,uv,ie,wax0,bone,hg,wax1,j5,y1,o9,q4,y5,bzero,j1]
        ·linarith only[hk,o1,q3,y9,o7,uv,ie,wax0,bone,hg,wax1,j5,y1,o9,q6,y5,bzero,j1]
        ·linarith only[hk,o1,q3,y9,o7,uv,ie,wax0,bone,hg,wax1,j5,y1,o9,q6,y5,bzero,j1]
        ·linarith only[hk,o1,q3,y9,o7,uv,ie,wax0,bone,q8,hg,wax1,j5,y1,o9,y5,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,q3,y9,o7,uv,ie,wax0,bone,hg,wax1,q0,y1,o9,q4,y5,bzero,j6]
        ·linarith only[hk,o1,q3,y9,o7,uv,ie,wax0,bone,hg,wax1,q0,y1,o9,q6,y5,bzero,j6]
        ·linarith only[hk,o1,q3,y9,o7,uv,ie,wax0,bone,hg,wax1,q0,y1,o9,q6,y5,bzero,j6]
        ·linarith only[hk,o1,q3,y9,o7,uv,ie,wax0,bone,q8,hg,wax1,q0,y1,o9,y5,bzero,j6]
     ·rcases nu with q3|q3
      ·rcases eqn2 with ⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,lmu2,bone,q0,wax1,j1,y1,o9,q4,y5,bzero,hg]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,hg,wax1,j1,y1,o9,q6,y5,bzero,q4]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,hg,wax1,j1,y1,o9,q6,y5,bzero,q4]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,q8,hg,wax1,j1,y1,o9,y5,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,j5,wax0,y1,av,q4,q3,bzero,j1]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,j5,wax0,y1,av,q6,q3,bzero,j1]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,j5,wax0,y1,av,q6,q3,bzero,j1]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,q8,hg,wax1,j5,wax0,y1,av,q3,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,j5,wax0,y1,av,q4,q3,bzero,j1]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,j5,wax0,y1,av,q6,q3,bzero,j1]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,j5,wax0,y1,av,q6,q3,bzero,j1]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,q8,hg,wax1,j5,wax0,y1,av,q3,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,q0,wax0,y1,av,q4,q3,bzero,j6]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,q0,wax0,y1,av,q6,q3,bzero,j6]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,q0,wax0,y1,av,q6,q3,bzero,j6]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,q8,hg,wax1,q0,wax0,y1,av,q3,bzero,j6]
      ·rcases eqn2 with ⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,lmu2,bone,wax0,wax1,j1,y1,q3,o9,q4,y5,bzero,hg]
        ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,j1,y1,q3,o9,q6,y5,bzero,q4]
        ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,j1,y1,q3,o9,q6,y5,bzero,q4]
        ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,q8,hg,wax1,j1,y1,q3,o9,y5,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,j5,y1,q3,o9,q4,y5,bzero,j1]
        ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,j5,y1,q3,o9,q6,y5,bzero,j1]
        ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,j5,y1,q3,o9,q6,y5,bzero,j1]
        ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,q8,hg,wax1,j5,y1,q3,o9,y5,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,j5,y1,q3,o9,q4,y5,bzero,j1]
        ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,j5,y1,q3,o9,q6,y5,bzero,j1]
        ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,j5,y1,q3,o9,q6,y5,bzero,j1]
        ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,q8,hg,wax1,j5,y1,q3,o9,y5,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,q0,y1,q3,o9,q4,y5,bzero,j6]
        ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,q0,y1,q3,o9,q6,y5,bzero,j6]
        ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,q0,y1,q3,o9,q6,y5,bzero,j6]
        ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,q8,hg,wax1,q0,y1,q3,o9,y5,bzero,j6]
    ·rcases nearDiv53 nuq3 with q5|⟨q5,q7⟩
     ·rcases nu2 with q3|q3
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,lmu3,bone,q1,wax1,q4,y5,o9,q9,y1,bzero,hg]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,q4,wax0,q0,av,j4,y1,bzero,q9]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,q4,wax0,q0,av,j4,y1,bzero,q9]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,j2,hg,wax1,q4,wax0,q0,av,y1,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,hg,wax1,q6,y5,o9,q9,y1,bzero,q4]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,q6,wax0,q0,av,j4,y1,bzero,q4]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,q6,wax0,q0,av,j4,y1,bzero,q4]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,j2,hg,wax1,q6,wax0,q0,av,y1,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,hg,wax1,q6,y5,o9,q9,y1,bzero,q4]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,q6,wax0,q0,av,j4,y1,bzero,q4]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,q6,wax0,q0,av,j4,y1,bzero,q4]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,j2,hg,wax1,q6,wax0,q0,av,y1,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,hg,wax1,q2,y5,o9,q9,y1,bzero,q8]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,q2,wax0,q0,av,j4,y1,bzero,q8]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,q2,wax0,q0,av,j4,y1,bzero,q8]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,j2,hg,wax1,q2,wax0,q0,av,y1,bzero,q8]
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,lmu3,bone,wax0,wax1,q4,y1,y5,o9,q9,q0,bzero,hg]
         ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,q4,y1,y5,o9,j4,q0,bzero,q9]
         ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,q4,y1,y5,o9,j4,q0,bzero,q9]
         ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,j2,hg,wax1,q4,y1,y5,o9,q0,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,q6,y1,y5,o9,q9,q0,bzero,q4]
         ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,q6,y1,y5,o9,j4,q0,bzero,q4]
         ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,q6,y1,y5,o9,j4,q0,bzero,q4]
         ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,j2,hg,wax1,q6,y1,y5,o9,q0,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,q6,y1,y5,o9,q9,q0,bzero,q4]
         ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,q6,y1,y5,o9,j4,q0,bzero,q4]
         ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,q6,y1,y5,o9,j4,q0,bzero,q4]
         ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,j2,hg,wax1,q6,y1,y5,o9,q0,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,q2,y1,y5,o9,q9,q0,bzero,q8]
         ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,q2,y1,y5,o9,j4,q0,bzero,q8]
         ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,hg,wax1,q2,y1,y5,o9,j4,q0,bzero,q8]
         ·linarith only[hk,o1,y9,o7,uv,ie,wax0,bone,j2,hg,wax1,q2,y1,y5,o9,q0,bzero,q8]
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,lmu3,bone,q2,wax1,q4,y5,y1,o9,q9,q3,bzero,hg]
         ·linarith only[hk,o1,y9,o7,uv,ie,q2,bone,hg,wax1,q4,y5,y1,o9,j4,q3,bzero,q9]
         ·linarith only[hk,o1,y9,o7,uv,ie,q2,bone,hg,wax1,q4,y5,y1,o9,j4,q3,bzero,q9]
         ·linarith only[hk,o1,y9,o7,uv,ie,q2,bone,j2,hg,wax1,q4,y5,y1,o9,q3,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,hg,wax1,q6,y5,y1,o9,q9,bzero,q4]
         ·linarith only[o9,hk,o3,q0,y9,o8,bone,y6,o1,y4,hg,wax1,q6,wax0,y1,av,j4,bzero,q4]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,q0,wax1,q6,wax0,y1,av,j4,bzero,q4]
         ·linarith only[o9,hk,o3,q0,y9,o8,bone,y6,o1,y4,j2,hg,wax1,q6,wax0,y1,av,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,hg,wax1,q6,y5,y1,o9,q9,bzero,q4]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,q0,wax1,q6,wax0,y1,av,j4,bzero,q4]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,q0,wax1,q6,wax0,y1,av,j4,bzero,q4]
         ·linarith only[o9,hk,o3,q0,y9,o8,bone,y6,o1,y4,j2,hg,wax1,q6,wax0,y1,av,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,hg,wax1,q2,y5,y1,o9,q9,bzero,q8]
         ·linarith only[o9,hk,o3,q0,y9,o8,bone,y6,o1,y4,hg,wax1,q2,wax0,y1,av,j4,bzero,q8]
         ·linarith only[o9,hk,o3,q0,y9,o8,bone,y6,o1,y4,hg,wax1,q2,wax0,y1,av,j4,bzero,q8]
         ·linarith only[o9,hk,o3,q0,y9,o8,bone,y6,o1,y4,j2,hg,wax1,q2,wax0,y1,av,bzero,q8]
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[o9,hk,y8,o1,j3,y9,o7,ie,y1,uv,bone,wax0,wax1,q4,lmu3,q0,q9,bzero,hg]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax1,q4,wax0,q0,j4,bzero,q9]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax1,q4,wax0,q0,j4,bzero,q9]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,j2,hg,wax1,q4,wax0,q0,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax1,q6,wax0,q0,q9,bzero,q4]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax1,q6,wax0,q0,j4,bzero,q4]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax1,q6,wax0,q0,j4,bzero,q4]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,j2,hg,wax1,q6,wax0,q0,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax1,q6,wax0,q0,q9,bzero,q4]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax1,q6,wax0,q0,j4,bzero,q4]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax1,q6,wax0,q0,j4,bzero,q4]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,j2,hg,wax1,q6,wax0,q0,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax1,q2,wax0,q0,q9,bzero,q8]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax1,q2,wax0,q0,j4,bzero,q8]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax1,q2,wax0,q0,j4,bzero,q8]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,j2,hg,wax1,q2,wax0,q0,bzero,q8]
     ·rcases nu2 with q3|q3
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q1,q7,hg]
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[y4,o9,o3,y9,o8,y6,av,y1,bone,o1,j2,hg,wax1,q4,wax0,q0,hk,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[y4,o9,o3,y9,o8,y6,av,y1,bone,o1,j2,hg,wax1,q6,wax0,q0,hk,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[y4,o9,o3,y9,o8,y6,av,y1,bone,o1,j2,hg,wax1,q6,wax0,q0,hk,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[y4,o9,o3,y9,o8,y6,av,y1,bone,o1,j2,hg,wax1,q2,wax0,q0,hk,bzero,q8]
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q1,q7,hg]
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[o1,q0,y9,o7,uv,ie,wax0,bone,j2,hg,wax1,q4,y1,y5,o9,hk,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[o1,q0,y9,o7,uv,ie,wax0,bone,j2,hg,wax1,q6,y1,y5,o9,hk,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o1,q0,y9,o7,uv,ie,wax0,bone,j2,hg,wax1,q6,y1,y5,o9,hk,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[q1,q7,hg]
         ·linarith only[o1,q0,y9,o7,uv,ie,wax0,bone,j2,hg,wax1,q2,y1,y5,o9,hk,bzero,q8]
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q1,q7,hg]
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[o1,q3,y9,o7,uv,ie,q2,bone,j2,hg,wax1,q4,y5,y1,o9,hk,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,o3,q0,y9,o8,bone,y6,o1,y4,j2,hg,wax1,q6,wax0,y1,av,hk,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,o3,q0,y9,o8,bone,y6,o1,y4,j2,hg,wax1,q6,wax0,y1,av,hk,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[q1,q7,hg]
         ·linarith only[o9,o3,q0,y9,o8,bone,y6,o1,y4,j2,hg,wax1,q2,wax0,y1,av,hk,bzero,q8]
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q1,q7,hg]
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,y8,o1,hk,y9,o7,ie,y1,uv,bone,j2,hg,wax1,q4,wax0,q0,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,y8,o1,hk,y9,o7,ie,y1,uv,bone,j2,hg,wax1,q6,wax0,q0,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,y8,o1,hk,y9,o7,ie,y1,uv,bone,j2,hg,wax1,q6,wax0,q0,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,y8,o1,hk,y9,o7,ie,y1,uv,bone,j2,hg,wax1,q2,wax0,q0,bzero,q8]
   ·rcases nu3 with j3|j3
    ·rcases nu2 with q5|q5
     ·rcases nu with q3|q3
      ·rcases eqn2 with ⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,wax3,hg,j1,q0,q4,q5,bzero,wax1]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,wax3,hg,j1,q0,q6,q5,bzero,wax1]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,wax3,hg,j1,q0,q6,q5,bzero,wax1]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,q8,wax3,hg,j1,q0,q5,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,y4,o9,o3,j3,y9,o8,y6,av,y1,bone,o1,wax3,hg,j5,q2,q4,bzero,wax1]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,wax3,wax0,hg,j5,q3,q6,bzero,wax1]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,wax3,hg,j5,wax0,q3,q6,bzero,wax1]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,q8,wax3,hg,j5,wax0,q3,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,wax3,j3,hg,j5,q2,q4,bzero,wax1]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,wax3,hg,j5,wax0,q3,q6,bzero,wax1]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,wax3,hg,j5,wax0,q3,q6,bzero,wax1]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,q8,wax3,hg,j5,wax0,q3,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,y4,o9,o3,j3,y9,o8,y6,av,y1,bone,o1,wax3,hg,q0,q2,q4,bzero,j6]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,wax3,hg,q0,wax0,q3,q6,bzero,j6]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,wax3,hg,q0,wax0,q3,q6,bzero,j6]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,q8,wax3,hg,q0,wax0,q3,bzero,j6]
      ·rcases eqn2 with ⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,wax3,hg,j1,y1,q0,av,q4,q5,bzero,wax1]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,wax3,hg,j1,y1,q0,av,q6,q5,bzero,wax1]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,wax3,hg,j1,y1,q0,av,q6,q5,bzero,wax1]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,q8,wax3,hg,j1,y1,q0,av,q5,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,wax3,hg,j5,y1,q2,av,q4,bzero,wax1]
        ·linarith only[o9,hk,y8,q3,y9,o7,bone,ie,o1,uv,wax3,wax0,hg,j5,y1,q6,bzero,wax1]
        ·linarith only[o9,hk,y8,q3,y9,o7,bone,ie,o1,uv,wax3,hg,j5,y1,wax0,q6,bzero,wax1]
        ·linarith only[o9,hk,y8,q3,y9,o7,bone,ie,o1,uv,q8,wax3,hg,j5,y1,wax0,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,wax3,j3,hg,j5,y1,q2,av,q4,bzero,wax1]
        ·linarith only[o9,hk,y8,q3,y9,o7,bone,ie,o1,uv,wax3,hg,j5,y1,wax0,q6,bzero,wax1]
        ·linarith only[o9,hk,y8,q3,y9,o7,bone,ie,o1,uv,wax3,hg,j5,y1,wax0,q6,bzero,wax1]
        ·linarith only[o9,hk,y8,q3,y9,o7,bone,ie,o1,uv,q8,wax3,hg,j5,y1,wax0,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,wax3,hg,q0,y1,q2,av,q4,bzero,j6]
        ·linarith only[o9,hk,y8,q3,y9,o7,bone,ie,o1,uv,wax3,hg,q0,y1,wax0,q6,bzero,j6]
        ·linarith only[o9,hk,y8,q3,y9,o7,bone,ie,o1,uv,wax3,hg,q0,y1,wax0,q6,bzero,j6]
        ·linarith only[o9,hk,y8,q3,y9,o7,bone,ie,o1,uv,q8,wax3,hg,q0,y1,wax0,bzero,j6]
     ·rcases nu with q3|q3
      ·rcases eqn2 with ⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,wax3,hg,j1,y1,o9,q4,y5,bzero,wax1]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,wax3,hg,j1,y1,o9,q6,y5,bzero,wax1]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,wax3,hg,j1,y1,o9,q6,y5,bzero,wax1]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,q8,wax3,hg,j1,y1,o9,y5,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,wax3,hg,j5,q2,y1,av,q4,bzero,wax1]
        ·linarith only[o9,hk,y8,q5,y9,o7,bone,ie,o1,uv,wax3,q0,hg,j5,y1,q6,bzero,wax1]
        ·linarith only[o9,hk,y8,q5,y9,o7,bone,ie,o1,uv,wax3,hg,j5,q0,y1,q6,bzero,wax1]
        ·linarith only[o9,hk,y8,q5,y9,o7,bone,ie,o1,uv,q8,wax3,hg,j5,q0,y1,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,wax3,j3,hg,j5,q2,y1,av,q4,bzero,wax1]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,wax3,hg,j5,wax0,y1,av,q6,q3,bzero,wax1]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,wax3,hg,j5,wax0,y1,av,q6,q3,bzero,wax1]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,q8,wax3,hg,j5,wax0,y1,av,q3,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,wax3,hg,q0,q2,y1,av,q4,bzero,j6]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,wax3,hg,q0,wax0,y1,av,q6,q3,bzero,j6]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,wax3,hg,q0,wax0,y1,av,q6,q3,bzero,j6]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,q8,wax3,hg,q0,wax0,y1,av,q3,bzero,j6]
      ·rcases eqn2 with ⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,wax3,hg,j1,y1,o9,q4,y5,bzero,wax1]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,wax3,hg,j1,y1,o9,q6,y5,bzero,wax1]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,wax3,hg,j1,y1,o9,q6,y5,bzero,wax1]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,q8,wax3,hg,j1,y1,o9,y5,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,wax3,hg,j5,y1,av,q4,q2,bzero,wax1]
        ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,wax3,wax0,hg,j5,y1,q3,q6,bzero,wax1]
        ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,wax3,hg,j5,y1,q3,q6,wax0,bzero,wax1]
        ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,q8,wax3,hg,j5,y1,q3,wax0,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,wax3,j3,hg,j5,y1,av,q4,q2,bzero,wax1]
        ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,wax3,hg,j5,y1,q3,q6,wax0,bzero,wax1]
        ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,wax3,hg,j5,y1,q3,q6,wax0,bzero,wax1]
        ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,q8,wax3,hg,j5,y1,q3,wax0,bzero,q2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,wax3,hg,q0,y1,av,q4,q2,bzero,j6]
        ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,wax3,hg,q0,y1,q3,q6,wax0,bzero,j6]
        ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,wax3,hg,q0,y1,q3,q6,wax0,bzero,j6]
        ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,q8,wax3,hg,q0,y1,q3,wax0,bzero,j6]
    ·rcases nearDiv53 nuq3 with q5|⟨q5,q7⟩
     ·rcases nu2 with q3|q3
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,wax3,hg,q4,y5,o9,q9,y1,bzero,wax1]
         ·linarith only[o9,hk,o3,q3,y9,o8,bone,y6,o1,y4,wax3,hg,q4,q2,av,j4,y1,bzero,wax1]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,wax3,q3,hg,q4,q2,av,j4,y1,bzero,wax1]
         ·linarith only[o9,hk,o3,q3,y9,o8,bone,y6,o1,y4,j2,wax3,hg,q4,q2,av,y1,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,wax3,hg,q6,y5,o9,q9,y1,bzero,wax1]
         ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,wax3,q1,hg,q6,j4,y1,bzero,wax1]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,wax3,hg,q6,wax0,q0,av,j4,y1,bzero,wax1]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,j2,wax3,hg,q6,wax0,q0,av,y1,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,wax3,hg,q6,y5,o9,q9,y1,bzero,wax1]
         ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,wax3,hg,q6,q1,j4,y1,bzero,wax1]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,wax3,hg,q6,wax0,q0,av,j4,y1,bzero,wax1]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,j2,wax3,hg,q6,wax0,q0,av,y1,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,wax3,hg,q2,y5,o9,q9,y1,bzero,q8]
         ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,wax3,hg,q2,q1,j4,y1,bzero,q8]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,wax3,hg,q2,wax0,q0,av,j4,y1,bzero,q8]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,j2,wax3,hg,q2,wax0,q0,av,y1,bzero,q8]
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,wax3,hg,q4,y1,y5,o9,q9,bzero,wax1]
         ·linarith only[o9,hk,o3,q3,y9,o8,bone,y6,o1,y4,wax3,hg,q4,y1,q2,av,j4,bzero,wax1]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,wax3,q3,hg,q4,y1,q2,av,j4,bzero,wax1]
         ·linarith only[o9,hk,o3,q3,y9,o8,bone,y6,o1,y4,j2,wax3,hg,q4,y1,q2,av,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,wax3,hg,q6,y1,y5,o9,q9,bzero,wax1]
         ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,wax3,wax0,hg,q6,y1,j4,q0,bzero,wax1]
         ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,wax3,hg,q6,y1,wax0,j4,q0,bzero,wax1]
         ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,j2,wax3,hg,q6,y1,wax0,q0,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,wax3,hg,q6,y1,y5,o9,q9,bzero,wax1]
         ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,wax3,hg,q6,y1,wax0,j4,q0,bzero,wax1]
         ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,wax3,hg,q6,y1,wax0,j4,q0,bzero,wax1]
         ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,j2,wax3,hg,q6,y1,wax0,q0,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,wax3,hg,q2,y1,y5,o9,q9,bzero,q8]
         ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,wax3,hg,q2,y1,wax0,j4,q0,bzero,q8]
         ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,wax3,hg,q2,y1,wax0,j4,q0,bzero,q8]
         ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,j2,wax3,hg,q2,y1,wax0,q0,bzero,q8]
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,y9,o7,uv,ie,q2,bone,wax3,hg,q4,y5,y1,o9,q9,q3,bzero,wax1]
         ·linarith only[hk,o1,y9,o7,uv,ie,q2,bone,wax3,hg,q4,y5,y1,o9,j4,q3,bzero,wax1]
         ·linarith only[hk,o1,y9,o7,uv,ie,q2,bone,wax3,hg,q4,y5,y1,o9,j4,q3,bzero,wax1]
         ·linarith only[hk,o1,y9,o7,uv,ie,q2,bone,j2,wax3,hg,q4,y5,y1,o9,q3,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,wax3,hg,q6,y5,y1,o9,q9,bzero,wax1]
         ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,wax3,q2,hg,q6,y1,j4,q3,bzero,wax1]
         ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,wax3,hg,q6,q2,y1,j4,q3,bzero,wax1]
         ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,j2,wax3,hg,q6,q2,y1,q3,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,wax3,hg,q6,y5,y1,o9,q9,bzero,wax1]
         ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,wax3,hg,q6,q1,y1,j4,bzero,wax1]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,wax3,q0,hg,q6,wax0,y1,av,j4,bzero,wax1]
         ·linarith only[o9,hk,o3,q0,y9,o8,bone,y6,o1,y4,j2,wax3,hg,q6,wax0,y1,av,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,wax3,hg,q2,y5,y1,o9,q9,bzero,q8]
         ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,wax3,hg,q2,q1,y1,j4,bzero,q8]
         ·linarith only[o9,hk,o3,q0,y9,o8,bone,y6,o1,y4,wax3,hg,q2,wax0,y1,av,j4,bzero,q8]
         ·linarith only[o9,hk,o3,q0,y9,o8,bone,y6,o1,y4,j2,wax3,hg,q2,wax0,y1,av,bzero,q8]
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,wax3,hg,q4,q2,q9,q3,bzero,wax1]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,wax3,hg,q4,q2,j4,q3,bzero,wax1]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,wax3,hg,q4,q2,j4,q3,bzero,wax1]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,j2,wax3,hg,q4,q2,q3,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[o9,hk,y8,o1,j3,y9,o7,ie,y1,uv,bone,wax3,hg,q6,q1,q9,bzero,wax1]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,wax3,wax0,hg,q6,q0,j4,bzero,wax1]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,wax3,hg,q6,wax0,q0,j4,bzero,wax1]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,j2,wax3,hg,q6,wax0,q0,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,wax3,j3,hg,q6,q1,q9,bzero,wax1]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,wax3,hg,q6,wax0,q0,j4,bzero,wax1]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,wax3,hg,q6,wax0,q0,j4,bzero,wax1]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,j2,wax3,hg,q6,wax0,q0,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[o9,hk,y8,o1,j3,y9,o7,ie,y1,uv,bone,wax3,hg,q2,q1,q9,bzero,q8]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,wax3,hg,q2,wax0,q0,j4,bzero,q8]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,wax3,hg,q2,wax0,q0,j4,bzero,q8]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,j2,wax3,hg,q2,wax0,q0,bzero,q8]
     ·rcases nu2 with q3|q3
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[y4,o9,o3,q3,y9,o8,y6,av,y1,bone,o1,j2,wax3,hg,q4,q2,hk,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[y4,o9,o3,y9,o8,y6,av,y1,bone,o1,j2,wax3,hg,q6,wax0,q0,hk,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[y4,o9,o3,y9,o8,y6,av,y1,bone,o1,j2,wax3,hg,q6,wax0,q0,hk,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[y4,o9,o3,y9,o8,y6,av,y1,bone,o1,j2,wax3,hg,q2,wax0,q0,hk,bzero,q8]
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,o3,q3,y9,o8,bone,y6,o1,y4,j2,wax3,hg,q4,y1,q2,av,hk,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,y8,q0,y9,o7,bone,ie,o1,uv,j2,wax3,hg,q6,y1,wax0,hk,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,y8,q0,y9,o7,bone,ie,o1,uv,j2,wax3,hg,q6,y1,wax0,hk,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[q1,q7,hg]
         ·linarith only[o9,y8,q0,y9,o7,bone,ie,o1,uv,j2,wax3,hg,q2,y1,wax0,hk,bzero,q8]
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o1,q3,y9,o7,uv,ie,q2,bone,j2,wax3,hg,q4,y5,y1,o9,hk,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,y8,q3,y9,o7,bone,ie,o1,uv,j2,wax3,hg,q6,q2,y1,hk,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,o3,q0,y9,o8,bone,y6,o1,y4,j2,wax3,hg,q6,wax0,y1,av,hk,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[q1,q7,hg]
         ·linarith only[o9,o3,q0,y9,o8,bone,y6,o1,y4,j2,wax3,hg,q2,wax0,y1,av,hk,bzero,q8]
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,y8,o1,hk,y9,o7,ie,y1,uv,bone,j2,wax3,hg,q4,q2,q3,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,y8,o1,hk,y9,o7,ie,y1,uv,bone,j2,wax3,hg,q6,wax0,q0,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,y8,o1,hk,y9,o7,ie,y1,uv,bone,j2,wax3,hg,q6,wax0,q0,bzero,q1]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,y8,o1,hk,y9,o7,ie,y1,uv,bone,j2,wax3,hg,q2,wax0,q0,bzero,q8]
   ·rcases nu3 with j3|j3
    ·rcases nu2 with q5|q5
     ·rcases nu with q3|q3
      ·rcases eqn2 with ⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax1,j1,q0,q4,q5,bzero,wax3]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax1,j1,q0,q6,q5,bzero,wax3]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax1,j1,q0,q6,q5,bzero,wax3]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,q8,hg,q2,j1,q0,q5,bzero,wax3]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,j3,wax1,j5,q2,q4,bzero,wax3]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax1,j5,q0,q6,q5,bzero,wax3]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax1,j5,q0,q6,q5,bzero,wax3]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,q8,hg,q2,j5,q0,q5,bzero,wax3]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,j3,wax1,j5,q2,q4,bzero,wax3]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,j3,wax1,j5,q2,q6,bzero,wax3]
        ·linarith only[hk,y4,o9,o3,wax0,y9,o8,y6,av,y1,bone,o1,hg,j3,j5,lmu3,q3,q6,bzero,wax3]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,q8,hg,q2,j5,wax0,q3,bzero,wax3]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,y4,o9,o3,j3,y9,o8,y6,av,y1,bone,o1,hg,j6,q0,q2,q4,bzero,wax3]
        ·linarith only[hk,y4,o9,o3,j3,y9,o8,y6,av,y1,bone,o1,hg,j6,q0,q2,q6,bzero,wax3]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,j6,q0,wax0,q3,q6,bzero,wax3]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,q8,hg,j6,q0,wax0,q3,bzero,wax3]
      ·rcases eqn2 with ⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,j1,y1,q0,av,q4,q5,bzero,wax3]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,j1,y1,q0,av,q6,q5,bzero,wax3]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,j1,y1,q0,av,q6,q5,bzero,wax3]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,q8,hg,q2,j1,y1,q0,av,q5,bzero,wax3]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,j3,wax1,j5,y1,q2,av,q4,bzero,wax3]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,j5,y1,q0,av,q6,q5,bzero,wax3]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax1,j5,y1,q0,av,q6,q5,bzero,wax3]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,q8,hg,q2,j5,y1,q0,av,q5,bzero,wax3]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,j3,wax1,j5,y1,q2,av,q4,bzero,wax3]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,j3,wax1,j5,y1,q2,av,q6,bzero,wax3]
        ·linarith only[o9,hk,o3,q0,y9,o8,bone,y6,o1,y4,hg,j3,j5,y1,lmu3,av,q6,q5,bzero,wax3]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,q8,hg,q2,j5,y1,q0,av,q5,bzero,wax3]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,j6,q0,y1,q2,av,q4,bzero,wax3]
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,j6,q0,y1,q2,av,q6,bzero,wax3]
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,j6,q0,y1,q2,av,q6,bzero,wax3]
        ·linarith only[o9,hk,y8,q3,y9,o7,bone,ie,o1,uv,q8,hg,j6,q0,y1,wax0,bzero,wax3]
     ·rcases nu with q3|q3
      ·rcases eqn2 with ⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,hg,wax1,j1,y1,o9,q4,y5,bzero,wax3]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,hg,wax1,j1,y1,o9,q6,y5,bzero,wax3]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,hg,wax1,j1,y1,o9,q6,y5,bzero,wax3]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,q8,hg,q2,j1,y1,o9,y5,bzero,wax3]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,j3,wax1,j5,q2,y1,av,q4,bzero,wax3]
        ·linarith only[o9,hk,y8,q5,y9,o7,bone,ie,o1,uv,hg,wax1,j5,q0,y1,q6,bzero,wax3]
        ·linarith only[o9,hk,y8,q5,y9,o7,bone,ie,o1,uv,hg,wax1,j5,q0,y1,q6,bzero,wax3]
        ·linarith only[o9,hk,y8,q5,y9,o7,bone,ie,o1,uv,q8,hg,q2,j5,q0,y1,bzero,wax3]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,j3,wax1,j5,q2,y1,av,q4,bzero,wax3]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,j3,wax1,j5,q2,y1,av,q6,bzero,wax3]
        ·linarith only[o9,hk,o3,wax0,y9,o8,bone,y6,o1,y4,hg,j3,j5,lmu3,y1,av,q6,q3,bzero,wax3]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,q8,hg,q2,j5,wax0,y1,av,q3,bzero,wax3]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,j6,q0,q2,y1,av,q4,bzero,wax3]
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,j6,q0,q2,y1,av,q6,bzero,wax3]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,j6,q0,wax0,y1,av,q6,q3,bzero,wax3]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,q8,hg,j6,q0,wax0,y1,av,q3,bzero,wax3]
      ·rcases eqn2 with ⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,hg,wax1,j1,y1,o9,q4,y5,bzero,wax3]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,hg,wax1,j1,y1,o9,q6,y5,bzero,wax3]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,hg,wax1,j1,y1,o9,q6,y5,bzero,wax3]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,q8,hg,q2,j1,y1,o9,y5,bzero,wax3]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,j3,wax1,j5,y1,av,q4,q2,bzero,wax3]
        ·linarith only[o9,hk,y8,q5,y9,o7,bone,ie,o1,uv,hg,wax1,j5,y1,q6,q0,bzero,wax3]
        ·linarith only[o9,hk,y8,q5,y9,o7,bone,ie,o1,uv,hg,wax1,j5,y1,q6,q0,bzero,wax3]
        ·linarith only[o9,hk,y8,q5,y9,o7,bone,ie,o1,uv,q8,hg,q2,j5,y1,q0,bzero,wax3]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,j3,wax1,j5,y1,av,q4,q2,bzero,wax3]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,j3,wax1,j5,y1,av,q6,q2,bzero,wax3]
        ·linarith only[o9,hk,o3,q2,y9,o8,bone,y6,o1,y4,hg,j3,j5,y1,av,q6,lmu3,bzero,wax3]
        ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,q8,hg,q2,j5,y1,q3,wax0,bzero,wax3]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,j6,q0,y1,av,q4,q2,bzero,wax3]
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,j6,q0,y1,av,q6,q2,bzero,wax3]
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,j6,q0,y1,av,q6,q2,bzero,wax3]
        ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,q8,hg,j6,q0,y1,q3,wax0,bzero,wax3]
    ·rcases nearDiv53 nuq3 with q5|⟨q5,q7⟩
     ·rcases nu2 with q3|q3
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,hg,wax1,q4,y5,o9,q9,y1,bzero,wax3]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,q3,wax1,q4,q2,av,j4,y1,bzero,wax3]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,q3,wax1,q4,q2,av,j4,y1,bzero,wax3]
         ·linarith only[o9,hk,o3,q3,y9,o8,bone,y6,o1,y4,j2,hg,q1,q4,q2,av,y1,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,hg,wax1,q6,y5,o9,q9,y1,bzero,wax3]
         ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,hg,wax1,q6,q1,j4,y1,bzero,wax3]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,q3,wax1,q6,q2,av,j4,y1,bzero,wax3]
         ·linarith only[o9,hk,o3,q3,y9,o8,bone,y6,o1,y4,j2,hg,q1,q6,q2,av,y1,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,hg,wax1,q6,y5,o9,q9,y1,bzero,wax3]
         ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,hg,wax1,q6,q1,j4,y1,bzero,wax3]
         ·linarith only[o9,hk,o3,wax0,y9,o8,bone,y6,o1,y4,hg,q3,q6,lmu2,q0,av,j4,y1,bzero,wax3]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,j2,hg,q1,q6,wax0,q0,av,y1,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,hg,q8,q2,y5,o9,q9,y1,bzero,wax3]
         ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,hg,q8,q2,q1,j4,y1,bzero,wax3]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,q8,q2,wax0,q0,av,j4,y1,bzero,wax3]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,j2,hg,q8,q2,wax0,q0,av,y1,bzero,wax3]
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,hg,wax1,q4,y1,y5,o9,q9,bzero,wax3]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,q3,wax1,q4,y1,q2,av,j4,bzero,wax3]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,q3,wax1,q4,y1,q2,av,j4,bzero,wax3]
         ·linarith only[o9,hk,o3,q3,y9,o8,bone,y6,o1,y4,j2,hg,q1,q4,y1,q2,av,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,hg,wax1,q6,y1,y5,o9,q9,bzero,wax3]
         ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,hg,wax1,q6,y1,q1,j4,bzero,wax3]
         ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,q3,wax1,q6,y1,q2,av,j4,bzero,wax3]
         ·linarith only[o9,hk,o3,q3,y9,o8,bone,y6,o1,y4,j2,hg,q1,q6,y1,q2,av,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,hg,wax1,q6,y1,y5,o9,q9,bzero,wax3]
         ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,hg,wax1,q6,y1,q1,j4,bzero,wax3]
         ·linarith only[o9,hk,o3,q2,y9,o8,bone,y6,o1,y4,hg,q3,q6,y1,lmu2,av,j4,bzero,wax3]
         ·linarith only[o9,hk,o3,q3,y9,o8,bone,y6,o1,y4,j2,hg,q1,q6,y1,q2,av,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,hg,q8,q2,y1,y5,o9,q9,bzero,wax3]
         ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,hg,q8,q2,y1,q1,j4,bzero,wax3]
         ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,hg,q8,q2,y1,wax0,j4,q0,bzero,wax3]
         ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,j2,hg,q8,q2,y1,wax0,q0,bzero,wax3]
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,y9,o7,uv,ie,q2,bone,hg,wax1,q4,y5,y1,o9,q9,q3,bzero,wax3]
         ·linarith only[hk,o1,y9,o7,uv,ie,q2,bone,hg,wax1,q4,y5,y1,o9,j4,q3,bzero,wax3]
         ·linarith only[hk,o1,y9,o7,uv,ie,q2,bone,hg,wax1,q4,y5,y1,o9,j4,q3,bzero,wax3]
         ·linarith only[hk,o1,y9,o7,uv,ie,q2,bone,j2,hg,q1,q4,y5,y1,o9,q3,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,hg,wax1,q6,y5,y1,o9,q9,bzero,wax3]
         ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,hg,wax1,q6,q2,y1,j4,q3,bzero,wax3]
         ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,hg,wax1,q6,q2,y1,j4,q3,bzero,wax3]
         ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,j2,hg,q1,q6,q2,y1,q3,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,hg,wax1,q6,y5,y1,o9,q9,bzero,wax3]
         ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,hg,wax1,q6,q1,y1,j4,bzero,wax3]
         ·linarith only[o9,hk,o3,wax0,y9,o8,bone,y6,o1,y4,hg,q0,q6,lmu,y1,av,j4,bzero,wax3]
         ·linarith only[o9,hk,o3,q0,y9,o8,bone,y6,o1,y4,j2,hg,q1,q6,wax0,y1,av,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[hk,o1,j3,y9,o7,uv,ie,q1,bone,hg,q8,q2,y5,y1,o9,q9,bzero,wax3]
         ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,hg,q8,q2,q1,y1,j4,bzero,wax3]
         ·linarith only[o9,hk,o3,q0,y9,o8,bone,y6,o1,y4,hg,q8,q2,wax0,y1,av,j4,bzero,wax3]
         ·linarith only[o9,hk,o3,q0,y9,o8,bone,y6,o1,y4,j2,hg,q8,q2,wax0,y1,av,bzero,wax3]
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax1,q4,q2,q9,q3,bzero,wax3]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax1,q4,q2,j4,q3,bzero,wax3]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax1,q4,q2,j4,q3,bzero,wax3]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,j2,hg,q1,q4,q2,q3,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,j3,wax1,q6,q1,q9,bzero,wax3]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax1,q6,q2,j4,q3,bzero,wax3]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax1,q6,q2,j4,q3,bzero,wax3]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,j2,hg,q1,q6,q2,q3,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,j3,wax1,q6,q1,q9,bzero,wax3]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,j3,wax1,q6,q1,j4,bzero,wax3]
         ·linarith only[o9,hk,y8,o1,wax0,y9,o7,ie,y1,uv,bone,hg,j3,q6,lmu3,q0,j4,bzero,wax3]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,j2,hg,q1,q6,wax0,q0,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[o9,hk,y8,o1,j3,y9,o7,ie,y1,uv,bone,hg,q8,q2,q1,q9,bzero,wax3]
         ·linarith only[o9,hk,y8,o1,j3,y9,o7,ie,y1,uv,bone,hg,q8,q2,q1,j4,bzero,wax3]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,q8,q2,wax0,q0,j4,bzero,wax3]
         ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,j2,hg,q8,q2,wax0,q0,bzero,wax3]
     ·rcases nu2 with q3|q3
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[y4,o9,o3,q3,y9,o8,y6,av,y1,bone,o1,j2,hg,q1,q4,q2,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[y4,o9,o3,q3,y9,o8,y6,av,y1,bone,o1,j2,hg,q1,q6,q2,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[y4,o9,o3,y9,o8,y6,av,y1,bone,o1,j2,hg,q1,q6,wax0,q0,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[y4,o9,o3,y9,o8,y6,av,y1,bone,o1,j2,hg,q8,q2,wax0,q0,hk,bzero,wax3]
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,o3,q3,y9,o8,bone,y6,o1,y4,j2,hg,q1,q4,y1,q2,av,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,o3,q3,y9,o8,bone,y6,o1,y4,j2,hg,q1,q6,y1,q2,av,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,o3,q3,y9,o8,bone,y6,o1,y4,j2,hg,q1,q6,y1,q2,av,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[q1,q7,hg]
         ·linarith only[o9,y8,q0,y9,o7,bone,ie,o1,uv,j2,hg,q8,q2,y1,wax0,hk,bzero,wax3]
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o1,q3,y9,o7,uv,ie,q2,bone,j2,hg,q1,q4,y5,y1,o9,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,y8,q3,y9,o7,bone,ie,o1,uv,j2,hg,q1,q6,q2,y1,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,o3,q0,y9,o8,bone,y6,o1,y4,j2,hg,q1,q6,wax0,y1,av,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[q1,q7,hg]
         ·linarith only[o9,o3,q0,y9,o8,bone,y6,o1,y4,j2,hg,q8,q2,wax0,y1,av,hk,bzero,wax3]
       ·rcases eqn2 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,y8,o1,hk,y9,o7,ie,y1,uv,bone,j2,hg,q1,q4,q2,q3,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,y8,o1,hk,y9,o7,ie,y1,uv,bone,j2,hg,q1,q6,q2,q3,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,hg,q1]
         ·linarith only[o9,y8,o1,hk,y9,o7,ie,y1,uv,bone,j2,hg,q1,q6,wax0,q0,bzero,wax3]
        ·rcases eqn3 with ⟨q1,q9⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2,j4⟩|⟨q1,q9,j2⟩
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,hg,q1]
         ·linarith only[q7,q1,hg]
         ·linarith only[o9,y8,o1,hk,y9,o7,ie,y1,uv,bone,j2,hg,q8,q2,wax0,q0,bzero,wax3]
   ·rcases nu3 with j3|j3
    ·rcases nu2 with q5|q5
     ·rcases nu with q3|q3
      ·rcases eqn2 with ⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax0,j1,q0,q4,q5,bzero,wax2]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax0,j1,q0,q6,q5,bzero,wax2]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax0,j1,q0,q6,q5,bzero,wax2]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,q8,hg,wax0,j1,q0,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,y4,o9,o3,j3,y9,o8,y6,av,y1,bone,o1,hg,wax0,j5,q2,q4,bzero,wax2]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax0,j5,q0,q6,q5,bzero,wax2]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax0,j5,q0,q6,q5,bzero,wax2]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,q8,hg,wax0,j5,q0,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,y4,o9,o3,j3,y9,o8,y6,av,y1,bone,o1,hg,wax0,j5,q2,q4,bzero,wax2]
        ·linarith only[hk,y4,o9,o3,j3,y9,o8,y6,av,y1,bone,o1,hg,wax0,j5,q2,q6,bzero,wax2]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,hg,wax0,j5,q0,q6,q5,bzero,wax2]
        ·linarith only[hk,y4,o9,o3,y9,o8,y6,av,y1,bone,o1,q8,hg,wax0,j5,q0,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,y4,o9,o3,j3,y9,o8,y6,av,y1,bone,o1,hg,j6,wax0,q2,q4,bzero,wax2]
        ·linarith only[hk,y4,o9,o3,j3,y9,o8,y6,av,y1,bone,o1,hg,j6,wax0,q2,q6,bzero,wax2]
        ·linarith only[hk,y4,o9,o3,j3,y9,o8,y6,av,y1,bone,o1,hg,j6,wax0,q2,q6,bzero,wax2]
        ·linarith only[hk,re,o9,ie,j3,g0x0,o8,uk,av,y1,bone,o1,q8,cm,j6,lmu3,o2,bzero,wax2]
      ·rcases eqn2 with ⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax0,j1,y1,q0,av,q4,q5,bzero,wax2]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax0,j1,y1,q0,av,q6,q5,bzero,wax2]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax0,j1,y1,q0,av,q6,q5,bzero,wax2]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,q8,hg,wax0,j1,y1,q0,av,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,wax0,j5,y1,q2,av,q4,bzero,wax2]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax0,j5,y1,q0,av,q6,q5,bzero,wax2]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax0,j5,y1,q0,av,q6,q5,bzero,wax2]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,q8,hg,wax0,j5,y1,q0,av,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,wax0,j5,y1,q2,av,q4,bzero,wax2]
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,wax0,j5,y1,q2,av,q6,bzero,wax2]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,hg,wax0,j5,y1,q0,av,q6,q5,bzero,wax2]
        ·linarith only[o9,hk,o3,y9,o8,bone,y6,o1,y4,q8,hg,wax0,j5,y1,q0,av,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,j6,wax0,y1,q2,av,q4,bzero,wax2]
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,j6,wax0,y1,q2,av,q6,bzero,wax2]
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,j6,wax0,y1,q2,av,q6,bzero,wax2]
        ·linarith only[o9,hk,ie,j3,g0x0,o8,bone,uk,o1,re,q8,cm,j6,y1,lmu3,av,o2,bzero,wax2]
     ·rcases nu with q3|q3
      ·rcases eqn2 with ⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,hg,wax0,j1,y1,o9,q4,y5,bzero,wax2]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,hg,wax0,j1,y1,o9,q6,y5,bzero,wax2]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,hg,wax0,j1,y1,o9,q6,y5,bzero,wax2]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,q8,hg,wax0,j1,y1,o9,y5,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,wax0,j5,q2,y1,av,q4,bzero,wax2]
        ·linarith only[o9,hk,y8,q5,y9,o7,bone,ie,o1,uv,hg,wax0,j5,q0,y1,q6,bzero,wax2]
        ·linarith only[o9,hk,y8,q5,y9,o7,bone,ie,o1,uv,hg,wax0,j5,q0,y1,q6,bzero,wax2]
        ·linarith only[o9,hk,y8,q5,y9,o7,bone,ie,o1,uv,q8,hg,wax0,j5,q0,y1,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,wax0,j5,q2,y1,av,q4,bzero,wax2]
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,wax0,j5,q2,y1,av,q6,bzero,wax2]
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,wax0,j5,q2,y1,av,q6,bzero,wax2]
        ·linarith only[o9,hk,y8,q5,y9,o7,bone,ie,o1,uv,q8,hg,wax0,j5,q0,y1,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,j6,wax0,q2,y1,av,q4,bzero,wax2]
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,j6,wax0,q2,y1,av,q6,bzero,wax2]
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,j6,wax0,q2,y1,av,q6,bzero,wax2]
        ·linarith only[o9,hk,ie,j3,g0x0,o8,bone,uk,o1,re,q8,cm,j6,lmu3,y1,av,o2,bzero,wax2]
      ·rcases eqn2 with ⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,hg,wax0,j1,y1,o9,q4,y5,bzero,wax2]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,hg,wax0,j1,y1,o9,q6,y5,bzero,wax2]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,hg,wax0,j1,y1,o9,q6,y5,bzero,wax2]
        ·linarith only[hk,o1,q5,y9,o7,uv,ie,q0,bone,q8,hg,wax0,j1,y1,o9,y5,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,wax0,j5,y1,av,q4,q2,bzero,wax2]
        ·linarith only[o9,hk,y8,q5,y9,o7,bone,ie,o1,uv,hg,wax0,j5,y1,q6,q0,bzero,wax2]
        ·linarith only[o9,hk,y8,q5,y9,o7,bone,ie,o1,uv,hg,wax0,j5,y1,q6,q0,bzero,wax2]
        ·linarith only[o9,hk,y8,q5,y9,o7,bone,ie,o1,uv,q8,hg,wax0,j5,y1,q0,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,wax0,j5,y1,av,q4,q2,bzero,wax2]
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,wax0,j5,y1,av,q6,q2,bzero,wax2]
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,wax0,j5,y1,av,q6,q2,bzero,wax2]
        ·linarith only[o9,hk,y8,q5,y9,o7,bone,ie,o1,uv,q8,hg,wax0,j5,y1,q0,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,j6,wax0,y1,av,q4,q2,bzero,wax2]
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,j6,wax0,y1,av,q6,q2,bzero,wax2]
        ·linarith only[o9,hk,o3,j3,y9,o8,bone,y6,o1,y4,hg,j6,wax0,y1,av,q6,q2,bzero,wax2]
        ·linarith only[o9,hk,ie,j3,g0x0,o8,bone,uk,o1,re,q8,cm,j6,y1,av,o2,lmu3,bzero,wax2]
    ·rcases nu2 with q5|q5
     ·rcases nu with q3|q3
      ·rcases eqn2 with ⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,j3,y9,o7,uv,ie,q2,bone,hg,wax0,j1,y5,o9,q4,y1,bzero,wax2]
        ·linarith only[o9,hk,o3,q5,y9,o8,bone,y6,o1,y4,hg,wax0,j1,q0,av,q6,y1,bzero,wax2]
        ·linarith only[o9,hk,o3,q5,y9,o8,bone,y6,o1,y4,hg,wax0,j1,q0,av,q6,y1,bzero,wax2]
        ·linarith only[o9,hk,o3,q5,y9,o8,bone,y6,o1,y4,q8,hg,wax0,j1,q0,av,y1,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,j3,y9,o7,uv,ie,q2,bone,hg,wax0,j5,y5,o9,q4,y1,bzero,wax2]
        ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,hg,wax0,j5,q2,q6,y1,bzero,wax2]
        ·linarith only[o9,hk,o3,q5,y9,o8,bone,y6,o1,y4,hg,wax0,j5,q0,av,q6,y1,bzero,wax2]
        ·linarith only[o9,hk,o3,q5,y9,o8,bone,y6,o1,y4,q8,hg,wax0,j5,q0,av,y1,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,j3,y9,o7,uv,ie,q2,bone,hg,wax0,j5,y5,o9,q4,y1,bzero,wax2]
        ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,hg,wax0,j5,q2,q6,y1,bzero,wax2]
        ·linarith only[o9,hk,o3,q5,y9,o8,bone,y6,o1,y4,hg,wax0,j5,q0,av,q6,y1,bzero,wax2]
        ·linarith only[o9,hk,o3,q5,y9,o8,bone,y6,o1,y4,q8,hg,wax0,j5,q0,av,y1,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,j3,y9,o7,uv,ie,q2,bone,hg,j6,wax0,y5,o9,q4,y1,bzero,wax2]
        ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,hg,j6,wax0,q2,q6,y1,bzero,wax2]
        ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,hg,j6,wax0,q2,q6,y1,bzero,wax2]
        ·linarith only[o9,hk,ie,q5,g0x0,o8,bone,uk,o1,re,q8,cm,j6,lmu2,av,o2,y1,bzero,wax2]
      ·rcases eqn2 with ⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,j3,y9,o7,uv,ie,q2,bone,hg,wax0,j1,y1,y5,o9,q4,bzero,wax2]
        ·linarith only[o9,hk,o3,q5,y9,o8,bone,y6,o1,y4,hg,wax0,j1,y1,q0,av,q6,bzero,wax2]
        ·linarith only[o9,hk,o3,q5,y9,o8,bone,y6,o1,y4,hg,wax0,j1,y1,q0,av,q6,bzero,wax2]
        ·linarith only[o9,hk,o3,q5,y9,o8,bone,y6,o1,y4,q8,hg,wax0,j1,y1,q0,av,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,j3,y9,o7,uv,ie,q2,bone,hg,wax0,j5,y1,y5,o9,q4,bzero,wax2]
        ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,hg,wax0,j5,y1,q2,q6,bzero,wax2]
        ·linarith only[o9,hk,o3,q5,y9,o8,bone,y6,o1,y4,hg,wax0,j5,y1,q0,av,q6,bzero,wax2]
        ·linarith only[o9,hk,o3,q5,y9,o8,bone,y6,o1,y4,q8,hg,wax0,j5,y1,q0,av,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,j3,y9,o7,uv,ie,q2,bone,hg,wax0,j5,y1,y5,o9,q4,bzero,wax2]
        ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,hg,wax0,j5,y1,q2,q6,bzero,wax2]
        ·linarith only[o9,hk,o3,q5,y9,o8,bone,y6,o1,y4,hg,wax0,j5,y1,q0,av,q6,bzero,wax2]
        ·linarith only[o9,hk,o3,q5,y9,o8,bone,y6,o1,y4,q8,hg,wax0,j5,y1,q0,av,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,j3,y9,o7,uv,ie,q2,bone,hg,j6,wax0,y1,y5,o9,q4,bzero,wax2]
        ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,hg,j6,wax0,y1,q2,q6,bzero,wax2]
        ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,hg,j6,wax0,y1,q2,q6,bzero,wax2]
        ·linarith only[o9,hk,ie,q5,g0x0,o8,bone,uk,o1,re,q8,cm,j6,y1,lmu2,av,o2,bzero,wax2]
     ·rcases nu with q3|q3
      ·rcases eqn2 with ⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,y9,o7,uv,ie,q0,bone,hg,wax0,j1,y5,y1,o9,q4,q5,bzero,wax2]
        ·linarith only[hk,o1,y9,o7,uv,ie,q0,bone,hg,wax0,j1,y5,y1,o9,q6,q5,bzero,wax2]
        ·linarith only[hk,o1,y9,o7,uv,ie,q0,bone,hg,wax0,j1,y5,y1,o9,q6,q5,bzero,wax2]
        ·linarith only[hk,o1,y9,o7,uv,ie,q0,bone,q8,hg,wax0,j1,y5,y1,o9,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,j3,y9,o7,uv,ie,q2,bone,hg,wax0,j5,y5,y1,o9,q4,bzero,wax2]
        ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,hg,wax0,j5,q0,y1,q6,q5,bzero,wax2]
        ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,hg,wax0,j5,q0,y1,q6,q5,bzero,wax2]
        ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,q8,hg,wax0,j5,q0,y1,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,j3,y9,o7,uv,ie,q2,bone,hg,wax0,j5,y5,y1,o9,q4,bzero,wax2]
        ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,hg,wax0,j5,q2,y1,q6,bzero,wax2]
        ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,hg,wax0,j5,q0,y1,q6,q5,bzero,wax2]
        ·linarith only[o9,hk,y8,y9,o7,bone,ie,o1,uv,q8,hg,wax0,j5,q0,y1,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[hk,o1,j3,y9,o7,uv,ie,q2,bone,hg,j6,wax0,y5,y1,o9,q4,bzero,wax2]
        ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,hg,j6,wax0,q2,y1,q6,bzero,wax2]
        ·linarith only[o9,hk,y8,j3,y9,o7,bone,ie,o1,uv,hg,j6,wax0,q2,y1,q6,bzero,wax2]
        ·linarith only[o9,hk,ie,q3,g0x0,o8,bone,uk,o1,re,q8,cm,j6,lmu,y1,av,o2,bzero,wax2]
      ·rcases eqn2 with ⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax0,j1,q0,q4,q5,bzero,wax2]
        ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax0,j1,q0,q6,q5,bzero,wax2]
        ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax0,j1,q0,q6,q5,bzero,wax2]
        ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,q8,hg,wax0,j1,q0,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,y8,o1,j3,y9,o7,ie,y1,uv,bone,hg,wax0,j5,q2,q4,bzero,wax2]
        ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax0,j5,q0,q6,q5,bzero,wax2]
        ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax0,j5,q0,q6,q5,bzero,wax2]
        ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,q8,hg,wax0,j5,q0,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,y8,o1,j3,y9,o7,ie,y1,uv,bone,hg,wax0,j5,q2,q4,bzero,wax2]
        ·linarith only[o9,hk,y8,o1,j3,y9,o7,ie,y1,uv,bone,hg,wax0,j5,q2,q6,bzero,wax2]
        ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,hg,wax0,j5,q0,q6,q5,bzero,wax2]
        ·linarith only[o9,hk,y8,o1,y9,o7,ie,y1,uv,bone,q8,hg,wax0,j5,q0,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q2,q4⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8,q6⟩|⟨q2,q4,q8⟩
        ·linarith only[o9,hk,y8,o1,j3,y9,o7,ie,y1,uv,bone,hg,j6,wax0,q2,q4,bzero,wax2]
        ·linarith only[o9,hk,y8,o1,j3,y9,o7,ie,y1,uv,bone,hg,j6,wax0,q2,q6,bzero,wax2]
        ·linarith only[o9,hk,y8,o1,j3,y9,o7,ie,y1,uv,bone,hg,j6,wax0,q2,q6,bzero,wax2]
        ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
         ·linarith only[o9,hk,o1,g0x0,o7,y4,ie,y1,ur,q1,q8,cm,j6,wax0,rv,bzero,wax2]
         ·linarith only[hk,h.q.hs,y4,q1,o1,g0x0,o7,y6,y1,bone,un,q8,cm,j6,wax0,rv,wax2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with j3|j3
   ·rcases nu2 with q5|q5
    ·rcases nu with q3|q3
     ·linarith only[hk,y4,o9,o3,j3,av,o8,y6,cm,y1,bone,o1,y2,hL,y,lmu3,q3,y3,q5,bzero,g0x0]
     ·linarith only[cm,hk,q3,o3,j3,o9,o8,y4,y6,o1,bone,y,y1,o2,lmu3,y2,av,y3,q5,bzero,g0x0]
    ·rcases nu with q3|q3
     ·linarith only[cm,hk,q5,re,j3,o9,o8,un,ie,o1,bone,y2,y1,lmu3,o2,y,av,y3,q3,bzero,g0x0]
     ·linarith only[cm,hk,q5,ie,j3,o9,o8,re,uk,o1,bone,y2,y1,ur,y,q3,av,y3,lmu3,bzero,g0x0]
   ·rcases nearDiv53 nuq3 with q5|⟨q5,q7⟩
    ·rcases nu2 with q3|q3
     ·rcases nu with q0|q0
      ·linarith only[cm,hk,j3,o3,q3,o9,o8,bone,y6,o1,y4,y1,lmu2,y,y2,q0,av,y3,lmu3,bzero,g0x0]
      ·linarith only[cm,hk,j3,o3,q3,o9,o8,y4,y6,o1,bone,y,y1,q5,lmu2,y2,av,y3,q0,bzero,g0x0]
     ·rcases nu with q0|q0
      ·linarith only[cm,hk,j3,y5,q0,o9,o8,un,ie,o1,bone,y2,y1,lmu,q5,y,av,y3,q3,bzero,g0x0]
      ·linarith only[o9,hk,y8,o1,j3,ie,o7,cm,y1,uv,bone,y2,q5,y,lmu3,q0,y3,q3,bzero,g0x0]
    ·rcases nu2 with q3|q3
     ·rcases nu with q0|q0
      ·linarith only[q5,y4,lmu2,o3,q3,av,o8,y6,cm,y1,bone,o1,o9,y,y2,q0,y3,hk,bzero,g0x0]
      ·linarith only[cm,o2,q0,o3,q3,o9,o8,bone,lmu2,o1,y4,y6,y1,y,y2,av,y3,hk,bzero,g0x0]
     ·rcases nu with q0|q0
      ·linarith only[cm,o2,q3,o3,q0,o9,o8,re,lmu,o1,bone,ie,y1,y,y2,av,y3,hk,bzero,g0x0]
      ·rcases h.bucket hg with q2|⟨q2,q4⟩|⟨q2,q4⟩|⟨q2,q4⟩
       ·linarith only[q2,g0x0]
       ·rcases h.vCases with q1|⟨q1,q9,j2,j4,g5,g6⟩
        ·rcases splitGap53 h.modT (by decide) (0) with f3|f3
         ·linarith only[hk,q5,y4,q1,h.q.hs,o7,o2,o1,y1,f3,q4,y2,ur,y,q0,y3,q3,bzero,g0x0]
         ·linarith only[hk,q5,y4,f3,q1,h.q.hs,o7,o1,y1,bone,un,q4,y2,o2,y,q0,y3,q3,g0x0]
        ·have vr:=hv q1
         linarith only[o9,q5,ut,hk,o7,o1,ie,y1,q1,g5,q4,y2,rv,y,q0,y3,q3,bzero,g0x0]
       ·linarith only[o9,q5,o1,q4,o7,ie,y1,uv,bone,hk,y2,rv,y,q0,ur,y3,q3,bzero,q2]
       ·linarith only[o9,q5,o1,q4,o7,ie,y1,uv,bone,hk,y2,rv,y,q0,ur,y3,q3,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,eSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·rcases extra with ⟨j3,j8,f4,f6⟩|⟨j3,j8,f4⟩|⟨j3,j8,f4⟩|⟨j3,j8⟩|⟨j3,j8,f4,f6⟩|⟨j3,j8,f4⟩|⟨j3,j8,f4,_⟩|⟨j3,j8⟩
    ·linarith only[j3,wax0]
    ·linarith only[j3,wax0]
    ·rcases extraJ with ⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,wax2,f4,j9,bzero,wax0]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
    ·linarith only[wax0,j3]
    ·linarith only[wax0,j3]
    ·linarith only[wax0,j3]
    ·linarith only[wax0,j3]
    ·linarith only[wax0,j3]
   ·rcases extra with ⟨j3,j8,f4,f6⟩|⟨j3,j8,f4⟩|⟨j3,j8,f4⟩|⟨j3,j8⟩|⟨j3,j8,f4,f6⟩|⟨j3,j8,f4⟩|⟨j3,j8,f4,_⟩|⟨j3,j8⟩
    ·linarith only[j3,wax0]
    ·linarith only[j3,wax0]
    ·linarith only[j3,wax0]
    ·rcases extraJ with ⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
      ·rcases splitGap53 h.q.hp (by decide) (57) with q0|q0
       ·rcases step53 k (69) with q2|q2
        ·linarith only[q2,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,wax0]
        ·rcases step53 i (0) with q1|q1
         ·linarith only[q1,high.eq,la,h.q.hv.1,h.q.ha,h.b0,h.q.he.2,hg,q0,wax0]
         ·linarith only[ie,high.eq,la,h.bi,q1,h.q.hc,q2,h.q.hv.2,hg,h.pay.pos,av,q3,h.q.hL,wax1,j8,q7,bzero,wax0]
       ·rcases h.uCases with q2|⟨q2,q4,q8,q6,g4⟩
        ·linarith only[q0,h.q.hi,h.so,g0x0,h.bi,wax0,h.pay.pos,ie,q3,h.q.he.1,h.q.hL,wax1,j8,q2,q7,bzero,cm]
        ·rcases splitGap53 h.q.hp (by decide) (58) with q1|q1
         ·linarith only[hg,high.eq,q1,q8,uv,h.q.hc,h.b0,wax0,h.so,h.q.hi,h.q.hv.1,q3,h.q.hL,wax1,j8,h.pay.pos,q7,bzero]
         ·linarith only[h.q.he.1,cm,h.so,q1,g0x0,h.bi,wax0,uv,h.q.hi,h.q.hv.1,q3,h.q.hL,wax1,j8,h.pay.pos,q7,bzero]
      ·linarith only[q3,high.eq,bone,h.q.hv.1,la,h.q.hi,h.q.hc,h.b0,un,hg,h.pay.pos,h.q.he.1,h.q.hL,wax1,j8,q7,av,wax0]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
    ·linarith only[wax0,j3]
    ·linarith only[wax0,j3]
    ·linarith only[wax0,j3]
    ·linarith only[wax0,j3]
   ·rcases extra with ⟨j3,j8,f4,f6⟩|⟨j3,j8,f4⟩|⟨j3,j8,f4⟩|⟨j3,j8⟩|⟨j3,j8,f4,f6⟩|⟨j3,j8,f4⟩|⟨j3,j8,f4,_⟩|⟨j3,j8⟩
    ·linarith only[j3,wax0]
    ·linarith only[j3,wax0]
    ·linarith only[j3,wax0]
    ·linarith only[j3,wax0]
    ·rcases extraJ with ⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
      ·rcases step53 r (102) with q0|q0
       ·rcases splitGap53 h.q.hp (by decide) (50) with q2|q2
        ·linarith only[h.b0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,q2,hg,h.q.he.2,wax0]
        ·linarith only[q0,q2,high.eq,h.b0,h.q.ha,h.q.hv.1,h.so,hg,ie,wax0]
       ·rcases h.uCases with q2|⟨q2,q4,q8,q6,g4⟩
        ·rcases h.vCases with q1|⟨q1,q9,j2,j4,g5,g6⟩
         ·rcases splitGap53 h.q.hp (by decide) (51) with f3|f3
          ·linarith only[h.q.hi,h.pay.pos,h.so,q2,cm,g0x0,h.bi,q1,f3,q0,q3,wax1,wax3,f6,f2,bzero,wax0]
          ·linarith only[cm,h.q.he.1,h.pay.pos,q2,h.q.hi,g0x0,h.bi,q1,f3,q3,wax1,wax3,f6,h.so,f2,bzero,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (51) with f3|f3
          ·linarith only[h.q.he.2,q9,f3,j4,hg,high.eq,wax0]
          ·linarith only[high.eq,h.pay.floor,f3,uv,h.q.hi,g0x0,h.bi,q1,ie,cm,q3,wax1,wax3,f6,q9,f2,bzero,wax0]
        ·rcases step53 k (77) with q1|q1
         ·linarith only[h.so,h.q.hv.1,h.pay.pos,um,q1,ie,h.q.hc,hg,h.b0,q8,high.eq,q3,wax1,wax3,f6,f2,bzero,wax0]
         ·linarith only[h.q.he.1,q1,q4,q8,uv,h.q.hc,h.bi,h.pay.pos,hg,high.eq,q3,wax1,wax3,f6,h.q.hi,f2,bzero,wax0]
      ·linarith only[h.b0,high.eq,h.q.hv.1,la,h.q.hi,h.q.hc,q3,h.pay.pos,hg,bone,un,h.q.he.1,wax1,wax3,f6,f2,av,wax0]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
    ·linarith only[wax0,j3]
    ·linarith only[wax0,j3]
    ·linarith only[wax0,j3]
   ·rcases extra with ⟨j3,j8,f4,f6⟩|⟨j3,j8,f4⟩|⟨j3,j8,f4⟩|⟨j3,j8⟩|⟨j3,j8,f4,f6⟩|⟨j3,j8,f4⟩|⟨j3,j8,f4,_⟩|⟨j3,j8⟩
    ·linarith only[j3,wax0]
    ·linarith only[j3,wax0]
    ·linarith only[j3,wax0]
    ·linarith only[j3,wax0]
    ·linarith only[j3,wax0]
    ·rcases extraJ with ⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
      ·rcases step53 r (89) with q0|q0
       ·linarith only[h.q.hv.1,h.so,q0,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,q3,h.q.hL,wax2,f4,j9,bzero,wax0]
       ·rcases h.uCases with q2|⟨q2,q4,q8,q6,g4⟩
        ·rcases h.vCases with q1|⟨q1,q9,j2,j4,g5,g6⟩
         ·rcases step53 k (83) with f3|f3
          ·linarith only[ie,h.pay.pos,h.q.hv.1,f3,g0x0,h.b0,cm,q0,h.so,q2,q3,h.q.hL,wax2,f4,j9,bzero,wax0]
          ·linarith only[h.q.he.1,h.q.hi,q0,q2,g0x0,h.bi,q1,cm,h.pay.pos,f3,q3,h.q.hL,wax2,f4,j9,bzero,wax0]
         ·linarith only[ie,high.eq,h.q.hi,h.so,q9,h.pay.pos,h.q.hc,av,h.b0,hg,q2,q3,h.q.hL,wax2,f4,j9,bzero,wax0]
        ·linarith only[h.q.hi,high.eq,h.so,q8,uv,h.q.hc,h.q.he.1,hg,h.b0,h.q.hv.1,q3,h.q.hL,wax2,f4,h.pay.pos,j9,bzero,wax0]
      ·linarith only[h.q.hv.1,h.q.hi,bone,la,high.eq,h.q.hc,h.b0,h.pay.pos,hg,q3,un,h.q.he.1,h.q.hL,wax2,f4,j9,av,wax0]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
    ·linarith only[wax0,j3]
    ·linarith only[wax0,j3]
   ·rcases h.mains60 high with ⟨j3,j8⟩|⟨j3,j8,f4,f6⟩|⟨j3,j8,f4,f6⟩|⟨j3,j8,f4,f6,g0⟩|⟨j3,j8,f4,f6,g0⟩
    ·rcases h.cash67 with q5|⟨q5,q7⟩
     ·linarith only[j3,q5]
     ·rcases extra with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0,_⟩|⟨q3,j7⟩
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·rcases extraJ with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6,_⟩|⟨q0,j1⟩
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[j8,cm,high.eq,ie,bone,g0x0,h.bi,lm,q7,high.w2,j3,av,wax1,wax2,f0,j6,h.q.hv.1,wax0]
       ·linarith only[wax0,q0]
      ·linarith only[wax0,q3]
    ·rcases extra with ⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·rcases extraJ with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0,_⟩|⟨q3,j7⟩
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (42) with q0|q0
       ·rcases step53 p (373) with q2|q2
        ·linarith only[f6,h.q.hv.1,h.q.hv.2,j8,q2,high.eq,g0x0,h.q.he.2,q0,wax0]
        ·linarith only[av,f4,q0,h.q.ha,high.eq,h.q.hc,h.bi,hg,q2,h.q.hv.2,j3,h.q.hv.1,wax1,wax2,j9,f0,bzero,wax0]
       ·linarith only[f6,high.eq,h.q.hi,f4,ie,g0x0,h.bi,j8,cm,j3,ut,wax1,wax2,j9,q0,f0,bzero,wax0]
      ·linarith only[wax0,q3]
     ·linarith only[wax0,q5]
    ·rcases h.vCases with q5|⟨q5,q7,j9,f2,f7,g7⟩
     ·rcases extra with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0,_⟩|⟨q3,j7⟩
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·rcases extraJ with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6,_⟩|⟨q0,j1⟩
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[f6,cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,j8,q5,j3,ut,wax1,wax2,f0,high.eq,j6,bzero,wax0]
       ·linarith only[wax0,q0]
      ·linarith only[wax0,q3]
     ·linarith only[h.q.hi,f4,high.w2,h.q.he.2,q5,q7]
    ·rcases extra with ⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·rcases extraJ with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0,_⟩|⟨q3,j7⟩
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[f6,h.q.hv.1,cm,high.eq,lm,j8,g0x0,h.bi,h.q.he.1,j3,ut,wax1,wax2,j9,ie,f0,bzero,wax0]
      ·linarith only[wax0,q3]
     ·linarith only[wax0,q5]
    ·rcases extra with ⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·rcases extraJ with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0,_⟩|⟨q3,j7⟩
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[q3,wax0]
      ·linarith only[f6,h.q.he.1,h.q.hv.1,j8,high.eq,g0x0,h.bi,cm,lm,j3,ut,wax1,wax2,j9,ie,f0,bzero,wax0]
      ·linarith only[wax0,q3]
     ·linarith only[wax0,q5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j3,j8⟩|⟨j3,j8,f4,f6⟩|⟨j3,j8,f4,f6⟩|⟨j3,j8,f4,f6,g0⟩|⟨j3,j8,f4,f6,g0⟩
     ·rcases h.cash67 with q5|⟨q5,q7⟩
      ·linarith only[j3,q5]
      ·rcases extra with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0,_⟩|⟨q3,j7⟩
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·rcases extraJ with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6,_⟩|⟨q0,j1⟩
        ·linarith only[q0,wax0]
        ·linarith only[q0,wax0]
        ·linarith only[q0,wax0]
        ·linarith only[q0,wax0]
        ·linarith only[q0,wax0]
        ·linarith only[q0,wax0]
        ·linarith only[q0,wax0]
        ·linarith only[j8,cm,high.eq,ie,bone,g0x0,h.bi,lm,q7,high.w2,j3,av,h.q.hL,y7,j7,j1,h.q.hv.1,wax0]
     ·rcases extra with ⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·rcases extraJ with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0,_⟩|⟨q3,j7⟩
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[f6,high.eq,h.q.hv.1,j8,lm,h.q.he.1,g0x0,h.bi,cm,j3,ut,h.q.hL,y7,q7,high.w2,j7,bzero,wax0]
     ·rcases h.vCases with q5|⟨q5,q7,j9,f2,f7,g7⟩
      ·rcases extra with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0,_⟩|⟨q3,j7⟩
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·rcases extraJ with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6,_⟩|⟨q0,j1⟩
        ·linarith only[q0,wax0]
        ·linarith only[q0,wax0]
        ·linarith only[q0,wax0]
        ·linarith only[q0,wax0]
        ·linarith only[q0,wax0]
        ·linarith only[q0,wax0]
        ·linarith only[q0,wax0]
        ·linarith only[f6,cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,j8,q5,j3,ut,h.q.hL,y7,j7,high.eq,j1,bzero,wax0]
      ·linarith only[h.q.hi,f4,high.w2,h.q.he.2,q5,q7]
     ·rcases extra with ⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·rcases extraJ with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0,_⟩|⟨q3,j7⟩
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[f6,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,h.bi,j8,cm,j3,ut,h.q.hL,y7,q7,ie,j7,bzero,wax0]
     ·rcases extra with ⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·rcases extraJ with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0,_⟩|⟨q3,j7⟩
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[q3,wax0]
       ·linarith only[f6,h.q.hv.1,cm,j8,h.q.he.1,g0x0,h.bi,high.eq,lm,j3,ut,h.q.hL,y7,q7,ie,j7,bzero,wax0]
    ·rcases h.mains60 high with ⟨j3,j8⟩|⟨j3,j8,f4,f6⟩|⟨j3,j8,f4,f6⟩|⟨j3,j8,f4,f6,g0⟩|⟨j3,j8,f4,f6,g0⟩
     ·rcases h.cash67 with q5|⟨q5,q7⟩
      ·linarith only[j3,q5]
      ·rcases extra with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0,_⟩|⟨q3,j7⟩
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·rcases extraJ with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6,_⟩|⟨q0,j1⟩
        ·linarith only[q0,ge8]
        ·linarith only[q0,ge8]
        ·linarith only[q0,ge8]
        ·linarith only[q0,ge8]
        ·linarith only[q0,ge8]
        ·linarith only[q0,ge8]
        ·linarith only[q0,ge8]
        ·linarith only[j8,cm,j3,ie,high.eq,g0x0,h.bi,bone,q7,high.w2,lm,av,h.q.hL,wax1,j7,j1,h.q.hv.1,ge8]
     ·rcases extra with ⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·rcases extraJ with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0,_⟩|⟨q3,j7⟩
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[f6,high.eq,high.w2,j8,lm,h.q.he.1,g0x0,h.bi,cm,h.q.hv.1,j3,ut,h.q.hL,wax1,q7,j7,bzero,ge8]
     ·rcases h.vCases with q5|⟨q5,q7,j9,f2,f7,g7⟩
      ·rcases extra with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0,_⟩|⟨q3,j7⟩
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·rcases extraJ with ⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6⟩|⟨q0,j1⟩|⟨q0,j1,j6,j5⟩|⟨q0,j1,j6⟩|⟨q0,j1,j6,_⟩|⟨q0,j1⟩
        ·linarith only[q0,ge8]
        ·linarith only[q0,ge8]
        ·linarith only[q0,ge8]
        ·linarith only[q0,ge8]
        ·linarith only[q0,ge8]
        ·linarith only[q0,ge8]
        ·linarith only[q0,ge8]
        ·linarith only[f6,h.q.he.2,cm,h.q.ha,g0x0,h.bi,lm,j8,q5,j3,ut,h.q.hL,wax1,j7,high.eq,j1,bzero,ge8]
      ·linarith only[high.w2,f4,h.q.hi,h.q.he.2,q5,q7]
     ·rcases extra with ⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·rcases extraJ with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0,_⟩|⟨q3,j7⟩
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[f6,lm,h.q.he.1,high.eq,j8,g0x0,h.bi,h.q.hv.1,cm,j3,ut,h.q.hL,wax1,q7,ie,j7,bzero,ge8]
     ·rcases extra with ⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9⟩|⟨q5,q7⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9⟩|⟨q5,q7,j9,_⟩|⟨q5,q7⟩
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·rcases extraJ with ⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0⟩|⟨q3,j7⟩|⟨q3,j7,f0,f5⟩|⟨q3,j7,f0⟩|⟨q3,j7,f0,_⟩|⟨q3,j7⟩
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[q3,ge8]
       ·linarith only[f6,h.q.hv.1,cm,j8,h.q.he.1,g0x0,h.bi,high.eq,lm,j3,ut,h.q.hL,wax1,q7,ie,j7,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with j3|⟨j3,j8⟩|j3
   ·linarith only[av,high.eq,la,g0x1,h.q.hi,j3,h.b0,h.q.he.1,h.so,h.pay.pos,bone,h.q.hv.1,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,la,h.b0,h.pay.pos,g0x0,h.q.he.1,bone,h.q.hv.1,j8,y,y2,y3,bzero,j3]
   ·rcases h.mains60 high with ⟨q5,q7⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9,f2⟩|⟨q5,q7,j9,f2,f7⟩|⟨q5,q7,j9,f2,f7⟩
    ·linarith only[q7,g0x1,h.q.hv.1,q5,h.q.he.2,lm,high.w2,h.bi,ie,g0x0,bone,av,h.q.hL,y,y2,y3,high.eq,j3]
    ·linarith only[f2,h.q.he.1,h.q.hv.1,g0x1,lm,high.eq,q7,h.bi,g0x0,q5,ut,h.q.hL,y,y2,high.w2,y3,bzero,j3]
    ·linarith only[f2,g0x1,g0x0,high.w5,high.w2,h.q.hv.2,h.bi,h.q.he.2,ut,uv,q5,h.q.hL,y,y2,high.eq,y3,bzero,j3]
    ·linarith only[f2,lm,h.q.hv.1,high.eq,q7,g0x0,h.bi,g0x1,ie,h.q.he.1,q5,ut,h.q.hL,y,y2,y3,bzero,j3]
    ·linarith only[f2,g0x1,h.q.he.1,q7,ie,high.eq,g0x0,h.bi,h.q.hv.1,lm,q5,ut,h.q.hL,y,y2,y3,bzero,j3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with j3|⟨j3,j8,f4⟩|j3
   ·linarith only[av,g0x1,la,j3,h.q.hi,high.eq,h.b0,h.q.he.1,h.so,h.pay.pos,bone,h.q.hv.1,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.pay.pos,g0x1,h.q.hi,av,la,high.eq,h.q.hv.1,h.b0,h.q.he.1,g0x0,bone,h.so,j8,y,y2,y3,bzero,j3]
   ·linarith only[j3,g0x0,h.q.he.2,lm,ie,high.eq,h.pay.floor,h.bi,h.q.hv.1,cm,high.w2,av,bone,h.q.hL,y,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,lm,h.bi,h.q.hi,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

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
theorem wideB128z:JRulesB72 .z .psi 128 ⟨65139127259904,60180629249280,-70167762608896,12036975405080,44974684268520,-57011659673600,-12314768872680,0,3794333761590,84220738755840,1326638673920,-13604539541120,-22397936172735,0,1153437931395,834090361810,610790645565⟩ 1246320281475 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[Zero,JSpec72,zSpec72] at jetCost
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q5,j8,f8,g0⟩|⟨q5,j8⟩|⟨q5,j8⟩|⟨q5,j8⟩|⟨q5,j8⟩
  ·rcases mix with ⟨q3,q9,j7,j9⟩|⟨q3,q9,j7,j9,f7⟩|⟨q3,q9⟩|⟨q3,q9,j7⟩|⟨q3,q9⟩|⟨q3,q9,j7⟩|⟨q3,q9,j7⟩|⟨q3,q9⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·linarith only[q5,ue,h.q.hi,h.q.hv.1,erz,h.q.hc,h.bi,ezr,h.pay.pos,q1,j8,f8,g0,j9,bzero]
    ·linarith only[q5,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,j8,f8,g0,j9,q1]
   ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·linarith only[q5,ue,h.q.hi,h.q.hv.1,erz,h.q.hc,h.bi,ezr,h.pay.pos,q1,j8,f8,g0,f7,bzero]
    ·linarith only[q5,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,q1,j8,f8,g0,f7]
   ·linarith only[q5,q3]
   ·linarith only[q5,q3]
   ·linarith only[q5,q3]
   ·linarith only[q5,q3]
   ·linarith only[q5,q3]
   ·linarith only[q5,q3]
  ·rcases mix with ⟨q3,q9,j7,j9⟩|⟨q3,q9,j7,j9,f7⟩|⟨q3,q9⟩|⟨q3,q9,j7⟩|⟨q3,q9⟩|⟨q3,q9,j7⟩|⟨q3,q9,j7⟩|⟨q3,q9⟩
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·rcases h.noGPay with q1|⟨q1,q6⟩|q1
    ·linarith only[hz.hw,h.q.he.1,az,q1,h.b0,h.q.hv.1,h.q.hv.2,h.so,q5]
    ·linarith only[q6,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,ezr,h.q.hL,h.q.hX,j8,q9,h.pay.floor,q5]
    ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j5,f0⟩|⟨q0,q7,j5,f0⟩|⟨q0,q7,j5,f0⟩|⟨q0,q7,j5,f0⟩|⟨q0,q7,j5,f0⟩
     ·linarith only[q7,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,h.q.hL,h.q.hX,j8,q9,ezr,q1,q5]
     ·linarith only[q1,h.limit,ez,ezr,q0,h.q.hc,h.bi,q7,un,re,h.q.hL,h.q.hX,j8,q9,h.q.hi,bzero,q5]
     ·linarith only[f0,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,q0,ut,h.q.hL,h.q.hX,j8,q9,h.q.hr,bzero,q5]
     ·linarith only[f0,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,q0,un,re,h.q.hL,h.q.hX,j8,q9,h.limit,bzero,q5]
     ·linarith only[f0,h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,j5,ez,q0,ut,h.q.hL,h.q.hX,j8,q9,h.q.hr,bzero,q5]
     ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
      ·linarith only[q2,q0]
      ·linarith only[q2,q7]
      ·linarith only[h.limit,h.q.hv.1,ez,h.q.hc,h.bi,h.q.hr,q2,erz,q0,ut,h.q.hL,h.q.hX,j8,q9,h.q.he.1,bzero,q5]
      ·linarith only[j0,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.limit,ezr,q0,h.q.hv.1,h.q.hL,h.q.hX,j8,q9,h.q.hv.2,bzero,q5]
      ·linarith only[f0,q2,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,q0,ut,h.q.hL,h.q.hX,j8,q9,h.q.hv.2,bzero,q5]
      ·linarith only[q2,h.q.hv.2,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.limit,q0,ut,h.q.hL,h.q.hX,j8,q9,h.q.hv.1,bzero,q5]
      ·linarith only[q2,h.q.hv.2,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.limit,q0,ut,h.q.hL,h.q.hX,j8,q9,h.q.hv.1,bzero,q5]
     ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
      ·linarith only[q2,q0]
      ·linarith only[q2,q7]
      ·linarith only[h.limit,h.q.hv.1,ez,h.q.hc,h.bi,h.q.hr,q2,erz,q0,ut,h.q.hL,h.q.hX,j8,q9,h.q.he.1,bzero,q5]
      ·linarith only[h.q.hv.2,j0,h.limit,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,q0,h.q.hv.1,h.q.hL,h.q.hX,j8,q9,bzero,q5]
      ·linarith only[f0,q2,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,q0,ut,h.q.hL,h.q.hX,j8,q9,h.q.hv.2,bzero,q5]
      ·linarith only[q2,h.q.hr,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.limit,q0,ut,h.q.hL,h.q.hX,j8,q9,h.q.hv.2,bzero,q5]
      ·linarith only[q2,h.q.hr,h.q.hv.2,hz.hw,h.q.hc,h.bi,erz,h.limit,q0,ut,h.q.hL,h.q.hX,j8,q9,h.q.hv.1,bzero,q5]
   ·linarith only[hz.hw,ez,ezr,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,um,bone,rb,h.q.hL,h.q.hX,j8,j7,bzero,q5]
   ·linarith only[q5,q3]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q5,q3]
  ·rcases h.noGPay with q3|⟨q3,q9⟩|q3
   ·linarith only[h.so,hz.hw,h.q.he.1,az,q3,h.b0,h.q.hv.1,h.q.hv.2,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q3,q1]
    ·rcases mix with ⟨q0,q7,j5,f0⟩|⟨q0,q7,j5,f0,f5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q9,hz.hw,h.q.hr,az,q3,h.q.hc,bone,erz,q6,h.q.hv.1,av,h.q.hL,h.q.hX,j8,q7,h.bi,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j2,f1⟩|⟨q1,q6,j2,f1⟩|⟨q1,q6,j2,f1⟩|⟨q1,q6,j2,f1⟩|⟨q1,q6,j2,f1⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6,f9⟩|⟨q2,j0⟩|⟨q2,j0,j3⟩|⟨q2,j0⟩|⟨q2,j0,j3⟩|⟨q2,j0,j3⟩|⟨q2,j0⟩
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q6,hz.hw,bone,az,av,h.q.hc,h.bi,q7,erz,q1,h.q.hr,h.q.hL,h.q.hX,j8,j0,h.q.hv.1,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
    ·rcases mix with ⟨q0,q7,j5,f0⟩|⟨q0,q7,j5,f0,f5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q3,h.limit,ez,ezr,q1,h.q.hc,h.bi,q6,un,re,h.q.hL,h.q.hX,j8,q7,h.q.hi,bzero,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
    ·rcases mix with ⟨q0,q7,j5,f0⟩|⟨q0,q7,j5,f0,f5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[f1,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,q1,ut,h.q.hL,h.q.hX,j8,q7,h.q.hr,bzero,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
    ·rcases mix with ⟨q0,q7,j5,f0⟩|⟨q0,q7,j5,f0,f5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[f1,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,q1,un,re,h.q.hL,h.q.hX,j8,q7,h.limit,bzero,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
    ·rcases mix with ⟨q0,q7,j5,f0⟩|⟨q0,q7,j5,f0,f5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[f1,h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,j2,ez,q1,ut,h.q.hL,h.q.hX,j8,q7,h.q.hr,bzero,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
    ·rcases mix with ⟨q0,q7,j5,f0⟩|⟨q0,q7,j5,f0,f5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[f1,q3,ez,h.q.hi,h.q.hc,h.bi,ezr,q1,un,re,h.q.hL,h.q.hX,j8,q7,h.limit,bzero,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
    ·rcases mix with ⟨q0,q7,j5,f0⟩|⟨q0,q7,j5,f0,f5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[f1,q3,ez,h.q.hi,h.q.hc,h.bi,ezr,q1,un,re,h.q.hL,h.q.hX,j8,q7,h.limit,bzero,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
  ·rcases h.noGPay with q3|⟨q3,q9⟩|q3
   ·linarith only[h.so,hz.hw,h.q.he.1,az,q3,h.b0,h.q.hv.1,h.q.hv.2,q5]
   ·rcases h.cash67 with q1|⟨q1,q6⟩
    ·linarith only[q3,q1]
    ·rcases mix with ⟨q0,q7,j5,f0⟩|⟨q0,q7,j5,f0,f5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q9,hz.hw,h.q.hr,az,q3,h.q.hc,h.bi,bone,q6,h.q.hv.1,av,h.q.hL,h.q.hX,j8,q7,erz,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j2,f1⟩|⟨q1,q6,j2,f1⟩|⟨q1,q6,j2,f1⟩|⟨q1,q6,j2,f1⟩|⟨q1,q6,j2,f1⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·linarith only[q1,q0]
     ·rcases mix with ⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6,f9⟩|⟨q2,j0⟩|⟨q2,j0,j3⟩|⟨q2,j0⟩|⟨q2,j0,j3⟩|⟨q2,j0,j3⟩|⟨q2,j0⟩
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q6,hz.hw,q1,az,h.q.hv.1,h.q.hc,h.bi,q7,erz,h.q.hr,av,h.q.hL,h.q.hX,j8,j0,bone,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
      ·linarith only[q2,q5]
    ·rcases mix with ⟨q0,q7,j5,f0⟩|⟨q0,q7,j5,f0,f5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q3,h.limit,ez,ezr,q1,h.q.hc,h.bi,q6,un,re,h.q.hL,h.q.hX,j8,q7,h.q.hi,bzero,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
    ·rcases mix with ⟨q0,q7,j5,f0⟩|⟨q0,q7,j5,f0,f5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[f1,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,q1,ut,h.q.hL,h.q.hX,j8,q7,h.q.hr,bzero,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
    ·rcases mix with ⟨q0,q7,j5,f0⟩|⟨q0,q7,j5,f0,f5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[f1,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,q1,un,re,h.q.hL,h.q.hX,j8,q7,h.limit,bzero,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
    ·rcases mix with ⟨q0,q7,j5,f0⟩|⟨q0,q7,j5,f0,f5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[f1,h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,j2,ez,q1,ut,h.q.hL,h.q.hX,j8,q7,h.q.hr,bzero,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
    ·rcases mix with ⟨q0,q7,j5,f0⟩|⟨q0,q7,j5,f0,f5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[f1,q3,ez,h.q.hi,h.q.hc,h.bi,ezr,q1,un,re,h.q.hL,h.q.hX,j8,q7,h.limit,bzero,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
    ·rcases mix with ⟨q0,q7,j5,f0⟩|⟨q0,q7,j5,f0,f5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[f1,q3,ez,h.q.hi,h.q.hc,h.bi,ezr,q1,un,re,h.q.hL,h.q.hX,j8,q7,h.limit,bzero,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
     ·linarith only[q0,q5]
  ·rcases mix with ⟨q3,q9,j7,j9⟩|⟨q3,q9,j7,j9,f7⟩|⟨q3,q9⟩|⟨q3,q9,j7⟩|⟨q3,q9⟩|⟨q3,q9,j7⟩|⟨q3,q9,j7⟩|⟨q3,q9⟩
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q3,q5]
   ·linarith only[q5,q3]
   ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,q9,j8,j7,kz,bzero,q5]
   ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,h.q.hX,j8,j7,kz,bzero,q5]
   ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,h.q.hX,j8,q9,kz,bzero,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,j8⟩|⟨q5,j8⟩|⟨q5,j8,f8⟩|⟨q5,j8,f8⟩|⟨q5,j8⟩
  ·rcases hf with q3|q3
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[h.q.hi,q3,ie,h.q.he.2,h.q.hc,h.bi,uk,h.pay.pos,bone,h.q.hL,h.q.hX,j8,q6,uv,bzero,hg]
    ·linarith only[q1,ie,h.q.hi,h.q.hc,h.b0,h.q.he.1,q3,h.pay.pos,uv,bone,h.q.hL,h.q.hX,j8,j2,h.so,bzero,hg]
    ·linarith only[q5,q1]
    ·linarith only[q5,q1]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q5,q3,h.q.hi,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.pay.pos,av,bone,h.q.hL,h.q.hX,j8,q6,bzero,hg]
    ·linarith only[h.so,q5,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,q3,h.pay.pos,bone,un,h.q.hL,h.q.hX,j8,j2,bzero,hg]
    ·linarith only[q5,q1]
    ·linarith only[q5,q1]
  ·rcases hf with q3|q3
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·linarith only[q5,h.q.hi,h.q.he.1,h.q.hc,h.b0,ie,q3,h.pay.pos,uv,bone,h.q.hL,h.q.hX,j8,j2,h.so,bzero,hg]
    ·linarith only[q5,q1]
    ·linarith only[q5,q1]
   ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
    ·linarith only[q5,q1]
    ·linarith only[h.so,q5,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,q3,h.pay.pos,bone,un,h.q.hL,h.q.hX,j8,j2,bzero,hg]
    ·linarith only[q5,q1]
    ·linarith only[q5,q1]
  ·rcases costs53 mix hp with ⟨q3,q9⟩|⟨q3,q9,j7⟩|⟨q3,q9,j7⟩|⟨q3,q9⟩
   ·linarith only[q3,q5]
   ·linarith only[q9,q5]
   ·linarith only[h.pay.pos,h.so,ie,her,gr,h.b0,h.q.hc,h.q.he.1,h.q.hi,bone,q9,h.q.hX,f8,j7,um,bzero,q5]
   ·linarith only[hw,h.pay.floor,ie,her,gr,h.bi,av,cm,h.q.hi,uv,bone,h.q.hL,h.q.hX,f8,q9,h.q.he.2,bzero,q3]
  ·rcases costs53 mix hp with ⟨q3,q9⟩|⟨q3,q9,j7⟩|⟨q3,q9,j7⟩|⟨q3,q9⟩
   ·linarith only[q3,q5]
   ·linarith only[q9,q5]
   ·linarith only[q3,q5]
   ·linarith only[hw,h.pay.floor,ie,av,her,gr,h.bi,bone,cm,uv,h.q.hi,h.q.hL,h.q.hX,f8,q9,h.q.he.2,bzero,q5]
  ·rcases costs53 mix hp with ⟨q3,q9⟩|⟨q3,q9,j7⟩|⟨q3,q9,j7⟩|⟨q3,q9⟩
   ·linarith only[q3,q5]
   ·linarith only[q9,q5]
   ·linarith only[q3,q5]
   ·linarith only[hw,h.pay.floor,ie,av,her,gr,h.bi,uv,cm,h.q.hi,bone,h.q.hL,h.q.hX,j8,q9,h.q.he.2,bzero,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g8:=h.pay.pos;have g9:=h.q.he.1;have y1:=h.q.hv.1;have y5:=h.q.hc;have y8:=h.q.hi;have y9:=h.q.hr;have o0:=h.q.ha;have o5:=h.b0;have o6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=y9;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[JSpec72,zSpec72] at eqn3
   have jlz : L<0 ∨ (2*128≤L ∧ L<4*128) ∨ 6*128≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with q3|q3
    ·rcases nu2 with q1|q1
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q2,j0⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3⟩
       ·linarith only[hk,g9,o6,o0,q3,y5,o5,y8,y1,g8,av,bone,wax0,hX,wax1,j0,lmu3,q0,bzero,hg]
       ·linarith only[hk,g9,o6,o0,y5,o5,y8,y1,g8,av,bone,hg,j3,wax1,j6,wax0,q0,bzero,j0]
       ·linarith only[hk,g9,o6,o0,j3,y5,o5,y8,y1,g8,av,bone,hg,wax1,j6,wax0,q0,bzero,j0]
       ·linarith only[hk,g9,o6,o0,y5,o5,y8,y1,g8,av,bone,j0,hg,wax1,q2,wax0,q0,bzero,j3]
      ·rcases eqn2 with ⟨q2,j0⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3⟩
       ·linarith only[hk,y8,q0,y5,o5,uv,ie,lmu,bone,wax0,hX,wax1,j0,g8,o6,g9,bzero,hg]
       ·linarith only[hk,y8,q0,y5,o5,uv,ie,wax0,bone,hg,j3,wax1,j6,g8,o6,g9,bzero,j0]
       ·linarith only[hk,y8,q0,j3,y5,o5,uv,ie,wax0,bone,hg,wax1,j6,g8,o6,g9,bzero,j0]
       ·linarith only[hk,y8,q0,y5,o5,uv,ie,wax0,bone,j0,hg,wax1,q2,g8,o6,g9,bzero,j3]
     ·rcases nu with q0|q0
      ·rcases jlz with q2|⟨q2,j0⟩|q2
       ·linarith only[hL,q2]
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[hk,y8,q1,y5,o5,uv,ie,q4,bone,hg,hX,wax1,q8,g8,o6,g9,bzero,q2]
        ·linarith only[o6,hk,o0,y5,o5,g9,y1,y8,bone,hg,j1,wax1,j4,wax0,g8,av,q0,bzero,q2]
        ·linarith only[o6,hk,o0,j1,y5,o5,g9,y1,y8,bone,hg,wax1,j4,wax0,g8,av,q0,bzero,q2]
        ·linarith only[j0,q4]
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[hk,y8,q1,y5,o5,uv,ie,q4,bone,hg,hX,wax1,q8,g8,o6,g9,bzero,q2]
        ·linarith only[o6,hk,o0,y5,o5,g9,y1,y8,bone,hg,j1,wax1,j4,wax0,g8,av,q0,bzero,q2]
        ·linarith only[o6,hk,o0,j1,y5,o5,g9,y1,y8,bone,hg,wax1,j4,wax0,g8,av,q0,bzero,q2]
        ·linarith only[o6,hk,o0,y5,o5,g9,y1,y8,bone,j1,hg,wax1,q8,wax0,g8,av,q0,bzero,q2]
      ·rcases eqn2 with ⟨q2,j0⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3⟩
       ·linarith only[hk,y8,q1,y5,o5,uv,ie,lmu2,bone,wax0,hX,wax1,j0,g8,q0,o6,g9,bzero,hg]
       ·linarith only[hk,y8,y5,o5,uv,ie,wax0,bone,hg,j3,wax1,j6,g8,q0,o6,g9,bzero,j0]
       ·linarith only[hk,y8,j3,y5,o5,uv,ie,wax0,bone,hg,wax1,j6,g8,q0,o6,g9,bzero,j0]
       ·linarith only[hk,y8,y5,o5,uv,ie,wax0,bone,j0,hg,wax1,q2,g8,q0,o6,g9,bzero,j3]
    ·rcases nearDiv53 nuq3 with q1|⟨q1,q6⟩
     ·rcases nu2 with q0|q0
      ·rcases nu with q2|q2
       ·rcases jlz with q4|⟨q4,q8⟩|q4
        ·linarith only[hL,q4]
        ·rcases eqn2 with ⟨f2,f3⟩|⟨f2,f3,f4,f6⟩|⟨f2,f3,f4,f6⟩|⟨f2,f3,f4⟩
         ·linarith only[o6,hk,q3,o0,y5,o5,g9,y1,y8,bone,hg,xmu3,wax1,f3,wax0,q2,av,g8,bzero,q4]
         ·linarith only[o6,hk,o0,y5,o5,g9,y1,y8,bone,hg,f4,wax1,f6,wax0,q2,av,g8,bzero,q4]
         ·linarith only[o6,hk,o0,f4,y5,o5,g9,y1,y8,bone,hg,wax1,f6,wax0,q2,av,g8,bzero,q4]
         ·linarith only[q8,f2]
        ·rcases eqn2 with ⟨f2,f3⟩|⟨f2,f3,f4,f6⟩|⟨f2,f3,f4,f6⟩|⟨f2,f3,f4⟩
         ·linarith only[o6,hk,q3,o0,y5,o5,g9,y1,y8,bone,hg,xmu3,wax1,f3,wax0,q2,av,g8,bzero,q4]
         ·linarith only[o6,hk,o0,y5,o5,g9,y1,y8,bone,hg,f4,wax1,f6,wax0,q2,av,g8,bzero,q4]
         ·linarith only[o6,hk,o0,f4,y5,o5,g9,y1,y8,bone,hg,wax1,f6,wax0,q2,av,g8,bzero,q4]
         ·linarith only[o6,hk,o0,y5,o5,g9,y1,y8,bone,f4,hg,wax1,f3,wax0,q2,av,g8,bzero,q4]
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[hk,y8,q3,y5,o5,uv,ie,lmu3,bone,wax0,hX,wax1,q8,g8,g9,o6,q2,bzero,hg]
        ·linarith only[hk,y8,y5,o5,uv,ie,wax0,bone,hg,j1,wax1,j4,g8,g9,o6,q2,bzero,q8]
        ·linarith only[hk,y8,j1,y5,o5,uv,ie,wax0,bone,hg,wax1,j4,g8,g9,o6,q2,bzero,q8]
        ·linarith only[hk,y8,y5,o5,uv,ie,wax0,bone,q8,hg,wax1,q4,g8,g9,o6,q2,bzero,j1]
      ·rcases nu with q2|q2
       ·rcases jlz with q4|⟨q4,q8⟩|q4
        ·linarith only[hL,q4]
        ·rcases eqn2 with ⟨f2,f3⟩|⟨f2,f3,f4,f6⟩|⟨f2,f3,f4,f6⟩|⟨f2,f3,f4⟩
         ·linarith only[hk,y8,y5,o5,uv,ie,f2,bone,hg,hX,wax1,f3,g9,g8,o6,q0,bzero,q4]
         ·linarith only[o6,hk,o0,q2,y5,o5,g9,y1,y8,bone,hg,f4,wax1,f6,wax0,g8,av,bzero,q4]
         ·linarith only[o6,hk,o0,f4,y5,o5,g9,y1,y8,bone,hg,q2,wax1,f6,wax0,g8,av,bzero,q4]
         ·linarith only[q8,f2]
        ·rcases eqn2 with ⟨f2,f3⟩|⟨f2,f3,f4,f6⟩|⟨f2,f3,f4,f6⟩|⟨f2,f3,f4⟩
         ·linarith only[hk,y8,y5,o5,uv,ie,f2,bone,hg,hX,wax1,f3,g9,g8,o6,q0,bzero,q4]
         ·linarith only[o6,hk,o0,q2,y5,o5,g9,y1,y8,bone,hg,f4,wax1,f6,wax0,g8,av,bzero,q4]
         ·linarith only[o6,hk,o0,f4,y5,o5,g9,y1,y8,bone,hg,q2,wax1,f6,wax0,g8,av,bzero,q4]
         ·linarith only[o6,hk,o0,q2,y5,o5,g9,y1,y8,bone,f4,hg,wax1,f3,wax0,g8,av,bzero,q4]
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[hk,y8,q3,y5,o5,g9,ie,g8,uv,bone,wax0,hX,wax1,q8,lmu3,q2,o6,bzero,hg]
        ·linarith only[hk,y8,y5,o5,g9,ie,g8,uv,bone,hg,j1,wax1,j4,wax0,q2,o6,bzero,q8]
        ·linarith only[hk,y8,j1,y5,o5,g9,ie,g8,uv,bone,hg,wax1,j4,wax0,q2,o6,bzero,q8]
        ·linarith only[hk,y8,y5,o5,g9,ie,g8,uv,bone,q8,hg,wax1,q4,wax0,q2,o6,bzero,j1]
     ·rcases nu2 with q0|q0
      ·rcases nu with q2|q2
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[q1,g9,o6,o0,y5,o5,xmu3,y1,g8,av,bone,q6,y8,wax1,q8,wax0,q2,hk,bzero,hg]
        ·linarith only[q6,g9,q1,o0,y5,o5,xmu3,y1,g8,av,bone,hg,y8,wax1,j4,wax0,q2,hk,bzero,o6]
        ·linarith only[q6,g9,q1,o0,y1,y5,o5,y8,xmu3,g8,av,bone,hg,wax1,j4,wax0,q2,hk,bzero,o6]
        ·linarith only[g9,o6,o0,y5,o5,y8,y1,g8,av,bone,q8,hg,wax1,q4,wax0,q2,hk,bzero,j1]
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[q1,y8,q2,y5,o5,xmu3,ie,wax0,bone,q6,uv,wax1,q8,g8,g9,o6,hk,bzero,hg]
        ·linarith only[q6,y8,q2,y5,o5,xmu3,q1,wax0,bone,hg,uv,wax1,j4,g8,g9,o6,hk,bzero,ie]
        ·linarith only[xmu3,q6,y8,q2,y5,o5,uv,q1,wax0,bone,hg,wax1,j4,g8,g9,o6,hk,bzero,ie]
        ·linarith only[y8,q2,y5,o5,uv,ie,wax0,bone,q8,hg,wax1,q4,g8,g9,o6,hk,bzero,j1]
      ·rcases nu with q2|q2
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[q1,y8,q0,y5,o5,xmu3,ie,q4,bone,q6,uv,wax1,q8,g9,g8,o6,hk,bzero,hg]
        ·linarith only[o6,q6,o0,q2,y5,o5,xmu3,q1,y8,bone,hg,g9,wax1,j4,wax0,g8,av,hk,bzero,y1]
        ·linarith only[xmu3,q6,o0,o6,y5,o5,g9,q1,y8,bone,hg,q2,wax1,j4,wax0,g8,av,hk,bzero,y1]
        ·linarith only[o6,o0,q2,y5,o5,g9,y1,y8,bone,q8,hg,wax1,q4,wax0,g8,av,hk,bzero,j1]
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[q1,y8,hk,y5,o5,g9,xmu3,g8,uv,bone,q6,ie,wax1,q8,wax0,q2,o6,bzero,hg]
        ·linarith only[q6,y8,q1,y5,o5,g9,xmu3,g8,uv,bone,hg,ie,wax1,j4,wax0,q2,o6,bzero,hk]
        ·linarith only[q6,y8,ie,y5,o5,g9,xmu3,g8,uv,bone,hg,q1,wax1,j4,wax0,q2,o6,bzero,hk]
        ·linarith only[y8,hk,y5,o5,g9,ie,g8,uv,bone,q8,hg,wax1,q4,wax0,q2,o6,bzero,j1]
   ·rcases nu3 with q3|q3
    ·rcases nu2 with q1|q1
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q2,j0⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3⟩
       ·linarith only[hk,g9,o6,o0,y5,o5,y8,y1,g8,av,bone,wax3,wax2,hg,j0,q2,q1,bzero,wax1]
       ·linarith only[hk,g9,o6,o0,q3,y5,o5,y8,y1,g8,av,bone,wax3,wax0,hg,j6,xmu3,q0,bzero,wax1]
       ·linarith only[hk,g9,o6,o0,j3,y5,o5,y8,y1,g8,av,bone,wax3,hg,j6,wax0,q0,bzero,wax1]
       ·linarith only[hk,g9,o6,o0,y5,o5,y8,y1,g8,av,bone,j0,wax3,hg,q2,wax0,q0,bzero,j3]
      ·rcases eqn2 with ⟨q2,j0⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3⟩
       ·linarith only[o6,hk,o0,y5,o5,g9,y1,y8,bone,wax3,wax2,hg,j0,g8,q2,av,q1,bzero,wax1]
       ·linarith only[o6,hk,g9,q0,y5,o5,uv,ie,y8,bone,wax3,wax0,hg,j6,g8,xmu,bzero,wax1]
       ·linarith only[o6,hk,g9,q0,j3,y5,o5,uv,ie,y8,bone,wax3,hg,j6,g8,wax0,bzero,wax1]
       ·linarith only[o6,hk,g9,q0,y5,o5,uv,ie,y8,bone,j0,wax3,hg,q2,g8,wax0,bzero,j3]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q2,j0⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3⟩
       ·linarith only[hk,y8,q1,y5,o5,uv,ie,q2,bone,wax3,wax2,hg,j0,g8,o6,g9,bzero,wax1]
       ·linarith only[o6,hk,g9,q1,y5,o5,uv,ie,y8,bone,wax3,q2,hg,j6,xmu2,g8,bzero,wax1]
       ·linarith only[o6,hk,o0,j3,y5,o5,g9,y1,y8,bone,wax3,hg,j6,wax0,g8,av,q0,bzero,wax1]
       ·linarith only[o6,hk,o0,y5,o5,g9,y1,y8,bone,j0,wax3,hg,q2,wax0,g8,av,q0,bzero,j3]
      ·rcases eqn2 with ⟨q2,j0⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3⟩
       ·linarith only[hk,y8,q1,y5,o5,uv,ie,q2,bone,wax3,wax2,hg,j0,g8,o6,g9,bzero,wax1]
       ·linarith only[o6,hk,g9,q1,y5,o5,uv,ie,y8,bone,wax3,wax0,hg,j6,g8,q0,xmu2,bzero,wax1]
       ·linarith only[o6,hk,g9,j3,y5,o5,uv,ie,y8,bone,wax3,hg,j6,g8,q0,wax0,bzero,wax1]
       ·linarith only[o6,hk,g9,y5,o5,uv,ie,y8,bone,j0,wax3,hg,q2,g8,q0,wax0,bzero,j3]
    ·rcases nearDiv53 nuq3 with q1|⟨q1,q6⟩
     ·rcases nu2 with q0|q0
      ·rcases nu with q2|q2
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[o6,hk,o0,q0,y5,o5,g9,y1,y8,bone,wax3,wax2,hg,q8,q4,av,g8,bzero,wax1]
        ·linarith only[o6,hk,q3,o0,y5,o5,g9,y1,y8,bone,wax3,wax0,hg,j4,xmu3,q2,av,g8,bzero,wax1]
        ·linarith only[o6,hk,o0,j1,y5,o5,g9,y1,y8,bone,wax3,hg,j4,wax0,q2,av,g8,bzero,wax1]
        ·linarith only[o6,hk,o0,y5,o5,g9,y1,y8,bone,q8,wax3,hg,q4,wax0,q2,av,g8,bzero,j1]
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[o6,hk,o0,q0,y5,o5,g9,y1,y8,bone,wax3,wax2,hg,q8,g8,q4,av,bzero,wax1]
        ·linarith only[o6,hk,g9,q3,y5,o5,uv,ie,y8,bone,wax3,wax0,hg,j4,g8,xmu3,q2,bzero,wax1]
        ·linarith only[o6,hk,g9,j1,y5,o5,uv,ie,y8,bone,wax3,hg,j4,g8,wax0,q2,bzero,wax1]
        ·linarith only[o6,hk,g9,y5,o5,uv,ie,y8,bone,q8,wax3,hg,q4,g8,wax0,q2,bzero,j1]
      ·rcases nu with q2|q2
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[hk,y8,y5,o5,uv,ie,q4,bone,wax3,wax2,hg,q8,g9,g8,o6,q0,bzero,wax1]
        ·linarith only[o6,hk,g9,q3,y5,o5,uv,ie,y8,bone,wax3,q4,hg,j4,xmu3,g8,q0,bzero,wax1]
        ·linarith only[o6,hk,o0,j1,y5,o5,g9,y1,y8,bone,wax3,q2,hg,j4,wax0,g8,av,bzero,wax1]
        ·linarith only[o6,hk,o0,q2,y5,o5,g9,y1,y8,bone,q8,wax3,hg,q4,wax0,g8,av,bzero,j1]
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[hk,y8,y5,o5,g9,ie,g8,uv,bone,wax3,wax2,hg,q8,q4,o6,q0,bzero,wax1]
        ·linarith only[hk,y8,q3,y5,o5,g9,ie,g8,uv,bone,wax3,wax0,hg,j4,xmu3,q2,o6,bzero,wax1]
        ·linarith only[hk,y8,j1,y5,o5,g9,ie,g8,uv,bone,wax3,hg,j4,wax0,q2,o6,bzero,wax1]
        ·linarith only[hk,y8,y5,o5,g9,ie,g8,uv,bone,q8,wax3,hg,q4,wax0,q2,o6,bzero,j1]
     ·rcases nu2 with q0|q0
      ·rcases nu with q2|q2
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[q6,g9,q1,o0,q0,y5,o5,xmu3,y1,g8,av,bone,wax3,y8,hg,q8,q4,hk,bzero,o6]
        ·linarith only[q6,g9,q1,o0,y5,o5,xmu3,y1,g8,av,bone,wax3,y8,hg,j4,wax0,q2,hk,bzero,o6]
        ·linarith only[q6,g9,q1,o0,y1,y5,o5,y8,xmu3,g8,av,bone,wax3,hg,j4,wax0,q2,hk,bzero,o6]
        ·linarith only[g9,o6,o0,y5,o5,y8,y1,g8,av,bone,q8,wax3,hg,q4,wax0,q2,hk,bzero,j1]
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[o6,q6,o0,q0,y5,o5,xmu3,q1,y8,bone,wax3,g9,hg,q8,g8,q4,av,hk,bzero,y1]
        ·linarith only[o6,q6,g9,q2,y5,o5,xmu3,q1,y8,bone,wax3,uv,hg,j4,g8,wax0,hk,bzero,ie]
        ·linarith only[xmu3,q6,g9,q2,o6,y5,o5,uv,q1,y8,bone,wax3,hg,j4,g8,wax0,hk,bzero,ie]
        ·linarith only[o6,g9,q2,y5,o5,uv,ie,y8,bone,q8,wax3,hg,q4,g8,wax0,hk,bzero,j1]
      ·rcases nu with q2|q2
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[q6,y8,q0,y5,o5,xmu3,q1,q4,bone,wax3,uv,hg,q8,g9,g8,o6,hk,bzero,ie]
        ·linarith only[o6,q6,g9,q0,y5,o5,xmu3,q1,y8,bone,wax3,uv,hg,j4,q4,g8,hk,bzero,ie]
        ·linarith only[xmu3,q6,o0,o6,y5,o5,g9,q1,y8,bone,wax3,q2,hg,j4,wax0,g8,av,hk,bzero,y1]
        ·linarith only[o6,o0,q2,y5,o5,g9,y1,y8,bone,q8,wax3,hg,q4,wax0,g8,av,hk,bzero,j1]
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[q6,y8,hk,y5,o5,g9,xmu3,g8,uv,bone,wax3,ie,hg,q8,q1,o6,q0,bzero,q4]
        ·linarith only[q6,y8,hk,y5,o5,g9,ie,g8,uv,bone,wax3,wax0,hg,j4,q1,q2,o6,bzero,xmu3]
        ·linarith only[q6,y8,ie,y5,o5,g9,xmu3,g8,uv,bone,wax3,hk,hg,j4,q1,q2,o6,bzero,wax0]
        ·linarith only[y8,hk,y5,o5,g9,ie,g8,uv,bone,q8,wax3,hg,q4,wax0,q2,o6,bzero,j1]
   ·rcases nu3 with q3|q3
    ·rcases nu2 with q1|q1
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q2,j0⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3⟩
       ·linarith only[hk,g9,o6,o0,wax2,y5,o5,y8,y1,g8,av,bone,hg,wax1,j0,q2,q1,bzero,wax3]
       ·linarith only[hk,g9,o6,o0,wax2,y5,o5,y8,y1,g8,av,bone,hg,wax1,j6,q2,q1,bzero,wax3]
       ·linarith only[hk,g9,o6,o0,wax0,y5,o5,y8,y1,g8,av,bone,hg,q3,xmu3,j6,lmu3,q0,bzero,wax3]
       ·linarith only[hk,g9,o6,o0,y5,o5,y8,y1,g8,av,bone,j0,hg,j3,q2,wax0,q0,bzero,wax3]
      ·rcases eqn2 with ⟨q2,j0⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3⟩
       ·linarith only[o6,hk,o0,wax2,y5,o5,g9,y1,y8,bone,hg,wax1,j0,g8,q2,av,q1,bzero,wax3]
       ·linarith only[o6,hk,o0,wax2,y5,o5,g9,y1,y8,bone,hg,wax1,j6,g8,q2,av,q1,bzero,wax3]
       ·linarith only[o6,hk,o0,q2,y5,o5,g9,y1,y8,bone,hg,q3,xmu3,j6,g8,lmu3,av,q1,bzero,wax3]
       ·linarith only[o6,hk,g9,q0,y5,o5,uv,ie,y8,bone,j0,hg,j3,q2,g8,wax0,bzero,wax3]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q2,j0⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3⟩
       ·linarith only[hk,y8,q1,wax2,y5,o5,uv,ie,q2,bone,hg,wax1,j0,g8,o6,g9,bzero,wax3]
       ·linarith only[o6,hk,g9,q1,wax2,y5,o5,uv,ie,y8,bone,hg,wax1,j6,q2,g8,bzero,wax3]
       ·linarith only[o6,hk,o0,wax0,y5,o5,g9,y1,y8,bone,hg,q3,xmu3,j6,lmu3,g8,av,q0,bzero,wax3]
       ·linarith only[o6,hk,o0,y5,o5,g9,y1,y8,bone,j0,hg,j3,q2,wax0,g8,av,q0,bzero,wax3]
      ·rcases eqn2 with ⟨q2,j0⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3⟩
       ·linarith only[hk,y8,q1,wax2,y5,o5,uv,ie,q2,bone,hg,wax1,j0,g8,o6,g9,bzero,wax3]
       ·linarith only[o6,hk,g9,q1,wax2,y5,o5,uv,ie,y8,bone,hg,wax1,j6,g8,q2,bzero,wax3]
       ·linarith only[o6,hk,g9,wax0,y5,o5,uv,ie,y8,bone,hg,q3,xmu3,j6,g8,q0,av,lmu3,bzero,wax3]
       ·linarith only[o6,hk,g9,y5,o5,uv,ie,y8,bone,j0,hg,j3,q2,g8,q0,wax0,bzero,wax3]
    ·rcases nearDiv53 nuq3 with q1|⟨q1,q6⟩
     ·rcases nu2 with q0|q0
      ·rcases nu with q2|q2
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[o6,hk,o0,wax2,y5,o5,g9,y1,y8,bone,hg,q0,wax1,q8,q4,av,g8,bzero,wax3]
        ·linarith only[o6,hk,o0,wax2,y5,o5,g9,y1,y8,bone,hg,q0,wax1,j4,q4,av,g8,bzero,wax3]
        ·linarith only[o6,hk,o0,wax0,y5,o5,g9,y1,y8,bone,hg,q0,xmu2,j4,lmu2,q2,av,g8,bzero,wax3]
        ·linarith only[o6,hk,o0,y5,o5,g9,y1,y8,bone,q8,hg,j1,q4,wax0,q2,av,g8,bzero,wax3]
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[o6,hk,o0,wax2,y5,o5,g9,y1,y8,bone,hg,q0,wax1,q8,g8,q4,av,bzero,wax3]
        ·linarith only[o6,hk,o0,wax2,y5,o5,g9,y1,y8,bone,hg,q0,wax1,j4,g8,q4,av,bzero,wax3]
        ·linarith only[o6,hk,o0,q4,y5,o5,g9,y1,y8,bone,hg,q0,xmu2,j4,g8,lmu2,av,bzero,wax3]
        ·linarith only[o6,hk,g9,y5,o5,uv,ie,y8,bone,q8,hg,j1,q4,g8,wax0,q2,bzero,wax3]
      ·rcases nu with q2|q2
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[hk,y8,wax2,y5,o5,uv,ie,q4,bone,hg,wax1,q8,g9,g8,o6,q0,bzero,wax3]
        ·linarith only[o6,hk,g9,wax2,y5,o5,uv,ie,y8,bone,hg,wax1,j4,q4,g8,q0,bzero,wax3]
        ·linarith only[o6,hk,o0,wax0,y5,o5,g9,y1,y8,bone,hg,q2,xmu,j4,lmu,g8,av,bzero,wax3]
        ·linarith only[o6,hk,o0,q2,y5,o5,g9,y1,y8,bone,q8,hg,j1,q4,wax0,g8,av,bzero,wax3]
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[hk,y8,wax2,y5,o5,g9,ie,g8,uv,bone,hg,wax1,q8,q4,o6,q0,bzero,wax3]
        ·linarith only[hk,y8,wax2,y5,o5,g9,ie,g8,uv,bone,hg,wax1,j4,q4,o6,q0,bzero,wax3]
        ·linarith only[hk,y8,wax0,y5,o5,g9,ie,g8,uv,bone,hg,q3,xmu3,j4,lmu3,q2,o6,bzero,wax3]
        ·linarith only[hk,y8,y5,o5,g9,ie,g8,uv,bone,q8,hg,j1,q4,wax0,q2,o6,bzero,wax3]
     ·rcases nu2 with q0|q0
      ·rcases nu with q2|q2
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[q6,g9,q1,o0,y1,y5,o5,y8,xmu3,g8,av,bone,hg,q0,o6,q8,q4,hk,bzero,wax3]
        ·linarith only[q6,g9,q1,o0,y1,y5,o5,y8,xmu3,g8,av,bone,hg,q0,o6,j4,q4,hk,bzero,wax3]
        ·linarith only[q6,g9,q1,o0,y1,y5,o5,y8,xmu3,g8,av,bone,hg,o6,j4,wax0,q2,hk,bzero,wax3]
        ·linarith only[g9,o6,o0,y5,o5,y8,y1,g8,av,bone,q8,hg,j1,q4,wax0,q2,hk,bzero,wax3]
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[xmu3,q6,o0,o6,y5,o5,g9,q1,y8,bone,hg,q0,y1,q8,g8,q4,av,hk,bzero,wax3]
        ·linarith only[xmu3,q6,o0,o6,y5,o5,g9,q1,y8,bone,hg,q0,y1,j4,g8,q4,av,hk,bzero,wax3]
        ·linarith only[xmu3,q6,o0,o6,y5,o5,g9,q1,y8,bone,hg,q0,y1,j4,g8,q4,av,hk,bzero,wax3]
        ·linarith only[o6,g9,q2,y5,o5,uv,ie,y8,bone,q8,hg,j1,q4,g8,wax0,hk,bzero,wax3]
      ·rcases nu with q2|q2
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[xmu3,q6,y8,q0,y5,o5,uv,q1,q4,bone,hg,ie,q8,g9,g8,o6,hk,bzero,wax3]
        ·linarith only[xmu3,q6,g9,q0,o6,y5,o5,uv,q1,y8,bone,hg,ie,j4,q4,g8,hk,bzero,wax3]
        ·linarith only[xmu3,q6,o0,o6,y5,o5,g9,q1,y8,bone,hg,q2,y1,j4,wax0,g8,av,hk,bzero,wax3]
        ·linarith only[o6,o0,q2,y5,o5,g9,y1,y8,bone,q8,hg,j1,q4,wax0,g8,av,hk,bzero,wax3]
       ·rcases eqn2 with ⟨q4,q8⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1⟩
        ·linarith only[q6,y8,ie,y5,o5,g9,xmu3,g8,uv,bone,hg,hk,q4,q8,q1,o6,q0,bzero,wax3]
        ·linarith only[q6,y8,ie,y5,o5,g9,xmu3,g8,uv,bone,hg,hk,q4,j4,q1,o6,q0,bzero,wax3]
        ·linarith only[q6,y8,wax0,y5,o5,g9,ie,g8,uv,bone,hg,hk,xmu3,j4,q1,q2,o6,bzero,wax3]
        ·linarith only[y8,hk,y5,o5,g9,ie,g8,uv,bone,q8,hg,j1,q4,wax0,q2,o6,bzero,wax3]
   ·rcases nu3 with q3|q3
    ·rcases nu2 with q1|q1
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q2,j0⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3⟩
       ·linarith only[hk,g9,o6,o0,y5,o5,y8,y1,g8,av,bone,wax1,hg,wax0,j0,q2,q1,bzero,wax2]
       ·linarith only[hk,g9,o6,o0,y5,o5,y8,y1,g8,av,bone,wax1,hg,wax0,j6,q2,q1,bzero,wax2]
       ·linarith only[hk,g9,o6,o0,y5,o5,y8,y1,g8,av,bone,wax1,hg,wax0,j6,q2,q1,bzero,wax2]
       ·linarith only[hk,re,o6,ie,q3,g0x0,o5,y8,uk,g8,av,bone,y9,cm,j3,xmu3,lmu3,bzero,wax2]
      ·rcases eqn2 with ⟨q2,j0⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3⟩
       ·linarith only[o6,hk,o0,y5,o5,g9,y1,y8,bone,wax1,hg,wax0,j0,g8,q2,av,q1,bzero,wax2]
       ·linarith only[o6,hk,o0,y5,o5,g9,y1,y8,bone,wax1,hg,wax0,j6,g8,q2,av,q1,bzero,wax2]
       ·linarith only[o6,hk,o0,y5,o5,g9,y1,y8,bone,wax1,hg,wax0,j6,g8,q2,av,q1,bzero,wax2]
       ·linarith only[o6,hk,ur,g9,q3,g0x0,o5,h.q.hs,y8,bone,rv,cm,j3,xmu3,g8,lmu3,av,bzero,wax2]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q2,j0⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3⟩
       ·linarith only[hk,y8,q1,y5,o5,uv,ie,q2,bone,wax1,hg,wax0,j0,g8,o6,g9,bzero,wax2]
       ·linarith only[o6,hk,g9,q1,y5,o5,uv,ie,y8,bone,wax1,hg,wax0,j6,q2,g8,bzero,wax2]
       ·linarith only[o6,hk,g9,q1,y5,o5,uv,ie,y8,bone,wax1,hg,wax0,j6,q2,g8,bzero,wax2]
       ·linarith only[o6,hk,ur,g9,q3,g0x0,o5,h.q.hs,y8,bone,rv,cm,j3,xmu3,lmu3,g8,av,bzero,wax2]
      ·rcases eqn2 with ⟨q2,j0⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3⟩
       ·linarith only[hk,y8,q1,y5,o5,uv,ie,q2,bone,wax1,hg,wax0,j0,g8,o6,g9,bzero,wax2]
       ·linarith only[o6,hk,g9,q1,y5,o5,uv,ie,y8,bone,wax1,hg,wax0,j6,g8,q2,bzero,wax2]
       ·linarith only[o6,hk,g9,q1,y5,o5,uv,ie,y8,bone,wax1,hg,wax0,j6,g8,q2,bzero,wax2]
       ·linarith only[o6,hk,ur,g9,q3,g0x0,o5,h.q.hs,y8,bone,rv,cm,j3,xmu3,g8,av,lmu3,bzero,wax2]
    ·rcases nu2 with q1|q1
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q2,j0⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3⟩
       ·linarith only[o6,hk,o0,q1,y5,o5,g9,y1,y8,bone,wax1,hg,wax0,j0,q2,av,g8,bzero,wax2]
       ·linarith only[o6,hk,o0,q1,y5,o5,g9,y1,y8,bone,wax1,hg,wax0,j6,q2,av,g8,bzero,wax2]
       ·linarith only[o6,hk,o0,q1,y5,o5,g9,y1,y8,bone,wax1,hg,wax0,j6,q2,av,g8,bzero,wax2]
       ·linarith only[o6,hk,ur,g9,q1,g0x0,o5,h.q.hs,y8,bone,rv,cm,j3,xmu2,lmu2,av,g8,bzero,wax2]
      ·rcases eqn2 with ⟨q2,j0⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3⟩
       ·linarith only[o6,hk,o0,q1,y5,o5,g9,y1,y8,bone,wax1,hg,wax0,j0,g8,q2,av,bzero,wax2]
       ·linarith only[o6,hk,o0,q1,y5,o5,g9,y1,y8,bone,wax1,hg,wax0,j6,g8,q2,av,bzero,wax2]
       ·linarith only[o6,hk,o0,q1,y5,o5,g9,y1,y8,bone,wax1,hg,wax0,j6,g8,q2,av,bzero,wax2]
       ·linarith only[o6,hk,ur,g9,q1,g0x0,o5,h.q.hs,y8,bone,rv,cm,j3,xmu2,g8,lmu2,av,bzero,wax2]
     ·rcases nu with q0|q0
      ·rcases eqn2 with ⟨q2,j0⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3⟩
       ·linarith only[hk,y8,y5,o5,uv,ie,q2,bone,wax1,hg,wax0,j0,g9,g8,o6,q1,bzero,wax2]
       ·linarith only[o6,hk,g9,y5,o5,uv,ie,y8,bone,wax1,hg,wax0,j6,q2,g8,q1,bzero,wax2]
       ·linarith only[o6,hk,g9,y5,o5,uv,ie,y8,bone,wax1,hg,wax0,j6,q2,g8,q1,bzero,wax2]
       ·linarith only[o6,hk,ur,g9,q0,g0x0,o5,h.q.hs,y8,bone,rv,cm,j3,xmu,lmu,g8,av,bzero,wax2]
      ·rcases eqn2 with ⟨q2,j0⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3,j6⟩|⟨q2,j0,j3⟩
       ·linarith only[hk,y8,y5,o5,g9,ie,g8,uv,bone,wax1,hg,wax0,j0,q2,o6,q1,bzero,wax2]
       ·linarith only[hk,y8,y5,o5,g9,ie,g8,uv,bone,wax1,hg,wax0,j6,q2,o6,q1,bzero,wax2]
       ·linarith only[hk,y8,y5,o5,g9,ie,g8,uv,bone,wax1,hg,wax0,j6,q2,o6,q1,bzero,wax2]
       ·rcases jlz with q4|⟨q4,q8⟩|q4
        ·linarith only[q4,wax0]
        ·linarith only[q8,wax0]
        ·rcases splitGap53 h.modT (by decide) (0) with f2|f2
         ·linarith only[o6,hk,y8,g0x0,o5,g9,ie,g8,ur,f2,wax1,cm,j3,q4,rv,bzero,wax2]
         ·linarith only[h.q.hK,hk,g9,f2,y8,g0x0,h.bi,h.q.hs,g8,bone,un,wax1,cm,j3,q4,rv,wax2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q3|q3
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·linarith only[hk,g9,o6,o0,q3,y1,o5,y8,cm,g8,av,bone,y2,hX,xmu3,y,lmu3,q0,q1,bzero,g0x0]
     ·linarith only[cm,hk,q0,o0,q3,o6,o5,g9,un,y8,bone,y,g8,y9,lmu3,xmu3,y2,av,q1,bzero,g0x0]
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,q1,ie,q3,o6,o5,g9,un,y8,bone,y2,g8,lmu3,y9,y,xmu3,av,q0,bzero,g0x0]
     ·linarith only[cm,hk,ur,q1,g9,q3,o6,o5,h.q.hs,y8,bone,y2,g8,rv,y,xmu3,q0,av,lmu3,bzero,g0x0]
   ·rcases nearDiv53 nuq3 with q1|⟨q1,q6⟩
    ·rcases nu2 with q0|q0
     ·rcases nu with q2|q2
      ·linarith only[cm,hk,q3,o0,q0,o6,o5,g9,y1,y8,bone,xmu3,g8,lmu2,y,y2,q2,av,xmu2,bzero,g0x0]
      ·linarith only[cm,hk,q3,o0,q0,o6,o5,g9,un,y8,bone,y,g8,q1,lmu2,xmu2,y2,av,q2,bzero,g0x0]
     ·rcases nu with q2|q2
      ·linarith only[cm,hk,q3,ie,q2,o6,o5,g9,un,y8,bone,y2,g8,lmu,q1,y,xmu,av,q0,bzero,g0x0]
      ·linarith only[hk,y8,q3,ie,o5,g9,cm,g8,uv,bone,y2,q1,xmu3,y,lmu3,q2,o6,q0,bzero,g0x0]
    ·rcases nu2 with q0|q0
     ·rcases nu with q2|q2
      ·linarith only[q1,g9,lmu2,o0,q0,y1,o5,y8,cm,g8,av,bone,o6,xmu2,y,y2,q2,hk,bzero,g0x0]
      ·linarith only[cm,y9,q2,o0,q0,o6,o5,g9,lmu2,y8,bone,un,g8,xmu2,y,y2,av,hk,bzero,g0x0]
     ·rcases nu with q2|q2
      ·linarith only[cm,y9,q0,ie,q2,o6,o5,g9,lmu,y8,bone,un,xmu,g8,y,y2,av,hk,bzero,g0x0]
      ·linarith only[o6,q1,y8,xmu3,ie,h.q.hK,g9,cm,g8,ur,bone,q6,hk,y2,rv,y,q2,q0,bzero,g0x0]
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
  ·have jlz : L<0 ∨ (2*128≤L ∧ L<4*128) ∨ 6*128≤L:=by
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
   ·linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·rcases extra with ⟨q3,q9,j7,j9⟩|⟨q3,q9,j7⟩|⟨q3,q9,j7⟩|⟨q3,q9⟩|⟨q3,q9,j7,j9⟩|⟨q3,q9,j7⟩|⟨q3,q9,j7,_⟩|⟨q3,q9⟩
    ·linarith only[q3,wax0]
    ·linarith only[q3,wax0]
    ·linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,h.q.hX,wax2,j7,bzero,wax0]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases extra with ⟨q3,q9,j7,j9⟩|⟨q3,q9,j7⟩|⟨q3,q9,j7⟩|⟨q3,q9⟩|⟨q3,q9,j7,j9⟩|⟨q3,q9,j7⟩|⟨q3,q9,j7,_⟩|⟨q3,q9⟩
    ·linarith only[q3,wax0]
    ·linarith only[q3,wax0]
    ·linarith only[q3,wax0]
    ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (57) with q0|q0
      ·rcases step53 k (69) with q2|q2
       ·linarith only[q2,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,wax0]
       ·linarith only[high.eq,la,h.q.hv.1,h.q.ha,h.pay.pos,h.q.hc,h.b0,q2,hg,q0,av,q1,h.q.hL,h.q.hX,wax1,q9,bzero,wax0]
      ·rcases h.uCases with q2|⟨q2,j0,j3,j6,f9⟩
       ·rcases h.highCash64 high with ⟨q4,q8⟩|q4|⟨q4,q8,j1,j4⟩|⟨q4,q8,j1,j4⟩
        ·linarith only[q4,q2,q1]
        ·linarith only[q0,high.eq,h.q.hi,h.q.he.1,g0x0,h.bi,wax0,h.pay.pos,ie,q1,q2,h.q.hL,h.q.hX,wax1,q9,q4,bzero,cm]
        ·linarith only[wax0,q8,h.so,ie,h.q.hc,h.b0,high.eq,hg,h.pay.pos,q2,q1,h.q.hL,h.q.hX,wax1,q9,h.q.he.1,bzero,h.q.hi]
        ·linarith only[h.q.hv.2,high.eq,h.so,h.q.he.2,hw,h.b0,j1,hg,h.q.hv.1,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (58) with q4|q4
        ·rcases step53 r (116) with f2|f2
         ·linarith only[h.so,h.q.hv.1,high.eq,q0,j3,ie,h.b0,wax0,f2,hg]
         ·linarith only[hg,h.so,h.q.hv.1,q4,h.pay.pos,h.q.hc,h.b0,wax0,j3,f2,high.eq,q1,h.q.hL,h.q.hX,wax1,q9,uv,bzero]
        ·linarith only[q4,cm,h.so,h.q.he.1,g0x0,h.b0,wax0,uv,h.q.hi,h.q.hv.1,q1,h.q.hL,h.q.hX,wax1,q9,h.pay.pos,bzero]
     ·rcases splitGap53 h.q.hp (by decide) (57) with q0|q0
      ·linarith only[q1,high.eq,bone,h.b0,h.so,h.q.hc,h.q.ha,h.q.hv.1,hg,h.pay.pos,ie,q0,h.q.hL,h.q.hX,wax1,q9,un,wax0]
      ·linarith only[q1,q0,h.q.hi,bone,g0x0,h.b0,wax0,h.pay.pos,ie,h.q.he.1,h.q.hL,h.q.hX,wax1,q9,h.so,un,cm]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases extra with ⟨q3,q9,j7,j9⟩|⟨q3,q9,j7⟩|⟨q3,q9,j7⟩|⟨q3,q9⟩|⟨q3,q9,j7,j9⟩|⟨q3,q9,j7⟩|⟨q3,q9,j7,_⟩|⟨q3,q9⟩
    ·linarith only[q3,wax0]
    ·linarith only[q3,wax0]
    ·linarith only[q3,wax0]
    ·linarith only[q3,wax0]
    ·linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,h.q.hv.1,h.pay.pos,hg,av,bone,un,wax1,wax2,wax3,j9,bzero,wax0]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases extra with ⟨q3,q9,j7,j9⟩|⟨q3,q9,j7⟩|⟨q3,q9,j7⟩|⟨q3,q9⟩|⟨q3,q9,j7,j9⟩|⟨q3,q9,j7⟩|⟨q3,q9,j7,_⟩|⟨q3,q9⟩
    ·linarith only[q3,wax0]
    ·linarith only[q3,wax0]
    ·linarith only[q3,wax0]
    ·linarith only[q3,wax0]
    ·linarith only[q3,wax0]
    ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
     ·rcases step53 r (89) with q0|q0
      ·linarith only[h.q.hv.1,h.so,q0,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,q1,h.q.hL,wax1,wax2,j7,bzero,wax0]
      ·rcases h.uCases with q2|⟨q2,j0,j3,j6,f9⟩
       ·rcases h.vCases with q4|⟨q4,q8,j1,j4,g1,g2⟩
        ·rcases step53 k (83) with f2|f2
         ·linarith only[ie,h.pay.pos,h.q.hv.1,f2,g0x0,h.b0,cm,q0,h.so,q2,q1,h.q.hL,wax1,wax2,j7,bzero,wax0]
         ·linarith only[h.q.he.1,h.q.hi,q0,q2,g0x0,h.bi,q4,cm,h.pay.pos,f2,q1,h.q.hL,wax1,wax2,j7,bzero,wax0]
        ·linarith only[ie,high.eq,h.q.hi,h.so,q8,h.pay.pos,h.q.hc,q4,h.b0,hg,q2,q1,h.q.hL,wax1,wax2,j7,bzero,wax0]
       ·rcases step53 r (91) with q4|q4
        ·linarith only[high.eq,h.so,j3,h.q.hv.1,h.q.hc,q4,ie,hg,h.b0,um,q1,h.q.hL,wax1,wax2,j7,h.pay.pos,bzero,wax0]
        ·linarith only[q4,h.q.hv.1,h.so,uv,g0x0,cm,h.q.hi,h.q.he.1,h.b0,q1,h.q.hL,wax1,wax2,j7,h.pay.pos,bzero,wax0]
     ·rcases step53 r (89) with q0|q0
      ·linarith only[h.q.hv.1,h.so,bone,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,q1,un,ie,h.q.hL,wax1,wax2,j7,q0,wax0]
      ·rcases h.vCases with q2|⟨q2,j0,j3,j6,f9,g3⟩
       ·rcases step53 k (83) with q4|q4
        ·linarith only[ie,q1,bone,q4,g0x0,h.b0,cm,q0,h.so,un,h.pay.pos,h.q.hL,wax1,wax2,j7,h.q.hv.1,wax0]
        ·linarith only[bone,h.q.hi,q0,q4,g0x0,h.bi,q2,cm,q1,un,h.pay.pos,h.q.hL,wax1,wax2,j7,h.q.he.1,wax0]
       ·linarith only[q1,un,f9]
    ·linarith only[wax0,q3]
    ·linarith only[wax0,q3]
   ·rcases h.mains60 high with ⟨q3,q9⟩|⟨q3,q9,j7,j9⟩|⟨q3,q9,j7,j9⟩|⟨q3,q9,j7,j9,f7⟩|⟨q3,q9,j7,j9,f7⟩
    ·rcases h.cash67 with q1|⟨q1,q6⟩
     ·linarith only[q3,q1]
     ·rcases extra with ⟨q0,q7,j5,f0⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5,f0⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5,_⟩|⟨q0,q7⟩
      ·linarith only[q0,wax0]
      ·linarith only[q0,wax0]
      ·linarith only[q0,wax0]
      ·linarith only[q0,wax0]
      ·linarith only[q0,wax0]
      ·linarith only[q0,wax0]
      ·linarith only[q9,cm,high.eq,ie,bone,g0x0,h.bi,lm,q6,high.w2,h.q.he.1,av,wax1,h.q.hX,wax2,j5,h.q.hi,wax0]
      ·linarith only[wax0,q0]
    ·rcases extra with ⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
     ·linarith only[q1,wax0]
     ·linarith only[q1,wax0]
     ·linarith only[q1,wax0]
     ·linarith only[q1,wax0]
     ·linarith only[q1,wax0]
     ·linarith only[q1,wax0]
     ·rcases jlz with q0|⟨q0,q7⟩|q0
      ·linarith only[q0,wax1]
      ·rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
       ·rcases step53 p (373) with q4|q4
        ·linarith only[j9,h.q.hv.1,h.q.hv.2,q9,q4,high.eq,g0x0,h.q.he.2,q2,wax0]
        ·linarith only[av,j7,q2,h.q.ha,high.eq,h.q.hc,h.bi,hg,q4,q0,q3,h.q.hv.1,h.q.hv.2,h.q.hX,wax2,j2,bzero,wax0]
       ·rcases h.vCases with q4|⟨q4,q8,j1,j4,g1,g2⟩
        ·linarith only[j9,high.eq,q4,h.q.he.1,h.q.hi,g0x0,h.bi,q9,q0,q3,ut,cm,h.q.hX,wax2,j2,q2,bzero,wax0]
        ·linarith only[j9,high.eq,high.w2,q4,h.q.hi,g0x0,h.bi,ie,q0,uv,q3,cm,h.q.hX,wax2,j2,q8,bzero,wax0]
      ·linarith only[q0,h.q.he.1,h.q.hv.1,q9,lm,high.eq,g0x0,h.bi,cm,q3,ut,j9,h.q.hX,wax2,j2,high.w2,bzero,wax0]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
     ·linarith only[q1,wax0]
     ·linarith only[q1,wax0]
     ·linarith only[q1,wax0]
     ·linarith only[q1,wax0]
     ·linarith only[q1,wax0]
     ·linarith only[q1,wax0]
     ·rcases h.vCases with q0|⟨q0,q7,j5,f0,f5,g4⟩
      ·rcases jlz with q2|⟨q2,j0⟩|q2
       ·linarith only[q2,wax1]
       ·linarith only[j9,cm,h.q.ha,lm,g0x0,h.bi,h.q.hi,q2,q0,q3,ut,q9,h.q.hX,wax2,j2,high.eq,bzero,wax0]
       ·linarith only[q2,cm,h.q.ha,lm,g0x0,h.bi,h.q.hi,q9,q0,q3,ut,j9,h.q.hX,wax2,j2,high.eq,bzero,wax0]
      ·linarith only[h.q.hi,j7,high.w2,h.q.he.2,q0,q7]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
     ·linarith only[q1,wax0]
     ·linarith only[q1,wax0]
     ·linarith only[q1,wax0]
     ·linarith only[q1,wax0]
     ·linarith only[q1,wax0]
     ·linarith only[q1,wax0]
     ·linarith only[j9,h.q.hv.1,cm,high.eq,lm,q9,g0x0,h.bi,h.q.he.1,q3,ut,wax1,h.q.hX,wax2,j2,ie,bzero,wax0]
     ·linarith only[wax0,q1]
    ·rcases extra with ⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
     ·linarith only[q1,wax0]
     ·linarith only[q1,wax0]
     ·linarith only[q1,wax0]
     ·linarith only[q1,wax0]
     ·linarith only[q1,wax0]
     ·linarith only[q1,wax0]
     ·linarith only[j9,h.q.he.1,h.q.hv.1,q9,high.eq,g0x0,h.bi,cm,lm,q3,ut,wax1,h.q.hX,wax2,j2,ie,bzero,wax0]
     ·linarith only[wax0,q1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,q9⟩|⟨q3,q9,j7,j9⟩|⟨q3,q9,j7,j9⟩|⟨q3,q9,j7,j9,f7⟩|⟨q3,q9,j7,j9,f7⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q3,q1]
      ·rcases extra with ⟨q0,q7,j5,f0⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5,f0⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5,_⟩|⟨q0,q7⟩
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[q9,cm,high.eq,ie,bone,g0x0,h.bi,lm,q6,high.w2,h.q.he.1,av,h.q.hL,h.q.hX,y7,q7,h.q.hi,wax0]
     ·rcases extra with ⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (42) with q0|q0
       ·rcases step53 p (1013) with q2|q2
        ·linarith only[j9,high.eq,h.q.hv.2,q9,q2,h.q.hv.1,g0x0,h.q.he.2,q0,wax0]
        ·linarith only[av,j7,q0,h.q.ha,high.eq,h.q.hc,h.bi,hg,h.q.hv.2,wax0,q3,h.q.hv.1,h.q.hL,h.q.hX,y7,q6,bzero,q2]
       ·rcases h.vCases with q2|⟨q2,j0,j3,j6,f9,g3⟩
        ·linarith only[j9,q9,q2,cm,h.q.he.1,g0x0,h.bi,h.q.hi,high.eq,q3,ut,h.q.hL,h.q.hX,y7,q6,q0,bzero,wax0]
        ·linarith only[j9,ie,high.w2,cm,q2,g0x0,h.bi,h.q.hi,high.eq,uv,q3,h.q.hL,h.q.hX,y7,q6,j0,bzero,wax0]
     ·rcases extra with ⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·rcases h.vCases with q0|⟨q0,q7,j5,f0,f5,g4⟩
       ·linarith only[j9,cm,h.q.ha,lm,g0x0,h.bi,h.q.hi,q9,q0,q3,ut,h.q.hL,h.q.hX,y7,q6,high.eq,bzero,wax0]
       ·linarith only[h.q.hi,j7,high.w2,h.q.he.2,q0,q7]
     ·rcases extra with ⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[j9,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,h.bi,q9,cm,q3,ut,h.q.hL,h.q.hX,y7,q6,ie,bzero,wax0]
     ·rcases extra with ⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[q1,wax0]
      ·linarith only[j9,h.q.hv.1,cm,q9,h.q.he.1,g0x0,h.bi,high.eq,lm,q3,ut,h.q.hL,h.q.hX,y7,q6,ie,bzero,wax0]
    ·rcases h.mains60 high with ⟨q3,q9⟩|⟨q3,q9,j7,j9⟩|⟨q3,q9,j7,j9⟩|⟨q3,q9,j7,j9,f7⟩|⟨q3,q9,j7,j9,f7⟩
     ·rcases h.cash67 with q1|⟨q1,q6⟩
      ·linarith only[q3,q1]
      ·rcases extra with ⟨q0,q7,j5,f0⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5⟩|⟨q0,q7⟩|⟨q0,q7,j5,f0⟩|⟨q0,q7,j5⟩|⟨q0,q7,j5,_⟩|⟨q0,q7⟩
       ·linarith only[q0,ge8]
       ·linarith only[q0,ge8]
       ·linarith only[q0,ge8]
       ·linarith only[q0,ge8]
       ·linarith only[q0,ge8]
       ·linarith only[q0,ge8]
       ·linarith only[q0,ge8]
       ·linarith only[q9,cm,h.q.he.1,ie,high.eq,g0x0,h.bi,bone,q6,high.w2,lm,av,h.q.hL,h.q.hX,wax1,q7,h.q.hi,ge8]
     ·rcases extra with ⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[j9,high.eq,q9,lm,h.q.he.1,g0x0,h.bi,cm,h.q.hv.1,high.w2,q3,ut,h.q.hL,h.q.hX,wax1,q6,bzero,ge8]
     ·rcases extra with ⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[j9,ie,cm,high.w5,h.q.hi,g0x0,h.bi,high.w2,lm,q3,ut,h.q.hL,h.q.hX,wax1,q6,high.eq,bzero,ge8]
     ·rcases extra with ⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[j9,lm,h.q.he.1,high.eq,q9,g0x0,h.bi,h.q.hv.1,cm,q3,ut,h.q.hL,h.q.hX,wax1,q6,ie,bzero,ge8]
     ·rcases extra with ⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩|⟨q1,q6,j2,f1⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2,_⟩|⟨q1,q6⟩
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[q1,ge8]
      ·linarith only[j9,h.q.hv.1,cm,q9,h.q.he.1,g0x0,h.bi,high.eq,lm,q3,ut,h.q.hL,h.q.hX,wax1,q6,ie,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with q3|⟨q3,q9⟩|q3
   ·linarith only[h.q.hv.1,high.eq,h.q.he.1,g0x1,h.q.ha,q3,h.b0,h.q.hi,h.so,h.pay.pos,av,bone,h.q.hL,h.q.hX,y,y2,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,h.q.hv.1,bone,un,q9,h.q.hX,y,y2,bzero,q3]
   ·linarith only[q3,h.pay.floor,h.q.hv.1,lm,g0x1,high.eq,ie,h.bi,h.q.he.1,g0x0,high.w2,av,bone,h.q.hL,h.q.hX,y,y2,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with q3|⟨q3,q9,j7⟩|q3
   ·linarith only[h.q.hv.1,g0x1,h.q.he.1,q3,h.q.ha,high.eq,h.b0,h.q.hi,h.so,h.pay.pos,av,bone,h.q.hL,h.q.hX,y,y2,bzero,g0x0]
   ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,h.q.hv.1,g0x0,q1,h.so,q9,j7,y,y2,bzero,q3]
    ·linarith only[q1,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,bone,h.so,un,h.pay.pos,q9,j7,y,y2,h.q.hv.1,g0x0]
   ·linarith only[q3,g0x0,h.q.hv.1,lm,ie,high.eq,h.pay.floor,h.bi,h.q.he.1,cm,high.w2,av,bone,h.q.hL,h.q.hX,y,y2,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,h.q.hX,y,y2,bzero,cm]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

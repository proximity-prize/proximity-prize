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
theorem wideB128e:JRulesB72 .e .psi 128 ⟨5372299155456,4963350865920,-5787031967744,1160343557440,3541648992960,-4701992550400,-848047723200,0,201988140055,9403985100800,109413498880,-1122023879680,-1965983154130,0,185902362590,0,37342935070⟩ 99983125590 71597133650:=by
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
  rcases cost with ⟨j3,f2,g3,g1⟩|⟨j3,f2⟩|⟨j3,f2⟩|⟨j3,f2⟩|⟨j3,f2⟩
  ·rcases mix with ⟨j1,f0,f3,f5⟩|⟨j1,f0,f3,f5,f9⟩|⟨j1,f0⟩|⟨j1,f0,f3⟩|⟨j1,f0⟩|⟨j1,f0,f3⟩|⟨j1,f0,f3⟩|⟨j1,f0⟩
   ·rcases jetCost with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8,f1,g0⟩|⟨q5,q9⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
     ·linarith only[j3,ue,h.q.hi,h.q.hv.1,erz,h.q.hc,h.bi,ezr,h.pay.pos,q2,f2,g1,f5,f1,bzero]
     ·linarith only[j3,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,f2,g1,f5,f1,q2]
    ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
     ·linarith only[j3,ue,h.q.hi,h.q.hv.1,erz,h.q.hc,h.bi,ezr,h.pay.pos,q2,f2,g1,f5,g0,bzero]
     ·linarith only[j3,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,q2,f2,g1,f5,g0]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
   ·rcases jetCost with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8,f1,g0⟩|⟨q5,q9⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
     ·linarith only[j3,ue,h.q.hi,h.q.hv.1,erz,h.q.hc,h.bi,ezr,h.pay.pos,q2,f2,g1,f9,f1,bzero]
     ·linarith only[j3,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,q2,f2,g1,f9,f1]
    ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
     ·linarith only[j3,ue,h.q.hi,h.q.hv.1,erz,h.q.hc,h.bi,ezr,h.pay.pos,q2,f2,g1,f9,g0,bzero]
     ·linarith only[j3,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,q2,f2,g1,f9,g0]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
   ·linarith only[j3,j1]
   ·linarith only[j3,j1]
   ·linarith only[j3,j1]
   ·linarith only[j3,j1]
   ·linarith only[j3,j1]
   ·linarith only[j3,j1]
  ·rcases mix with ⟨j1,f0,f3,f5⟩|⟨j1,f0,f3,f5,f9⟩|⟨j1,f0⟩|⟨j1,f0,f3⟩|⟨j1,f0⟩|⟨j1,f0,f3⟩|⟨j1,f0,f3⟩|⟨j1,f0⟩
   ·linarith only[j1,j3]
   ·linarith only[j1,j3]
   ·rcases jetCost with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8,f1,g0⟩|⟨q5,q9⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·rcases h.noGPay with q2|⟨q2,j5⟩|q2
     ·linarith only[hz.hw,h.q.he.1,az,q2,h.b0,h.q.hv.1,h.q.hv.2,h.so,j3]
     ·linarith only[j5,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,ezr,h.q.hL,f2,f0,q9,h.pay.floor,j3]
     ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩
      ·linarith only[j2,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,h.q.hL,f2,f0,ezr,q9,q2,j3]
      ·linarith only[q2,h.limit,ez,ezr,q0,h.q.hc,h.bi,j2,un,re,h.q.hL,f2,f0,h.q.hi,q9,bzero,j3]
      ·linarith only[j6,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,q0,ut,h.q.hL,f2,f0,h.q.hr,q9,bzero,j3]
      ·linarith only[j6,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,q0,un,re,h.q.hL,f2,f0,h.limit,q9,bzero,j3]
      ·linarith only[j6,h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,j7,ez,q0,ut,h.q.hL,f2,f0,h.q.hr,q9,bzero,j3]
      ·rcases h.zero67 with q1|q1|q1|⟨q1,q4⟩|q1|q1|q1
       ·linarith only[q1,q0]
       ·linarith only[q1,j2]
       ·linarith only[h.limit,h.q.hv.1,ez,h.q.hc,h.bi,h.q.hr,q1,erz,q0,ut,h.q.hL,f2,f0,h.q.he.1,q9,bzero,j3]
       ·linarith only[q4,erz,h.q.hr,h.q.he.1,h.q.hc,h.bi,h.limit,ezr,q0,h.q.hv.1,h.q.hL,f2,f0,h.q.hv.2,q9,bzero,j3]
       ·linarith only[j6,q1,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,q0,ut,h.q.hL,f2,f0,h.q.hv.2,q9,bzero,j3]
       ·linarith only[q1,h.q.hv.2,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.limit,q0,ut,h.q.hL,f2,f0,h.q.hv.1,q9,bzero,j3]
       ·linarith only[q1,h.q.hv.2,hz.hw,h.q.hr,h.q.hc,h.bi,erz,h.limit,q0,ut,h.q.hL,f2,f0,h.q.hv.1,q9,bzero,j3]
      ·rcases h.zero67 with q1|q1|q1|⟨q1,q4⟩|q1|q1|q1
       ·linarith only[q1,q0]
       ·linarith only[q1,j2]
       ·linarith only[h.limit,h.q.hv.1,ez,h.q.hc,h.bi,h.q.hr,q1,erz,q0,ut,h.q.hL,f2,f0,h.q.he.1,q9,bzero,j3]
       ·linarith only[h.q.hv.2,q4,h.limit,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,q0,h.q.hv.1,h.q.hL,f2,f0,q9,bzero,j3]
       ·linarith only[j6,q1,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hr,q0,ut,h.q.hL,f2,f0,h.q.hv.2,q9,bzero,j3]
       ·linarith only[q1,h.q.hr,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.limit,q0,ut,h.q.hL,f2,f0,h.q.hv.2,q9,bzero,j3]
       ·linarith only[q1,h.q.hr,h.q.hv.2,hz.hw,h.q.hc,h.bi,erz,h.limit,q0,ut,h.q.hL,f2,f0,h.q.hv.1,q9,bzero,j3]
    ·rcases h.noGPay with q2|⟨q2,j5⟩|q2
     ·linarith only[hz.hw,h.q.he.1,az,q2,h.b0,h.q.hv.1,h.q.hv.2,h.so,j3]
     ·linarith only[hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,ezr,j5,h.q.hL,f2,f0,j8,h.pay.floor,j3]
     ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩
      ·linarith only[hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,j2,h.q.hL,f2,f0,ezr,j8,q2,j3]
      ·linarith only[h.limit,ez,ezr,q0,h.q.hc,h.bi,j2,un,re,q2,h.q.hL,f2,f0,h.q.hi,j8,bzero,j3]
      ·linarith only[erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,q0,ut,j6,h.q.hL,f2,f0,h.q.hr,j8,bzero,j3]
      ·linarith only[ezr,ez,erz,h.q.hc,h.bi,h.q.hi,q0,un,re,j6,h.q.hL,f2,f0,h.limit,j8,bzero,j3]
      ·linarith only[h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,j7,ez,q0,ut,j6,h.q.hL,f2,f0,h.q.hr,j8,bzero,j3]
      ·linarith only[q2,ez,h.q.hi,h.q.hc,h.bi,ezr,q0,un,re,j6,h.q.hL,f2,f0,h.limit,j8,bzero,j3]
      ·linarith only[q2,ez,h.q.hi,h.q.hc,h.bi,ezr,q0,un,re,j6,h.q.hL,f2,f0,h.limit,j8,bzero,j3]
    ·linarith only[j3,q5]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[j3,q5]
   ·rcases jetCost with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8,f1,g0⟩|⟨q5,q9⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[hz.hw,ez,ezr,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,um,bone,rb,h.q.hL,f2,f3,q9,bzero,j3]
    ·linarith only[hz.hw,ez,ezr,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,um,bone,rb,h.q.hL,f2,f3,j8,bzero,j3]
    ·linarith only[j3,q5]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[j3,q5]
   ·linarith only[j3,j1]
   ·linarith only[j1,j3]
   ·linarith only[j1,j3]
   ·linarith only[j3,j1]
  ·rcases h.noGPay with j1|⟨j1,f0⟩|j1
   ·linarith only[h.so,hz.hw,h.q.he.1,az,j1,h.b0,h.q.hv.1,h.q.hv.2,j3]
   ·rcases h.cash67 with q5|⟨q5,q9⟩
    ·linarith only[j1,q5]
    ·rcases mix with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9,f4,f7⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·rcases jetCost with ⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6,f6⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[f0,hz.hw,h.q.hr,az,j1,h.q.hc,bone,erz,q9,h.q.hv.1,av,h.q.hL,f2,j5,j2,h.bi,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
   ·rcases h.zeros60 with ⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8,f1⟩
    ·rcases h.cash67 with q2|⟨q2,j5⟩
     ·linarith only[q5,q2]
     ·rcases mix with ⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6,f6⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·rcases jetCost with ⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6,g4⟩|⟨q1,q4⟩|⟨q1,q4,q7⟩|⟨q1,q4⟩|⟨q1,q4,q7⟩|⟨q1,q4,q7⟩|⟨q1,q4⟩
       ·linarith only[q1,j3]
       ·linarith only[q1,j3]
       ·linarith only[q1,j3]
       ·linarith only[q1,j3]
       ·linarith only[q9,hz.hw,bone,az,av,h.q.hc,h.bi,j5,erz,q5,h.q.hr,h.q.hL,f2,j2,h.q.hv.1,q4,j3]
       ·linarith only[q1,j3]
       ·linarith only[q1,j3]
       ·linarith only[q1,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
    ·rcases mix with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9,f4,f7⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·rcases jetCost with ⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6,f6⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[j1,h.limit,ez,ezr,q5,h.q.hc,h.bi,q9,un,re,h.q.hL,f2,j5,h.q.hi,j2,bzero,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
    ·rcases mix with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9,f4,f7⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·rcases jetCost with ⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6,f6⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[f1,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,q5,ut,h.q.hL,f2,j5,h.q.hr,j2,bzero,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
    ·rcases mix with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9,f4,f7⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·rcases jetCost with ⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6,f6⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[f1,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,q5,un,re,h.q.hL,f2,j5,h.limit,j2,bzero,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
    ·rcases mix with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9,f4,f7⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·rcases jetCost with ⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6,f6⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[f1,h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,j8,ez,q5,ut,h.q.hL,f2,j5,h.q.hr,j2,bzero,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
    ·rcases mix with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9,f4,f7⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·rcases jetCost with ⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6,f6⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[f1,j1,ez,h.q.hi,h.q.hc,h.bi,ezr,q5,un,re,h.q.hL,f2,j5,h.limit,j2,bzero,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
    ·rcases mix with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9,f4,f7⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·rcases jetCost with ⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6,f6⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[f1,j1,ez,h.q.hi,h.q.hc,h.bi,ezr,q5,un,re,h.q.hL,f2,j5,h.limit,j2,bzero,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
  ·rcases h.noGPay with j1|⟨j1,f0⟩|j1
   ·linarith only[h.so,hz.hw,h.q.he.1,az,j1,h.b0,h.q.hv.1,h.q.hv.2,j3]
   ·rcases h.cash67 with q5|⟨q5,q9⟩
    ·linarith only[j1,q5]
    ·rcases mix with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9,f4,f7⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·rcases jetCost with ⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6,f6⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[f0,hz.hw,h.q.hr,az,j1,h.q.hc,h.bi,bone,q9,h.q.hv.1,av,h.q.hL,f2,j5,j2,erz,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
   ·rcases h.zeros60 with ⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8,f1⟩
    ·rcases h.cash67 with q2|⟨q2,j5⟩
     ·linarith only[q5,q2]
     ·rcases mix with ⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6,f6⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·rcases jetCost with ⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6,g4⟩|⟨q1,q4⟩|⟨q1,q4,q7⟩|⟨q1,q4⟩|⟨q1,q4,q7⟩|⟨q1,q4,q7⟩|⟨q1,q4⟩
       ·linarith only[q1,j3]
       ·linarith only[q1,j3]
       ·linarith only[q1,j3]
       ·linarith only[q1,j3]
       ·linarith only[q9,hz.hw,q5,az,h.q.hv.1,h.q.hc,h.bi,j5,erz,h.q.hr,av,h.q.hL,f2,j2,bone,q4,j3]
       ·linarith only[q1,j3]
       ·linarith only[q1,j3]
       ·linarith only[q1,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
    ·rcases mix with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9,f4,f7⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·rcases jetCost with ⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6,f6⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[j1,h.limit,ez,ezr,q5,h.q.hc,h.bi,q9,un,re,h.q.hL,f2,j5,h.q.hi,j2,bzero,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
    ·rcases mix with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9,f4,f7⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·rcases jetCost with ⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6,f6⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[f1,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,q5,ut,h.q.hL,f2,j5,h.q.hr,j2,bzero,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
    ·rcases mix with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9,f4,f7⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·rcases jetCost with ⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6,f6⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[f1,ezr,ez,erz,h.q.hc,h.bi,h.q.hi,q5,un,re,h.q.hL,f2,j5,h.limit,j2,bzero,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
    ·rcases mix with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9,f4,f7⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·rcases jetCost with ⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6,f6⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[f1,h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,j8,ez,q5,ut,h.q.hL,f2,j5,h.q.hr,j2,bzero,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
    ·rcases mix with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9,f4,f7⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·rcases jetCost with ⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6,f6⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[f1,j1,ez,h.q.hi,h.q.hc,h.bi,ezr,q5,un,re,h.q.hL,f2,j5,h.limit,j2,bzero,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
    ·rcases mix with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9,f4,f7⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·rcases jetCost with ⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6,f6⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[f1,j1,ez,h.q.hi,h.q.hc,h.bi,ezr,q5,un,re,h.q.hL,f2,j5,h.limit,j2,bzero,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
      ·linarith only[q0,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
     ·linarith only[q2,j3]
  ·rcases mix with ⟨j1,f0,f3,f5⟩|⟨j1,f0,f3,f5,f9⟩|⟨j1,f0⟩|⟨j1,f0,f3⟩|⟨j1,f0⟩|⟨j1,f0,f3⟩|⟨j1,f0,f3⟩|⟨j1,f0⟩
   ·linarith only[j1,j3]
   ·linarith only[j1,j3]
   ·linarith only[j1,j3]
   ·linarith only[j1,j3]
   ·linarith only[j3,j1]
   ·rcases jetCost with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8,f1,g0⟩|⟨q5,q9⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[j3,q5]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,f2,f3,kz,j8,bzero,j3]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,f2,f3,kz,j8,bzero,j3]
    ·linarith only[j1,q5]
   ·rcases jetCost with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8,f1,g0⟩|⟨q5,q9⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[q5,j3]
    ·linarith only[j3,q5]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,f2,f3,kz,j8,bzero,j3]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,f2,f3,kz,j8,bzero,j3]
    ·linarith only[j1,q5]
   ·rcases jetCost with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8,f1,g0⟩|⟨q5,q9⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩
    ·linarith only[q5,j1]
    ·linarith only[q5,j1]
    ·linarith only[q5,j1]
    ·linarith only[q5,j1]
    ·linarith only[q5,j1]
    ·linarith only[q5,j1]
    ·linarith only[q5,j1]
    ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,f2,f0,kz,q9,bzero,j1]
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
  rcases cost with ⟨j3,f2⟩|⟨j3,f2⟩|⟨j3,f2,g3⟩|⟨j3,f2,g3⟩|⟨j3,f2⟩
  ·rcases hf with j1|j1
   ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩
    ·linarith only[h.q.hi,j1,ie,h.q.he.2,h.q.hc,h.bi,h.pay.pos,uk,bone,h.q.hL,f2,q9,uv,jetCost,bzero,hg]
    ·linarith only[h.so,q5,ie,h.q.hi,h.q.hc,h.b0,j1,h.pay.pos,uv,bone,h.q.hL,f2,j8,h.q.he.1,jetCost,bzero,hg]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
   ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩
    ·linarith only[j3,j1,h.q.hi,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hv.1,h.pay.pos,av,bone,h.q.hL,f2,q9,jetCost,bzero,hg]
    ·linarith only[h.so,j3,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,j1,h.pay.pos,bone,un,h.q.hL,f2,j8,jetCost,bzero,hg]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
  ·rcases hf with j1|j1
   ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩
    ·linarith only[j3,q5]
    ·linarith only[h.so,j3,h.q.hi,h.q.hc,h.b0,ie,j1,h.pay.pos,uv,bone,h.q.hL,f2,j8,h.q.he.1,jetCost,bzero,hg]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
   ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩
    ·linarith only[j3,q5]
    ·linarith only[h.so,j3,h.q.hv.1,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,j1,h.pay.pos,bone,un,h.q.hL,f2,j8,jetCost,bzero,hg]
    ·linarith only[j3,q5]
    ·linarith only[j3,q5]
  ·rcases id hp with j1|⟨j1,f0⟩|j1
   ·linarith only[j1,j3]
   ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩
    ·linarith only[q5,j3]
    ·linarith only[q9,j3]
    ·linarith only[h.pay.pos,h.so,ie,her,gr,h.b0,h.q.he.1,cm,h.q.hi,bone,f0,g3,j8,um,jetCost,bzero,j3]
    ·linarith only[j1,q5]
   ·rcases costs53 mix hp with ⟨q5,q9⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩
    ·linarith only[q5,j1]
    ·linarith only[q9,j1]
    ·linarith only[q5,j1]
    ·linarith only[hw,h.pay.floor,ie,her,gr,h.bi,uv,cm,h.q.hi,av,bone,h.q.hL,g3,q9,um,jetCost,bzero,j1]
  ·rcases costs53 mix hp with ⟨j1,f0⟩|⟨j1,f0,f3⟩|⟨j1,f0,f3⟩|⟨j1,f0⟩
   ·linarith only[j1,j3]
   ·linarith only[f0,j3]
   ·linarith only[j1,j3]
   ·linarith only[hw,h.pay.floor,ie,uv,her,gr,h.bi,bone,cm,av,h.q.hi,h.q.hL,g3,f0,um,jetCost,bzero,j3]
  ·rcases costs53 mix hp with ⟨j1,f0⟩|⟨j1,f0,f3⟩|⟨j1,f0,f3⟩|⟨j1,f0⟩
   ·linarith only[j1,j3]
   ·linarith only[f0,j3]
   ·linarith only[j1,j3]
   ·linarith only[hw,h.pay.floor,ie,uv,her,gr,h.bi,av,cm,h.q.hi,bone,h.q.hL,f2,f0,um,jetCost,bzero,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o0:=h.pay.pos;have o1:=h.q.he.1;have o3:=h.q.hv.1;have o5:=h.q.hc;have o7:=h.q.hi;have o8:=h.q.hr;have o9:=h.q.ha;have t4:=h.b0;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=o8;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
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
   ·rcases nu3 with j1|j1
    ·rcases nu2 with q5|q5
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o1,t5,o9,j1,o5,t4,o7,o3,o0,av,bone,wax0,wax1,j2,lmu3,q2,q4,bzero,hg]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax1,j2,wax0,q2,q6,bzero,q4]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax1,j2,wax0,q2,q6,bzero,q4]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,q7,hg,wax1,j2,wax0,q2,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax1,j6,wax0,q2,q4,bzero,j2]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax1,j6,wax0,q2,q6,bzero,j2]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax1,j6,wax0,q2,q6,bzero,j2]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,q7,hg,wax1,j6,wax0,q2,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax1,j6,wax0,q2,q4,bzero,j2]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax1,j6,wax0,q2,q6,bzero,j2]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax1,j6,wax0,q2,q6,bzero,j2]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,q7,hg,wax1,j6,wax0,q2,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax1,q0,wax0,q2,q4,bzero,j7]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax1,q0,wax0,q2,q6,bzero,j7]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax1,q0,wax0,q2,q6,bzero,j7]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,q7,hg,wax1,q0,wax0,q2,bzero,j7]
      ·rcases eqn2 with ⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,q2,o5,t4,uv,ie,lmu,bone,wax0,wax1,j2,o0,t5,q4,o1,bzero,hg]
        ·linarith only[hk,o7,q2,o5,t4,uv,ie,wax0,bone,hg,wax1,j2,o0,t5,q6,o1,bzero,q4]
        ·linarith only[hk,o7,q2,o5,t4,uv,ie,wax0,bone,hg,wax1,j2,o0,t5,q6,o1,bzero,q4]
        ·linarith only[hk,o7,q2,o5,t4,uv,ie,wax0,bone,q7,hg,wax1,j2,o0,t5,o1,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,q2,o5,t4,uv,ie,wax0,bone,hg,wax1,j6,o0,t5,q4,o1,bzero,j2]
        ·linarith only[hk,o7,q2,o5,t4,uv,ie,wax0,bone,hg,wax1,j6,o0,t5,q6,o1,bzero,j2]
        ·linarith only[hk,o7,q2,o5,t4,uv,ie,wax0,bone,hg,wax1,j6,o0,t5,q6,o1,bzero,j2]
        ·linarith only[hk,o7,q2,o5,t4,uv,ie,wax0,bone,q7,hg,wax1,j6,o0,t5,o1,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,q2,o5,t4,uv,ie,wax0,bone,hg,wax1,j6,o0,t5,q4,o1,bzero,j2]
        ·linarith only[hk,o7,q2,o5,t4,uv,ie,wax0,bone,hg,wax1,j6,o0,t5,q6,o1,bzero,j2]
        ·linarith only[hk,o7,q2,o5,t4,uv,ie,wax0,bone,hg,wax1,j6,o0,t5,q6,o1,bzero,j2]
        ·linarith only[hk,o7,q2,o5,t4,uv,ie,wax0,bone,q7,hg,wax1,j6,o0,t5,o1,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,q2,o5,t4,uv,ie,wax0,bone,hg,wax1,q0,o0,t5,q4,o1,bzero,j7]
        ·linarith only[hk,o7,q2,o5,t4,uv,ie,wax0,bone,hg,wax1,q0,o0,t5,q6,o1,bzero,j7]
        ·linarith only[hk,o7,q2,o5,t4,uv,ie,wax0,bone,hg,wax1,q0,o0,t5,q6,o1,bzero,j7]
        ·linarith only[hk,o7,q2,o5,t4,uv,ie,wax0,bone,q7,hg,wax1,q0,o0,t5,o1,bzero,j7]
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,lmu2,bone,q0,wax1,j2,o0,t5,q4,o1,bzero,hg]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,hg,wax1,j2,o0,t5,q6,o1,bzero,q4]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,hg,wax1,j2,o0,t5,q6,o1,bzero,q4]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,q7,hg,wax1,j2,o0,t5,o1,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,j6,wax0,o0,av,q4,q2,bzero,j2]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,j6,wax0,o0,av,q6,q2,bzero,j2]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,j6,wax0,o0,av,q6,q2,bzero,j2]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,q7,hg,wax1,j6,wax0,o0,av,q2,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,j6,wax0,o0,av,q4,q2,bzero,j2]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,j6,wax0,o0,av,q6,q2,bzero,j2]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,j6,wax0,o0,av,q6,q2,bzero,j2]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,q7,hg,wax1,j6,wax0,o0,av,q2,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,q0,wax0,o0,av,q4,q2,bzero,j7]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,q0,wax0,o0,av,q6,q2,bzero,j7]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,q0,wax0,o0,av,q6,q2,bzero,j7]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,q7,hg,wax1,q0,wax0,o0,av,q2,bzero,j7]
      ·rcases eqn2 with ⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,lmu2,bone,wax0,wax1,j2,o0,q2,t5,q4,o1,bzero,hg]
        ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,j2,o0,q2,t5,q6,o1,bzero,q4]
        ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,j2,o0,q2,t5,q6,o1,bzero,q4]
        ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,q7,hg,wax1,j2,o0,q2,t5,o1,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,j6,o0,q2,t5,q4,o1,bzero,j2]
        ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,j6,o0,q2,t5,q6,o1,bzero,j2]
        ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,j6,o0,q2,t5,q6,o1,bzero,j2]
        ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,q7,hg,wax1,j6,o0,q2,t5,o1,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,j6,o0,q2,t5,q4,o1,bzero,j2]
        ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,j6,o0,q2,t5,q6,o1,bzero,j2]
        ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,j6,o0,q2,t5,q6,o1,bzero,j2]
        ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,q7,hg,wax1,j6,o0,q2,t5,o1,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,q0,o0,q2,t5,q4,o1,bzero,j7]
        ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,q0,o0,q2,t5,q6,o1,bzero,j7]
        ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,q0,o0,q2,t5,q6,o1,bzero,j7]
        ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,q7,hg,wax1,q0,o0,q2,t5,o1,bzero,j7]
    ·rcases nearDiv53 nuq3 with q5|⟨q5,q9⟩
     ·rcases nu2 with q2|q2
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,lmu3,bone,q3,wax1,q4,o1,t5,q8,o0,bzero,hg]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,q4,wax0,q0,av,j4,o0,bzero,q8]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,q4,wax0,q0,av,j4,o0,bzero,q8]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,j0,hg,wax1,q4,wax0,q0,av,o0,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,hg,wax1,q6,o1,t5,q8,o0,bzero,q4]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,q6,wax0,q0,av,j4,o0,bzero,q4]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,q6,wax0,q0,av,j4,o0,bzero,q4]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,j0,hg,wax1,q6,wax0,q0,av,o0,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,hg,wax1,q6,o1,t5,q8,o0,bzero,q4]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,q6,wax0,q0,av,j4,o0,bzero,q4]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,q6,wax0,q0,av,j4,o0,bzero,q4]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,j0,hg,wax1,q6,wax0,q0,av,o0,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,hg,wax1,q1,o1,t5,q8,o0,bzero,q7]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,q1,wax0,q0,av,j4,o0,bzero,q7]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,q1,wax0,q0,av,j4,o0,bzero,q7]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,j0,hg,wax1,q1,wax0,q0,av,o0,bzero,q7]
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,lmu3,bone,wax0,wax1,q4,o0,o1,t5,q8,q0,bzero,hg]
         ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,q4,o0,o1,t5,j4,q0,bzero,q8]
         ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,q4,o0,o1,t5,j4,q0,bzero,q8]
         ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,j0,hg,wax1,q4,o0,o1,t5,q0,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,q6,o0,o1,t5,q8,q0,bzero,q4]
         ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,q6,o0,o1,t5,j4,q0,bzero,q4]
         ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,q6,o0,o1,t5,j4,q0,bzero,q4]
         ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,j0,hg,wax1,q6,o0,o1,t5,q0,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,q6,o0,o1,t5,q8,q0,bzero,q4]
         ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,q6,o0,o1,t5,j4,q0,bzero,q4]
         ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,q6,o0,o1,t5,j4,q0,bzero,q4]
         ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,j0,hg,wax1,q6,o0,o1,t5,q0,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,q1,o0,o1,t5,q8,q0,bzero,q7]
         ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,q1,o0,o1,t5,j4,q0,bzero,q7]
         ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,hg,wax1,q1,o0,o1,t5,j4,q0,bzero,q7]
         ·linarith only[hk,o7,o5,t4,uv,ie,wax0,bone,j0,hg,wax1,q1,o0,o1,t5,q0,bzero,q7]
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,lmu3,bone,q1,wax1,q4,o1,o0,t5,q8,q2,bzero,hg]
         ·linarith only[hk,o7,o5,t4,uv,ie,q1,bone,hg,wax1,q4,o1,o0,t5,j4,q2,bzero,q8]
         ·linarith only[hk,o7,o5,t4,uv,ie,q1,bone,hg,wax1,q4,o1,o0,t5,j4,q2,bzero,q8]
         ·linarith only[hk,o7,o5,t4,uv,ie,q1,bone,j0,hg,wax1,q4,o1,o0,t5,q2,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,hg,wax1,q6,o1,o0,t5,q8,bzero,q4]
         ·linarith only[t5,hk,o9,q0,o5,t4,o1,o3,o7,bone,hg,wax1,q6,wax0,o0,av,j4,bzero,q4]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,q0,wax1,q6,wax0,o0,av,j4,bzero,q4]
         ·linarith only[t5,hk,o9,q0,o5,t4,o1,o3,o7,bone,j0,hg,wax1,q6,wax0,o0,av,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,hg,wax1,q6,o1,o0,t5,q8,bzero,q4]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,q0,wax1,q6,wax0,o0,av,j4,bzero,q4]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,q0,wax1,q6,wax0,o0,av,j4,bzero,q4]
         ·linarith only[t5,hk,o9,q0,o5,t4,o1,o3,o7,bone,j0,hg,wax1,q6,wax0,o0,av,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,hg,wax1,q1,o1,o0,t5,q8,bzero,q7]
         ·linarith only[t5,hk,o9,q0,o5,t4,o1,o3,o7,bone,hg,wax1,q1,wax0,o0,av,j4,bzero,q7]
         ·linarith only[t5,hk,o9,q0,o5,t4,o1,o3,o7,bone,hg,wax1,q1,wax0,o0,av,j4,bzero,q7]
         ·linarith only[t5,hk,o9,q0,o5,t4,o1,o3,o7,bone,j0,hg,wax1,q1,wax0,o0,av,bzero,q7]
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[t5,hk,o7,j1,o5,t4,ie,o0,uv,bone,wax0,wax1,q4,lmu3,q0,o1,q8,bzero,hg]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax1,q4,wax0,q0,o1,j4,bzero,q8]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax1,q4,wax0,q0,o1,j4,bzero,q8]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,j0,hg,wax1,q4,wax0,q0,o1,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax1,q6,wax0,q0,o1,q8,bzero,q4]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax1,q6,wax0,q0,o1,j4,bzero,q4]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax1,q6,wax0,q0,o1,j4,bzero,q4]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,j0,hg,wax1,q6,wax0,q0,o1,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax1,q6,wax0,q0,o1,q8,bzero,q4]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax1,q6,wax0,q0,o1,j4,bzero,q4]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax1,q6,wax0,q0,o1,j4,bzero,q4]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,j0,hg,wax1,q6,wax0,q0,o1,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax1,q1,wax0,q0,o1,q8,bzero,q7]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax1,q1,wax0,q0,o1,j4,bzero,q7]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax1,q1,wax0,q0,o1,j4,bzero,q7]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,j0,hg,wax1,q1,wax0,q0,o1,bzero,q7]
     ·rcases nu2 with q2|q2
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q3,q9,hg]
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[o1,t5,o9,o5,t4,o7,o3,o0,av,bone,j0,hg,wax1,q4,wax0,q0,hk,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[o1,t5,o9,o5,t4,o7,o3,o0,av,bone,j0,hg,wax1,q6,wax0,q0,hk,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[o1,t5,o9,o5,t4,o7,o3,o0,av,bone,j0,hg,wax1,q6,wax0,q0,hk,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[o1,t5,o9,o5,t4,o7,o3,o0,av,bone,j0,hg,wax1,q1,wax0,q0,hk,bzero,q7]
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q3,q9,hg]
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[o7,q0,o5,t4,uv,ie,wax0,bone,j0,hg,wax1,q4,o0,o1,t5,hk,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[o7,q0,o5,t4,uv,ie,wax0,bone,j0,hg,wax1,q6,o0,o1,t5,hk,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[o7,q0,o5,t4,uv,ie,wax0,bone,j0,hg,wax1,q6,o0,o1,t5,hk,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[q3,q9,hg]
         ·linarith only[o7,q0,o5,t4,uv,ie,wax0,bone,j0,hg,wax1,q1,o0,o1,t5,hk,bzero,q7]
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q3,q9,hg]
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[o7,q2,o5,t4,uv,ie,q1,bone,j0,hg,wax1,q4,o1,o0,t5,hk,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o9,q0,o5,t4,o1,o3,o7,bone,j0,hg,wax1,q6,wax0,o0,av,hk,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o9,q0,o5,t4,o1,o3,o7,bone,j0,hg,wax1,q6,wax0,o0,av,hk,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[q3,q9,hg]
         ·linarith only[t5,o9,q0,o5,t4,o1,o3,o7,bone,j0,hg,wax1,q1,wax0,o0,av,hk,bzero,q7]
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q3,q9,hg]
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o7,hk,o5,t4,ie,o0,uv,bone,j0,hg,wax1,q4,wax0,q0,o1,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o7,hk,o5,t4,ie,o0,uv,bone,j0,hg,wax1,q6,wax0,q0,o1,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o7,hk,o5,t4,ie,o0,uv,bone,j0,hg,wax1,q6,wax0,q0,o1,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o7,hk,o5,t4,ie,o0,uv,bone,j0,hg,wax1,q1,wax0,q0,o1,bzero,q7]
   ·rcases nu3 with j1|j1
    ·rcases nu2 with q5|q5
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,wax3,hg,j2,q0,q4,q5,bzero,wax1]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,wax3,hg,j2,q0,q6,q5,bzero,wax1]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,wax3,hg,j2,q0,q6,q5,bzero,wax1]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,q7,wax3,hg,j2,q0,q5,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o1,t5,o9,j1,o5,t4,o7,o3,o0,av,bone,wax3,hg,j6,q1,q4,bzero,wax1]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,wax3,wax0,hg,j6,q2,q6,bzero,wax1]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,wax3,hg,j6,wax0,q2,q6,bzero,wax1]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,q7,wax3,hg,j6,wax0,q2,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,wax3,j1,hg,j6,q1,q4,bzero,wax1]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,wax3,hg,j6,wax0,q2,q6,bzero,wax1]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,wax3,hg,j6,wax0,q2,q6,bzero,wax1]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,q7,wax3,hg,j6,wax0,q2,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o1,t5,o9,j1,o5,t4,o7,o3,o0,av,bone,wax3,hg,q0,q1,q4,bzero,j7]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,wax3,hg,q0,wax0,q2,q6,bzero,j7]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,wax3,hg,q0,wax0,q2,q6,bzero,j7]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,q7,wax3,hg,q0,wax0,q2,bzero,j7]
      ·rcases eqn2 with ⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,wax3,hg,j2,o0,q0,av,q4,q5,bzero,wax1]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,wax3,hg,j2,o0,q0,av,q6,q5,bzero,wax1]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,wax3,hg,j2,o0,q0,av,q6,q5,bzero,wax1]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,q7,wax3,hg,j2,o0,q0,av,q5,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,wax3,hg,j6,o0,q1,av,q4,bzero,wax1]
        ·linarith only[t5,hk,o1,q2,o5,t4,uv,ie,o7,bone,wax3,wax0,hg,j6,o0,q6,bzero,wax1]
        ·linarith only[t5,hk,o1,q2,o5,t4,uv,ie,o7,bone,wax3,hg,j6,o0,wax0,q6,bzero,wax1]
        ·linarith only[t5,hk,o1,q2,o5,t4,uv,ie,o7,bone,q7,wax3,hg,j6,o0,wax0,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,wax3,j1,hg,j6,o0,q1,av,q4,bzero,wax1]
        ·linarith only[t5,hk,o1,q2,o5,t4,uv,ie,o7,bone,wax3,hg,j6,o0,wax0,q6,bzero,wax1]
        ·linarith only[t5,hk,o1,q2,o5,t4,uv,ie,o7,bone,wax3,hg,j6,o0,wax0,q6,bzero,wax1]
        ·linarith only[t5,hk,o1,q2,o5,t4,uv,ie,o7,bone,q7,wax3,hg,j6,o0,wax0,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,wax3,hg,q0,o0,q1,av,q4,bzero,j7]
        ·linarith only[t5,hk,o1,q2,o5,t4,uv,ie,o7,bone,wax3,hg,q0,o0,wax0,q6,bzero,j7]
        ·linarith only[t5,hk,o1,q2,o5,t4,uv,ie,o7,bone,wax3,hg,q0,o0,wax0,q6,bzero,j7]
        ·linarith only[t5,hk,o1,q2,o5,t4,uv,ie,o7,bone,q7,wax3,hg,q0,o0,wax0,bzero,j7]
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,wax3,hg,j2,o0,t5,q4,o1,bzero,wax1]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,wax3,hg,j2,o0,t5,q6,o1,bzero,wax1]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,wax3,hg,j2,o0,t5,q6,o1,bzero,wax1]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,q7,wax3,hg,j2,o0,t5,o1,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,wax3,hg,j6,q1,o0,av,q4,bzero,wax1]
        ·linarith only[t5,hk,o1,q5,o5,t4,uv,ie,o7,bone,wax3,q0,hg,j6,o0,q6,bzero,wax1]
        ·linarith only[t5,hk,o1,q5,o5,t4,uv,ie,o7,bone,wax3,hg,j6,q0,o0,q6,bzero,wax1]
        ·linarith only[t5,hk,o1,q5,o5,t4,uv,ie,o7,bone,q7,wax3,hg,j6,q0,o0,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,wax3,j1,hg,j6,q1,o0,av,q4,bzero,wax1]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,wax3,hg,j6,wax0,o0,av,q6,q2,bzero,wax1]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,wax3,hg,j6,wax0,o0,av,q6,q2,bzero,wax1]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,q7,wax3,hg,j6,wax0,o0,av,q2,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,wax3,hg,q0,q1,o0,av,q4,bzero,j7]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,wax3,hg,q0,wax0,o0,av,q6,q2,bzero,j7]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,wax3,hg,q0,wax0,o0,av,q6,q2,bzero,j7]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,q7,wax3,hg,q0,wax0,o0,av,q2,bzero,j7]
      ·rcases eqn2 with ⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,wax3,hg,j2,o0,t5,q4,o1,bzero,wax1]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,wax3,hg,j2,o0,t5,q6,o1,bzero,wax1]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,wax3,hg,j2,o0,t5,q6,o1,bzero,wax1]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,q7,wax3,hg,j2,o0,t5,o1,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,wax3,hg,j6,o0,av,q4,q1,bzero,wax1]
        ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,wax3,wax0,hg,j6,o0,q2,q6,bzero,wax1]
        ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,wax3,hg,j6,o0,q2,q6,wax0,bzero,wax1]
        ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,q7,wax3,hg,j6,o0,q2,wax0,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,wax3,j1,hg,j6,o0,av,q4,q1,bzero,wax1]
        ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,wax3,hg,j6,o0,q2,q6,wax0,bzero,wax1]
        ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,wax3,hg,j6,o0,q2,q6,wax0,bzero,wax1]
        ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,q7,wax3,hg,j6,o0,q2,wax0,bzero,q1]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,wax3,hg,q0,o0,av,q4,q1,bzero,j7]
        ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,wax3,hg,q0,o0,q2,q6,wax0,bzero,j7]
        ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,wax3,hg,q0,o0,q2,q6,wax0,bzero,j7]
        ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,q7,wax3,hg,q0,o0,q2,wax0,bzero,j7]
    ·rcases nearDiv53 nuq3 with q5|⟨q5,q9⟩
     ·rcases nu2 with q2|q2
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,wax3,hg,q4,o1,t5,q8,o0,bzero,wax1]
         ·linarith only[t5,hk,o9,q2,o5,t4,o1,o3,o7,bone,wax3,hg,q4,q1,av,j4,o0,bzero,wax1]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,wax3,q2,hg,q4,q1,av,j4,o0,bzero,wax1]
         ·linarith only[t5,hk,o9,q2,o5,t4,o1,o3,o7,bone,j0,wax3,hg,q4,q1,av,o0,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,wax3,hg,q6,o1,t5,q8,o0,bzero,wax1]
         ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,wax3,q3,hg,q6,j4,o0,bzero,wax1]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,wax3,hg,q6,wax0,q0,av,j4,o0,bzero,wax1]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,j0,wax3,hg,q6,wax0,q0,av,o0,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,wax3,hg,q6,o1,t5,q8,o0,bzero,wax1]
         ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,wax3,hg,q6,q3,j4,o0,bzero,wax1]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,wax3,hg,q6,wax0,q0,av,j4,o0,bzero,wax1]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,j0,wax3,hg,q6,wax0,q0,av,o0,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,wax3,hg,q1,o1,t5,q8,o0,bzero,q7]
         ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,wax3,hg,q1,q3,j4,o0,bzero,q7]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,wax3,hg,q1,wax0,q0,av,j4,o0,bzero,q7]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,j0,wax3,hg,q1,wax0,q0,av,o0,bzero,q7]
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,wax3,hg,q4,o0,o1,t5,q8,bzero,wax1]
         ·linarith only[t5,hk,o9,q2,o5,t4,o1,o3,o7,bone,wax3,hg,q4,o0,q1,av,j4,bzero,wax1]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,wax3,q2,hg,q4,o0,q1,av,j4,bzero,wax1]
         ·linarith only[t5,hk,o9,q2,o5,t4,o1,o3,o7,bone,j0,wax3,hg,q4,o0,q1,av,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,wax3,hg,q6,o0,o1,t5,q8,bzero,wax1]
         ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,wax3,wax0,hg,q6,o0,j4,q0,bzero,wax1]
         ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,wax3,hg,q6,o0,wax0,j4,q0,bzero,wax1]
         ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,j0,wax3,hg,q6,o0,wax0,q0,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,wax3,hg,q6,o0,o1,t5,q8,bzero,wax1]
         ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,wax3,hg,q6,o0,wax0,j4,q0,bzero,wax1]
         ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,wax3,hg,q6,o0,wax0,j4,q0,bzero,wax1]
         ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,j0,wax3,hg,q6,o0,wax0,q0,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,wax3,hg,q1,o0,o1,t5,q8,bzero,q7]
         ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,wax3,hg,q1,o0,wax0,j4,q0,bzero,q7]
         ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,wax3,hg,q1,o0,wax0,j4,q0,bzero,q7]
         ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,j0,wax3,hg,q1,o0,wax0,q0,bzero,q7]
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,o5,t4,uv,ie,q1,bone,wax3,hg,q4,o1,o0,t5,q8,q2,bzero,wax1]
         ·linarith only[hk,o7,o5,t4,uv,ie,q1,bone,wax3,hg,q4,o1,o0,t5,j4,q2,bzero,wax1]
         ·linarith only[hk,o7,o5,t4,uv,ie,q1,bone,wax3,hg,q4,o1,o0,t5,j4,q2,bzero,wax1]
         ·linarith only[hk,o7,o5,t4,uv,ie,q1,bone,j0,wax3,hg,q4,o1,o0,t5,q2,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,wax3,hg,q6,o1,o0,t5,q8,bzero,wax1]
         ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,wax3,q1,hg,q6,o0,j4,q2,bzero,wax1]
         ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,wax3,hg,q6,q1,o0,j4,q2,bzero,wax1]
         ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,j0,wax3,hg,q6,q1,o0,q2,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,wax3,hg,q6,o1,o0,t5,q8,bzero,wax1]
         ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,wax3,hg,q6,q3,o0,j4,bzero,wax1]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,wax3,q0,hg,q6,wax0,o0,av,j4,bzero,wax1]
         ·linarith only[t5,hk,o9,q0,o5,t4,o1,o3,o7,bone,j0,wax3,hg,q6,wax0,o0,av,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,wax3,hg,q1,o1,o0,t5,q8,bzero,q7]
         ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,wax3,hg,q1,q3,o0,j4,bzero,q7]
         ·linarith only[t5,hk,o9,q0,o5,t4,o1,o3,o7,bone,wax3,hg,q1,wax0,o0,av,j4,bzero,q7]
         ·linarith only[t5,hk,o9,q0,o5,t4,o1,o3,o7,bone,j0,wax3,hg,q1,wax0,o0,av,bzero,q7]
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,wax3,hg,q4,q1,o1,q8,q2,bzero,wax1]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,wax3,hg,q4,q1,o1,j4,q2,bzero,wax1]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,wax3,hg,q4,q1,o1,j4,q2,bzero,wax1]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,j0,wax3,hg,q4,q1,o1,q2,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[t5,hk,o7,j1,o5,t4,ie,o0,uv,bone,wax3,hg,q6,q3,o1,q8,bzero,wax1]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,wax3,wax0,hg,q6,q0,o1,j4,bzero,wax1]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,wax3,hg,q6,wax0,q0,o1,j4,bzero,wax1]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,j0,wax3,hg,q6,wax0,q0,o1,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,wax3,j1,hg,q6,q3,o1,q8,bzero,wax1]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,wax3,hg,q6,wax0,q0,o1,j4,bzero,wax1]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,wax3,hg,q6,wax0,q0,o1,j4,bzero,wax1]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,j0,wax3,hg,q6,wax0,q0,o1,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[t5,hk,o7,j1,o5,t4,ie,o0,uv,bone,wax3,hg,q1,q3,o1,q8,bzero,q7]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,wax3,hg,q1,wax0,q0,o1,j4,bzero,q7]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,wax3,hg,q1,wax0,q0,o1,j4,bzero,q7]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,j0,wax3,hg,q1,wax0,q0,o1,bzero,q7]
     ·rcases nu2 with q2|q2
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[o1,t5,o9,q2,o5,t4,o7,o3,o0,av,bone,j0,wax3,hg,q4,q1,hk,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[o1,t5,o9,o5,t4,o7,o3,o0,av,bone,j0,wax3,hg,q6,wax0,q0,hk,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[o1,t5,o9,o5,t4,o7,o3,o0,av,bone,j0,wax3,hg,q6,wax0,q0,hk,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[o1,t5,o9,o5,t4,o7,o3,o0,av,bone,j0,wax3,hg,q1,wax0,q0,hk,bzero,q7]
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o9,q2,o5,t4,o1,o3,o7,bone,j0,wax3,hg,q4,o0,q1,av,hk,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o1,q0,o5,t4,uv,ie,o7,bone,j0,wax3,hg,q6,o0,wax0,hk,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o1,q0,o5,t4,uv,ie,o7,bone,j0,wax3,hg,q6,o0,wax0,hk,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[q3,q9,hg]
         ·linarith only[t5,o1,q0,o5,t4,uv,ie,o7,bone,j0,wax3,hg,q1,o0,wax0,hk,bzero,q7]
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[o7,q2,o5,t4,uv,ie,q1,bone,j0,wax3,hg,q4,o1,o0,t5,hk,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o1,q2,o5,t4,uv,ie,o7,bone,j0,wax3,hg,q6,q1,o0,hk,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o9,q0,o5,t4,o1,o3,o7,bone,j0,wax3,hg,q6,wax0,o0,av,hk,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[q3,q9,hg]
         ·linarith only[t5,o9,q0,o5,t4,o1,o3,o7,bone,j0,wax3,hg,q1,wax0,o0,av,hk,bzero,q7]
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o7,hk,o5,t4,ie,o0,uv,bone,j0,wax3,hg,q4,q1,o1,q2,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o7,hk,o5,t4,ie,o0,uv,bone,j0,wax3,hg,q6,wax0,q0,o1,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o7,hk,o5,t4,ie,o0,uv,bone,j0,wax3,hg,q6,wax0,q0,o1,bzero,q3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o7,hk,o5,t4,ie,o0,uv,bone,j0,wax3,hg,q1,wax0,q0,o1,bzero,q7]
   ·rcases nu3 with j1|j1
    ·rcases nu2 with q5|q5
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax1,j2,q0,q4,q5,bzero,wax3]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax1,j2,q0,q6,q5,bzero,wax3]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax1,j2,q0,q6,q5,bzero,wax3]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,q7,hg,q1,j2,q0,q5,bzero,wax3]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,j1,wax1,j6,q1,q4,bzero,wax3]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax1,j6,q0,q6,q5,bzero,wax3]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax1,j6,q0,q6,q5,bzero,wax3]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,q7,hg,q1,j6,q0,q5,bzero,wax3]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,j1,wax1,j6,q1,q4,bzero,wax3]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,j1,wax1,j6,q1,q6,bzero,wax3]
        ·linarith only[hk,o1,t5,o9,wax0,o5,t4,o7,o3,o0,av,bone,hg,j1,j6,lmu3,q2,q6,bzero,wax3]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,q7,hg,q1,j6,wax0,q2,bzero,wax3]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o1,t5,o9,j1,o5,t4,o7,o3,o0,av,bone,hg,j7,q0,q1,q4,bzero,wax3]
        ·linarith only[hk,o1,t5,o9,j1,o5,t4,o7,o3,o0,av,bone,hg,j7,q0,q1,q6,bzero,wax3]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,j7,q0,wax0,q2,q6,bzero,wax3]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,q7,hg,j7,q0,wax0,q2,bzero,wax3]
      ·rcases eqn2 with ⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,j2,o0,q0,av,q4,q5,bzero,wax3]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,j2,o0,q0,av,q6,q5,bzero,wax3]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,j2,o0,q0,av,q6,q5,bzero,wax3]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,q7,hg,q1,j2,o0,q0,av,q5,bzero,wax3]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,j1,wax1,j6,o0,q1,av,q4,bzero,wax3]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,j6,o0,q0,av,q6,q5,bzero,wax3]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax1,j6,o0,q0,av,q6,q5,bzero,wax3]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,q7,hg,q1,j6,o0,q0,av,q5,bzero,wax3]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,j1,wax1,j6,o0,q1,av,q4,bzero,wax3]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,j1,wax1,j6,o0,q1,av,q6,bzero,wax3]
        ·linarith only[t5,hk,o9,q0,o5,t4,o1,o3,o7,bone,hg,j1,j6,o0,lmu3,av,q6,q5,bzero,wax3]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,q7,hg,q1,j6,o0,q0,av,q5,bzero,wax3]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,j7,q0,o0,q1,av,q4,bzero,wax3]
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,j7,q0,o0,q1,av,q6,bzero,wax3]
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,j7,q0,o0,q1,av,q6,bzero,wax3]
        ·linarith only[t5,hk,o1,q2,o5,t4,uv,ie,o7,bone,q7,hg,j7,q0,o0,wax0,bzero,wax3]
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,hg,wax1,j2,o0,t5,q4,o1,bzero,wax3]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,hg,wax1,j2,o0,t5,q6,o1,bzero,wax3]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,hg,wax1,j2,o0,t5,q6,o1,bzero,wax3]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,q7,hg,q1,j2,o0,t5,o1,bzero,wax3]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,j1,wax1,j6,q1,o0,av,q4,bzero,wax3]
        ·linarith only[t5,hk,o1,q5,o5,t4,uv,ie,o7,bone,hg,wax1,j6,q0,o0,q6,bzero,wax3]
        ·linarith only[t5,hk,o1,q5,o5,t4,uv,ie,o7,bone,hg,wax1,j6,q0,o0,q6,bzero,wax3]
        ·linarith only[t5,hk,o1,q5,o5,t4,uv,ie,o7,bone,q7,hg,q1,j6,q0,o0,bzero,wax3]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,j1,wax1,j6,q1,o0,av,q4,bzero,wax3]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,j1,wax1,j6,q1,o0,av,q6,bzero,wax3]
        ·linarith only[t5,hk,o9,wax0,o5,t4,o1,o3,o7,bone,hg,j1,j6,lmu3,o0,av,q6,q2,bzero,wax3]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,q7,hg,q1,j6,wax0,o0,av,q2,bzero,wax3]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,j7,q0,q1,o0,av,q4,bzero,wax3]
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,j7,q0,q1,o0,av,q6,bzero,wax3]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,j7,q0,wax0,o0,av,q6,q2,bzero,wax3]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,q7,hg,j7,q0,wax0,o0,av,q2,bzero,wax3]
      ·rcases eqn2 with ⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,hg,wax1,j2,o0,t5,q4,o1,bzero,wax3]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,hg,wax1,j2,o0,t5,q6,o1,bzero,wax3]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,hg,wax1,j2,o0,t5,q6,o1,bzero,wax3]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,q7,hg,q1,j2,o0,t5,o1,bzero,wax3]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,j1,wax1,j6,o0,av,q4,q1,bzero,wax3]
        ·linarith only[t5,hk,o1,q5,o5,t4,uv,ie,o7,bone,hg,wax1,j6,o0,q6,q0,bzero,wax3]
        ·linarith only[t5,hk,o1,q5,o5,t4,uv,ie,o7,bone,hg,wax1,j6,o0,q6,q0,bzero,wax3]
        ·linarith only[t5,hk,o1,q5,o5,t4,uv,ie,o7,bone,q7,hg,q1,j6,o0,q0,bzero,wax3]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,j1,wax1,j6,o0,av,q4,q1,bzero,wax3]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,j1,wax1,j6,o0,av,q6,q1,bzero,wax3]
        ·linarith only[t5,hk,o9,q1,o5,t4,o1,o3,o7,bone,hg,j1,j6,o0,av,q6,lmu3,bzero,wax3]
        ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,q7,hg,q1,j6,o0,q2,wax0,bzero,wax3]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,j7,q0,o0,av,q4,q1,bzero,wax3]
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,j7,q0,o0,av,q6,q1,bzero,wax3]
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,j7,q0,o0,av,q6,q1,bzero,wax3]
        ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,q7,hg,j7,q0,o0,q2,wax0,bzero,wax3]
    ·rcases nearDiv53 nuq3 with q5|⟨q5,q9⟩
     ·rcases nu2 with q2|q2
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,hg,wax1,q4,o1,t5,q8,o0,bzero,wax3]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,q2,wax1,q4,q1,av,j4,o0,bzero,wax3]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,q2,wax1,q4,q1,av,j4,o0,bzero,wax3]
         ·linarith only[t5,hk,o9,q2,o5,t4,o1,o3,o7,bone,j0,hg,q3,q4,q1,av,o0,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,hg,wax1,q6,o1,t5,q8,o0,bzero,wax3]
         ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,hg,wax1,q6,q3,j4,o0,bzero,wax3]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,q2,wax1,q6,q1,av,j4,o0,bzero,wax3]
         ·linarith only[t5,hk,o9,q2,o5,t4,o1,o3,o7,bone,j0,hg,q3,q6,q1,av,o0,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,hg,wax1,q6,o1,t5,q8,o0,bzero,wax3]
         ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,hg,wax1,q6,q3,j4,o0,bzero,wax3]
         ·linarith only[t5,hk,o9,wax0,o5,t4,o1,o3,o7,bone,hg,q2,q6,lmu2,q0,av,j4,o0,bzero,wax3]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,j0,hg,q3,q6,wax0,q0,av,o0,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,hg,q7,q1,o1,t5,q8,o0,bzero,wax3]
         ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,hg,q7,q1,q3,j4,o0,bzero,wax3]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,q7,q1,wax0,q0,av,j4,o0,bzero,wax3]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,j0,hg,q7,q1,wax0,q0,av,o0,bzero,wax3]
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,hg,wax1,q4,o0,o1,t5,q8,bzero,wax3]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,q2,wax1,q4,o0,q1,av,j4,bzero,wax3]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,q2,wax1,q4,o0,q1,av,j4,bzero,wax3]
         ·linarith only[t5,hk,o9,q2,o5,t4,o1,o3,o7,bone,j0,hg,q3,q4,o0,q1,av,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,hg,wax1,q6,o0,o1,t5,q8,bzero,wax3]
         ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,hg,wax1,q6,o0,q3,j4,bzero,wax3]
         ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,q2,wax1,q6,o0,q1,av,j4,bzero,wax3]
         ·linarith only[t5,hk,o9,q2,o5,t4,o1,o3,o7,bone,j0,hg,q3,q6,o0,q1,av,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,hg,wax1,q6,o0,o1,t5,q8,bzero,wax3]
         ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,hg,wax1,q6,o0,q3,j4,bzero,wax3]
         ·linarith only[t5,hk,o9,q1,o5,t4,o1,o3,o7,bone,hg,q2,q6,o0,lmu2,av,j4,bzero,wax3]
         ·linarith only[t5,hk,o9,q2,o5,t4,o1,o3,o7,bone,j0,hg,q3,q6,o0,q1,av,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,hg,q7,q1,o0,o1,t5,q8,bzero,wax3]
         ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,hg,q7,q1,o0,q3,j4,bzero,wax3]
         ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,hg,q7,q1,o0,wax0,j4,q0,bzero,wax3]
         ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,j0,hg,q7,q1,o0,wax0,q0,bzero,wax3]
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,o5,t4,uv,ie,q1,bone,hg,wax1,q4,o1,o0,t5,q8,q2,bzero,wax3]
         ·linarith only[hk,o7,o5,t4,uv,ie,q1,bone,hg,wax1,q4,o1,o0,t5,j4,q2,bzero,wax3]
         ·linarith only[hk,o7,o5,t4,uv,ie,q1,bone,hg,wax1,q4,o1,o0,t5,j4,q2,bzero,wax3]
         ·linarith only[hk,o7,o5,t4,uv,ie,q1,bone,j0,hg,q3,q4,o1,o0,t5,q2,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,hg,wax1,q6,o1,o0,t5,q8,bzero,wax3]
         ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,hg,wax1,q6,q1,o0,j4,q2,bzero,wax3]
         ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,hg,wax1,q6,q1,o0,j4,q2,bzero,wax3]
         ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,j0,hg,q3,q6,q1,o0,q2,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,hg,wax1,q6,o1,o0,t5,q8,bzero,wax3]
         ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,hg,wax1,q6,q3,o0,j4,bzero,wax3]
         ·linarith only[t5,hk,o9,wax0,o5,t4,o1,o3,o7,bone,hg,q0,q6,lmu,o0,av,j4,bzero,wax3]
         ·linarith only[t5,hk,o9,q0,o5,t4,o1,o3,o7,bone,j0,hg,q3,q6,wax0,o0,av,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[hk,o7,j1,o5,t4,uv,ie,q3,bone,hg,q7,q1,o1,o0,t5,q8,bzero,wax3]
         ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,hg,q7,q1,q3,o0,j4,bzero,wax3]
         ·linarith only[t5,hk,o9,q0,o5,t4,o1,o3,o7,bone,hg,q7,q1,wax0,o0,av,j4,bzero,wax3]
         ·linarith only[t5,hk,o9,q0,o5,t4,o1,o3,o7,bone,j0,hg,q7,q1,wax0,o0,av,bzero,wax3]
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax1,q4,q1,o1,q8,q2,bzero,wax3]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax1,q4,q1,o1,j4,q2,bzero,wax3]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax1,q4,q1,o1,j4,q2,bzero,wax3]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,j0,hg,q3,q4,q1,o1,q2,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,j1,wax1,q6,q3,o1,q8,bzero,wax3]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax1,q6,q1,o1,j4,q2,bzero,wax3]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax1,q6,q1,o1,j4,q2,bzero,wax3]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,j0,hg,q3,q6,q1,o1,q2,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,j1,wax1,q6,q3,o1,q8,bzero,wax3]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,j1,wax1,q6,q3,o1,j4,bzero,wax3]
         ·linarith only[t5,hk,o7,wax0,o5,t4,ie,o0,uv,bone,hg,j1,q6,lmu3,q0,o1,j4,bzero,wax3]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,j0,hg,q3,q6,wax0,q0,o1,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[t5,hk,o7,j1,o5,t4,ie,o0,uv,bone,hg,q7,q1,q3,o1,q8,bzero,wax3]
         ·linarith only[t5,hk,o7,j1,o5,t4,ie,o0,uv,bone,hg,q7,q1,q3,o1,j4,bzero,wax3]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,q7,q1,wax0,q0,o1,j4,bzero,wax3]
         ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,j0,hg,q7,q1,wax0,q0,o1,bzero,wax3]
     ·rcases nu2 with q2|q2
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[o1,t5,o9,q2,o5,t4,o7,o3,o0,av,bone,j0,hg,q3,q4,q1,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[o1,t5,o9,q2,o5,t4,o7,o3,o0,av,bone,j0,hg,q3,q6,q1,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[o1,t5,o9,o5,t4,o7,o3,o0,av,bone,j0,hg,q3,q6,wax0,q0,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[o1,t5,o9,o5,t4,o7,o3,o0,av,bone,j0,hg,q7,q1,wax0,q0,hk,bzero,wax3]
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o9,q2,o5,t4,o1,o3,o7,bone,j0,hg,q3,q4,o0,q1,av,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o9,q2,o5,t4,o1,o3,o7,bone,j0,hg,q3,q6,o0,q1,av,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o9,q2,o5,t4,o1,o3,o7,bone,j0,hg,q3,q6,o0,q1,av,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[q3,q9,hg]
         ·linarith only[t5,o1,q0,o5,t4,uv,ie,o7,bone,j0,hg,q7,q1,o0,wax0,hk,bzero,wax3]
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[o7,q2,o5,t4,uv,ie,q1,bone,j0,hg,q3,q4,o1,o0,t5,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o1,q2,o5,t4,uv,ie,o7,bone,j0,hg,q3,q6,q1,o0,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o9,q0,o5,t4,o1,o3,o7,bone,j0,hg,q3,q6,wax0,o0,av,hk,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[q3,q9,hg]
         ·linarith only[t5,o9,q0,o5,t4,o1,o3,o7,bone,j0,hg,q7,q1,wax0,o0,av,hk,bzero,wax3]
       ·rcases eqn2 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o7,hk,o5,t4,ie,o0,uv,bone,j0,hg,q3,q4,q1,o1,q2,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o7,hk,o5,t4,ie,o0,uv,bone,j0,hg,q3,q6,q1,o1,q2,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,hg,q3]
         ·linarith only[t5,o7,hk,o5,t4,ie,o0,uv,bone,j0,hg,q3,q6,wax0,q0,o1,bzero,wax3]
        ·rcases eqn3 with ⟨q3,q8⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0⟩
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,hg,q3]
         ·linarith only[q9,q3,hg]
         ·linarith only[t5,o7,hk,o5,t4,ie,o0,uv,bone,j0,hg,q7,q1,wax0,q0,o1,bzero,wax3]
   ·rcases nu3 with j1|j1
    ·rcases nu2 with q5|q5
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax0,j2,q0,q4,q5,bzero,wax2]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax0,j2,q0,q6,q5,bzero,wax2]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax0,j2,q0,q6,q5,bzero,wax2]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,q7,hg,wax0,j2,q0,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o1,t5,o9,j1,o5,t4,o7,o3,o0,av,bone,hg,wax0,j6,q1,q4,bzero,wax2]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax0,j6,q0,q6,q5,bzero,wax2]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax0,j6,q0,q6,q5,bzero,wax2]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,q7,hg,wax0,j6,q0,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o1,t5,o9,j1,o5,t4,o7,o3,o0,av,bone,hg,wax0,j6,q1,q4,bzero,wax2]
        ·linarith only[hk,o1,t5,o9,j1,o5,t4,o7,o3,o0,av,bone,hg,wax0,j6,q1,q6,bzero,wax2]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,hg,wax0,j6,q0,q6,q5,bzero,wax2]
        ·linarith only[hk,o1,t5,o9,o5,t4,o7,o3,o0,av,bone,q7,hg,wax0,j6,q0,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o1,t5,o9,j1,o5,t4,o7,o3,o0,av,bone,hg,j7,wax0,q1,q4,bzero,wax2]
        ·linarith only[hk,o1,t5,o9,j1,o5,t4,o7,o3,o0,av,bone,hg,j7,wax0,q1,q6,bzero,wax2]
        ·linarith only[hk,o1,t5,o9,j1,o5,t4,o7,o3,o0,av,bone,hg,j7,wax0,q1,q6,bzero,wax2]
        ·linarith only[hk,o1,t5,ie,j1,g0x0,t4,o7,uk,o0,av,bone,q7,cm,j7,lmu3,o8,bzero,wax2]
      ·rcases eqn2 with ⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax0,j2,o0,q0,av,q4,q5,bzero,wax2]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax0,j2,o0,q0,av,q6,q5,bzero,wax2]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax0,j2,o0,q0,av,q6,q5,bzero,wax2]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,q7,hg,wax0,j2,o0,q0,av,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,wax0,j6,o0,q1,av,q4,bzero,wax2]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax0,j6,o0,q0,av,q6,q5,bzero,wax2]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax0,j6,o0,q0,av,q6,q5,bzero,wax2]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,q7,hg,wax0,j6,o0,q0,av,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,wax0,j6,o0,q1,av,q4,bzero,wax2]
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,wax0,j6,o0,q1,av,q6,bzero,wax2]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,hg,wax0,j6,o0,q0,av,q6,q5,bzero,wax2]
        ·linarith only[t5,hk,o9,o5,t4,o1,o3,o7,bone,q7,hg,wax0,j6,o0,q0,av,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,j7,wax0,o0,q1,av,q4,bzero,wax2]
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,j7,wax0,o0,q1,av,q6,bzero,wax2]
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,j7,wax0,o0,q1,av,q6,bzero,wax2]
        ·linarith only[t5,hk,ie,j1,g0x0,t4,o1,uk,o7,bone,q7,cm,j7,o0,lmu3,av,o8,bzero,wax2]
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,hg,wax0,j2,o0,t5,q4,o1,bzero,wax2]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,hg,wax0,j2,o0,t5,q6,o1,bzero,wax2]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,hg,wax0,j2,o0,t5,q6,o1,bzero,wax2]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,q7,hg,wax0,j2,o0,t5,o1,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,wax0,j6,q1,o0,av,q4,bzero,wax2]
        ·linarith only[t5,hk,o1,q5,o5,t4,uv,ie,o7,bone,hg,wax0,j6,q0,o0,q6,bzero,wax2]
        ·linarith only[t5,hk,o1,q5,o5,t4,uv,ie,o7,bone,hg,wax0,j6,q0,o0,q6,bzero,wax2]
        ·linarith only[t5,hk,o1,q5,o5,t4,uv,ie,o7,bone,q7,hg,wax0,j6,q0,o0,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,wax0,j6,q1,o0,av,q4,bzero,wax2]
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,wax0,j6,q1,o0,av,q6,bzero,wax2]
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,wax0,j6,q1,o0,av,q6,bzero,wax2]
        ·linarith only[t5,hk,o1,q5,o5,t4,uv,ie,o7,bone,q7,hg,wax0,j6,q0,o0,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,j7,wax0,q1,o0,av,q4,bzero,wax2]
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,j7,wax0,q1,o0,av,q6,bzero,wax2]
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,j7,wax0,q1,o0,av,q6,bzero,wax2]
        ·linarith only[t5,hk,ie,j1,g0x0,t4,o1,uk,o7,bone,q7,cm,j7,lmu3,o0,av,o8,bzero,wax2]
      ·rcases eqn2 with ⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,hg,wax0,j2,o0,t5,q4,o1,bzero,wax2]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,hg,wax0,j2,o0,t5,q6,o1,bzero,wax2]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,hg,wax0,j2,o0,t5,q6,o1,bzero,wax2]
        ·linarith only[hk,o7,q5,o5,t4,uv,ie,q0,bone,q7,hg,wax0,j2,o0,t5,o1,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,wax0,j6,o0,av,q4,q1,bzero,wax2]
        ·linarith only[t5,hk,o1,q5,o5,t4,uv,ie,o7,bone,hg,wax0,j6,o0,q6,q0,bzero,wax2]
        ·linarith only[t5,hk,o1,q5,o5,t4,uv,ie,o7,bone,hg,wax0,j6,o0,q6,q0,bzero,wax2]
        ·linarith only[t5,hk,o1,q5,o5,t4,uv,ie,o7,bone,q7,hg,wax0,j6,o0,q0,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,wax0,j6,o0,av,q4,q1,bzero,wax2]
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,wax0,j6,o0,av,q6,q1,bzero,wax2]
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,wax0,j6,o0,av,q6,q1,bzero,wax2]
        ·linarith only[t5,hk,o1,q5,o5,t4,uv,ie,o7,bone,q7,hg,wax0,j6,o0,q0,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,j7,wax0,o0,av,q4,q1,bzero,wax2]
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,j7,wax0,o0,av,q6,q1,bzero,wax2]
        ·linarith only[t5,hk,o9,j1,o5,t4,o1,o3,o7,bone,hg,j7,wax0,o0,av,q6,q1,bzero,wax2]
        ·linarith only[t5,hk,ie,j1,g0x0,t4,o1,uk,o7,bone,q7,cm,j7,o0,av,o8,lmu3,bzero,wax2]
    ·rcases nu2 with q5|q5
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,j1,o5,t4,uv,ie,q1,bone,hg,wax0,j2,o1,t5,q4,o0,bzero,wax2]
        ·linarith only[t5,hk,o9,q5,o5,t4,o1,o3,o7,bone,hg,wax0,j2,q0,av,q6,o0,bzero,wax2]
        ·linarith only[t5,hk,o9,q5,o5,t4,o1,o3,o7,bone,hg,wax0,j2,q0,av,q6,o0,bzero,wax2]
        ·linarith only[t5,hk,o9,q5,o5,t4,o1,o3,o7,bone,q7,hg,wax0,j2,q0,av,o0,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,j1,o5,t4,uv,ie,q1,bone,hg,wax0,j6,o1,t5,q4,o0,bzero,wax2]
        ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,hg,wax0,j6,q1,q6,o0,bzero,wax2]
        ·linarith only[t5,hk,o9,q5,o5,t4,o1,o3,o7,bone,hg,wax0,j6,q0,av,q6,o0,bzero,wax2]
        ·linarith only[t5,hk,o9,q5,o5,t4,o1,o3,o7,bone,q7,hg,wax0,j6,q0,av,o0,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,j1,o5,t4,uv,ie,q1,bone,hg,wax0,j6,o1,t5,q4,o0,bzero,wax2]
        ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,hg,wax0,j6,q1,q6,o0,bzero,wax2]
        ·linarith only[t5,hk,o9,q5,o5,t4,o1,o3,o7,bone,hg,wax0,j6,q0,av,q6,o0,bzero,wax2]
        ·linarith only[t5,hk,o9,q5,o5,t4,o1,o3,o7,bone,q7,hg,wax0,j6,q0,av,o0,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,j1,o5,t4,uv,ie,q1,bone,hg,j7,wax0,o1,t5,q4,o0,bzero,wax2]
        ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,hg,j7,wax0,q1,q6,o0,bzero,wax2]
        ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,hg,j7,wax0,q1,q6,o0,bzero,wax2]
        ·linarith only[t5,hk,ie,q5,g0x0,t4,o1,uk,o7,bone,q7,cm,j7,lmu2,av,o8,o0,bzero,wax2]
      ·rcases eqn2 with ⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,j1,o5,t4,uv,ie,q1,bone,hg,wax0,j2,o0,o1,t5,q4,bzero,wax2]
        ·linarith only[t5,hk,o9,q5,o5,t4,o1,o3,o7,bone,hg,wax0,j2,o0,q0,av,q6,bzero,wax2]
        ·linarith only[t5,hk,o9,q5,o5,t4,o1,o3,o7,bone,hg,wax0,j2,o0,q0,av,q6,bzero,wax2]
        ·linarith only[t5,hk,o9,q5,o5,t4,o1,o3,o7,bone,q7,hg,wax0,j2,o0,q0,av,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,j1,o5,t4,uv,ie,q1,bone,hg,wax0,j6,o0,o1,t5,q4,bzero,wax2]
        ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,hg,wax0,j6,o0,q1,q6,bzero,wax2]
        ·linarith only[t5,hk,o9,q5,o5,t4,o1,o3,o7,bone,hg,wax0,j6,o0,q0,av,q6,bzero,wax2]
        ·linarith only[t5,hk,o9,q5,o5,t4,o1,o3,o7,bone,q7,hg,wax0,j6,o0,q0,av,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,j1,o5,t4,uv,ie,q1,bone,hg,wax0,j6,o0,o1,t5,q4,bzero,wax2]
        ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,hg,wax0,j6,o0,q1,q6,bzero,wax2]
        ·linarith only[t5,hk,o9,q5,o5,t4,o1,o3,o7,bone,hg,wax0,j6,o0,q0,av,q6,bzero,wax2]
        ·linarith only[t5,hk,o9,q5,o5,t4,o1,o3,o7,bone,q7,hg,wax0,j6,o0,q0,av,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,j1,o5,t4,uv,ie,q1,bone,hg,j7,wax0,o0,o1,t5,q4,bzero,wax2]
        ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,hg,j7,wax0,o0,q1,q6,bzero,wax2]
        ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,hg,j7,wax0,o0,q1,q6,bzero,wax2]
        ·linarith only[t5,hk,ie,q5,g0x0,t4,o1,uk,o7,bone,q7,cm,j7,o0,lmu2,av,o8,bzero,wax2]
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,o5,t4,uv,ie,q0,bone,hg,wax0,j2,o1,o0,t5,q4,q5,bzero,wax2]
        ·linarith only[hk,o7,o5,t4,uv,ie,q0,bone,hg,wax0,j2,o1,o0,t5,q6,q5,bzero,wax2]
        ·linarith only[hk,o7,o5,t4,uv,ie,q0,bone,hg,wax0,j2,o1,o0,t5,q6,q5,bzero,wax2]
        ·linarith only[hk,o7,o5,t4,uv,ie,q0,bone,q7,hg,wax0,j2,o1,o0,t5,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,j1,o5,t4,uv,ie,q1,bone,hg,wax0,j6,o1,o0,t5,q4,bzero,wax2]
        ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,hg,wax0,j6,q0,o0,q6,q5,bzero,wax2]
        ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,hg,wax0,j6,q0,o0,q6,q5,bzero,wax2]
        ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,q7,hg,wax0,j6,q0,o0,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,j1,o5,t4,uv,ie,q1,bone,hg,wax0,j6,o1,o0,t5,q4,bzero,wax2]
        ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,hg,wax0,j6,q1,o0,q6,bzero,wax2]
        ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,hg,wax0,j6,q0,o0,q6,q5,bzero,wax2]
        ·linarith only[t5,hk,o1,o5,t4,uv,ie,o7,bone,q7,hg,wax0,j6,q0,o0,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[hk,o7,j1,o5,t4,uv,ie,q1,bone,hg,j7,wax0,o1,o0,t5,q4,bzero,wax2]
        ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,hg,j7,wax0,q1,o0,q6,bzero,wax2]
        ·linarith only[t5,hk,o1,j1,o5,t4,uv,ie,o7,bone,hg,j7,wax0,q1,o0,q6,bzero,wax2]
        ·linarith only[t5,hk,ie,q2,g0x0,t4,o1,uk,o7,bone,q7,cm,j7,lmu,o0,av,o8,bzero,wax2]
      ·rcases eqn2 with ⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax0,j2,q0,o1,q4,q5,bzero,wax2]
        ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax0,j2,q0,o1,q6,q5,bzero,wax2]
        ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax0,j2,q0,o1,q6,q5,bzero,wax2]
        ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,q7,hg,wax0,j2,q0,o1,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o7,j1,o5,t4,ie,o0,uv,bone,hg,wax0,j6,q1,o1,q4,bzero,wax2]
        ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax0,j6,q0,o1,q6,q5,bzero,wax2]
        ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax0,j6,q0,o1,q6,q5,bzero,wax2]
        ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,q7,hg,wax0,j6,q0,o1,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o7,j1,o5,t4,ie,o0,uv,bone,hg,wax0,j6,q1,o1,q4,bzero,wax2]
        ·linarith only[t5,hk,o7,j1,o5,t4,ie,o0,uv,bone,hg,wax0,j6,q1,o1,q6,bzero,wax2]
        ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,hg,wax0,j6,q0,o1,q6,q5,bzero,wax2]
        ·linarith only[t5,hk,o7,o5,t4,ie,o0,uv,bone,q7,hg,wax0,j6,q0,o1,q5,bzero,wax2]
       ·rcases eqn3 with ⟨q1,q4⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7,q6⟩|⟨q1,q4,q7⟩
        ·linarith only[t5,hk,o7,j1,o5,t4,ie,o0,uv,bone,hg,j7,wax0,q1,o1,q4,bzero,wax2]
        ·linarith only[t5,hk,o7,j1,o5,t4,ie,o0,uv,bone,hg,j7,wax0,q1,o1,q6,bzero,wax2]
        ·linarith only[t5,hk,o7,j1,o5,t4,ie,o0,uv,bone,hg,j7,wax0,q1,o1,q6,bzero,wax2]
        ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
         ·linarith only[t5,hk,o7,g0x0,h.q.hK,o1,ie,o0,q3,q7,cm,j7,wax0,ur,ue,bzero,wax2]
         ·linarith only[h.q.hK,hk,o1,q3,o7,g0x0,h.bi,h.q.hs,o0,bone,un,q7,cm,j7,wax0,rv,wax2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with j1|j1
   ·rcases nu2 with q5|q5
    ·rcases nu with q2|q2
     ·linarith only[hk,o1,t5,o9,j1,o3,t4,o7,cm,o0,av,bone,y2,o8,y,lmu3,q2,y3,q5,bzero,g0x0]
     ·linarith only[cm,hk,q2,o9,j1,t5,t4,o1,un,o7,bone,y,o0,o8,lmu3,y2,av,y3,q5,bzero,g0x0]
    ·rcases nu with q2|q2
     ·linarith only[cm,hk,q5,ie,j1,t5,t4,o1,un,o7,bone,y2,o0,lmu3,o8,y,av,y3,q2,bzero,g0x0]
     ·linarith only[cm,hk,q5,ie,j1,t5,t4,o1,uk,o7,bone,y2,o0,o8,y,q2,av,y3,lmu3,bzero,g0x0]
   ·rcases nearDiv53 nuq3 with q5|⟨q5,q9⟩
    ·rcases nu2 with q2|q2
     ·rcases nu with q0|q0
      ·linarith only[cm,hk,j1,o9,q2,t5,t4,o1,o3,o7,bone,q5,o0,lmu2,y,y2,q0,av,y3,bzero,g0x0]
      ·linarith only[cm,hk,j1,o9,q2,t5,t4,o1,un,o7,bone,y,o0,q5,lmu2,y2,av,y3,q0,bzero,g0x0]
     ·rcases nu with q0|q0
      ·linarith only[cm,hk,j1,ie,q0,t5,t4,o1,un,o7,bone,y2,o0,lmu,q5,y,av,y3,q2,bzero,g0x0]
      ·linarith only[t5,hk,o7,j1,ie,t4,cm,o0,uv,bone,y2,q5,y,lmu3,q0,o1,y3,q2,bzero,g0x0]
    ·rcases nu2 with q2|q2
     ·rcases nu with q0|q0
      ·linarith only[o8,o1,lmu2,o9,q2,o3,t4,o7,cm,o0,av,bone,t5,y,y2,q0,y3,hk,bzero,g0x0]
      ·linarith only[cm,o8,q0,o9,q2,t5,t4,o1,lmu2,o7,bone,un,o0,y,y2,av,y3,hk,bzero,g0x0]
     ·rcases nu with q0|q0
      ·linarith only[cm,o8,q2,ie,q0,t5,t4,o1,lmu,o7,bone,un,o0,y,y2,av,y3,hk,bzero,g0x0]
      ·rcases h.bucket hg with q1|⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4⟩
       ·linarith only[q1,g0x0]
       ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
        ·linarith only[t5,q5,o7,hk,h.q.hK,o1,ie,o0,q3,q4,y2,ur,y,q0,o8,y3,q2,bzero,g0x0]
        ·linarith only[h.q.hK,q5,o1,q3,o7,hk,h.bi,ie,o0,bone,un,q4,y2,rv,y,q0,y3,q2,g0x0]
       ·linarith only[h.q.hK,q5,o7,q4,h.bi,o1,ie,o0,bone,hk,y2,ur,y,q0,ue,y3,q2,bzero,q1]
       ·linarith only[h.q.hK,q5,o7,q4,h.bi,o1,ie,o0,bone,hk,y2,ur,y,q0,ue,y3,q2,bzero,q1]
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
   ·rcases extra with ⟨j1,f0,f3,f5⟩|⟨j1,f0,f3⟩|⟨j1,f0,f3⟩|⟨j1,f0⟩|⟨j1,f0,f3,f5⟩|⟨j1,f0,f3⟩|⟨j1,f0,f3,_⟩|⟨j1,f0⟩
    ·linarith only[j1,wax0]
    ·linarith only[j1,wax0]
    ·rcases extraJ with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8,_⟩|⟨q5,q9⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,wax2,f3,j8,bzero,wax0]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
    ·linarith only[wax0,j1]
    ·linarith only[wax0,j1]
    ·linarith only[wax0,j1]
    ·linarith only[wax0,j1]
    ·linarith only[wax0,j1]
   ·rcases extra with ⟨j1,f0,f3,f5⟩|⟨j1,f0,f3⟩|⟨j1,f0,f3⟩|⟨j1,f0⟩|⟨j1,f0,f3,f5⟩|⟨j1,f0,f3⟩|⟨j1,f0,f3,_⟩|⟨j1,f0⟩
    ·linarith only[j1,wax0]
    ·linarith only[j1,wax0]
    ·linarith only[j1,wax0]
    ·rcases extraJ with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8,_⟩|⟨q5,q9⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
      ·rcases splitGap53 h.q.hp (by decide) (57) with q0|q0
       ·linarith only[q0,high.eq,ie,h.b0,h.so,h.q.hc,h.q.ha,av,hg,h.pay.pos,h.q.hv.1,q2,h.q.hL,wax1,f0,q9,bzero,wax0]
       ·rcases h.uCases with q1|⟨q1,q4,q7,q6,g4⟩
        ·rcases h.highCash64 high with ⟨q3,q8⟩|q3|⟨q3,q8,j0,j4⟩|⟨q3,q8,j0,j4⟩
         ·linarith only[q3,q1,q2]
         ·linarith only[q0,high.eq,h.q.hi,h.q.he.1,g0x0,h.bi,wax0,h.pay.pos,ie,q2,q1,h.q.hL,wax1,f0,q3,q9,bzero,cm]
         ·linarith only[wax0,q8,h.so,ie,h.q.hc,h.b0,high.eq,hg,h.pay.pos,q1,q2,h.q.hL,wax1,f0,h.q.he.1,q9,bzero,h.q.hi]
         ·linarith only[h.q.hv.2,high.eq,h.so,h.q.he.2,hw,h.b0,j0,hg,h.q.hv.1,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (58) with q3|q3
         ·linarith only[hg,high.eq,q3,q7,uv,h.q.hc,h.b0,wax0,h.so,ie,h.q.hv.1,q2,h.q.hL,wax1,f0,h.pay.pos,q9,bzero]
         ·linarith only[q3,cm,h.so,h.q.he.1,g0x0,h.b0,wax0,uv,h.q.hi,h.q.hv.1,q2,h.q.hL,wax1,f0,h.pay.pos,q9,bzero]
      ·rcases splitGap53 h.q.hp (by decide) (57) with q0|q0
       ·linarith only[q2,high.eq,bone,h.b0,h.so,h.q.hc,h.q.ha,h.q.hv.1,hg,h.pay.pos,ie,q0,h.q.hL,wax1,f0,q9,un,wax0]
       ·linarith only[q2,q0,h.q.hi,bone,g0x0,h.b0,wax0,h.pay.pos,ie,h.q.he.1,h.q.hL,wax1,f0,h.so,q9,un,cm]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
    ·linarith only[wax0,j1]
    ·linarith only[wax0,j1]
    ·linarith only[wax0,j1]
    ·linarith only[wax0,j1]
   ·rcases extra with ⟨j1,f0,f3,f5⟩|⟨j1,f0,f3⟩|⟨j1,f0,f3⟩|⟨j1,f0⟩|⟨j1,f0,f3,f5⟩|⟨j1,f0,f3⟩|⟨j1,f0,f3,_⟩|⟨j1,f0⟩
    ·linarith only[j1,wax0]
    ·linarith only[j1,wax0]
    ·linarith only[j1,wax0]
    ·linarith only[j1,wax0]
    ·rcases extraJ with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8,_⟩|⟨q5,q9⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
      ·rcases step53 r (102) with q0|q0
       ·rcases splitGap53 h.q.hp (by decide) (50) with q1|q1
        ·linarith only[h.b0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,q1,hg,h.q.he.2,wax0]
        ·linarith only[q0,q1,high.eq,h.b0,h.q.ha,h.q.hv.1,h.so,hg,ie,wax0]
       ·rcases h.uCases with q1|⟨q1,q4,q7,q6,g4⟩
        ·rcases splitGap53 h.q.hp (by decide) (51) with q3|q3
         ·rcases h.vCases with f8|⟨f8,g5,g6,g8,g9,y0⟩
          ·linarith only[h.q.hi,h.pay.pos,h.so,q1,cm,g0x0,h.b0,f8,q3,q0,q2,wax1,wax3,f5,f1,bzero,wax0]
          ·linarith only[h.q.he.2,g5,q3,g8,hg,high.eq,wax0]
         ·rcases step53 k (77) with f8|f8
          ·linarith only[h.b0,h.pay.pos,q1,f8,g0x0,h.so,ie,q3,cm,q2,wax1,wax3,f5,h.q.hv.1,f1,bzero,wax0]
          ·linarith only[ie,q3,h.pay.pos,f8,h.q.he.1,g0x0,h.bi,cm,h.q.hi,q2,wax1,wax3,f5,q1,f1,bzero,wax0]
        ·rcases step53 k (77) with q3|q3
         ·rcases step53 e (0) with f8|f8
          ·linarith only[h.so,h.q.hv.1,hg,q3,f8,h.b0,q7,high.eq,ie,wax0]
          ·rcases splitGap53 h.q.hp (by decide) (51) with g2|g2
           ·linarith only[h.so,g2,h.q.hv.1,h.q.he.2,hg,h.b0,q7,high.eq,h.q.hv.2,wax0]
           ·linarith only[h.so,cm,f8,um,q3,h.pay.pos,g0x0,h.b0,g2,h.q.hv.1,q2,wax1,wax3,f5,f1,bzero,wax0]
         ·rcases h.fix with f8|⟨f8,g5,g6⟩
          ·linarith only[q4,f8]
          ·rcases step53 r (104) with g2|g2
           ·linarith only[q7,g2,high.eq,q3,hg,wax0]
           ·rcases splitGap53 h.q.hp (by decide) (52) with g7|g7
            ·linarith only[g6,g2,q3,high.eq,h.q.hi,cm,g0x0,h.bi,g7,g5,uv,wax0,wax1,wax3,f5,bone,f1,q2]
            ·linarith only[g6,h.q.hi,high.eq,h.bi,g7,ie,g0x0,h.q.he.1,cm,uv,bone,wax1,wax3,f5,q3,f1,q2,wax0]
      ·rcases step53 r (102) with q0|q0
       ·rcases splitGap53 h.q.hp (by decide) (50) with q1|q1
        ·linarith only[h.b0,high.eq,h.q.hv.2,h.q.ha,h.so,hg,h.q.he.2,q1,h.q.hv.1,wax0]
        ·linarith only[q0,q1,high.eq,h.b0,h.q.ha,h.q.hv.1,hg,ie,h.so,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (51) with q1|q1
        ·linarith only[q0,h.q.hi,un,bone,av,h.q.hc,h.b0,la,hg,q2,high.eq,h.pay.pos,wax1,wax3,f5,f1,q1,wax0]
        ·rcases step53 k (77) with q3|q3
         ·linarith only[h.b0,h.pay.pos,un,q3,g0x0,h.so,ie,q1,q2,bone,wax1,wax3,f5,h.q.hv.1,f1,cm,wax0]
         ·linarith only[ie,q1,h.pay.pos,h.q.he.1,g0x0,h.bi,un,q2,h.q.hi,bone,cm,wax1,wax3,f5,q3,f1,wax0]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
    ·linarith only[wax0,j1]
    ·linarith only[wax0,j1]
    ·linarith only[wax0,j1]
   ·rcases extra with ⟨j1,f0,f3,f5⟩|⟨j1,f0,f3⟩|⟨j1,f0,f3⟩|⟨j1,f0⟩|⟨j1,f0,f3,f5⟩|⟨j1,f0,f3⟩|⟨j1,f0,f3,_⟩|⟨j1,f0⟩
    ·linarith only[j1,wax0]
    ·linarith only[j1,wax0]
    ·linarith only[j1,wax0]
    ·linarith only[j1,wax0]
    ·linarith only[j1,wax0]
    ·rcases extraJ with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8,_⟩|⟨q5,q9⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
      ·rcases step53 r (89) with q0|q0
       ·linarith only[h.q.hv.1,h.so,q0,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,q2,h.q.hL,wax2,f3,j8,bzero,wax0]
       ·rcases h.uCases with q1|⟨q1,q4,q7,q6,g4⟩
        ·rcases step53 k (83) with q3|q3
         ·linarith only[ie,h.pay.pos,h.q.hv.1,q3,g0x0,h.b0,cm,q0,h.so,q1,q2,h.q.hL,wax2,f3,j8,bzero,wax0]
         ·linarith only[ie,high.eq,q3,h.q.he.1,h.q.hi,av,h.q.hc,h.bi,hg,h.pay.pos,q2,q1,h.q.hL,wax2,f3,j8,bzero,wax0]
        ·rcases step53 r (91) with q3|q3
         ·linarith only[high.eq,h.so,q7,h.q.hv.1,h.q.hc,q3,ie,hg,h.b0,um,q2,h.q.hL,wax2,f3,h.pay.pos,j8,bzero,wax0]
         ·linarith only[q3,h.q.hv.1,h.so,uv,g0x0,cm,h.q.hi,h.q.he.1,h.b0,q2,h.q.hL,wax2,f3,h.pay.pos,j8,bzero,wax0]
      ·rcases step53 r (89) with q0|q0
       ·linarith only[h.q.hv.1,h.so,bone,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,q2,un,ie,h.q.hL,wax2,f3,j8,q0,wax0]
       ·rcases step53 k (83) with q1|q1
        ·linarith only[ie,q2,bone,q1,g0x0,h.b0,cm,q0,h.so,un,h.pay.pos,h.q.hL,wax2,f3,j8,h.q.hv.1,wax0]
        ·linarith only[ie,high.eq,q1,h.q.he.1,bone,av,h.q.hc,h.bi,hg,q2,un,h.pay.pos,h.q.hL,wax2,f3,j8,h.q.hi,wax0]
     ·linarith only[wax0,q5]
     ·linarith only[wax0,q5]
    ·linarith only[wax0,j1]
    ·linarith only[wax0,j1]
   ·rcases h.mains60 high with ⟨j1,f0⟩|⟨j1,f0,f3,f5⟩|⟨j1,f0,f3,f5⟩|⟨j1,f0,f3,f5,f9⟩|⟨j1,f0,f3,f5,f9⟩
    ·rcases h.cash67 with q5|⟨q5,q9⟩
     ·linarith only[j1,q5]
     ·rcases extra with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9,_⟩|⟨q2,j5⟩
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·rcases extraJ with ⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7,_⟩|⟨q0,j2⟩
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[q0,wax0]
       ·linarith only[f0,cm,high.eq,ie,bone,g0x0,h.bi,lm,q9,high.w2,h.q.he.1,av,wax1,wax2,j9,j7,h.q.hi,wax0]
       ·linarith only[wax0,q0]
      ·linarith only[wax0,q2]
    ·rcases extra with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8,_⟩|⟨q5,q9⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·rcases extraJ with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9,_⟩|⟨q2,j5⟩
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (42) with q0|q0
       ·linarith only[f5,av,lm,f0,high.eq,h.q.hc,h.bi,cm,h.q.he.2,j1,un,wax1,wax2,j8,q0,j9,bzero,wax0]
       ·rcases step53 p (399) with q1|q1
        ·rcases h.vCases with q3|⟨q3,q8,j0,j4,y1,y4⟩
         ·linarith only[f5,high.eq,q3,q1,ie,g0x0,h.bi,f0,cm,j1,ut,wax1,wax2,j8,q0,j9,bzero,wax0]
         ·linarith only[f5,high.eq,high.w2,q3,g0x0,q1,h.q.hv.2,q8,wax0]
        ·linarith only[h.q.he.1,high.eq,h.q.hi,q0,g0x0,h.bi,cm,q1,ie,j1,ut,wax1,wax2,j8,f0,j9,bzero,wax0]
      ·linarith only[wax0,q2]
     ·linarith only[wax0,q5]
    ·rcases extra with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8,_⟩|⟨q5,q9⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·rcases extraJ with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9,_⟩|⟨q2,j5⟩
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·rcases h.vCases with q0|⟨q0,j2,j7,j6,f6,y5⟩
       ·linarith only[f5,cm,h.q.ha,lm,g0x0,h.bi,h.q.hi,f0,q0,j1,ut,wax1,wax2,j8,high.eq,j9,bzero,wax0]
       ·linarith only[h.q.hi,f3,high.w2,h.q.he.2,q0,j2]
      ·linarith only[wax0,q2]
     ·linarith only[wax0,q5]
    ·rcases extra with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8,_⟩|⟨q5,q9⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·rcases extraJ with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9,_⟩|⟨q2,j5⟩
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[f5,h.q.hv.1,cm,high.eq,lm,f0,g0x0,h.bi,h.q.he.1,j1,ut,wax1,wax2,j8,ie,j9,bzero,wax0]
      ·linarith only[wax0,q2]
     ·linarith only[wax0,q5]
    ·rcases extra with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8,_⟩|⟨q5,q9⟩
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·linarith only[q5,wax0]
     ·rcases extraJ with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9,_⟩|⟨q2,j5⟩
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[q2,wax0]
      ·linarith only[f5,h.q.he.1,h.q.hv.1,f0,high.eq,g0x0,h.bi,cm,lm,j1,ut,wax1,wax2,j8,ie,j9,bzero,wax0]
      ·linarith only[wax0,q2]
     ·linarith only[wax0,q5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j1,f0⟩|⟨j1,f0,f3,f5⟩|⟨j1,f0,f3,f5⟩|⟨j1,f0,f3,f5,f9⟩|⟨j1,f0,f3,f5,f9⟩
     ·rcases h.cash67 with q5|⟨q5,q9⟩
      ·linarith only[j1,q5]
      ·rcases extra with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9,_⟩|⟨q2,j5⟩
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·rcases extraJ with ⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7,_⟩|⟨q0,j2⟩
        ·linarith only[q0,wax0]
        ·linarith only[q0,wax0]
        ·linarith only[q0,wax0]
        ·linarith only[q0,wax0]
        ·linarith only[q0,wax0]
        ·linarith only[q0,wax0]
        ·linarith only[q0,wax0]
        ·linarith only[f0,cm,high.eq,ie,bone,g0x0,h.bi,lm,q9,high.w2,h.q.he.1,av,h.q.hL,y7,j5,j2,h.q.hi,wax0]
     ·rcases extra with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8,_⟩|⟨q5,q9⟩
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·rcases extraJ with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9,_⟩|⟨q2,j5⟩
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[f5,high.eq,h.q.hi,f0,h.q.he.1,g0x0,h.bi,cm,h.q.hv.1,j1,ut,h.q.hL,y7,q9,high.w2,j5,bzero,wax0]
     ·rcases extra with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8,_⟩|⟨q5,q9⟩
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·rcases extraJ with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9,_⟩|⟨q2,j5⟩
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[f5,h.q.hi,cm,high.w5,high.w2,g0x0,h.bi,ie,lm,j1,ut,h.q.hL,y7,q9,high.eq,j5,bzero,wax0]
     ·rcases extra with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8,_⟩|⟨q5,q9⟩
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·rcases extraJ with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9,_⟩|⟨q2,j5⟩
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[f5,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,h.bi,f0,cm,j1,ut,h.q.hL,y7,q9,ie,j5,bzero,wax0]
     ·rcases extra with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8,_⟩|⟨q5,q9⟩
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·linarith only[q5,wax0]
      ·rcases extraJ with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9,_⟩|⟨q2,j5⟩
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[q2,wax0]
       ·linarith only[f5,h.q.hv.1,cm,f0,h.q.he.1,g0x0,h.bi,high.eq,lm,j1,ut,h.q.hL,y7,q9,ie,j5,bzero,wax0]
    ·rcases h.mains60 high with ⟨j1,f0⟩|⟨j1,f0,f3,f5⟩|⟨j1,f0,f3,f5⟩|⟨j1,f0,f3,f5,f9⟩|⟨j1,f0,f3,f5,f9⟩
     ·rcases h.cash67 with q5|⟨q5,q9⟩
      ·linarith only[j1,q5]
      ·rcases extra with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9,_⟩|⟨q2,j5⟩
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·rcases extraJ with ⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7⟩|⟨q0,j2⟩|⟨q0,j2,j7,j6⟩|⟨q0,j2,j7⟩|⟨q0,j2,j7,_⟩|⟨q0,j2⟩
        ·linarith only[q0,ge8]
        ·linarith only[q0,ge8]
        ·linarith only[q0,ge8]
        ·linarith only[q0,ge8]
        ·linarith only[q0,ge8]
        ·linarith only[q0,ge8]
        ·linarith only[q0,ge8]
        ·linarith only[f0,cm,h.q.he.1,ie,high.eq,g0x0,h.bi,bone,q9,high.w2,lm,av,h.q.hL,wax1,j5,j2,h.q.hi,ge8]
     ·rcases extra with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8,_⟩|⟨q5,q9⟩
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·rcases extraJ with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9,_⟩|⟨q2,j5⟩
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[f5,high.eq,h.q.hv.1,f0,h.q.he.1,g0x0,h.bi,cm,h.q.hi,high.w2,j1,ut,h.q.hL,wax1,q9,j5,bzero,ge8]
     ·rcases extra with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8,_⟩|⟨q5,q9⟩
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·rcases extraJ with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9,_⟩|⟨q2,j5⟩
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[f5,ie,cm,high.w5,h.q.hi,g0x0,h.bi,high.w2,lm,j1,ut,h.q.hL,wax1,q9,high.eq,j5,bzero,ge8]
     ·rcases extra with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8,_⟩|⟨q5,q9⟩
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·rcases extraJ with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9,_⟩|⟨q2,j5⟩
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[f5,lm,h.q.he.1,high.eq,f0,g0x0,h.bi,h.q.hv.1,cm,j1,ut,h.q.hL,wax1,q9,ie,j5,bzero,ge8]
     ·rcases extra with ⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8⟩|⟨q5,q9⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8⟩|⟨q5,q9,j8,_⟩|⟨q5,q9⟩
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·linarith only[q5,ge8]
      ·rcases extraJ with ⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9⟩|⟨q2,j5⟩|⟨q2,j5,j9,f4⟩|⟨q2,j5,j9⟩|⟨q2,j5,j9,_⟩|⟨q2,j5⟩
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[q2,ge8]
       ·linarith only[f5,h.q.hv.1,cm,f0,h.q.he.1,g0x0,h.bi,high.eq,lm,j1,ut,h.q.hL,wax1,q9,ie,j5,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with j1|⟨j1,f0⟩|j1
   ·linarith only[h.q.hv.1,high.eq,h.q.he.1,g0x1,h.q.ha,j1,h.b0,h.q.hi,h.so,h.pay.pos,av,bone,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,h.q.hv.1,bone,un,f0,y,y2,y3,bzero,j1]
   ·rcases h.mains60 high with ⟨q5,q9⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8,f1⟩|⟨q5,q9,j8,f1,g0⟩|⟨q5,q9,j8,f1,g0⟩
    ·linarith only[q9,g0x1,h.q.he.1,h.pay.floor,h.q.ha,lm,h.q.hi,h.bi,ie,g0x0,bone,av,h.q.hL,y,y2,y3,high.eq,j1]
    ·linarith only[f1,h.q.hi,g0x1,h.q.he.1,high.eq,q9,h.bi,g0x0,h.q.hv.1,q5,ut,h.q.hL,y,y2,high.w2,y3,bzero,j1]
    ·linarith only[f1,g0x1,g0x0,high.w5,high.w2,h.q.hi,h.bi,ie,lm,q5,ut,h.q.hL,y,y2,high.eq,y3,bzero,j1]
    ·linarith only[f1,lm,h.q.hv.1,high.eq,q9,g0x0,h.bi,g0x1,ie,h.q.he.1,q5,ut,h.q.hL,y,y2,y3,bzero,j1]
    ·linarith only[f1,g0x1,h.q.he.1,q9,ie,high.eq,g0x0,h.bi,h.q.hv.1,lm,q5,ut,h.q.hL,y,y2,y3,bzero,j1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with j1|⟨j1,f0,f3⟩|j1
   ·linarith only[h.q.hv.1,g0x1,h.q.he.1,j1,h.q.ha,high.eq,h.b0,h.q.hi,h.so,h.pay.pos,av,bone,h.q.hL,y,y2,y3,bzero,g0x0]
   ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,h.q.hv.1,g0x0,bone,h.so,f0,y,y2,y3,bzero,h.q.ha]
   ·linarith only[j1,g0x0,h.q.hv.1,lm,ie,high.eq,h.pay.floor,h.bi,h.q.he.1,cm,high.w2,av,bone,h.q.hL,y,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hi,high.eq,h.q.he.1,h.q.ha,g0x1,lm,h.b0,ie,h.so,h.pay.pos,av,bone,h.q.hL,y,y2,y3,bzero,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

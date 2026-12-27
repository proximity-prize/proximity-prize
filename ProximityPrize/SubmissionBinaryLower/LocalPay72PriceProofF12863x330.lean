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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x370:Rules53 .f 512 ⟨26893981675,26893981675,-29999997000,5907655557,18570138087,-24477777644,-1902237604,0,4024781671,5000,544476655,871413285,-12635047128,100,992536122,510505875,237779700⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q2|⟨q2,q6⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q2]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ur,ezr,erz,t0,y0,q4]
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩
    ·rcases h.cash67 with q1|⟨q1,q7⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,ez,ezr,erz,az,hz.hw,t0,y0,q2,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,q2,q4]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,q7⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,t0,y0,q0,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q0,j3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,q1]
    ·rcases h.zero66 with q1|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q4,q3]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j5⟩|q5|q5|q5
       ·linarith only[q0,q5]
       ·linarith only[q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.cz,ut,erz,hz.hw,t0,y0,q0,q3,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q0,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1,q5,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,j3,q8,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q0,q1,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j5⟩|q5|q5|q5
       ·linarith only[q0,q5]
       ·linarith only[q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.cz,ut,ezr,erz,t0,y0,q0,q1,j4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q0,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,t0,y0,q0,j3,q8,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q0,q1,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.cz,ut,av,erz,t0,y0,q0,q8,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q0,q1,q3]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,ut,ezr,erz,hz.hw,t0,y0,q0,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,ezr,erz,t0,y0,q0,q1,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.q.ha,h.cz,ut,erz,t0,y0,q0,j3,q8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,ezr,erz,t0,y0,q0,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ue,erz,t0,y0,q0,q1,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,re,ut,ez,erz,t0,y0,q0,j3,q8]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q7⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,t0,y0,q0,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,t0,y0,q0,q8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q3]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,ezr,erz,t0,y0,q0,q7,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q0,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,t0,y0,q0,q8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q0,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,t0,y0,q0,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q0,q1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q7⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,t0,y0,q0,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q3,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,q8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q3]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,ezr,erz,t0,y0,q0,q7,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,erz,hz.hw,t0,y0,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q0,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q0,q8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q0,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q0,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q0,q1]
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases h.fix with q2|⟨q2,q6,j1⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
    ·linarith only[h.q.hv.1,ez,kwz,tf,q0]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q1|q1
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,ez,kz,kwz,y0,q2,q1]
     ·rcases h.neg hz with q3|⟨q3,j4⟩
      ·rcases h.vCases with q5|⟨q5,j5,f0,f2,y6,g9⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,y0,q2,q0,q1,q5]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
        linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q3,q5,f2,g9,ve]
      ·rcases h.vCases with q5|⟨q5,j5,f0,f2,y6,g9⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,ut,y0,q2,q0,q1,q3,j4,q5]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
        linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,kz,tf,y0,j4,q5,g9,ve]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·rcases h.uCases with q1|⟨q1,q7,j7,f1,f6⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with q3|q3
      ·linarith only[h.q.hv.1,ez,kwz,tf,q3]
      ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
       ·linarith only[q2,q1,q5]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with j0|j0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.cz,h.pay.pos,kwz,y0,q6,q1,q5,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,y0,q6,q1,q3,q5,j0]
     ·rcases splitGap53 h.q.hp (by decide) (63) with q3|q3
      ·linarith only[h.q.hv.1,ez,kwz,tf,q3]
      ·rcases step53 T (15) with q5|q5
       ·rcases h.neg hz with j0|⟨j0,g5⟩
        ·rcases step53 T (10) with j2|j2
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,uk,tf,y0,q6,q4,q1,j7,j0,j2]
         ·rcases splitGap53 h.modT (by decide) (2) with j9|j9
          ·linarith only[um,j2,j9]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,uk,tf,y0,q6,q1,j0,j9]
        ·rcases splitGap53 h.modT (by decide) (3) with j2|j2
         ·rcases splitMultiple53 hb0 (by decide) (-2) with j9|j9
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,um,kwz,y0,q6,q4,j7,j0,j2,j9]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,um,kwz,y0,q6,q4,j7,q3,j0,j2,j9]
         ·linarith only[q1,q5,j2]
       ·rcases splitGap53 h.modT (by decide) (3) with j0|j0
        ·linarith only[um,q5,j0]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with j2|j2
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,um,uk,kwz,y0,q6,j0,j2]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,um,uk,y0,q6,q3,j0,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j8,j6⟩|⟨j8,j6⟩
  ·rcases h.fix with q2|⟨q2,q6,j1⟩
   ·rcases hf with q0|q0
    ·rcases more (by omega) with q1|q1
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,cm,hg,j6,q0,q1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,j8,j6,q1]
    ·rcases more (by omega) with q1|q1
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hg,j8,j6,q2,q1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,j8,j6,q1]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·rcases hf with q1|q1
     ·rcases more (by omega) with q3|q3
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,j6,q2,q6,q1,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,j8,j6,q2,q6,q3]
     ·rcases more (by omega) with q3|q3
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,j8,j6,q2,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,j8,j6,q2,q6,q3]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,j8,j6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pole.1;have o6:=h.pay.pos;have o8:=h.q.he.2;have o9:=h.q.hv.1;have t2:=h.q.hc;have t4:=h.q.hi;have t9:=h.cz;have w1:=h.b0;have w3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[t2,o8,t4,o9,h.q.ha,w1,w3,t9,o6,o3,av,hg,hk,hL,hX,wax0,wax1,q2]
    ·linarith only[t2,o8,t4,h.q.hv.2,w1,w3,t9,o6,ut,uv,hg,hk,hL,hX,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[t2,o8,t4,o9,h.q.ha,w1,w3,t9,o6,o3,av,hg,hk,wax0,wax1,wax2,wax3,q2]
    ·linarith only[t2,o8,t4,h.q.hv.2,w1,w3,t9,o6,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[t2,o8,t4,o9,h.q.ha,w1,w3,t9,o6,o3,av,hg,hk,wax0,wax1,wax2,wax3,q2]
    ·linarith only[t2,o8,t4,h.q.hv.2,w1,w3,t9,o6,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q2]
   ·rcases h.vCases with q2|⟨q2,q6,j1,q9,f4,f7⟩
    ·rcases step53 w (0) with q0|q0
     ·linarith only[t2,t4,t9,o6,o3,re,uk,ue,hk,g0x0,wax0,wax1,wax2,q2,q0]
     ·rcases h.uCases with q1|⟨q1,q7,j7,f1,f6⟩
      ·linarith only[t2,o8,o9,w1,w3,t9,o6,o3,re,hs,g0x0,wax0,wax1,wax2,q0,q1]
      ·linarith only[t2,o8,t4,t9,o6,uk,ur,hk,g0x0,wax0,wax1,wax2,q2,q1,q7]
    ·have vr:=hv q2
     rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[o8,vr,q0]
     ·linarith only[t2,o8,t4,w1,w3,t9,o6,o3,hk,g0x0,wax0,wax1,wax2,q2,f7,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[o8,t4,h.q.ha,w1,w3,t9,o6,o3,un,av,ue,cm,hs,lmu,xmu,g0x0,y,q2]
   ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
    ·linarith only[o8,t4,w1,w3,t9,o6,ut,uv,cm,ie,hk,lmu,xmu,g0x0,y,q2,q0]
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·linarith only[g0x0,q1]
     ·linarith only[o8,t4,w1,w3,t9,o6,ut,uv,ue,hk,rv,xmu,g0x0,y,q0,q4,q7]
     ·rcases h.vCases with q3|⟨q3,j4,f3,f5,g3,f9⟩
      ·rcases step53 w (0) with q5|q5
       ·linarith only[t4,t9,o6,o3,re,uk,ue,hk,xmu,y,q0,q4,q1,q7,q3,q5]
       ·rcases h.uCases with j0|⟨j0,g5,g6,y1,g7⟩
        ·linarith only[o8,o9,w1,w3,t9,o6,o3,re,hs,xmu,y,q0,q4,q1,q7,q5,j0]
        ·linarith only[o8,t4,t9,o6,uk,ur,hk,xmu,y,q0,q4,q1,q7,q3,j0,g5]
      ·have vr:=hv q3
       rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
       ·linarith only[o8,vr,q5]
       ·linarith only[o8,t4,w1,w3,t9,o6,o3,hk,xmu,y,q0,q4,q1,q7,q3,f9,q5]
     ·linarith only[o8,t4,w1,w3,t9,o6,ut,uv,ue,cm,hk,rv,xmu,y,q0,q4,q7]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (358) with q2|q2
    ·rcases splitGap53 h.q.hp (by decide) (178) with q0|q0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q2,q0]
    ·rcases h.uCases with q0|⟨q0,q4,j3,q8,f8⟩
     ·rcases h.vCases with q1|⟨q1,q7,j7,f1,f6,g4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,q2,q0,q1]
      ·rcases splitGap53 h.q.hp (by decide) (179) with q3|q3
       ·linarith only[h.q.he.2,hg,high.eq,wax0,q7,f1,q3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q0,q1,q7,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,wax2,q4,j3]
   ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9,f4⟩|⟨q2,q6,j1,q9,f4⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q4]
    ·rcases step53 p (1653) with q0|q0
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,q6,j1,q9,q0]
     ·rcases h.vCases with q1|⟨q1,q7,j7,f1,f6,g4⟩
      ·rcases step53 k (426) with q3|q3
       ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.cz,ut,lm,high.w2,g0x0,wax0,wax1,wax2,q2,j1,q0,q1,q3]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,j1,q9,q1,q3]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,q9,q1,q7,g4]
    ·rcases h.vCases with q0|⟨q0,q4,j3,q8,f8,g1⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j1,q0,q4]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashF256L70x1480x1:Rules53 .f 256 ⟨2000030000,1643999641,-1999970000,461743088,1182929814,-1644665883,-146475438,0,320855956,10,32387089,208888559,-825161208,10000,55900878,17427601,18309430⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q2|⟨q2,q6⟩|q2
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,t0,y0,q6]
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,ezr,erz,t0,y0,q2,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,q2,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,q8]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,q8]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,t0,y0,q0,j3,q8]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q7⟩|q1|q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,hz.hw,t0,y0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q0,q7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,t0,y0,q0,q8,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q0,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,q2,q8]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.vCases with q2|⟨q2,q6,j1,q9,f4,f7⟩
   ·rcases h.fix with q0|⟨q0,q4,j3⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,q1]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,ut,ez,kwz,y0,q2,q0,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,y0,q2,q0,q1,q3]
    ·rcases h.uCases with q1|⟨q1,q7,j7,f1,f6⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,kwz,y0,q2,q0,q1,q3]
     ·rcases h.cash67 with q3|⟨q3,j4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,uk,kwz,tf,y0,q2,q0,q1,j7,j4]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,kwz,tf,y0,q2,f7,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j8,j6⟩|⟨j8,j6⟩
  ·rcases hf with q2|q2
   ·rcases h.fix with q0|⟨q0,q4,j3⟩
    ·rcases more (by omega) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,j6,q2,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,j8,j6,q1]
    ·rcases h.cash67 with q1|⟨q1,q7⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q1]
     ·rcases more (by omega) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,j6,q2,q0,q4,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,um,av,cm,hg,j8,j6,q0,q4,q7,q3]
   ·rcases more (by omega) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,j8,j6,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,j8,j6,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,j8,j6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pole.1;have o6:=h.pay.pos;have o8:=h.q.he.2;have o9:=h.q.hv.1;have t1:=h.q.hv.2;have t2:=h.q.hc;have t4:=h.q.hi;have t9:=h.cz;have w0:=h.bi;have w3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,hL,hX,wax0,wax1,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,hL,hX,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,wax3,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax0,wax1,wax2,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,wax3,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wax0,wax1,wax2,wax3,q2]
   ·rcases h.vCases with q2|⟨q2,q6,j1,q9,f4,f7⟩
    ·rcases step53 w (0) with q0|q0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,re,ut,ue,hk,g0x0,wax0,wax1,wax2,q2,q0]
     ·rcases h.uCases with q1|⟨q1,q7,j7,f1,f6⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hk,hs,g0x0,wax0,wax1,wax2,q0,q1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,ur,hk,g0x0,wax0,wax1,wax2,q2,q1,q7]
    ·have vr:=hv q2
     rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,q0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hk,g0x0,wax0,wax1,wax2,q2,f7,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,cm,hs,lmu,xmu,g0x0,y,q2]
   ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,ie,hk,lmu,xmu,g0x0,y,q2,q0]
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g0x0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hk,rv,xmu,g0x0,y,q0,q4,q7]
     ·rcases h.vCases with q3|⟨q3,j4,f3,f5,g3,f9⟩
      ·rcases step53 w (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,re,ut,ue,hk,xmu,y,q0,q4,q1,q7,q3,q5]
       ·rcases h.uCases with j0|⟨j0,g5,g6,y1,g7⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hk,hs,xmu,y,q0,q4,q1,q7,q5,j0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,ur,hk,xmu,y,q0,q4,q1,q7,q3,j0,g5]
      ·have vr:=hv q3
       rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,vr,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hk,xmu,y,q0,q4,q1,q7,q3,f9,q5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hk,rv,xmu,y,q0,q4,q7]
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
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (230) with q2|q2
    ·rcases splitGap53 h.q.hp (by decide) (114) with q0|q0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q2,q0]
    ·rcases h.vCases with q0|⟨q0,q4,j3,q8,f8,g1⟩
     ·rcases h.uCases with q1|⟨q1,q7,j7,f1,f6⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.so,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,q2,q0,q1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,q0,q7,j7]
     ·rcases splitGap53 h.q.hp (by decide) (115) with q1|q1
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,wax0,q4,q8,q1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,q0,q4,g1,q1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (179) with q2|q2
    ·rcases step53 i (0) with q0|q0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q2,q0]
     ·rcases step53 r (178) with q1|q1
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
      ·rcases h.uCases with q3|⟨q3,j4,f3,f5,g3⟩
       ·rcases step53 w (333) with q5|q5
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,q0,q1,q3,q5]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,q2,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,q2,f3]
    ·rcases h.vCases with q0|⟨q0,q4,j3,q8,f8,g1⟩
     ·rcases h.uCases with q1|⟨q1,q7,j7,f1,f6⟩
      ·rcases h.highCash64 high with ⟨q3,j4⟩|q3|⟨q3,j4,f3,f5⟩|⟨q3,j4,f3,f5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,g0x0,wax0,wax1,wax2,q2,q0,q1,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,q2,q0,q1,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,q0,q1,j4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax1,wax2,q1,f3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,q0,q7,j7]
     ·rcases step53 r (180) with q1|q1
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,wax0,q4,q8,q1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,q0,q4,g1,q1]
   ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9,f4⟩|⟨q2,q6,j1,q9,f4⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q2,q0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q6,q4]
    ·rcases splitGap53 h.q.hp (by decide) (84) with q0|q0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q0]
     ·rcases h.vCases with q1|⟨q1,q7,j7,f1,f6,g4⟩
      ·rcases step53 a (0) with q3|q3
       ·rcases step53 k (213) with q5|q5
        ·rcases step53 r (170) with j0|j0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.ha,hg,high.eq,q6,q0,j0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,g0x0,wax0,q3,q5,j0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,q9,q1,q5]
       ·rcases step53 p (798) with q5|q5
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9,q5]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,j1,q9,q1,q3,q5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,q9,q1,q7,g4]
    ·rcases h.vCases with q0|⟨q0,q4,j3,q8,f8,g1⟩
     ·rcases step53 b (0) with q1|q1
      ·rcases step53 k (213) with q3|q3
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,g0x0,wax0,q6,q0,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,q9,q0,q1,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,q6,q0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j1,q0,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashF128L70x1389x0:Rules53 .f 128 ⟨20314805,30000,-71014182,2570308,50143562,-52706849,-3378860,0,6101705,161207508,2921775,19141498,-29212719,10000,1886313,3001562,422359⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.zeros60 with ⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.cz,h.pay.pos,re,un,ez,ezr,erz,t0,l0,x0,y0,q2]
   ·rcases step53 r (0) with q0|q0
    ·rcases step53 k (-1) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hr,h.so,h.cz,h.pay.pos,re,ut,ez,t0,l0,x0,y0,q2,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,un,ezr,t0,l0,x0,y0,q0,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ez,ezr,erz,t0,l0,x0,y0,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,ezr,erz,t0,l0,x0,y0,q6,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,ezr,erz,t0,l0,x0,y0,q6,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,ezr,erz,t0,l0,x0,y0,q6,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.cz,h.pay.pos,ut,ez,erz,t0,l0,x0,y0,q2,q6,j1,q9]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,t0,l0,x0,y0,q2,q6,j1,q9]
  ·rcases h.noGPay with q2|⟨q2,q6⟩|q2
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,t0,y0,q6]
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,um,ezr,erz,az,t0,y0,q2,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,t0,y0,q2,q0,q4]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,q7⟩|q1|q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,j3,q8,q1]
     ·rcases step53 r (21) with q3|q3
      ·rcases splitGap53 h.q.hp (by decide) (10) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,hz.hw,t0,y0,q0,q1,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,q3,q5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,erz,t0,y0,q0,q1,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,t0,y0,q0,q1,q7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,az,hz.hw,t0,y0,q0,j3,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,hz.hw,t0,y0,q0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,hz.hw,t0,y0,q0,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,t0,y0,q2,q0,q8]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ez,az,hz.hw,t0,y0,q0,j3,q8]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q7⟩|q1|q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,t0,y0,q0,q8,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,t0,y0,q0,q1,q7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q0,q8,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q0,q1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q7⟩|q1|q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,t0,y0,q0,q8,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,t0,y0,q0,q1,q7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q0,q8,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q0,q1]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.vCases with q2|⟨q2,q6,j1,q9,f4,f7⟩
   ·rcases h.fix with q0|⟨q0,q4,j3⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,q1]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,ut,ez,kwz,y0,q2,q0,q3]
      ·rcases h.zeros60 with ⟨q5,j5⟩|⟨q5,j5⟩|⟨q5,j5,f0,f2⟩|⟨q5,j5,f0,f2⟩|⟨q5,j5,f0,f2⟩|⟨q5,j5,f0,f2⟩|⟨q5,j5,f0,f2⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
        ·rcases step53 w (0) with j2|j2
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,kwz,y0,q2,q0,q1,q3,j2]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.so,h.cz,h.pay.pos,ut,ay,ez,tf,y0,q0,q1,j5,j0,j2]
        ·rcases step53 w (0) with j2|j2
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,ut,y0,q2,q0,q1,q3,j2]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hK,h.b0,h.so,h.cz,h.pay.pos,ut,ez,tf,y0,q0,j2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.floor,ut,ez,tf,y0,q0,j5,f0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,tf,y0,q0,j5,f0,f2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.floor,ut,ez,tf,y0,q0,j5,f0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ut,ez,tf,y0,q0,j5,f0,f2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ut,ez,tf,y0,q0,j5,f0,f2]
    ·rcases h.uCases with q1|⟨q1,q7,j7,f1,f6⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,ez,kwz,y0,q2,q0,q1,q3]
     ·rcases h.cash67 with q3|⟨q3,j4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pos,uk,ez,az,tf,y0,q2,q0,q1,j7,j4]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
    rcases h.neg hz with q0|⟨q0,q4⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q2,q9,f7,ve,q0]
    ·rcases splitGap53 h.q.hp (by decide) (16) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[tf,q2,ve,q4,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,y0,q2,f7,ve,q4,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j8,j6⟩|⟨j8,j6⟩
  ·rcases hf with q2|q2
   ·rcases more (by omega) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,ie,j6,q2,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,j8,j6,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,j8,j6,q2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,um,ut,cm,hg,ie,ef,gr,hw,j6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pole.1;have o6:=h.pay.pos;have o7:=h.q.he.1;have o9:=h.q.hv.1;have t2:=h.q.hc;have t4:=h.q.hi;have t5:=h.q.hr;have t9:=h.cz;have w0:=h.bi;have w3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=t5;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,hL,hX,wax0,wax1,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,hL,hX,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax1,wax2,wax3,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax0,wax1,wax2,wax3,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,ie,hs,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,hs,lmu,xmu,g0x0,y,q2]
   ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,hs,lmu,xmu,g0x0,y,q2,q0]
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g0x0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,ie,hs,xmu,g0x0,y,q0,q4,q7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,ie,hs,xmu,y,q0,q4,q1,q7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,cm,ie,hs,xmu,y,q2,q0,q7]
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
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9,f4⟩|⟨q2,q6,j1,q9,f4⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q2,q0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q2,q4]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q0|q0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q2,j1,q9,q0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9,q0]
    ·rcases h.vCases with q0|⟨q0,q4,j3,q8,f8,g1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,q2,q6,q9,q0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j1,q0,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9,f4⟩|⟨q2,q6,j1,q9,f4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,y7,q2,q6,q9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w5,g0x0,wax0,y7,q2,q6,q9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q6,q9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q6,q9]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,la,high.eq,high.w2,g0x0,g0x1,y]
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
theorem pay71PriceProofF12863x192:Rules53 .f 256 ⟨30000003000,30000003000,-29999997000,-1020726699,22758278975,-21737536276,-1020734699,0,1658694955,30000005000,1403150163,2050163564,-12663028338,100,962476723,1661789953,127591920⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q2|⟨q2,q6⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q2]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,t0,y0,q4]
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩
    ·rcases h.cash67 with q1|⟨q1,q7⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,um,ezr,erz,az,t0,y0,q2,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,t0,y0,q2,q0,q4]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,q7⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ezr,erz,hz.hw,t0,y0,q0,q8,q1]
     ·rcases step53 p (351) with q3|q3
      ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
       ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,hz.hw,t0,q1,q3,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,ut,erz,az,t0,y0,q0,q5]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,erz,t0,y0,q0,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.pay.floor,ut,erz,az,t0,y0,q0,q3,q5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,t0,y0,q0,q1,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,ut,erz,az,hz.hw,t0,y0,q0,j3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,hz.hw,t0,y0,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,hz.hw,t0,y0,q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,q2,q8]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ez,erz,az,t0,y0,q0,j3,q8]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q7⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,ut,uv,erz,t0,y0,q0,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q0,q1,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,t0,y0,q0,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q0,q1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q7⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q0,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q0,q1,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,t0,y0,q0,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q0,q1]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.fix with q2|⟨q2,q6,j1⟩
   ·rcases h.neg hz with q0|⟨q0,q4⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
     ·linarith only[h.q.hv.1,ez,kwz,tf,q1]
     ·rcases h.vCases with q3|⟨q3,j4,f3,f5,g3,f9⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q5|q5
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,kwz,y0,q2,q3,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,kwz,y0,q2,q1,q3,q5]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q0,q3,f5,f9,ve]
    ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
     ·linarith only[h.q.he.2,h.q.hv.1,tf,q4,q1]
     ·rcases h.vCases with q3|⟨q3,j4,f3,f5,g3,f9⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q5|q5
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,kwz,y0,q2,q0,q3,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,ut,kwz,y0,q2,q0,q1,q3,q5]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       rcases splitGap53 h.q.hp (by decide) (32) with q5|q5
       ·linarith only[tf,q4,q3,ve,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,kz,y0,q4,q3,f9,ve,q5]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·rcases h.uCases with q1|⟨q1,q7,j7,f1,f6⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with q3|q3
      ·linarith only[h.q.hv.1,ez,kwz,tf,q3]
      ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
       ·linarith only[q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,kwz,y0,q6,q1,q3,q5]
     ·rcases splitGap53 h.q.hp (by decide) (31) with q3|q3
      ·linarith only[h.q.hv.1,ez,kwz,tf,q3]
      ·rcases step53 T (10) with q5|q5
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,uk,tf,y0,q6,q4,q1,j7,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,um,uk,y0,q6,q4,j7,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j8,j6⟩|⟨j8,j6⟩
  ·rcases hf with q2|q2
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.pay.pos,h.pay.floor,um,ut,av,uk,cm,hg,ie,j6,q2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,j8,j6,q2]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,cm,hg,ie,gr,her,hw,j6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pole.1;have o6:=h.pay.pos;have o7:=h.q.he.1;have t1:=h.q.hv.2;have t2:=h.q.hc;have t4:=h.q.hi;have t9:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[t2,o7,t4,h.q.ha,t9,o6,o3,un,av,hg,hk,hs,hL,hX,wax0,wax1,q2]
    ·linarith only[t2,t4,t1,t9,o6,ut,uv,hg,ie,hk,hs,hL,hX,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[t2,o7,t4,h.q.ha,t9,o6,o3,un,av,hg,hk,hs,wax0,wax1,wax2,wax3,q2]
    ·linarith only[t2,t4,t1,t9,o6,ut,uv,hg,ie,hk,hs,wax0,wax1,wax2,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[t2,o7,t4,h.q.ha,t9,o6,o3,un,av,hg,hk,hs,wax0,wax1,wax2,wax3,q2]
    ·linarith only[t2,t4,t1,t9,o6,ut,uv,hg,ie,hk,hs,wax0,wax1,wax2,wax3,q2]
   ·linarith only[t2,o7,t4,t9,o6,ut,ur,ie,hk,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[o7,t4,h.q.ha,t9,o6,o3,un,av,cm,hk,hs,hX,lmu,xmu,g0x0,y,q2]
   ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
    ·linarith only[t4,t1,t9,o6,ut,uv,cm,ie,hk,hs,lmu,xmu,g0x0,y,q2,q0]
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·linarith only[g0x0,q1]
     ·linarith only[o7,t4,t9,o6,ut,ur,ie,hk,hs,rv,xmu,g0x0,y,q0,q4,q7]
     ·linarith only[o7,t4,t9,o6,ut,ur,ie,hk,hs,rv,xmu,y,q0,q4,q1,q7]
     ·linarith only[t4,t9,o6,ut,ur,ie,hk,hs,rv,xmu,y,q2,q0,q4,q1,q7]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (89) with q2|q2
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,q2]
    ·rcases h.uCases with q0|⟨q0,q4,j3,q8,f8⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,q2,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,wax2,q4,j3]
   ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9,f4⟩|⟨q2,q6,j1,q9,f4⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
      ·rcases splitGap53 h.modT (by decide) (87) with q3|q3
       ·rcases step53 r (170) with q5|q5
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,q5]
        ·rcases h.vCases with j0|⟨j0,g5,g6,y1,g7,o2⟩
         ·rcases h.uCases with j2|⟨j2,y2,y3,y5,g8⟩
          ·rcases step53 a (0) with j9|j9
           ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,high.eq,g0x0,wax0,wax1,wax2,q4,q1,q3,q5,j0,j2,j9]
           ·linarith only[h.q.hc,h.q.hX,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q1,q3,q5,j0,j2,j9]
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q1,y3]
         ·linarith only[q2,g7]
       ·rcases step53 p (283) with q5|q5
        ·rcases step53 r (170) with j0|j0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,j0]
         ·rcases h.vCases with j2|⟨j2,y2,y3,y5,g8,y8⟩
          ·rcases h.uCases with j9|⟨j9,y9,y4,o0,o1⟩
           ·rcases step53 T (355) with g2|g2
            ·rcases splitGap53 h.modT (by decide) (88) with g0|g0
             ·linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,q4,q1,q5,j0,g0]
             ·linarith only[un,g2,g0]
            ·rcases step53 k (212) with g0|g0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,g0]
             ·rcases step53 i (0) with d10x0|d10x0
              ·linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,q1,q5,g0,d10x0]
              ·rcases step53 T (359) with d11x0|d11x0
               ·rcases splitGap53 h.modT (by decide) (89) with d12x0|d12x0
                ·linarith only[h.q.he.2,un,high.eq,g0x0,wax0,q4,q1,q5,g0,d10x0,d12x0]
                ·linarith only[un,d11x0,d12x0]
               ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,j0,j2,j9,g0,d11x0]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q1,y4]
          ·linarith only[un,q3,g8]
        ·rcases step53 r (170) with j0|j0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,j0]
         ·rcases h.vCases with j2|⟨j2,y2,y3,y5,g8,y8⟩
          ·rcases h.uCases with j9|⟨j9,y9,y4,o0,o1⟩
           ·rcases step53 T (352) with g2|g2
            ·rcases step53 p (286) with g0|g0
             ·rcases step53 i (0) with d10x0|d10x0
              ·linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,q1,j0,g0,d10x0]
              ·rcases step53 k (212) with d11x0|d11x0
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d11x0]
               ·linarith only[h.q.he.2,un,high.eq,g0x0,wax0,q4,q1,g2,g0,d10x0,d11x0]
             ·rcases step53 i (0) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,q1,q3,j0,j2,j9,d10x0]
              ·linarith only[h.q.hc,h.q.hX,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q3,j0,j2,j9,g0,d10x0]
            ·rcases step53 i (0) with g0|g0
             ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,q1,j0,j2,j9,g2,g0]
             ·linarith only[h.q.hc,h.q.hX,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q5,j0,j2,j9,g2,g0]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q1,y4]
          ·linarith only[un,q3,g8]
      ·rcases h.uCases with q3|⟨q3,j4,f3,f5,g3⟩
       ·rcases step53 p (304) with q5|q5
        ·rcases step53 T (340) with j0|j0
         ·rcases step53 k (213) with j2|j2
          ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,q4,q5,j0,j2]
          ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q4,q3,q5,j0,j2]
         ·rcases step53 k (213) with j2|j2
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q4,q1,q3,j2]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q4,q1,q3,q5,j2]
        ·rcases step53 k (213) with j0|j0
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q4,q1,q3,q5,j0]
         ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,h.pay.floor,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,q4,q1,q3,j0]
       ·rcases step53 k (213) with q5|q5
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j0|j0
         ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,q1,q5,j0]
         ·rcases step53 r (172) with j2|j2
          ·linarith only[h.q.hv.1,ya,hg,ie,lm,q1,j0,j2]
          ·rcases step53 e (0) with j9|j9
           ·linarith only[h.q.hv.1,ie,high.w5,g0x0,wax0,q5,j2,j9]
           ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,uv,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,q4,q3,j2,j9]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,wax2,q4,q3,f3,q5]
    ·rcases splitGap53 h.q.hp (by decide) (84) with q0|q0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q0]
     ·rcases step53 r (170) with q1|q1
      ·linarith only[h.q.ha,hg,high.eq,q6,q0,q1]
      ·rcases h.vCases with q3|⟨q3,j4,f3,f5,g3,f9⟩
       ·rcases step53 p (798) with q5|q5
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q2,j1,q9,q5]
        ·rcases step53 i (0) with j0|j0
         ·linarith only[h.q.hc,h.q.hX,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9,q1,q3,j0]
         ·linarith only[h.q.hc,h.q.hX,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q1,q3,q5,j0]
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.cz,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,q9,q3,j4,f9]
    ·rcases h.vCases with q0|⟨q0,q4,j3,q8,f8,g1⟩
     ·rcases h.highCash64 high with ⟨q1,q7⟩|q1|⟨q1,q7,j7,f1⟩|⟨q1,q7,j7,f1⟩
      ·linarith only[q2,q1]
      ·rcases step53 i (0) with q3|q3
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q9,q0,q1,q3]
       ·linarith only[h.q.he.2,q6,q0,q3]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q0,q7,j7,f1]
      ·rcases step53 i (0) with q3|q3
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,q2,q0,f1,q3]
       ·linarith only[h.q.he.2,q6,q0,q3]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j1,q0,q4]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9,f4⟩|⟨q2,q6,j1,q9,f4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,y7,q2,j1,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax0,y7,q2,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q6,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q6,q9]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q2|⟨q2,q6⟩|q2
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,g0x0,g0x1,y,q2]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,g0x0,g0x1,y,q2,q6]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8,f8⟩|⟨q0,q4,j3,q8,f8⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q2,q4]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,high.eq,high.w2,g0x0,g0x1,y,q2,q0,q4,q8]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,g0x1,y,q2,q0,q8]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,q2,q0,q4,q8]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,q2,q0,q4,q8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q2|⟨q2,q6,j1⟩|q2
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,g0x0,g0x1,y,q2]
   ·linarith only[h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,g0x1,y,q2,q6,j1]
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashF128L70x1430x0:Rules53 .f 128 ⟨89762354,30000,-106792184,13265585,79443206,-92701770,-6206020,0,12101100,70289379,3917246,24099855,-49948094,10000,3877195,3724916,775752⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.zeros60 with ⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,un,ez,ezr,erz,t0,l0,x0,y0,q2]
   ·rcases step53 r (0) with q0|q0
    ·rcases step53 k (-1) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.cz,h.pay.pos,ut,ez,t0,l0,x0,y0,q2,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,un,ezr,t0,l0,x0,y0,q0,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,ezr,erz,t0,l0,x0,y0,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,t0,l0,x0,y0,q2,q6,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,t0,l0,x0,y0,q2,q6,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,t0,l0,x0,y0,q2,q6,j1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,erz,t0,l0,x0,y0,q2,q6,j1,q9]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,t0,l0,x0,y0,q2,q6,j1,q9]
  ·rcases h.fix with q2|⟨q2,q6,j1⟩
   ·rcases h.noGPay with q0|⟨q0,q4⟩|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q2,q0]
    ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,j7,f1⟩|⟨q1,q7,j7,f1⟩|⟨q1,q7,j7,f1⟩|⟨q1,q7,j7,f1⟩|⟨q1,q7,j7,f1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q2,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,ez,t0,y0,q2,q0,q7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q2,q0,f1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,ez,t0,y0,q2,q0,f1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,re,ut,ez,hz.hw,t0,y0,q2,j7,f1]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,t0,y0,q2,f1,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q2,j4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,t0,y0,q2,f1,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q2,q3]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q2,f1,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,t0,y0,q2,q3,j4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,t0,y0,q2,f1,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,t0,y0,q2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q2,q3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,ezr,erz,az,t0,y0,j1]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.vCases with q2|⟨q2,q6,j1,q9,f4,f7⟩
   ·rcases h.fix with q0|⟨q0,q4,j3⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,q1]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,kwz,y0,q0,q3]
      ·rcases h.zeros60 with ⟨q5,j5⟩|⟨q5,j5⟩|⟨q5,j5,f0,f2⟩|⟨q5,j5,f0,f2⟩|⟨q5,j5,f0,f2⟩|⟨q5,j5,f0,f2⟩|⟨q5,j5,f0,f2⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
        ·rcases step53 w (0) with j2|j2
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,kwz,y0,q2,q0,q1,q3,j2]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,ut,ay,ez,tf,y0,q0,j5,j0,j2]
        ·rcases step53 w (0) with j2|j2
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,kwz,y0,q2,q0,q1,q3,j2]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,tf,y0,q0,j2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.floor,ut,ez,tf,y0,q0,j5,f0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,tf,y0,q0,j5,f0,f2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.floor,ut,ez,tf,y0,q0,j5,f0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ut,ez,tf,y0,q0,j5,f0,f2]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ut,ez,tf,y0,q0,j5,f0,f2]
    ·rcases h.uCases with q1|⟨q1,q7,j7,f1,f6⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,tf,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,ez,kwz,y0,q2,q0,q1,q3]
     ·rcases h.cash67 with q3|⟨q3,j4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,uk,ez,az,tf,y0,q2,q0,q1,j7,j4]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
    rcases h.neg hz with q0|⟨q0,q4⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q2,q9,f7,ve,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,tf,y0,q2,f7,ve,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j8,j6⟩|⟨j8,j6⟩
  ·rcases hf with q2|q2
   ·rcases more (by omega) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,cm,hg,ie,j6,q2,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,j8,j6,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.q.hK,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,j6,q2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,gr,her,j8,j6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pole.1;have o6:=h.pay.pos;have o8:=h.q.he.2;have o9:=h.q.hv.1;have t1:=h.q.hv.2;have t2:=h.q.hc;have t9:=h.cz;have w0:=h.bi;have w3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,hL,hX,wax0,wax1,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,hL,hX,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,wax1,wax2,wax3,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,wax1,wax2,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,wax3,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,wax1,wax2,wax3,q2]
   ·rcases h.vCases with q2|⟨q2,q6,j1,q9,f4,f7⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,re,ut,ur,ie,hk,g0x0,wax0,wax1,wax2,q2]
    ·have vr:=hv q2
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hk,g0x0,wax0,wax1,wax2,q2,f7,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,av,cm,hk,lmu,xmu,g0x0,y,q2]
   ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hk,lmu,xmu,g0x0,y,q2,q0]
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g0x0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,re,ut,ue,ie,hk,rv,xmu,g0x0,y,q0,q4,q7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,re,ut,ue,ie,hk,rv,xmu,y,q0,q4,q1,q7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,re,ut,ue,cm,ie,hk,rv,xmu,y,q0,q4,q7]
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
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,high.eq,wax0,wax1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,high.eq,wax0,wax1,wax2,q2]
    ·rcases h.vCases with q0|⟨q0,q4,j3,q8,f8,g1⟩
     ·rcases h.uCases with q1|⟨q1,q7,j7,f1,f6⟩
      ·rcases h.highCash64 high with ⟨q3,j4⟩|q3|⟨q3,j4,f3,f5⟩|⟨q3,j4,f3,f5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,g0x0,wax0,wax1,wax2,q2,q0,q1,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,q2,q0,q1,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,q1,j4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax1,wax2,q1,f3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,q7,j7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,q0,q4,g1]
   ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9,f4⟩|⟨q2,q6,j1,q9,f4⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q2,q0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.ha,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q2,q4]
    ·rcases step53 p (373) with q0|q0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9,q0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,lm,high.w2,g0x0,wax0,wax1,wax2,q2,q0]
    ·rcases h.vCases with q0|⟨q0,q4,j3,q8,f8,g1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,q2,q6,q9,q0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j1,q0,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,high.w2,g0x0,g0x1,y]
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
theorem pay72PriceProofF12863x117:Rules53 .f 256 ⟨1000003000,979067899,-939808584,216165589,551470788,-767620377,-65547698,0,142798091,692101826,13957234,45806162,-389906026,100,29000696,9368458,8193462⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,t0,l0,x0,y0]
  ·rcases h.noGPay with q2|⟨q2,q6⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q2]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ur,erz,t0,y0,q4]
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩
    ·rcases h.cash67 with q1|⟨q1,q7⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,ur,erz,t0,y0,q2,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,q2,q4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,q8]
    ·rcases h.zero66 with q1|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,ut,av,erz,t0,y0,q0,q8,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1,q3]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,q0,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q0,q1,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,ut,erz,t0,y0,q0,q8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q0,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,t0,y0,q0,q1,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,re,ut,ue,erz,t0,y0,q0,j3,q8]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q7⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,erz,t0,y0,q0,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q7⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,erz,t0,y0,q0,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.vCases with q2|⟨q2,q6,j1,q9,f4,f7⟩
   ·rcases h.fix with q0|⟨q0,q4,j3⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
     ·linarith only[h.q.hv.1,ez,kwz,tf,q1]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q3|q3
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,ut,kwz,y0,q2,q0,q3]
      ·rcases h.zeros60 with ⟨q5,j5⟩|⟨q5,j5⟩|⟨q5,j5,f0,f2⟩|⟨q5,j5,f0,f2⟩|⟨q5,j5,f0,f2⟩|⟨q5,j5,f0,f2⟩|⟨q5,j5,f0,f2⟩
       ·linarith only[q0,q5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
        ·rcases step53 w (0) with j2|j2
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,kwz,y0,q2,q0,q1,q3,j2]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hK,h.so,h.cz,h.pay.pos,ut,ay,ez,y0,q2,q0,q1,j5,j0,j2]
        ·rcases step53 w (0) with j2|j2
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,kwz,y0,q2,q0,q1,q3,j2]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,ez,tf,y0,q0,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.floor,ut,tf,y0,q2,q0,j5,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,tf,y0,q2,q0,j5,f0,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.floor,ut,tf,y0,q2,q0,j5,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,tf,y0,q2,q0,j5,f0,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,tf,y0,q2,q0,j5,f0,f2]
    ·rcases h.uCases with q1|⟨q1,q7,j7,f1,f6⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with q3|q3
      ·linarith only[h.q.hv.1,ez,kwz,tf,q3]
      ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
       ·linarith only[q0,q1,q5]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with j0|j0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,kwz,y0,q2,q1,q5,j0]
        ·rcases step53 w (0) with j2|j2
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,kwz,y0,q2,q1,q3,q5,j0,j2]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ez,tf,y0,q1,q5,j2]
     ·rcases h.cash67 with q3|⟨q3,j4⟩
      ·linarith only[q0,q3]
      ·rcases splitGap53 h.q.hp (by decide) (31) with q5|q5
       ·linarith only[h.q.hv.1,ez,kwz,tf,q5]
       ·rcases step53 T (15) with j0|j0
        ·rcases splitGap53 h.modT (by decide) (3) with j2|j2
         ·rcases splitMultiple53 hb0 (by decide) (-2) with j9|j9
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,uk,kwz,y0,q2,q1,j7,j4,j2,j9]
          ·rcases step53 T (10) with g2|g2
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,uk,y0,q2,q1,j7,j4,q5,j9,g2]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,uk,y0,q2,q5,j9,g2]
         ·linarith only[q1,j0,j2]
        ·rcases splitGap53 h.modT (by decide) (3) with j2|j2
         ·linarith only[um,j0,j2]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,uk,kwz,y0,q2,q5,j2]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
    rcases h.neg hz with q0|⟨q0,q4⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q2,q9,f7,ve,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,tf,y0,q2,f7,ve,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j8,j6⟩|⟨j8,j6⟩
  ·rcases h.fix with q2|⟨q2,q6,j1⟩
   ·rcases hf with q0|q0
    ·rcases more (by omega) with q1|q1
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,cm,hg,j6,q0,q1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,j8,j6,q1]
    ·rcases more (by omega) with q1|q1
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hg,j8,j6,q2,q1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,j8,j6,q1]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·rcases hf with q1|q1
     ·rcases more (by omega) with q3|q3
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,j6,q2,q6,q1,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,j8,j6,q2,q6,q3]
     ·rcases more (by omega) with q3|q3
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,j8,j6,q2,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,j8,j6,q2,q6,q3]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,her,j8,j6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pole.1;have o6:=h.pay.pos;have o8:=h.q.he.2;have o9:=h.q.hv.1;have t1:=h.q.hv.2;have t2:=h.q.hc;have t4:=h.q.hi;have t9:=h.cz;have w1:=h.b0;have w3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[t2,o8,t4,o9,h.q.ha,h.bi,t9,o6,o3,av,hg,hk,hs,hL,hX,wax0,wax1,q2]
    ·linarith only[t2,o8,t4,t1,w1,w3,t9,o6,ut,uv,hg,hk,hL,hX,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[t2,o8,t4,o9,h.q.ha,h.bi,t9,o6,o3,av,hg,hk,hs,wax0,wax1,wax2,wax3,q2]
    ·linarith only[t2,o8,t4,t1,w1,w3,t9,o6,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[t2,o8,t4,o9,h.q.ha,h.bi,t9,o6,o3,av,hg,hk,hs,wax0,wax1,wax2,wax3,q2]
    ·linarith only[t2,o8,t4,t1,w1,w3,t9,o6,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q2]
   ·linarith only[t2,t4,h.q.hs,w1,w3,t9,o6,o3,ur,ue,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[o8,t4,o9,w1,w3,t9,o6,o3,re,un,av,cm,hs,lmu,xmu,g0x0,y,q2]
   ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
    ·linarith only[o8,t4,t1,w1,w3,t9,o6,ut,uv,cm,hk,lmu,xmu,g0x0,y,q2,q0]
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·linarith only[g0x0,q1]
     ·linarith only[t4,h.q.hs,w1,w3,t9,o6,o3,ur,ue,hk,rv,xmu,g0x0,y,q0,q4,q7]
     ·linarith only[t4,h.q.hs,w1,w3,t9,o6,o3,ur,ue,hk,rv,xmu,y,q0,q4,q1,q7]
     ·linarith only[t4,w3,t9,o6,ut,ur,ue,cm,hk,hs,rv,xmu,y,q2,q0,q4,q7]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (230) with q2|q2
    ·rcases splitGap53 h.q.hp (by decide) (114) with q0|q0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q2,q0]
    ·rcases h.vCases with q0|⟨q0,q4,j3,q8,f8,g1⟩
     ·rcases h.uCases with q1|⟨q1,q7,j7,f1,f6⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,q2,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,q0,q7,j7]
     ·rcases splitGap53 h.q.hp (by decide) (115) with q1|q1
      ·linarith only[h.q.he.2,hg,high.eq,wax0,q4,q8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,q0,q4,g1,q1]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (89) with q2|q2
    ·rcases step53 i (0) with q0|q0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,q2,q0]
     ·rcases step53 r (178) with q1|q1
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
      ·rcases h.uCases with q3|⟨q3,j4,f3,f5,g3⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
        ·rcases step53 k (165) with j0|j0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,q1,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,q0,q1,q3,j0]
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,wax0,q2,q5]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,q2,f3]
    ·rcases h.uCases with q0|⟨q0,q4,j3,q8,f8⟩
     ·rcases h.vCases with q1|⟨q1,q7,j7,f1,f6,g4⟩
      ·rcases h.highCash64 high with ⟨q3,j4⟩|q3|⟨q3,j4,f3,f5⟩|⟨q3,j4,f3,f5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,wax0,wax1,wax2,q2,q0,q1,q3]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,q2,q0,q1,q3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,q2,q0,q1,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax1,wax2,q0,f3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,q2,q0,q1,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,wax2,q4,j3]
   ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9,f4⟩|⟨q2,q6,j1,q9,f4⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q4]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q0|q0
     ·rcases h.vCases with q1|⟨q1,q7,j7,f1,f6,g4⟩
      ·rcases step53 r (170) with q3|q3
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q6,q3]
       ·rcases step53 p (834) with q5|q5
        ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,j1,q9,q0,q1,q3,q5]
        ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,wax0,wax1,wax2,q2,j1,q0,q1,q3,q5]
      ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q0,q1,q7]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,q2,q6,j1,q9,q0]
    ·rcases h.vCases with q0|⟨q0,q4,j3,q8,f8,g1⟩
     ·rcases step53 k (213) with q1|q1
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q6,q0,q1]
      ·rcases step53 p (834) with q3|q3
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,q9,q0,q1,q3]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,wax2,q2,q0,q1,q3]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j1,q0,q4]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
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
theorem pay71PriceProofF12863x223:Rules53 .f 512 ⟨13781938580,30000003000,-29999997000,-895016211,22850858073,-21955825862,-895024211,0,1454412008,5000,1323620457,1970308850,-12806621996,100,1090883315,1695586444,111877847⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q2|⟨q2,q6⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q2]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.pay.floor,av,ezr,erz,t0,y0,q4]
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩
    ·rcases h.cash67 with q1|⟨q1,q7⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,av,ezr,erz,az,t0,y0,q2,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,t0,y0,q2,q0,q4]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,q7⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ez,ezr,hz.hw,t0,y0,q0,q8,q1]
     ·rcases step53 r (85) with q3|q3
      ·rcases splitGap53 h.q.hp (by decide) (42) with q5|q5
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,q0,q1,q5]
       ·linarith only[h.q.he.1,q3,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.floor,ut,ez,hz.hw,t0,y0,q0,q1,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ezr,t0,y0,q0,q1,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,az,hz.hw,t0,y0,q0,j3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,ut,ezr,hz.hw,t0,y0,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.limit,ut,ezr,hz.hw,t0,y0,q0,q1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q7⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,ezr,t0,y0,q0,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q0,q8,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q0,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ez,erz,az,t0,y0,q0,j3,q8]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q7⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,q0,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q0,q1,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q0,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,hz.hw,t0,y0,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q0,q1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q7⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.limit,ut,ez,erz,t0,y0,q0,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q0,q1,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,t0,y0,q0,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,hz.hw,t0,y0,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,t0,y0,q0,q1]
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases h.fix with q2|⟨q2,q6,j1⟩
   ·rcases h.neg hz with q0|⟨q0,q4⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with q1|q1
     ·linarith only[h.q.hv.1,ez,kwz,tf,q1]
     ·rcases h.vCases with q3|⟨q3,j4,f3,f5,g3,f9⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q5|q5
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,ut,ez,kwz,y0,q2,q3,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,kwz,y0,q2,q1,q3,q5]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q0,q3,f5,f9,ve]
    ·rcases splitGap53 h.q.hp (by decide) (63) with q1|q1
     ·linarith only[h.q.he.2,h.q.hv.1,tf,q4,q1]
     ·rcases h.vCases with q3|⟨q3,j4,f3,f5,g3,f9⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with q5|q5
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.cz,h.pay.pos,ut,ez,kwz,y0,q2,q0,q3,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,ut,kwz,y0,q2,q0,q1,q3,q5]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       rcases splitGap53 h.q.hp (by decide) (64) with q5|q5
       ·linarith only[tf,q4,q3,ve,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,kz,y0,q4,q3,f9,ve,q5]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·rcases h.uCases with q1|⟨q1,q7,j7,f1,f6⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with q3|q3
      ·linarith only[h.q.hv.1,ez,kwz,tf,q3]
      ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
       ·linarith only[q2,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,kwz,y0,q6,q1,q3,q5]
     ·rcases splitGap53 h.q.hp (by decide) (63) with q3|q3
      ·linarith only[h.q.hv.1,ez,kwz,tf,q3]
      ·rcases step53 T (10) with q5|q5
       ·rcases step53 w (0) with j0|j0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,uk,tf,y0,q6,q4,q1,j7,q3,q5,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.cz,h.pay.pos,uk,ez,tf,y0,q6,q4,q1,j7,j0]
       ·rcases h.neg hz with j0|⟨j0,g5⟩
        ·rcases splitGap53 h.modT (by decide) (2) with j2|j2
         ·linarith only[um,q5,j2]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,um,uk,y0,q6,q3,j0,j2]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,um,kwz,y0,q6,q4,j7,q3,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j8,j6⟩|⟨j8,j6⟩
  ·rcases hf with q2|q2
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.floor,um,ut,av,uk,cm,hg,j6,q2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,j8,j6,q2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,j6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pole.1;have o6:=h.pay.pos;have o8:=h.q.he.2;have t1:=h.q.hv.2;have t2:=h.q.hc;have t4:=h.q.hi;have t5:=h.q.hr;have t9:=h.cz;have w1:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=t5;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[t2,o8,t4,h.q.ha,w1,t9,o6,o3,un,av,hg,hk,hs,hL,hX,wax0,wax1,q2]
    ·linarith only[t2,o8,t4,t1,w1,t9,o6,ut,uv,hg,hk,hs,hL,hX,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[t2,o8,t4,h.q.ha,w1,t9,o6,o3,un,av,hg,hk,hs,wax0,wax1,wax2,wax3,q2]
    ·linarith only[t2,o8,t4,t1,w1,t9,o6,ut,uv,hg,hk,hs,wax0,wax1,wax2,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[t2,o8,t4,h.q.ha,w1,t9,o6,o3,un,av,hg,hk,hs,wax0,wax1,wax2,wax3,q2]
    ·linarith only[t2,o8,t4,t1,w1,t9,o6,ut,uv,hg,hk,hs,wax0,wax1,wax2,wax3,q2]
   ·rcases h.vCases with q2|⟨q2,q6,j1,q9,f4,f7⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[t2,t4,t5,h.q.hs,w1,t9,o6,re,ut,hk,g0x0,wax0,wax1,wax2,q2,q0]
     ·rcases h.uCases with q1|⟨q1,q7,j7,f1,f6⟩
      ·linarith only[t2,t5,h.q.hs,w1,t9,o6,re,ue,hk,g0x0,wax0,wax1,wax2,q2,q0,q1]
      ·linarith only[t2,o8,t1,w1,t9,o6,uk,ur,hk,g0x0,wax0,wax1,wax2,q2,q4,q1,j7]
    ·have vr:=hv q2
     rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[o8,vr,q0]
     ·linarith only[t2,t4,w1,t9,o6,o3,ie,hk,hs,g0x0,wax0,wax1,wax2,q2,f7,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[o8,t4,h.q.ha,w1,t9,o6,o3,un,av,cm,hk,hs,hX,lmu,xmu,g0x0,y,q2]
   ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
    ·linarith only[o8,t4,t1,w1,t9,o6,ut,uv,cm,hk,hs,lmu,xmu,g0x0,y,q2,q0]
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·linarith only[g0x0,q1]
     ·rcases h.vCases with q3|⟨q3,j4,f3,f5,g3,f9⟩
      ·rcases h.cash67 with q5|⟨q5,j5⟩
       ·linarith only[t4,t5,h.q.hs,w1,t9,o6,re,ut,hk,xmu,g0x0,y,q0,q4,q7,q3,q5]
       ·rcases h.uCases with j0|⟨j0,g5,g6,y1,g7⟩
        ·linarith only[t5,h.q.hs,w1,t9,o6,re,ue,hk,xmu,g0x0,y,q0,q4,q7,q3,q5,j0]
        ·linarith only[o8,t1,w1,t9,o6,uk,ur,hk,xmu,g0x0,y,q0,q4,q7,q3,j5,j0,g6]
      ·have vr:=hv q3
       rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
       ·linarith only[o8,vr,q5]
       ·linarith only[t4,w1,t9,o6,o3,ie,hk,hs,xmu,g0x0,y,q0,q4,q7,q3,f9,q5]
     ·linarith only[o8,t4,w1,t9,o6,ut,uv,ue,hk,hs,rv,xmu,y,q0,q4,q1,q7]
     ·linarith only[o8,t4,w1,t9,o6,ut,uv,ue,hk,hs,rv,xmu,y,q0,q4,q1,q7]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (178) with q2|q2
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q2]
    ·rcases h.vCases with q0|⟨q0,q4,j3,q8,f8,g1⟩
     ·rcases h.uCases with q1|⟨q1,q7,j7,f1,f6⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,wax2,q2,q0,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,q0,q7,j7]
     ·rcases splitGap53 h.q.hp (by decide) (179) with q1|q1
      ·linarith only[h.q.he.2,hg,high.eq,wax0,q4,q8,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,q0,q4,g1,q1]
   ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9,f4⟩|⟨q2,q6,j1,q9,f4⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·rcases splitGap53 h.modT (by decide) (174) with q1|q1
      ·rcases h.vCases with q3|⟨q3,j4,f3,f5,g3,f9⟩
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q4,q1,q3]
       ·linarith only[q2,g3]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q1]
    ·rcases step53 p (1653) with q0|q0
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,q6,j1,q9,q0]
     ·rcases h.vCases with q1|⟨q1,q7,j7,f1,f6,g4⟩
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.cz,ut,hg,lm,high.eq,wax0,wax1,wax2,q2,j1,q0,q1]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,q9,q1,q7,g4]
    ·rcases h.vCases with q0|⟨q0,q4,j3,q8,f8,g1⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,q2,q6,q9,q0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j1,q0,q4]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9,f4⟩|⟨q2,q6,j1,q9,f4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,y7,q6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,q2,j1,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,q2,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q6,q9]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,q2,q6,q9]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q2|⟨q2,q6⟩|q2
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,la,high.eq,g0x0,g0x1,y,q2]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,la,high.eq,g0x0,g0x1,y,q2,q6]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8,f8⟩|⟨q0,q4,j3,q8,f8⟩
    ·rcases h.cash67 with q1|⟨q1,q7⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,g0x1,y,q2,q7]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,q2,q0,j3,q8]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,g0x1,y,q2,q0,q8]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,q2,q0,q4,q8]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,q2,q0,q4,q8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q2|⟨q2,q6,j1⟩|q2
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,la,high.eq,g0x0,g0x1,y,q2]
   ·linarith only[h.q.he.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,q2,q6,j1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,un,av,lm,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x330:Rules53 .f 256 ⟨26843054027,26843054027,-29999997000,5998810647,18477094675,-24475889322,-1937512249,0,4117724255,22108732617,545359751,1544891592,-12669651181,100,988479103,483356612,242189031⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q2|⟨q2,q6⟩|q2
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q2]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.cz,h.pay.floor,ur,erz,t0,y0,q4]
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩|⟨q0,q4,j3,q8⟩
    ·rcases h.cash67 with q1|⟨q1,q7⟩
     ·linarith only[q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.cz,av,ur,erz,t0,y0,q2,q7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,q2,q4]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,q7⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,t0,y0,q0,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q0,j3,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,q1]
    ·rcases h.zero66 with q1|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q4,q3]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j5⟩|q5|q5|q5
       ·linarith only[q0,q5]
       ·linarith only[q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.cz,ut,erz,hz.hw,t0,y0,q0,q3,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q0,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1,q5,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,j3,q8,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q0,q1,q5]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j5⟩|q5|q5|q5
       ·linarith only[q0,q5]
       ·linarith only[q4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.cz,ut,ezr,erz,t0,y0,q0,q1,j4,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,t0,y0,q0,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1,j5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,t0,y0,q0,j3,q8,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q0,q1,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.cz,ut,av,erz,t0,y0,q0,q8,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,t0,y0,q0,q1,q3]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,ut,ezr,erz,hz.hw,t0,y0,q0,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,ezr,erz,t0,y0,q0,q1,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.q.ha,h.cz,ut,erz,t0,y0,q0,j3,q8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,ezr,erz,t0,y0,q0,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ue,erz,t0,y0,q0,q1,q3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,re,ut,ez,erz,t0,y0,q0,j3,q8]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q7⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,t0,y0,q0,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,t0,y0,q0,q8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q3]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,ezr,erz,t0,y0,q0,q7,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,t0,y0,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q0,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,t0,y0,q0,q8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q0,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,t0,y0,q0,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q0,q1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,q7⟩|q1|q1|q1
     ·linarith only[q0,q1]
     ·linarith only[q4,q1]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,t0,y0,q0,q1,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q3,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,q8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,t0,y0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,q3]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
      ·linarith only[q0,q3]
      ·linarith only[q4,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,ezr,erz,t0,y0,q0,q7,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.limit,ut,ez,erz,hz.hw,t0,y0,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q0,j4]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q0,q8,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,ezr,erz,t0,y0,q0,q3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q0,q3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,t0,y0,q0,q8,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ezr,erz,t0,y0,q0,q1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,erz,t0,y0,q0,q1]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.vCases with q2|⟨q2,q6,j1,q9,f4,f7⟩
   ·rcases h.fix with q0|⟨q0,q4,j3⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
     ·linarith only[h.q.hv.1,ez,kwz,tf,q1]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q3|q3
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,ut,ez,kwz,y0,q2,q0,q3]
      ·rcases h.zeros60 with ⟨q5,j5⟩|⟨q5,j5⟩|⟨q5,j5,f0,f2⟩|⟨q5,j5,f0,f2⟩|⟨q5,j5,f0,f2⟩|⟨q5,j5,f0,f2⟩|⟨q5,j5,f0,f2⟩
       ·linarith only[q0,q5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
        ·rcases step53 w (0) with j2|j2
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.cz,h.pay.pos,ut,y0,q2,q0,q1,q3,j2]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,ay,y0,q0,q1,q3,j5,j0,j2]
        ·rcases step53 w (0) with j2|j2
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.cz,h.pay.pos,ut,y0,q2,q0,q1,q3,j2]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,ez,tf,y0,q0,j2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,ut,ez,tf,y0,q2,q0,j5,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,tf,y0,q2,q0,j5,f0,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.floor,ut,ez,tf,y0,q2,q0,j5,f0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,tf,y0,q2,q0,j5,f0,f2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,ut,ez,tf,y0,q2,q0,j5,f0,f2]
    ·rcases h.cash67 with q1|⟨q1,q7⟩
     ·linarith only[q0,q1]
     ·rcases h.uCases with q3|⟨q3,j4,f3,f5,g3⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with q5|q5
       ·linarith only[h.q.hv.1,ez,kwz,tf,q5]
       ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
        ·linarith only[q0,q3,j0]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with j2|j2
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,ez,kwz,y0,q2,q3,j0,j2]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,y0,q2,q3,q5,j0,j2]
      ·rcases splitGap53 h.q.hp (by decide) (31) with q5|q5
       ·linarith only[h.q.hv.1,ez,kwz,tf,q5]
       ·rcases step53 T (15) with j0|j0
        ·rcases h.neg hz with j2|⟨j2,y2⟩
         ·rcases step53 T (10) with j9|j9
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,uk,tf,y0,q2,q7,q3,f3,q5,j9]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,uk,y0,q2,q3,q5,j2,j9]
         ·rcases splitGap53 h.modT (by decide) (3) with j9|j9
          ·rcases splitMultiple53 hb0 (by decide) (-2) with g2|g2
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,um,kwz,y0,q2,q7,f3,j2,j9,g2]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,um,kwz,y0,q2,q7,f3,q5,j2,j9,g2]
          ·linarith only[q3,j0,j9]
        ·rcases splitGap53 h.modT (by decide) (3) with j2|j2
         ·linarith only[um,j0,j2]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,um,uk,kwz,y0,q2,q5,j2]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
    rcases h.neg hz with q0|⟨q0,q4⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,q2,q9,f7,ve,q0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,kz,tf,y0,q2,f7,ve,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j8,j6⟩|⟨j8,j6⟩
  ·rcases h.fix with q2|⟨q2,q6,j1⟩
   ·rcases hf with q0|q0
    ·rcases more (by omega) with q1|q1
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,cm,hg,j6,q0,q1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,j8,j6,q1]
    ·rcases more (by omega) with q1|q1
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hg,j8,j6,q2,q1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,j8,j6,q1]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·linarith only[q2,q0]
    ·rcases hf with q1|q1
     ·rcases more (by omega) with q3|q3
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,j6,q2,q6,q1,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,j8,j6,q2,q6,q3]
     ·rcases more (by omega) with q3|q3
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,j8,j6,q2,q3]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,j8,j6,q2,q6,q3]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,her,j8,j6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pole.1;have o6:=h.pay.pos;have o8:=h.q.he.2;have t1:=h.q.hv.2;have t2:=h.q.hc;have t4:=h.q.hi;have t9:=h.cz;have w1:=h.b0;have w3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[t2,o8,t4,h.q.hv.1,h.q.ha,w1,w3,t9,o6,o3,av,hg,hk,hL,hX,wax0,wax1,q2]
    ·linarith only[t2,o8,t4,t1,w1,w3,t9,o6,o3,uv,hg,hk,hL,hX,wax0,wax1,q2]
   ·rcases nu with q2|q2
    ·linarith only[t2,o8,t4,h.q.hv.1,h.q.ha,w1,w3,t9,o6,o3,av,hg,hk,wax0,wax1,wax2,wax3,q2]
    ·linarith only[t2,o8,t4,t1,w1,w3,t9,o6,o3,uv,hg,hk,wax0,wax1,wax2,wax3,q2]
   ·rcases nu with q2|q2
    ·linarith only[t2,o8,t4,h.q.hv.1,h.q.ha,w1,w3,t9,o6,o3,av,hg,hk,wax0,wax1,wax2,wax3,q2]
    ·linarith only[t2,o8,t4,t1,w1,w3,t9,o6,o3,uv,hg,hk,wax0,wax1,wax2,wax3,q2]
   ·linarith only[t2,t4,w1,w3,t9,o6,o3,un,ur,ue,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[o8,t4,h.q.ha,w1,w3,t9,o6,o3,un,av,ue,cm,hs,lmu,xmu,g0x0,y,q2]
   ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
    ·linarith only[o8,t4,t1,w1,w3,t9,o6,o3,uv,cm,hk,lmu,xmu,g0x0,y,q2,q0]
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·linarith only[g0x0,q1]
     ·linarith only[t4,w1,w3,t9,o6,o3,un,ur,ue,hk,rv,xmu,g0x0,y,q0,q4,q7]
     ·linarith only[t4,w1,w3,t9,o6,o3,un,ur,ue,hk,rv,xmu,y,q0,q4,q1,q7]
     ·linarith only[t4,w1,w3,t9,o6,o3,ur,ue,cm,hk,rv,xmu,y,q2,q0,q4,q7]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (89) with q2|q2
    ·rcases step53 k (165) with q0|q0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
     ·rcases step53 i (0) with q1|q1
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,q2,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,ut,av,hg,high.eq,wax0,wax1,wax2,q0,q1]
    ·rcases h.uCases with q0|⟨q0,q4,j3,q8,f8⟩
     ·rcases h.vCases with q1|⟨q1,q7,j7,f1,f6,g4⟩
      ·rcases h.highCash64 high with ⟨q3,j4⟩|q3|⟨q3,j4,f3,f5⟩|⟨q3,j4,f3,f5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,wax0,wax1,wax2,q2,q0,q1,q3]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,q2,q0,q1,q3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,q2,q0,q1,j4]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax1,wax2,q0,f3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,q2,q0,q1,q7]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,wax2,q4,j3]
   ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9⟩|⟨q2,q6,j1,q9,f4⟩|⟨q2,q6,j1,q9,f4⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q2,q0]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q4]
    ·rcases splitGap53 h.q.hp (by decide) (84) with q0|q0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q0]
     ·rcases step53 r (170) with q1|q1
      ·linarith only[h.q.ha,hg,high.eq,q6,q0,q1]
      ·rcases h.vCases with q3|⟨q3,j4,f3,f5,g3,f9⟩
       ·rcases step53 p (825) with q5|q5
        ·rcases splitGap53 h.q.hp (by decide) (85) with j0|j0
         ·rcases step53 p (798) with j2|j2
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,q6,q9,j0,j2]
          ·rcases step53 k (213) with j9|j9
           ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,j1,q1,q3,j0,j2,j9]
           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,g0x0,wax0,wax1,wax2,q2,q9,q3,q5,j0,j9]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9,q3,j0]
        ·rcases splitGap53 h.q.hp (by decide) (85) with j0|j0
         ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,j1,q9,q1,q3,q5,j0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q3,q5,j0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,q9,q3,j4,f9]
    ·rcases h.vCases with q0|⟨q0,q4,j3,q8,f8,g1⟩
     ·rcases step53 i (0) with q1|q1
      ·rcases step53 k (213) with q3|q3
       ·linarith only[lm,high.eq,g0x0,wax0,q6,q0,q1,q3]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q2,q9,q0,q3]
      ·linarith only[h.q.he.2,q6,q0,q1]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j1,q0,q4]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q2,q6,q9]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.ha,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.ha,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

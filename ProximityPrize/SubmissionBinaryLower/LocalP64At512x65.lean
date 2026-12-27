import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P

section UnitLocalE32At32x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalE32At32x65_1:EvenRules53 32 ⟨1832886221,1700111931,-1597977550,650039748,669843171,-1088393516,-794344290,4380964,268812681,1788309899,23367056,152677581,8000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q0|q0|q0
  ·rcases h.zeros60 with ⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1,y1,j4⟩|⟨q2,j1,y1,j4⟩|⟨q2,j1,y1,j4⟩|⟨q2,j1,y1,j4⟩|⟨q2,j1,y1,j4⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ay,erz,az,q0,q2]
   ·rcases step53 w (0) with q1|q1
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,yn,ezr,kz,q0,q1]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,kz,j1,q1,q3]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,q0,j1,q3]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,q0,j1,q1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,q0,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,q0,j1,q1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ya,erz,q0,j1,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,q0,j1,q1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,q0,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,az,j1,j4,q1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,erz,j1,q1]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,q0,j1,j4]
  ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,erz,az,hz.hw,q0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,kwz,q0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
  ·rcases step53 w (38) with q2|q2
   ·rcases splitMultiple53 hb0 (by decide) (1) with q1|q1
    ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hg,ie,hw,high.eq,q1]
    ·linarith only[h.q.hi,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,un,av,yn,cm,hg,ie,high.eq,q2,q1]
   ·rcases h.highCash64 high.toHigh53 with ⟨q1,j9⟩|q1|⟨q1,j9,y9,o0⟩|⟨q1,j9,y9,o0⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
     ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,av,ay,cm,hg,high.eq,q0,q1,q3]
     ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ay,cm,hg,ie,high.eq,q0,q2,q3]
    ·rcases h.bucket hg with q3|⟨q3,j5⟩|⟨q3,j5⟩|⟨q3,j5⟩
     ·rcases step53 e (0) with q4|q4
      ·linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,q0,q2,q1,q3,q4]
      ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,high.eq,q0,q2,q4]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,hw,high.eq,q0,q3,j5]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q0,q3]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q0,q3]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·linarith only[ay,j9,q3]
     ·rcases splitGap53 h.q.hp (by decide) (13) with q4|q4
      ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,high.eq,q0,j9,q3,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
       ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,high.eq,q0,q4,q7]
       ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,q0,q4,q7]
    ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,cm,hg,high.eq,q0,y9]
  ·rcases h.bucket hg with q2|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
   ·rcases h.vCases with q1|⟨q1,j9,y9,o0,o9,t0⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q3,j5⟩|q3|⟨q3,j5,y2,y3⟩|⟨q3,j5,y2,y3⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (11) with q7|q7
       ·rcases step53 k (26) with q8|q8
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,q0,q2,j5,q4,q8]
        ·rcases step53 w (43) with j0|j0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,lm,high.eq,q2,q1,j5,q8,j0]
         ·linarith only[h.q.hc,h.bi,h.pay.pos,un,ay,ie,lm,high.eq,q2,q1,j5,q7,q8,j0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,high.eq,q0,q2,q1,j5,q4,q7]
      ·rcases step53 T (10) with q7|q7
       ·rcases splitGap53 h.modT (by decide) (2) with q8|q8
        ·rcases splitGap53 h.q.hp (by decide) (11) with j0|j0
         ·linarith only[h.q.hc,h.bi,h.pay.pos,ya,ie,lm,high.w5,q0,q2,q1,j5,q4,q8,j0]
         ·rcases step53 k (26) with j2|j2
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q2,j0,j2]
          ·linarith only[h.q.hc,h.q.he.1,h.bi,um,ay,ie,high.eq,high.w5,q0,q2,q1,j5,q8,j2]
        ·linarith only[un,q7,q8]
       ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pos,un,ya,lm,high.w5,q0,q2,q1,q4,q7,q8]
        ·rcases splitGap53 h.modT (by decide) (2) with j0|j0
         ·linarith only[um,q7,j0]
         ·rcases step53 p (4) with j2|j2
          ·rcases step53 a (5) with j8|j8
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,q0,q2,j5,q4,q8,j2,j8]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d10x0|d10x0
            ·linarith only[ay,j8,d10x0]
            ·rcases step53 r (24) with d11x0|d11x0
             ·linarith only[h.q.hv.1,hg,ie,high.eq,high.w5,q8,j8,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pos,h.pay.floor,un,high.eq,high.w5,q0,q2,q1,j0,d10x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,q0,q2,j0,j2,d12x0]
          ·rcases step53 k (26) with j8|j8
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q2,q8,j8]
           ·rcases step53 p (6) with d10x0|d10x0
            ·rcases step53 w (45) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,q0,q2,q8,j0,d10x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,q2,q1,j0,j2,j8,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,q0,q2,q1,j0,d12x0]
            ·rcases step53 w (45) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,hg,q1,q4,q8,j0,j8,d10x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,q2,q1,j0,j8,d10x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,q0,q2,q1,j0,d10x0,d12x0]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,j7⟩|⟨q4,j7,y5,y4⟩|⟨q4,j7,y5,y4⟩|⟨q4,j7,y5,y4,o7⟩|⟨q4,j7,y5,y4,o7⟩
      ·rcases step53 p (7) with q7|q7
       ·rcases step53 k (26) with q8|q8
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,un,yn,ie,lm,high.eq,q0,q2,q3,j7,q8]
        ·linarith only[h.q.hc,h.bi,h.pay.floor,un,yn,ie,lm,high.eq,q2,q1,q3,j7,q7,q8]
       ·rcases step53 k (26) with q8|q8
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,yn,ie,lm,high.eq,q0,q2,q3,j7,q7,q8]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,lm,high.eq,q2,q1,q3,j7,q8]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q7|q7
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,yn,high.eq,high.w2,q0,q2,y4,q7]
       ·rcases step53 p (79) with q8|q8
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,ie,high.eq,q0,q2,q3,y4,q7,q8]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,high.eq,q0,q2,q1,j7,q7,q8]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,lm,high.eq,q0,q2,q1,q3,j7,y4]
      ·linarith only[h.q.hv.1,ie,lm,high.eq,q3,j7]
      ·linarith only[h.q.hv.1,ie,lm,high.eq,q3,j7]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,j7⟩|⟨q4,j7,y5,y4⟩|⟨q4,j7,y5,y4⟩|⟨q4,j7,y5,y4,o7⟩|⟨q4,j7,y5,y4,o7⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q0,q2,q1,j5,y2,y3,j7]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q0,q2,q1,j5,y2,y3,j7]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,q0,q2,j5,y2,y4]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ie,high.eq,q0,q2,j5,y2,y4]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,j7⟩|⟨q4,j7,y5,y4⟩|⟨q4,j7,y5,y4⟩|⟨q4,j7,y5,y4,o7⟩|⟨q4,j7,y5,y4,o7⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q0,q2,q1,j5,y3,j7,y5]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with q7|q7
       ·rcases step53 k (27) with q8|q8
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with j0|j0
         ·rcases step53 b (0) with j2|j2
          ·rcases step53 i (0) with j8|j8
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·rcases step53 a (2) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d12x0|d12x0
              ·linarith only[ay,j5,d12x0]
              ·rcases step53 r (22) with d13x0|d13x0
               ·linarith only[hg,lm,q1,j5,j7,j8,d13x0]
               ·linarith only[high.eq,q0,q2,q8,d11x0,d13x0]
             ·rcases step53 p (54) with d12x0|d12x0
              ·linarith only[h.q.he.2,lm,high.w5,q0,q2,q1,y3,j8,d10x0,d12x0]
              ·linarith only[h.q.hc,h.pay.pole.1,un,ay,lm,high.w5,q0,q2,q1,j2,j8,d10x0,d11x0,d12x0]
            ·linarith only[high.w5,q0,q2,q1,j7,q8,j8,d10x0]
           ·linarith only[h.q.he.2,q1,j7,j8]
          ·linarith only[h.q.he.2,h.bi,q1,j7,j2]
         ·rcases step53 b (0) with j2|j2
          ·rcases step53 i (0) with j8|j8
           ·linarith only[ya,high.eq,high.w5,q0,q2,q1,j7,q8,j0,j8]
           ·linarith only[h.q.he.2,q1,j7,j8]
          ·linarith only[h.q.he.2,h.bi,q1,j7,j2]
        ·rcases step53 e (0) with j0|j0
         ·linarith only[h.q.hi,q1,j7,j0]
         ·rcases splitGap53 h.q.hp (by decide) (12) with j2|j2
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,q2,q1,y3,q8,j0,j2]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q0,q2,q1,y3,q7,j0,j2]
       ·rcases step53 k (27) with q8|q8
        ·linarith only[h.q.he.2,ya,high.eq,high.w5,q0,q2,q1,j7,q7,q8]
        ·rcases step53 e (0) with j0|j0
         ·linarith only[h.q.hi,q1,j7,j0]
         ·rcases step53 p (12) with j2|j2
          ·rcases step53 w (47) with j8|j8
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,ya,hg,high.eq,q1,q7,q8,j0,j2,j8]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d10x0|d10x0
            ·linarith only[h.q.he.2,ay,high.eq,high.w5,q2,q1,j7,j8,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (13) with d11x0|d11x0
             ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,q1,j7,d10x0,d11x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,q0,q2,q1,j0,j2,d11x0,d12x0]
              ·rcases step53 b (0) with d13x0|d13x0
               ·rcases step53 i (0) with d14x0|d14x0
                ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,un,ya,high.eq,high.w5,q0,q2,q1,j0,d12x0,d13x0,d14x0]
                ·linarith only[h.q.he.2,q1,j7,d14x0]
               ·linarith only[h.q.he.2,h.bi,q1,j7,d13x0]
          ·rcases step53 r (26) with j8|j8
           ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,q1,j7,q7,j8]
           ·rcases step53 w (47) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,q1,q7,q8,j0,j2,j8,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·linarith only[h.q.he.2,ay,high.eq,high.w5,q2,q1,j7,d10x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (13) with d12x0|d12x0
              ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,q1,j7,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,q0,q2,q1,j0,j2,d12x0]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,q0,q2,q1,y4]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,q0,q2,q1,y4]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,yn,ie,high.eq,high.w2,q0,q2,q1,j9]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,high.eq,high.w2,q2,j1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,high.eq,high.w2,q2,j1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,lm,high.eq,high.w2,j1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalE32At32x65

section UnitLocalP64At1024x65
namespace ProximityPrize.SubmissionBinaryLower
namespace _FC598_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def J:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 17952226 (s v0 v1)) (m 17713731 v1)) (m (-16638065) v2)) (m 4236130 v3)) (m 9511250 (s v4 v5))) (m (-13746780) v6)) (m (-3593074) (s v7 v5))) (m 912448 v8)) (m 250106 v9)) (m 1679983 v10)) (m 1075819 v11)) (m 176268 v12)) (m 368158 v13)) (m 457494 v14)) z0
def e:=L z0 v8
def g:=L z0 v0
def i:=L v1 v0
def o:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def W:=L z0 v11
def h:=L z0 v9
def j:=L z0 v10
def M:=L z0 v5
def bA:=L (a v6 v5) (a v4 v0)
def b8:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def b2:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def dz:=E (a (s v3 v4) v7) z0
def b:=L z0 v12
def t:=L z0 v13
def d0:=L z0 v14
def K:=L (k 1024) v11
def dg:=L (m 0 (k 1024)) v14
def q:=L z0 v2
def O:=L (a v0 v2) z1
def f:=L z0 v1
def d3:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v6)
def dS:=L (s (m 2 v6) (m 2 v0)) v7
def dU:=L v6 (a v4 v0)
def fF:=E (m 4 (a (s v3 v4) v6)) (k 1024)
def dZ:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def U:=L (n (k 1024)) v12
def V:=L (m (-2) (k 1024)) v13
def da:=L z0 v4
def dr:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v15) v6) v9
def b5:=L (a (a v6 v0) v2) z1
def bN:=L (s (m 2 v7) (m 2 v0)) v15
def bP:=L v7 (a v4 v0)
def b3:=E (m 4 (a (s v3 v4) v7)) (k 1024)
def b6:=L (m (-3) (k 1024)) v14
def ds:=L (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 18 v10)) (m 10 v5)) v9
def dt:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def d:=L v6 z1
def bp:=L v15 (a (a (m 2 v4) v0) z1)
def gH:=L v3 (s v15 (m 2 v7))
def ed:=L z0 v6
def B:=L (m 2 v5) v10
def bb:=L v10 z0
def gJ:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def gK:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def gL:=L z0 v15
def ee:=L v6 v4
def gM:=L (a v4 (m 2 v7)) (m 2 v15)
def gN:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def bQ:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def ef:=L v9 (k 5019)
def x:=L v2 z0
def bG:=L z0 v7
def gP:=L v15 (k 3)
def gQ:=L (a (k 3) z1) v15
def gR:=L v7 (n z1)
def bg:=E v2 z1
def gS:=E v15 z1
def w:=L v5 z0
def gT:=E v6 z0
def gU:=L (k 2) v4
def gV:=L (a (k 5019) z1) v9
def gW:=L (s v15 v16) (a (m 2 v4) (m 2 v0))
def gX:=L v15 (a z1 (s v15 v16))
def gY:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bR:=L v5 z1
def gZ:=L (s (m 5 (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0))) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def h0:=L (m 2 (k 1024)) (m 4 (a (s v3 v4) v6))
def eg:=L (m 2 (k 1024)) (m 4 (a (s v3 v4) v7))
def eh:=L (m (-6) (k 1024)) v14
def bS:=L v5 (a v3 v0)
def du:=L z0 (a (a v3 v7) v0)
def ej:=E (m 4 (a (s v3 v4) v7)) (n (k 1024))
def A:=L (n (k 1024)) v13
def l:=L (m (-2) (k 1024)) v14
def h1:=L (m 4 (a (s v3 v4) v7)) (m (-2) (k 1024))
def h2:=L (a (m (-6) (k 1024)) (m 1 (m 4 (a (s v3 v4) v7)))) v14
def c:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 17952226 (s v0 v1)) (m 17713731 v1)) (m (-16638065) v2)) (m 4236130 v3)) (m 9511250 (s v4 v5))) (m (-13746780) v6)) (m (-3593074) (s v7 v5))) (m 912448 v8)) (m 50 v6)) (m 250106 v9)) (m 1679983 v10)) (m (-4554459) v11)) (m 1075819 v12)) (m 176268 v13)) (m 368158 v14)) (m 457494 v15)) z0
def bh:=L (a v2 v5) z1
def bq:=L (s v11 (k 1024)) v8
def ek:=L (a (m (-6) (k 1024)) (m 1 (m 4 (a (s v3 v4) v7)))) v15
def el:=L (s (m 2 v11) v0) v4
def b7:=L z0 v16
def N:=L (a v2 (m 3 v5)) v16
def h3:=L (m 4 (a (s v3 v4) v7)) z0
def br:=L (a (m 2 v11) v16) (a v7 v4)
def bs:=L (a v0 v2) v6
def em:=L v11 v4
def db:=L (a (k 1024) v6) v4
def h4:=L (m 4 (a (s v3 v4) v7)) (k 1024)
def y:=L (m (-6) (k 1024)) v15
def b9:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 1024))
def en:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def z:=E v11 (k 1024)
def h5:=L v3 (k 512)
def h6:=L (a (k 512) z1) v3
def bH:=L (k 2) v10
def ep:=L (k 3) v16
def bT:=E v11 (m 2 (k 1024))
def bU:=E v8 v11
def b0:=E v11 (m 3 (k 1024))
def b1:=L (m 2 v11) (m 3 v8)
def dv:=L (m 4 (k 1024)) v11
def dc:=L (m 4 (k 1024)) v8
def dw:=L (k 1024) v3
def er:=E (m 4 (a (s v0 v1) v2)) (m 2 (k 1024))
def es:=L (a (m 2 v3) v4) (a v2 v1)
def dx:=E v4 z1
def dy:=L (k 4) (s (m 2 v0) v2)
def et:=L v1 (k 1025)
def bV:=L v1 z1
def eu:=L (a (k 1025) z1) v0
def ev:=L (s v0 v1) (m 2 (k 512))
def ew:=L (m 2 (a (k 512) z1)) (s v4 v6)
def bB:=E v16 z1
def b4:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v16) v6) v9
def ex:=L v7 v4
def ey:=L (m 3 (k 1024)) (m 4 (a (s v3 v4) v7))
def bc:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def F:=L (n (k 1024)) v14
def ez:=L v17 (k 1024)
def dA:=L (m (-4) (k 1024)) v15
def bW:=L (m 4 (s (s (a v16 (m 2 v11)) v7) v4)) v17
def eA:=L v16 (k 1024)
def bX:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def eB:=L v17 (m 2 (k 1024))
def bY:=L (m 2 (k 1024)) v13
def dB:=L (m 1 (k 1024)) v15
def eC:=L v16 (m 2 (k 1024))
def eD:=L v17 (m 3 (k 1024))
def dC:=L (k 1024) v14
def bt:=L (m 6 (k 1024)) v15
def eE:=L v16 (m 3 (k 1024))
def bZ:=E v3 (s v4 v7)
def bJ:=L (m 4 (k 1024)) v13
def bK:=L (m 3 (k 1024)) v14
def dD:=L v3 z0
def bj:=L v0 z0
def bC:=L (a z0 z1) v0
def dE:=L z1 v5
def eF:=L (k 2) (a v4 v0)
def eG:=L (a z0 z1) v3
def dd:=L (k 2) v0
def de:=L (s v0 v1) (m 2 z0)
def eH:=L (m 2 (a z0 z1)) (s v4 v6)
def eJ:=L (s v17 (m 2 (k 1024))) v14
def dF:=L (m 2 (k 1024)) v11
def eK:=L (a (m (-2) (k 1024)) (m 2 v17)) v15
def eL:=L (m 2 v2) v4
def eM:=L (s v16 (k 1024)) v13
def eN:=L (s v16 (m 2 (k 1024))) v14
def eP:=L (a (m (-2) (k 1024)) (m 2 v16)) v15
def bd:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v5)
def bu:=L (k 1024) v6
def df:=L (a v4 z1) v5
def bk:=E v5 (s (a (m 2 v6) v7) v4)
def eQ:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 1024))
def eR:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 1024))
def dG:=E (m 4 (a (s v3 v4) v5)) (m 2 (k 1024))
def eS:=L v4 (k 1023)
def eT:=L (a (k 1023) z1) v0
def eU:=L (s v0 v1) (m 2 (k 511))
def eV:=L (a v0 v2) v5
def eW:=L (a v4 z1) v6
def eX:=E (m 4 (a (s v3 v4) v6)) (m 2 (k 1024))
def eY:=L (m 2 (a (k 511) z1)) (s v4 v5)
def eZ:=L (k 3) v7
def bD:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def r:=E v7 (s (a (m 2 v11) v16) v4)
def f0:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 1024))
def f1:=L (m (-3) (k 1024)) v15
def d1:=E (m 4 (a (s v3 v4) v5)) (m 4 (k 1024))
def dH:=L v4 (k 819)
def f2:=L v4 (k 818)
def dJ:=L (a (k 818) z1) v4
def f3:=L v3 (k 613)
def bl:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 1024))
def D:=L (m (-2) (k 1024)) v15
def f4:=L (a (k 613) z1) v3
def f5:=L (s v7 v8) v7
def f6:=L (m 2 (a z0 z1)) (s v7 v8)
def f7:=L (a (k 819) z1) v0
def f8:=L (s v0 v1) (m 2 (k 409))
def dK:=L (m 2 (a (k 409) z1)) (s v4 v6)
def dh:=L v16 z1
def dL:=L v0 (a z1 (s v0 v1))
def f9:=L (s v16 v17) v16
def fa:=L (m 2 (a z0 z1)) (s v16 v17)
def fb:=L v4 (k 820)
def dM:=L (a (k 820) z1) v4
def dN:=L (s (a (a (s (m 2 v4) v7) z1) v6) v16) (s (a (m 3 v6) v2) (m 2 v0))
def fc:=E v2 (s (a (m 2 v3) v4) v1)
def fd:=E (m 4 (a (s v0 v1) v2)) (m 4 (k 1024))
def fe:=L v1 (k 820)
def ff:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 1024))
def dP:=L (m 0 (k 1024)) v15
def be:=L (a (m 3 (s v16 v0)) v6) (m 2 (s (m 3 v4) (m 2 v11)))
def bv:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def fg:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 1024))
def bw:=L v3 z1
def bx:=L (a v0 v1) z1
def dQ:=L (k 1024) v4
def d2:=L (a (m 3 (s v5 v0)) v3) (m 2 (s (m 3 v2) (m 2 v4)))
def fh:=L (s v2 v3) (m 2 (k 340))
def fj:=L (a v0 v1) v5
def fk:=L (a (m 3 (s v10 v0)) v5) (m 2 (s (m 3 v3) (m 2 v9)))
def fl:=E v6 (s (a (m 2 v9) v10) v3)
def fm:=E v9 (k 1024)
def fp:=L (m 7 (k 1024)) (m 4 (a (s v2 v3) v6))
def fq:=L (a (s (m 5 (a (a (s (m 8 v2) (m 4 v6)) v10) v5)) (m 18 v8)) (m 10 v4)) v7
def fr:=L (m 2 (a (k 340) z1)) (s v3 v5)
def fs:=L v8 (k 760)
def ft:=L v7 (k 3351)
def fu:=L v10 z1
def fv:=L (a z1 z1) v0
def dR:=L (a v0 v1) v4
def dj:=L (a (m 3 (s v7 v0)) v4) (m 2 (s (m 3 v3) (m 2 v6)))
def dk:=E v5 (s (a (m 2 v6) v7) v3)
def d4:=E v6 (k 1024)
def dl:=L (m 7 (k 1024)) (m 4 (a (s v2 v3) v5))
def dT:=L v2 (k 1108)
def d5:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def bf:=E (m 4 (a (s v3 v4) v7)) (m 7 (k 1024))
def bE:=L (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 18 v10)) (m 10 v5)) v9
def d6:=L v10 (k 760)
def fw:=L v9 (k 3351)
def bz:=L (a (k 1108) z1) v3
def fx:=L (m 2 (a (k 340) z1)) (s v3 v4)
def fy:=L v5 (k 1366)
def dm:=L z0 v3
def dn:=L (a (m 3 (s v6 v0)) v3) (m 2 (s (m 3 v2) (m 2 v5)))
def d7:=E v4 (s (a (m 2 v5) v6) v2)
def dV:=E v5 (k 1024)
def dW:=L (m 7 (k 1024)) (m 4 (a (s v1 v2) v4))
def fz:=L v1 (k 1109)
def fA:=E v4 (s (a (m 2 v7) v8) v1)
def fB:=E v7 (k 1024)
def fC:=E (m 4 (a (s v0 v1) v4)) (m 7 (k 1024))
def fD:=L (a (s (m 5 (a (a (s (m 8 v0) (m 4 v4)) v8) v3)) (m 18 v6)) (m 10 v2)) v5
def fE:=L v6 (k 760)
def fG:=L v4 (k 1366)
def fH:=L v5 (k 3406)
def fJ:=L (a (k 1109) z1) v0
def bm:=L (m 2 (a (k 340) z1)) (s v4 v6)
def bF:=L v1 z0
def d8:=L (a (k 1109) z1) v3
def dX:=L v7 (k 1366)
def dp:=L (a z0 z1) v1
def fK:=L (a (k 1366) z1) v4
def dY:=L (s v2 v3) (m 2 (k 341))
def bn:=L (m 7 (k 1024)) (m 4 (a (s v3 v4) v7))
def fL:=L (a (k 3351) z1) v9
def dq:=L (m 2 (a (k 341) z1)) (s v4 v6)
def fM:=L (a (a (s (s (s (m 8 v1) (m 4 v4)) (k 34)) (m 31 v0)) v7) v3) v5
def fN:=E v4 (s (a (m 2 v6) v7) v2)
def fP:=L (m 5 v4) (a (a (s (a (m 4 v6) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def fQ:=L (a (k 1108) z1) v1
def fR:=L v5 (k 3355)
def e0:=L (a (k 760) z1) v1
def fS:=L (s v1 (m 2 v0)) (m 4 (k 190))
def bL:=L (m 4 (a (k 190) z1)) (s v10 (m 2 v5))
def e1:=L (a (k 3355) z1) v9
def e2:=L (k 3) v5
def fT:=L (s v10 (m 2 v5)) (m 4 (k 189))
def fU:=L z1 v0
def fV:=L v1 (k 760)
def fW:=L (m 4 (a (k 189) z1)) (s v1 (m 2 v0))
def fX:=L v0 z1
def fY:=L (s v1 (m 2 v0)) (m 4 (k 189))
def fZ:=L (m 4 (a (k 189) z1)) (s v10 (m 2 v5))
def d9:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v16))) (m 2 v9)
def g0:=L v3 (k 1109)
def g1:=L v16 z0
def g2:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def e3:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v16)
def g3:=L (a z0 z1) v16
def g4:=L v4 z1
def g5:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def g6:=L v2 (k 1109)
def g7:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def e4:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def g8:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def e5:=E v1 z1
def g9:=E v5 z1
def e6:=L (s (a (a (s (m 2 v4) v7) z1) v6) v16) z0
def e7:=L (s (a (m 3 v6) v2) (m 2 v0)) z1
def e8:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def ga:=L (m 8 (k 1024)) (m 4 (a (s v3 v4) v7))
def gb:=L (m 4 (a (s v3 v4) v7)) (m 9 (k 1024))
def gc:=E (m 4 (a (s v3 v4) v7)) (m 10 (k 1024))
def gd:=L (m 11 (k 1024)) (m 4 (a (s v3 v4) v7))
def gf:=L (m 4 (a (s v3 v4) v7)) (m 15 (k 1024))
def e9:=E v4 (m 3 (k 1024))
def gg:=L (s v2 v3) (m 2 (k 1023))
def gh:=L (k 2) v1
def gj:=L (s v1 (m 2 v0)) (m 4 z0)
def ba:=E (m 4 (a (s v3 v4) v7)) (m 16 (k 1024))
def bM:=L (m 2 (a (k 1023) z1)) (s v4 v6)
def gk:=L (m 4 (a z0 z1)) (s v10 (m 2 v5))
def gl:=L v4 (k 2048)
def gm:=L (a (k 2048) z1) v4
def gn:=L v7 (k 4096)
def gp:=E v6 (s (a (m 2 v7) v8) v4)
def gq:=E v7 (m 3 (k 1024))
def gr:=E (m 4 (a (s v3 v4) v6)) (m 16 (k 1024))
def gs:=L (m 2 (a (k 1023) z1)) (s v4 v5)
def gu:=L v8 z1
def gv:=L (k 2) (s (a (m 3 v5) v2) (m 2 v0))
def gw:=L (a (k 4096) z1) v6
def gx:=L (a v0 v1) v3
def gy:=L (s (a (a (s (m 2 v2) v4) z1) v3) v6) z0
def ea:=L (k 2) v16
def gz:=E v6 (m 3 (k 1024))
def gA:=E (m 4 (a (s v3 v4) v5)) (m 16 (k 1024))
def gB:=L (k 2) v7
def gC:=L v3 (k 2048)
def gD:=L (a (k 2048) z1) v3
def gE:=E v5 (m 3 (k 1024))
def gF:=E v6 z1
def eb:=L (s v2 v3) (m 2 (k 1024))
def ec:=L (m 2 (a (k 1024) z1)) (s v4 v6)
def gG:=L (m 17 (k 1024)) (m 4 (a (s v3 v4) v7))
@[reducible] def c0:List FQ.C:=[p [dd,bj] [1,1]]
@[reducible] def c1:List FQ.C:=[p [bV,eu,ev] [1,1,1],p [bV,dd,de] [1,1,1],p [bV,eT,eU] [1,1,1],p [bV,f7,f8] [1,1,1],p [dL,dd,de] [1,1,1],p [dL,fv,de] [1,1,1],p [bj,e0,fS] [2,1,1],p [fU,fV,fW] [2,1,1],p [fX,e0,fY] [2,1,1],p [bj,gh,gj] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [dw,er,es,dx,dy,et] [12,1,6,-6,2,10],p [dw,fc,fd,dx,dy,fe] [12,-6,1,-6,2,10]]
@[reducible] def c3:List FQ.C:=[p [q,O,f,bd,d1,dJ,f3] [28,12,4,4,-1,4,12],p [bw,f,bx,M,dQ,d2,fh] [5,3,3,3,4,1,6],p [bw,f,bx,dQ,d2,e2,dY] [5,3,3,4,1,3,6],p [bw,g,e4,g8,e5,g9] [2,1,1,1,-3,1],p [bw,f,bx,M,d2,e9,gg] [5,3,3,3,1,-4,6],p [bw,f,bx,d2,e9,e2,eb] [5,3,3,1,-4,3,6]]
@[reducible] def c4:List FQ.C:=[p [q,O,f,d3,eV,eW,eX,eY] [14,4,2,2,2,6,1,2],p [dm,dn,d7,dV,dW,bj,fz] [4,4,12,8,3,12,12],p [bw,f,bx,dn,d7,dV,fK,dY] [2,3,3,1,3,2,3,3],p [f,gx,dn,d7,d,gy] [3,3,1,2,1,2],p [bw,bx,d7,e4,gE,e5,gF,eb] [3,1,-1,1,-2,-5,-1,3]]
@[reducible] def c5:List FQ.C:=[p [M,q,O,f,d3,dS,dU,fF,dZ] [1,51,43,2,2,1,4,-1,1],p [M,q,O,f,d3,dS,dU,h0,dZ] [1,51,43,2,2,1,4,1,1],p [q,O,bG,f,bd,bu,df,bk,eQ] [14,6,1,2,2,2,5,-1,1],p [q,O,bG,f,bd,bu,df,bk,eR] [14,6,1,2,2,2,5,-1,1],p [q,O,bG,f,bd,bu,bk,dG,eS] [14,6,6,2,2,12,-6,1,10],p [q,O,f,bd,bu,df,bk,dG,eZ] [14,6,2,2,2,5,-1,1,1],p [q,bG,f,bd,bu,bk,d1,dH,bj] [8,6,2,2,12,-6,1,10,6],p [q,O,bG,f,bd,bu,bk,d1,f2] [14,6,6,2,2,12,-6,1,10],p [f,bx,dR,dj,dk,d4,dl,dT] [12,8,4,4,12,8,3,12],p [f,dR,dj,dk,d4,dl,fx,fy,dT] [12,12,4,12,8,5,8,8,20],p [dm,fM,fN,fP,d4,dW,fQ,fR,bj] [20,4,4,8,40,7,4,4,164],p [g4,dj,dk,d4,dl,g5,bF,g6] [14,4,12,8,3,6,6,12],p [q,f,bd,bk,gz,gA,gB,gC,bj] [32,8,8,-4,-8,-1,4,20,24]]
@[reducible] def c6:List FQ.C:=[p [q,O,f,bd,f5,bu,bk,d1,dH,f6] [14,6,2,2,6,12,-6,1,10,6],p [dm,q,fA,fB,fC,fD,fE,fG,fH,fJ] [20,40,20,40,5,4,72,40,4,180],p [q,f,d3,gp,gq,gr,gs,gu,gv,gw] [5,2,2,13,26,1,9,13,3,19]]
@[reducible] def c7:List FQ.C:=[p [f,da,fj,fk,fl,fm,fp,fq,fr,fs,ft,fu] [315,80,315,105,480,540,80,8,170,144,8,125]]
@[reducible] def c8:List FQ.C:=[p [J,e,g,i,o,W,h,j,M,bA,b8,b2,dz,b,t,d0] [2,1824896,8912959,476390,600,2151638,500212,3359966,980857,10856695,980257,15656608,-8471060,352536,736316,914988],p [J,e,g,i,o,h,j,M,bA,b8,b2,dz,b,t,K,dg] [2,1824896,8912959,476390,600,500212,3359966,980857,10856695,980257,15656608,-8471060,352536,736316,2151638,914988],p [J,e,U,d,g,f,o,W,h,B,bS,b5,du,ej,A,l] [2,1824896,352536,8273414,24115842,3037006,3513996,2151638,500212,3359966,5116420,19220146,15350348,4755625,736316,914988],p [J,e,U,V,d,g,f,o,h,B,bS,b5,du,ej,K,dg] [2,1824896,352536,736316,8273414,24115842,3037006,3513996,500212,3359966,5116420,19220146,15350348,4755625,2151638,914988],p [J,e,U,V,d,g,f,o,W,h,B,bS,b5,du,h1,h2] [2,1824896,352536,736316,8273414,24115842,3037006,3513996,2151638,500212,3359966,5116420,19220146,15350348,3840637,914988]]
@[reducible] def c9:List FQ.C:=[p [J,e,U,V,q,da,i,W,dr,b5,b8,b2,bN,bP,b3,b6,ds] [18,16424064,3172824,6626844,128734961,39219819,4292910,19364742,2821925,44220269,44863669,147136262,11221840,106007810,-41506265,8234892,1679983],p [J,e,U,V,q,i,W,M,b5,b8,b2,bN,bP,b3,b6,dt,ds] [54,49272192,9518472,19880532,307190983,12878730,58094226,99866514,200387007,184524264,318105479,67528620,441326737,-135806495,24704676,2821925,5039949],p [J,e,U,V,d,g,i,W,bp,j,M,b5,b8,b3,b6,dt,gH] [6,5474688,1057608,2208948,653926,49100904,1430970,6454914,69484764,10079898,5496336,58822998,20502696,-30603301,2744964,500212,76987944],p [J,e,U,V,ed,g,q,da,i,W,bp,B,b2,b3,b6,bb,gJ] [2,1824896,352536,736316,4421738,1761422,23051286,1832112,476990,2151638,2501060,5918176,30664768,-4619125,914988,2558210,250106],p [J,e,U,V,d,g,q,i,W,bp,j,M,b8,b2,b3,b6,gK] [2,1824896,352536,736316,3750390,6763542,11709150,476990,2151638,7503180,3359966,11836352,11836352,10656288,-4619125,914988,250106],p [J,e,U,V,q,gL,i,W,ee,B,bA,b2,b3,b6,bb,gM,gN] [2,1824896,352536,736316,13051846,2400,476990,2151638,1320020,5038665,1759022,23163988,-4619125,914988,1678699,3750390,250106],p [J,e,U,V,i,W,bp,B,b5,b3,b6,bb,bQ,ef,x,bG,gP] [58,52921984,10223544,21353164,13832710,62397502,1054322580,171627104,715357170,-225336025,26534652,74188090,16391214,18276280,249650600,529379008,256974540],p [J,e,U,V,d,g,i,W,bp,B,b2,b3,b6,bb,bQ,x,gQ] [2,1824896,352536,736316,25590982,845366,476990,2151638,23425596,5918176,652048,-4619125,914988,2558210,250106,31972034,3417116],p [J,e,U,V,d,i,W,bp,j,B,bA,b5,b3,b6,bQ,x,gR] [2,1824896,352536,736316,16185000,476990,2151638,20008480,1184930,2175036,7486280,2571750,-4619125,914988,250106,30704380,652048],p [J,e,U,V,g,i,W,j,b3,b6,bQ,ef,bg,gS,w,gT,gU] [30,27373440,5288040,11044740,366998646,7154850,32274570,50399490,-70916995,13724820,3914602,326024,499141950,313168160,177545280,392830390,725589560],p [J,e,U,V,g,q,i,W,bp,j,M,b8,b2,b3,b6,bQ,gV] [2,1824896,352536,736316,19768062,21710830,476990,2151638,1280,3359966,11835712,11836032,15657448,-2118225,914988,16,500180],p [J,e,U,V,q,i,dr,bR,gZ,b5,b8,b2,bN,bP,b3,K,dg] [24,21898752,4230432,8835792,93247408,5723880,962595,83571912,1679983,165359282,39312054,124288789,962595,174037037,-44141800,25819656,10979856],p [J,e,U,V,q,da,i,W,dr,b5,b8,b2,bN,bP,eg,eh,ds] [18,16424064,3172824,6626844,128734961,39219819,4292910,19364742,2821925,44220269,44863669,147136262,11221840,106007810,41506265,8234892,1679983],p [J,e,U,V,q,i,W,j,M,b5,b8,b2,bN,bP,eg,eh,dt] [6,5474688,1057608,2208948,42905576,1430970,6454914,10079898,5496336,17225274,20502696,42251650,7503180,19729934,11356315,2744964,500212],p [c,A,l,d,g,f,o,b,h,j,M,bh,bS,bq,K,ek,el] [1,176268,368158,13746730,2441748,1524603,1763098,1075819,250106,1679983,6207407,9585673,2539910,912448,11720537,457494,7681274],p [c,A,l,d,g,f,o,b,h,B,bh,bq,bs,em,db,h4,y] [6,1057608,2208948,75010480,82583630,14227438,15658408,6454914,1500636,10079898,15349260,5474688,21845498,21852066,29315398,1475009,2744964],p [c,l,d,g,f,o,b,h,j,M,bh,bq,K,b9,t,y,el] [6,2208948,82480380,9570668,14227438,15658408,6454914,1500636,10079898,1685702,37194758,5474688,80482862,1475009,1057608,2744964,51167464],p [c,e,l,q,f,o,b,h,j,en,db,b9,t,y,z,w,h5] [1,912448,368158,3609279,4823341,2295118,1075819,250106,1679983,2766718,10980012,-1058870,176268,457494,4554459,5918176,10123022],p [c,e,l,d,g,i,b,h,j,db,b9,t,y,x,z,w,h6] [2,1824896,736316,15657108,35427462,476990,2151638,500212,3359966,11836352,1796537,352536,914988,33276130,9108918,11836352,15658408],p [c,e,l,d,g,f,o,b,h,j,b9,t,y,bg,w,z,ew] [6,5474688,2208948,31312916,60738132,14227438,15658408,6454914,1500636,10079898,1475009,1057608,2744964,37194758,35509056,27326754,51167464],p [c,e,q,f,o,b,h,j,M,bA,bZ,z,bJ,bK,bt,dD,bj] [1,912448,14676151,7590059,7828554,1075819,250106,1679983,7828554,13746730,-4235480,4554459,176268,368158,457494,15656458,19280166],p [c,e,d,f,o,b,h,j,ee,bZ,z,bJ,bK,bt,x,w,bC] [3,2737344,15656458,7113719,7829204,3227457,750318,5039949,25583732,2950018,13663377,528804,1104474,1372482,18597379,17754528,30369066],p [c,e,d,i,b,h,bS,bZ,z,bJ,bK,bt,x,dD,dE,bH,eF] [1,912448,13746730,238495,1075819,250106,11795555,3593074,4554459,176268,368158,457494,16638065,3966351,5877379,1679983,5918176],p [c,e,d,g,i,b,h,j,bA,bZ,z,bJ,bK,bt,x,eG] [1,912448,7828554,11795555,238495,1075819,250106,1679983,5918176,3593074,4554459,176268,368158,457494,16638065,7829204],p [c,e,d,g,f,o,b,h,j,bc,z,bJ,bK,bt,bg,w,eH] [3,2737344,15656458,30369066,5638710,6354195,3227457,750318,5039949,1475009,13663377,528804,1104474,1372482,18597379,17754528,25583732],p [c,e,d,O,i,b,h,j,z,bl,t,F,D,w,bC,dJ,f4] [2,1824896,27493460,33276130,476990,2151638,500212,3359966,9108918,1796537,352536,736316,914988,11836352,68703592,11836352,15658408],p [c,e,d,g,f,o,b,h,z,bl,t,F,D,w,x,bH,dK] [6,5474688,31312916,60738132,14227438,15658408,6454914,1500636,27326754,1475009,1057608,2208948,2744964,35509056,37194758,10079898,51167464],p [c,e,d,g,f,o,b,h,j,z,bl,t,F,D,w,x,dM] [6,5474688,82480380,60738132,14227438,15658408,6454914,1500636,10079898,27326754,1475009,1057608,2208948,2744964,35509056,37194758,51167464],p [c,e,A,l,d,b,z,y,bf,x,bm,w,bz,e1,bF,bC,bL] [2,1824896,352536,736316,15657108,2151638,9108918,914988,1796537,33276130,11836352,5116420,15658408,500212,476990,35904452,3359966],p [c,e,A,l,d,i,b,z,y,bf,x,bm,w,bz,e1,dp,bL] [2,1824896,352536,736316,15657108,35904452,2151638,9108918,914988,1796537,33276130,11836352,5116420,15658408,500212,35427462,3359966],p [c,d,g,f,o,b,h,b0,b1,D,ba,t,F,w,bM,x,gk] [6,31312916,60738132,14227438,15658408,6454914,1500636,23676962,1824896,2744964,1475009,1057608,2208948,15349260,51167464,37194758,10079898],p [c,g,q,i,b,h,j,bv,b0,b1,D,ba,t,F,w,bM,gl] [6,59307162,88072506,1430970,6454914,1500636,10079898,46975224,23676962,1824896,2744964,-6354195,1057608,2208948,35509056,82480380,93946548]]
@[reducible] def c10:List FQ.C:=[p [c,d,f,o,b,h,j,b0,b1,D,ba,t,F,w,bM,x,bC] [6,31312916,14227438,15658408,6454914,1500636,10079898,23676962,1824896,2744964,1475009,1057608,2208948,35509056,51167464,37194758,60738132],p [c,d,g,f,o,b,h,bh,b0,b1,D,ba,t,F,dE,bH,ec] [6,31312916,60738132,14227438,15658408,6454914,1500636,37194758,23676962,1824896,2744964,1475009,1057608,2208948,1685702,10079898,51167464]]
@[reducible] def c11:List FQ.C:=[p [J,e,U,V,d,i,W,bp,j,gW,M,gX,b5,b8,b2,b3,b6,gY] [2,1824896,352536,736316,5455300,476990,2151638,7446668,3359966,10060752,1832112,10060752,8299330,6834232,5654168,-4619125,914988,250106],p [c,A,l,d,g,q,b7,f,o,b,h,j,N,bq,K,h3,ek,br] [30,5288040,11044740,412401900,150188268,77877826,94320632,122304654,129459504,32274570,7503180,50399490,59181760,27373440,197744454,19233957,13724820,153502392],p [c,e,l,d,g,f,b,h,bR,K,en,b9,t,y,br,x,bH,ep] [14,12774272,5154212,149301052,78718492,39814238,15061466,3501484,82854464,62245206,43153168,6750129,2467752,6404916,63003816,60320238,23519762,63003816],p [c,l,d,g,q,b7,f,o,b,h,B,N,b9,t,y,br,bT,bU] [30,11044740,412401900,150188268,44278166,127920292,122304654,129459504,32274570,7503180,50399490,25582100,32958777,5288040,13724820,153502392,-197744454,-27373440],p [c,l,d,g,q,b7,f,o,b,h,B,N,b9,t,y,br,b0,b1] [30,11044740,412401900,150188268,44278166,127920292,122304654,129459504,32274570,7503180,50399490,25582100,32958777,5288040,13724820,153502392,-188619974,9124480],p [c,l,d,g,q,b7,f,o,b,h,B,N,b9,t,y,br,dv,dc] [30,11044740,412401900,150188268,44278166,127920292,122304654,129459504,32274570,7503180,50399490,25582100,32958777,5288040,13724820,153502392,170371014,27373440],p [c,l,d,g,f,o,b,h,j,b9,t,y,br,bg,bB,w,bT,bU] [10,3681580,137467300,50062756,40768218,43153168,10758190,2501060,16799830,10986259,1762680,4574940,51167464,-6232022,-51167464,59181760,-65914818,-9124480],p [c,l,d,g,f,o,b,h,j,b9,t,y,br,bg,bB,w,b0,b1] [30,11044740,412401900,150188268,122304654,129459504,32274570,7503180,50399490,32958777,5288040,13724820,153502392,-18696066,-153502392,177545280,-188619974,9124480],p [c,l,d,g,f,o,b,h,j,b9,t,y,br,bg,bB,w,dv,dc] [10,3681580,137467300,50062756,40768218,43153168,10758190,2501060,16799830,10986259,1762680,4574940,51167464,-6232022,-51167464,59181760,56790338,9124480],p [c,A,l,d,g,i,b,b4,B,bh,N,bq,bs,em,db,ex,ey,y] [2,352536,736316,53601900,49081024,476990,2151638,500212,3359966,3615784,500212,1824896,29160134,7284022,2551482,21660952,3118489,914988],p [c,e,d,g,f,o,b,h,j,M,bh,K,bc,t,F,eA,dA,bX] [3,2737344,41240190,4785334,5638710,6354195,3227457,750318,5039949,842851,18597379,37504087,1475009,528804,1104474,12791866,1372482,12791866],p [c,e,d,g,f,o,b,h,j,M,bh,K,bc,eC,bY,d0,dB,bX] [3,2737344,41240190,4785334,5638710,6354195,3227457,750318,5039949,842851,18597379,37504087,1475009,12791866,528804,1104474,1372482,12791866],p [c,e,d,g,f,o,b,h,j,M,bh,K,bc,eE,bY,dC,bt,bX] [3,2737344,41240190,4785334,5638710,6354195,3227457,750318,5039949,842851,18597379,37504087,1475009,12791866,528804,1104474,1372482,12791866],p [c,d,g,f,o,b,h,B,bh,bA,bq,bc,eL,eM,eN,dF,eP,bX] [3,33662941,14035333,5638710,6354195,3227457,750318,5039949,97381,7577249,2737344,1475009,9249999,528804,1104474,6586935,1372482,4378242],p [c,e,A,l,d,g,q,f,o,b,h,B,N,K,bD,r,f0,f1] [30,27373440,5288040,11044740,284481608,22267976,44278166,250224946,1539212,32274570,7503180,50399490,25582100,170371014,127920292,-153502392,32958777,13724820],p [c,e,ed,g,i,b,h,j,r,z,bl,t,F,D,w,x,dh,dK] [2,1824896,15659708,35427462,476990,2151638,500212,3359966,15658408,40425734,-2118065,352536,736316,914988,11836352,33276130,15658408,43153168],p [c,e,d,q,O,f,o,b,j,b4,K,r,bl,t,F,D,w,dN] [2,1824896,134330296,85148590,762860,42355606,42832596,2151638,3359966,500212,97227706,-53168312,18297809,352536,736316,914988,11836352,53668524],p [c,e,d,g,i,b,h,j,r,z,bl,t,F,D,w,bg,bB,dM] [2,1824896,27493460,35427462,476990,2151638,500212,3359966,15658408,40425734,-2118065,352536,736316,914988,11836352,33276130,15658408,43153168],p [c,e,d,g,q,f,o,b,h,bR,K,r,bl,t,F,D,bH,ep] [10,9124480,137467300,50062756,6232022,40768218,43153168,10758190,2501060,59181760,56790338,-51167464,10986259,1762680,3681580,4574940,16799830,51167464],p [c,e,A,d,g,q,f,o,b,h,B,N,K,bD,r,ff,d0,dP] [30,27373440,5288040,284481608,22267976,44278166,250224946,1539212,32274570,7503180,50399490,25582100,170371014,127920292,-153502392,32958777,11044740,13724820],p [c,e,l,d,i,b,j,b4,B,N,bs,be,r,bv,z,fg,t,dP] [2,1824896,736316,24791494,476990,2151638,268648,500212,3091318,1884572,3124422,5326176,14594168,7066784,16992550,-3118489,352536,914988],p [c,e,A,l,d,i,b,M,r,d5,z,y,bf,bE,x,d6,fw,bz] [200,182489600,35253600,73631600,386155300,47699000,215163800,708549240,946092220,708549240,5637273200,91498800,3536315,189218444,3327613000,3069935392,139197244,8430109020],p [c,e,A,l,d,g,b7,b,z,y,bf,bE,x,bm,w,d6,bF,d8] [2,1824896,352536,736316,23160288,35904452,2501060,2151638,9108918,914988,4297597,500212,33276130,1832112,6834232,5643850,476990,45671128],p [c,e,A,l,d,b,r,z,y,bE,x,bm,w,d6,dX,bz,bF,bC] [1,912448,176268,368158,1734420,1075819,1250530,7055519,457494,250106,16638065,10761780,3417116,2821925,7344664,14240370,238495,17952226],p [c,e,A,l,d,i,b,r,z,y,bE,x,bm,w,d6,dX,bz,dp] [1,912448,176268,368158,1734420,17952226,1075819,1250530,7055519,457494,250106,16638065,10761780,3417116,2821925,7344664,14240370,17713731],p [c,e,A,l,i,b,b4,bs,r,d5,z,bn,y,bE,x,w,fL,dq] [468,427025664,82493424,172297944,111615660,503483292,54430983,62518340,272828773,1333036795,8009291538,1041284756,214107192,43679558,7724096080,2332910788,18939067,3557085617],p [c,e,A,l,d,b,b4,r,z,y,bf,x,bm,w,bz,bF,bC,bL] [1,912448,176268,368158,8078660,1075819,250106,250106,5054671,457494,1085848,16638065,5417964,2558210,10580370,238495,10198940,1679983],p [c,e,A,l,d,i,b,b4,r,z,y,bf,x,bm,w,bz,dp,bL] [1,912448,176268,368158,8078660,10198940,1075819,250106,250106,5054671,457494,1085848,16638065,5417964,2558210,10580370,9960445,1679983],p [c,e,A,l,d,g,b7,b,b4,K,r,y,bf,x,w,bF,bL,d8] [2,1824896,352536,736316,26993248,20397880,5417964,2151638,500212,726586,-4917752,914988,3526187,33276130,5116420,476990,3359966,26578704],p [c,e,A,l,i,b,bR,bs,be,r,d5,z,bn,y,bE,x,dq,fT] [4,3649792,705072,1472632,953980,4303276,36243864,15485212,3167,5011621,17266127,97292918,14240370,1829976,1000424,51067048,30934591,11287700],p [c,e,A,l,d,O,i,b,b4,bR,r,d5,z,bn,y,x,dq,fZ] [2,1824896,352536,736316,3460876,1239850,476990,2151638,500212,5116420,500212,4232148,27037934,3118489,914988,32036280,15068076,3359966],p [c,e,A,l,i,b,B,be,r,z,bn,y,bb,d9,bm,x,g0,g1] [8,7299584,1410144,2945264,1907960,8606552,23672704,33230680,134399396,172311744,26413701,3659952,10232840,1000424,76743160,133104520,31748804,24703116]]
@[reducible] def c12:List FQ.C:=[p [c,e,A,l,O,i,b,B,r,z,bn,y,bb,g2,e3,d9,x,g3] [6,5474688,1057608,2208948,15656162,1430970,6454914,17754528,23830536,74987826,13857375,2744964,7674630,7944812,45212596,750318,38959632,36830052],p [c,e,A,l,d,g,b7,i,b,B,r,z,y,bf,bb,d9,x,d8] [2,1824896,352536,736316,27493460,24923010,3417116,476990,2151638,5918176,-916056,7276806,914988,2025551,2558210,250106,33276130,26578704],p [c,e,A,l,d,g,i,b,j,r,bv,z,bn,y,d9,bg,bB,w] [2,1824896,352536,736316,27493460,7203874,476990,2151638,3359966,7943512,17719136,24995942,4619125,914988,250106,-37600414,5442452,11836352],p [c,e,A,l,d,g,b7,i,b,B,r,z,y,bf,bb,g7,x,d8] [1,912448,176268,368158,18748850,17463625,458028,238495,1075819,2959088,-1708558,1137343,457494,1950673,1279105,125053,19139125,17040942],p [c,e,A,l,d,i,b,B,bs,be,r,z,bn,y,bb,e6,e7,e8] [6,5474688,1057608,2208948,39499670,1430970,6454914,17754528,98467782,56838532,157516080,115004786,21360555,2744964,7674630,20502696,1360608,1500636],p [c,e,A,l,O,i,b,B,bs,be,r,z,bn,y,bb,e6,e7,e8] [6,5474688,1057608,2208948,39499670,1430970,6454914,17754528,58968112,56838532,157516080,115004786,21360555,2744964,7674630,20502696,1360608,1500636],p [c,e,A,l,d,O,i,b,j,b4,B,N,be,r,bv,z,y,ga] [2,1824896,352536,736316,21667072,3124422,476990,2151638,268648,500212,3091318,1884572,5326176,14594168,7066784,16992550,914988,3118489],p [c,A,l,d,g,q,f,o,b,h,B,N,bD,r,bT,bU,D,gb] [30,5288040,11044740,284481608,22267976,44278166,250224946,1539212,32274570,7503180,50399490,25582100,127920292,-153502392,-197744454,-27373440,13724820,32958777],p [c,l,d,g,q,f,o,b,h,B,N,bD,r,bT,bU,D,gc,t] [30,11044740,284481608,22267976,44278166,250224946,1539212,32274570,7503180,50399490,25582100,127920292,-153502392,-197744454,-27373440,13724820,32958777,5288040],p [c,A,l,d,O,i,b,j,b4,B,N,be,r,bv,bT,bU,D,gd] [2,352536,736316,21667072,3124422,476990,2151638,268648,500212,3091318,1884572,5326176,14594168,7066784,15167654,-1824896,914988,3118489],p [c,A,l,d,g,q,f,o,b,h,B,N,bD,r,b0,b1,D,gf] [30,5288040,11044740,284481608,22267976,44278166,250224946,1539212,32274570,7503180,50399490,25582100,127920292,-153502392,-188619974,9124480,13724820,32958777],p [c,g,f,o,b,h,r,b0,b1,D,ba,t,F,w,bM,x,dh,bH] [30,397629408,39824274,46979124,32274570,7503180,93938748,306262306,9124480,13724820,-8281413,5288040,11044740,177545280,412401900,311225454,93938748,50399490],p [c,d,g,i,b,h,j,r,b0,b1,D,ba,t,F,w,x,dh,gm] [6,82480380,106282386,1430970,6454914,1500636,10079898,46975224,117627410,1824896,2744964,-6354195,1057608,2208948,35509056,99828390,46975224,129459504],p [c,g,i,b,h,j,r,b0,b1,D,ba,t,F,w,bM,x,dN,gn] [6,106290186,1430970,6454914,1500636,10079898,-3900,23669162,1824896,2744964,-6354195,1057608,2208948,35509056,82488180,99832290,3900,46983024],p [c,g,i,o,b,h,j,r,b0,b1,D,ba,t,F,w,x,ea,e3] [15,53766081,707958,2869467,16137285,3751590,25199745,5729184,70650773,4562240,6862410,-14450754,2644020,5522370,88772640,134992632,97371291,103100475],p [c,d,g,i,b,h,j,r,b0,b1,D,ba,t,F,w,x,ea,gD] [6,82480380,106282386,1430970,6454914,1500636,10079898,-17754528,-11832094,1824896,2744964,9828243,1057608,2208948,35509056,99828390,17754528,64729752],p [c,g,i,b,j,b4,bs,r,b0,b1,D,ba,t,F,w,bg,bB,ec] [6,138255150,1430970,6454914,10079898,1500636,78492480,64982856,153642674,1824896,2744964,-9355467,1057608,2208948,35509056,21335910,63482220,159472224],p [c,A,l,d,O,i,b,j,b4,B,N,be,r,bv,b0,b1,D,gG] [6,1057608,2208948,65001216,9373266,1430970,6454914,805944,1500636,9273954,5653716,15978528,43782504,21200352,47327858,1824896,2744964,9355467],p [c,A,l,d,g,f,b,h,j,B,N,bq,be,bD,r,bv,dc,D] [42,7403256,15462636,449094614,205041630,167900670,45184398,10504452,9589341,60969945,42207834,7572782,39309316,88958730,-13238616,75188994,30750034,19214748]]
@[reducible] def c13:List FQ.C:=[p [c,e,d,g,q,b7,f,o,b,h,j,N,K,bc,t,F,ez,dA,bW] [15,13686720,206200950,75094134,38938913,47160316,28193550,31770975,16137285,3751590,25199745,29590880,85185507,32958777,2644020,5522370,19187799,6862410,19187799],p [c,e,d,g,q,b7,f,o,b,h,j,N,K,bc,eB,bY,d0,dB,bW] [15,13686720,206200950,75094134,38938913,47160316,28193550,31770975,16137285,3751590,25199745,29590880,85185507,32958777,19187799,2644020,5522370,6862410,19187799],p [c,e,d,g,q,b7,f,o,b,h,j,N,K,bc,eD,bY,dC,bt,bW] [15,13686720,206200950,75094134,38938913,47160316,28193550,31770975,16137285,3751590,25199745,29590880,85185507,32958777,19187799,2644020,5522370,6862410,19187799],p [c,d,g,q,b7,f,o,b,h,j,N,bq,bc,t,F,eJ,dF,eK,bW] [15,206200950,75094134,38938913,47160316,28193550,31770975,16137285,3751590,25199745,29590880,13686720,32958777,2644020,59391,5462979,98872227,6862410,19187799],p [c,e,d,q,f,o,b,h,j,f9,K,r,bl,t,F,D,w,fa,fb] [6,5474688,82480380,43789418,34473482,35904452,6454914,1500636,10079898,60738132,94149510,-60738132,11598031,1057608,2208948,2744964,35509056,60738132,50062756]]
end _FC598_0
private theorem _k0:FQ.allOk 1 _FC598_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _FC598_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 5 _FC598_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 6 _FC598_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 7 _FC598_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 8 _FC598_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 9 _FC598_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 11 _FC598_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 15 _FC598_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 16 _FC598_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 16 _FC598_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 17 _FC598_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 17 _FC598_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 18 _FC598_0.c13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalP64At1024x65_0:Rules53 .p 1024 ⟨17952226,17713731,-16638065,4236130,9511250,-13746780,-3593074,0,912448,50,250106,1679983,-4554459,1075819,176268,368158,457494⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q5,q6,j3,o4⟩|⟨q5,q6,j3,o4,t1⟩|⟨q5,q6⟩|⟨q5,q6,j3⟩|⟨q5,q6⟩|⟨q5,q6,j3⟩|⟨q5,q6,j3⟩|⟨q5,q6⟩
  ·exact _P fun z=>FQ.f15 _k8 0 z h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz q5 q6 j3 o4
  ·exact _P fun z=>FQ.f15 _k8 1 z h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz q5 q6 j3 o4 t1
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exact _P fun z=>FQ.f8 _k5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw q5 q0
   ·exact _P fun z=>FQ.f16 _k9 0 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw q5 q6 q9
   ·rcases h.zeros60 with ⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1,y1,j4⟩|⟨q2,j1,y1,j4⟩|⟨q2,j1,y1,j4⟩|⟨q2,j1,y1,j4⟩|⟨q2,j1,y1,j4⟩
    ·exact _P fun z=>FQ.f16 _k9 1 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz un ez ezr erz az hz.hw q5 q6 q0 j1
    ·exact _P fun z=>FQ.f16 _k9 2 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr q5 q6 q0 j1
    ·exact _P fun z=>FQ.f16 _k9 3 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz q5 q6 q2 j4
    ·exact _P fun z=>FQ.f16 _k9 4 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz q5 q6 j4
    ·exact _P fun z=>FQ.f16 _k9 5 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz re ut ue erz q5 q6 q2 y1 j4
    ·rcases step53 p (5019) with q1|q1
     ·rcases h.vCases with q3|⟨q3,j5,y2,y3,o2,o8⟩
      ·rcases h.neg hz with q4|⟨q4,j7⟩
       ·rcases step53 a (3) with q7|q7
        ·exact _P fun z=>FQ.f16 _k9 6 z h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut ez q5 q6 q2 j4 q1 q3 q4 q7
        ·exact _P fun z=>FQ.f16 _k9 7 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut erz q5 q6 q2 j4 q3 q7
       ·exact _P fun z=>FQ.f16 _k9 8 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 ut ue ez q5 q6 j4 q3 q4
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       exact _P fun z=>FQ.f16 _k9 9 z h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 q5 q6 j4 q1 q3 j5 o8 ve vr
     ·exact _P fun z=>FQ.f16 _k9 10 z h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz q5 q6 j4 q1
    ·exact _P fun z=>FQ.f17 _k11 0 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 h.oddLimit un ay ez ezr erz q5 q6 j4
  ·exact _P fun z=>FQ.f16 _k9 11 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.pay.floor um rb ez ezr erz az hz.hw q5 q6 j3
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exact _P fun z=>FQ.f8 _k5 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw q5 q0
   ·exact _P fun z=>FQ.f16 _k9 12 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw q5 q6 q9
   ·exact _P fun z=>FQ.f16 _k9 13 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.pole.1 un ez ezr erz az hz.hw q5 q6 q0
  ·exact _P fun z=>FQ.f15 _k8 2 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz q5 q6 j3
  ·exact _P fun z=>FQ.f15 _k8 3 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk ez kwz q5 q6 j3
  ·exact _P fun z=>FQ.f15 _k8 4 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz q5 q6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q5,q6⟩|⟨q5,q6,j3⟩|⟨q5,q6,j3⟩|⟨q5,q6⟩
  ·rcases hf with q0|q0
   ·exact _P fun z=>FQ.f16 _k9 14 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv uk cm hg q6 q0
   ·exact _P fun z=>FQ.f17 _k11 1 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg q5 q6 q0
  ·exact _P fun z=>FQ.f16 _k9 15 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm ie gr her q6 j3
  ·rcases hf with q0|q0
   ·exact _P fun z=>FQ.f16 _k9 16 z h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg q5 q6 j3 q0
   ·rcases h.vCases with q2|⟨q2,j1,y1,j4,o5,y8⟩
    ·rcases h.bucket hg with q1|⟨q1,j9⟩|⟨q1,j9⟩|⟨q1,j9⟩
     ·rcases h.uCases with q3|⟨q3,j5,y2,y3,o2⟩
      ·rcases step53 k (512) with q4|q4
       ·exact _P fun z=>FQ.f16 _k9 17 z h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ef her q5 q6 j3 q1 q3 q4
       ·exact _P fun z=>FQ.f16 _k9 18 z h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 her q5 q6 j3 q2 q1 q3 q4
      ·exact _P fun z=>FQ.f17 _k11 2 z h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um hg ef q5 q6 j3 q0 q2 j5 y2
     ·exact _P fun z=>FQ.f17 _k11 3 z h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av q5 q6 j3 q0 q1 j9
     ·exact _P fun z=>FQ.f17 _k11 4 z h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av q5 q6 j3 q0 q1 j9
     ·exact _P fun z=>FQ.f17 _k11 5 z h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av q5 q6 j3 q0 q1 j9
    ·rcases step53 r (1025) with q1|q1
     ·exact _P fun z=>FQ.f5 _k2 0 hg q5 q0 j1 j4 q1
     ·rcases h.bucket hg with q3|⟨q3,j5⟩|⟨q3,j5⟩|⟨q3,j5⟩
      ·rcases splitGap53 h.q.hp (by decide) (512) with q4|q4
       ·exact _P fun z=>FQ.f2 _k1 0 h.q.he.2 q1 q4
       ·exact _P fun z=>FQ.f16 _k9 19 z h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 q5 q6 j3 q2 y8 q3 q4
      ·exact _P fun z=>FQ.f17 _k11 6 z h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 q5 q6 j3 q0 q2 j1 y8 q3 j5
      ·exact _P fun z=>FQ.f17 _k11 7 z h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 q5 q6 j3 q0 q2 j1 y8 q3 j5
      ·exact _P fun z=>FQ.f17 _k11 8 z h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 q5 q6 j3 q0 q2 j1 y8 q3 j5
  ·exact _P fun z=>FQ.f17 _k11 9 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.floor ut uv av cm ie gr her hw q5 q6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.pole.1;have t8:=h.pay.pos;have w0:=h.q.he.2;have w1:=h.q.hv.1;have w4:=h.q.hc;have w7:=h.q.hi;have m2:=h.cz;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact _P fun z=>FQ.f18 _k13 0 z w4 w0 w7 w1 h.q.ha m4 m5 m2 t8 t5 av hg hs hL hX wax0 wax1 q0
    ·exact _P fun z=>FQ.f17 _k11 10 z w4 w0 w7 m4 m5 m2 t8 t5 un uv hg hs hL hX wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact _P fun z=>FQ.f18 _k13 1 z w4 w0 w7 w1 h.q.ha m4 m5 m2 t8 t5 av hg hs wax0 wax1 wax2 wax3 q0
    ·exact _P fun z=>FQ.f17 _k11 11 z w4 w0 w7 m4 m5 m2 t8 t5 un uv hg hs wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact _P fun z=>FQ.f18 _k13 2 z w4 w0 w7 w1 h.q.ha m4 m5 m2 t8 t5 av hg hs wax0 wax1 wax2 wax3 q0
    ·exact _P fun z=>FQ.f17 _k11 12 z w4 w0 w7 m4 m5 m2 t8 t5 un uv hg hs wax0 wax1 wax2 wax3 q0
   ·rcases h.vCases with q0|⟨q0,q9,j6,y0,o3,t3⟩
    ·rcases step53 k (0) with q2|q2
     ·rcases h.uCases with q1|⟨q1,j9,y9,o0,o9⟩
      ·rcases step53 i (0) with q3|q3
       ·exact _P fun z=>FQ.f16 _k9 20 z w4 w1 m4 m5 m2 t8 t5 un ue hk g0x0 wax0 wax1 wax2 q2 q3
       ·exact _P fun z=>FQ.f16 _k9 21 z w4 w0 m4 m5 m2 t8 t5 re hk g0x0 wax0 wax1 wax2 q0 q1 q3
      ·exact _P fun z=>FQ.f16 _k9 22 z w4 w0 h.bi m2 t8 uk hk g0x0 wax0 wax1 wax2 q0 q2 q1 j9 o0
     ·exact _P fun z=>FQ.f16 _k9 23 z w4 w0 w7 h.bi m2 t8 t5 ue hk g0x0 wax0 wax1 wax2 q0 q2
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
     ·exact _P fun z=>FQ.f2 _k1 1 w0 vr q2
     ·exact _P fun z=>FQ.f16 _k9 24 z w4 w0 w7 m4 m5 m2 t8 t5 hs g0x0 wax0 wax1 wax2 q0 t3 q2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact _P fun z=>FQ.f18 _k13 3 z w0 w7 w1 h.q.ha m4 m5 m2 t8 t5 av cm hs hL hX xmu g0x0 y q0
   ·exact _P fun z=>FQ.f17 _k11 13 z w0 w7 m4 m5 m2 t8 ut uv ue cm hs rv lmu xmu g0x0 y q0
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
   ·exact _P fun z=>FQ.f8 _k5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·rcases h.uCases with q0|⟨q0,q9,j6,y0,o3⟩
    ·rcases step53 r (1023) with q2|q2
     ·exact _P fun z=>FQ.f8 _k5 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 q2
     ·rcases splitGap53 h.q.hp (by decide) (511) with q1|q1
      ·exact _P fun z=>FQ.f2 _k1 2 h.q.he.2 q2 q1
      ·exact _P fun z=>FQ.f7 _k4 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ie hw wax0 q1
    ·exact _P fun z=>FQ.f8 _k5 5 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 j6
   ·exact _P fun z=>FQ.f17 _k11 14 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1
   ·rcases h.uCases with q0|⟨q0,q9,j6,y0,o3⟩
    ·rcases step53 r (819) with q2|q2
     ·rcases step53 i (0) with q1|q1
      ·exact _P fun z=>FQ.f8 _k5 6 h.q.hv.1 h.q.ha h.b0 h.so hg high.eq wax0 q2 q1
      ·rcases step53 r (818) with q3|q3
       ·exact _P fun z=>FQ.f8 _k5 7 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 q3
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
        ·rcases step53 k (613) with q7|q7
         ·exact _P fun z=>FQ.f6 _k3 0 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 q3 q7
         ·exact _P fun z=>FQ.f16 _k9 25 z h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 wax3 q0 q1 q3 q7
        ·exact _P fun z=>FQ.f9 _k6 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ya hg high.eq wax0 q2 q4
     ·rcases h.vCases with q1|⟨q1,j9,y9,o0,o9,t0⟩
      ·rcases h.highCash64 high with ⟨q3,j5⟩|q3|⟨q3,j5,y2,y3⟩|⟨q3,j5,y2,y3⟩
       ·rcases splitGap53 h.q.hp (by decide) (409) with q4|q4
        ·exact _P fun z=>FQ.f2 _k1 3 h.q.he.2 q2 q4
        ·exact _P fun z=>FQ.f16 _k9 26 z h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 wax0 wax1 wax2 wax3 q0 q1 q3 q4
       ·rcases splitGap53 h.q.hp (by decide) (409) with q4|q4
        ·exact _P fun z=>FQ.f2 _k1 3 h.q.he.2 q2 q4
        ·exact _P fun z=>FQ.f17 _k11 15 z h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 wax3 q0 q1 q3 q4
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
        ·exact _P fun z=>FQ.f2 _k1 4 ay j5 q4
        ·rcases step53 r (820) with q7|q7
         ·exact _P fun z=>FQ.f18 _k13 4 z h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ya hg high.eq wax0 wax1 wax2 wax3 q0 q4 q7
         ·exact _P fun z=>FQ.f16 _k9 27 z h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 wax3 q0 q1 q7
       ·exact _P fun z=>FQ.f17 _k11 16 z h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax1 wax2 wax3 q0 y2
      ·rcases step53 r (820) with q3|q3
       ·exact _P fun z=>FQ.f5 _k2 1 hg high.eq wax0 j9 o0 q3
       ·exact _P fun z=>FQ.f17 _k11 17 z h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 wax3 q0 q1 j9 q3
    ·exact _P fun z=>FQ.f17 _k11 18 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 wax3 q9 j6
   ·exact _P fun z=>FQ.f17 _k11 19 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2
   ·exact _P fun z=>FQ.f17 _k11 20 z h.q.hc h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j6,y0⟩|⟨q0,q9,j6,y0⟩|⟨q0,q9,j6,y0,o3⟩|⟨q0,q9,j6,y0,o3⟩
     ·rcases h.vCases with q2|⟨q2,j1,y1,j4,o5,y8⟩
      ·rcases splitGap53 h.q.hp (by decide) (340) with q1|q1
       ·exact _P fun z=>FQ.f6 _k3 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm q1
       ·rcases h.uCases with q3|⟨q3,j5,y2,y3,o2⟩
        ·rcases step53 T (760) with q4|q4
         ·rcases step53 p (3351) with q7|q7
          ·rcases step53 a (1) with q8|q8
           ·exact _P fun z=>FQ.f11 _k7 0 h.q.hv.1 un ie lm high.eq g0x0 wax0 q9 q1 q4 q7 q8
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
            ·exact _P fun z=>FQ.f2 _k1 5 ay q8 j0
            ·rcases step53 k (1108) with j2|j2
             ·exact _P fun z=>FQ.f8 _k5 8 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 j2
             ·exact _P fun z=>FQ.f17 _k11 21 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz un high.eq high.w5 g0x0 wax1 eq7 q9 q2 q4 q7 j2
          ·rcases step53 w (1366) with q8|q8
           ·rcases step53 k (1108) with j0|j0
            ·exact _P fun z=>FQ.f8 _k5 9 h.q.hv.1 ie lm high.eq g0x0 wax0 q1 q8 j0
            ·rcases step53 b (0) with j2|j2
             ·rcases step53 i (0) with j8|j8
              ·rcases step53 p (3406) with d10x0|d10x0
               ·rcases step53 k (1109) with d11x0|d11x0
                ·exact _P fun z=>FQ.f7 _k4 1 h.q.he.1 lm high.eq g0x0 wax0 j8 d11x0
                ·exact _P fun z=>FQ.f9 _k6 1 h.q.he.1 un high.eq g0x0 eq7 q9 q4 q8 d10x0 d11x0
               ·rcases step53 k (1109) with d11x0|d11x0
                ·exact _P fun z=>FQ.f7 _k4 1 h.q.he.1 lm high.eq g0x0 wax0 j8 d11x0
                ·exact _P fun z=>FQ.f17 _k11 22 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz g0x0 wax1 eq7 q9 q2 q1 q3 q4 j2 d11x0
              ·exact _P fun z=>FQ.f17 _k11 23 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz high.eq g0x0 wax1 q9 q2 q1 q3 q4 q8 j0 j2 j8
             ·exact _P fun z=>FQ.f17 _k11 24 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz high.eq g0x0 wax1 q9 q2 q1 q3 q4 q8 j0 j2
           ·rcases splitGap53 h.q.hp (by decide) (341) with j0|j0
            ·exact _P fun z=>FQ.f7 _k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 lm high.eq g0x0 q8 j0
            ·exact _P fun z=>FQ.f17 _k11 25 z h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 q9 q2 q3 q7 j0
         ·rcases step53 k (1108) with q7|q7
          ·exact _P fun z=>FQ.f8 _k5 8 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 q7
          ·rcases step53 p (3355) with q8|q8
           ·rcases step53 b (0) with j0|j0
            ·rcases step53 i (0) with j2|j2
             ·exact _P fun z=>FQ.f8 _k5 10 h.q.he.1 h.pay.floor high.eq high.w5 g0x0 wax0 q7 q8 j2
             ·rcases splitGap53 h.modT (by decide) (190) with j8|j8
              ·exact _P fun z=>FQ.f2 _k1 6 q3 q4 j8
              ·exact _P fun z=>FQ.f17 _k11 26 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz h.pay.floor high.eq g0x0 wax1 eq7 q2 q1 q3 q7 j0 j2 j8
            ·rcases splitGap53 h.modT (by decide) (190) with j2|j2
             ·exact _P fun z=>FQ.f2 _k1 6 q3 q4 j2
             ·exact _P fun z=>FQ.f17 _k11 27 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.floor high.eq g0x0 wax1 eq7 q2 q1 q3 q7 j0 j2
           ·rcases step53 b (0) with j0|j0
            ·rcases step53 i (0) with j2|j2
             ·rcases splitGap53 h.modT (by decide) (190) with j8|j8
              ·exact _P fun z=>FQ.f2 _k1 6 q3 q4 j8
              ·rcases step53 k (1109) with d10x0|d10x0
               ·exact _P fun z=>FQ.f7 _k4 1 h.q.he.1 lm high.eq g0x0 wax0 j2 d10x0
               ·exact _P fun z=>FQ.f17 _k11 28 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz h.pay.floor hg high.eq wax1 eq7 q2 q3 j0 j8 d10x0
             ·rcases splitGap53 h.modT (by decide) (190) with j8|j8
              ·exact _P fun z=>FQ.f2 _k1 6 q3 q4 j8
              ·exact _P fun z=>FQ.f16 _k9 28 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz g0x0 wax1 eq7 q2 q1 q3 q7 q8 j0 j2 j8
            ·rcases splitGap53 h.modT (by decide) (190) with j2|j2
             ·exact _P fun z=>FQ.f2 _k1 6 q3 q4 j2
             ·exact _P fun z=>FQ.f16 _k9 29 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz g0x0 wax1 eq7 q2 q1 q3 q7 q8 j0 j2
        ·rcases splitGap53 h.q.hp (by decide) (341) with q4|q4
         ·exact _P fun z=>FQ.f6 _k3 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm y2 q4
         ·rcases step53 T (760) with q7|q7
          ·rcases splitGap53 h.modT (by decide) (189) with q8|q8
           ·exact _P fun z=>FQ.f17 _k11 29 z h.q.hc h.q.hL h.q.hX h.bi h.cz um ie lm high.eq high.w5 g0x0 wax0 wax1 q9 q2 q4 q8
           ·exact _P fun z=>FQ.f2 _k1 7 q3 q7 q8
          ·rcases splitGap53 h.modT (by decide) (189) with q8|q8
           ·exact _P fun z=>FQ.f2 _k1 8 um q7 q8
           ·exact _P fun z=>FQ.f17 _k11 30 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor um high.eq high.w5 g0x0 wax0 wax1 q2 q4 q8
      ·exact _P fun z=>FQ.f1 _k0 0 q0 o5
     ·rcases splitGap53 h.q.hp (by decide) (340) with q2|q2
      ·exact _P fun z=>FQ.f6 _k3 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm q2
      ·rcases h.vCases with q1|⟨q1,j9,y9,o0,o9,t0⟩
       ·rcases step53 k (1109) with q3|q3
        ·rcases step53 a (0) with q4|q4
         ·exact _P fun z=>FQ.f17 _k11 31 z h.q.hc h.q.hL h.q.hX h.bi h.cz ut lm high.eq g0x0 wax0 wax1 q0 y0 q2 q1 q3 q4
         ·exact _P fun z=>FQ.f17 _k12 0 z h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 q0 q9 j6 y0 q1 q4
        ·exact _P fun z=>FQ.f17 _k12 1 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax1 eq7 q0 y0 q1 q3
       ·exact _P fun z=>FQ.f17 _k12 2 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 y0 q1 j9 t0
     ·rcases h.vCases with q2|⟨q2,j1,y1,j4,o5,y8⟩
      ·rcases step53 k (1109) with q1|q1
       ·exact _P fun z=>FQ.f8 _k5 11 h.q.he.2 lm high.eq g0x0 wax0 q9 q2 q1
       ·exact _P fun z=>FQ.f17 _k12 3 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax1 eq7 q0 y0 q2 q1
      ·exact _P fun z=>FQ.f6 _k3 3 h.q.he.2 h.q.hi high.w2 j6 q2 j1
     ·exact _P fun z=>FQ.f17 _k12 4 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 q0 q9 j6 y0
     ·exact _P fun z=>FQ.f17 _k12 5 z h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 q0 q9 j6 y0
    ·exact _P fun z=>FQ.f17 _k12 6 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q0|⟨q0,q9⟩|q0
   ·exact _P fun z=>FQ.f17 _k12 7 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y q0
   ·exact _P fun z=>FQ.f17 _k12 8 z h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y q0 q9
   ·exact _P fun z=>FQ.f17 _k12 9 z h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q0|⟨q0,q9,j6⟩|q0
   ·exact _P fun z=>FQ.f17 _k12 10 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y q0
   ·rcases h.uCases with q2|⟨q2,j1,y1,j4,o5⟩
    ·rcases splitGap53 h.q.hp (by decide) (1023) with q1|q1
     ·exact _P fun z=>FQ.f6 _k3 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 q1
     ·rcases h.vCases with q3|⟨q3,j5,y2,y3,o2,o8⟩
      ·rcases h.highCash64 high with ⟨q4,j7⟩|q4|⟨q4,j7,y5,y4⟩|⟨q4,j7,y5,y4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
        ·exact _P fun z=>FQ.f2 _k1 9 q2 q4 q7
        ·exact _P fun z=>FQ.f16 _k9 30 z h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 g0x1 y q0 q9 j6 q2 q1 q3 q7
       ·rcases h.mains60 high with ⟨q7,y6⟩|⟨q7,y6,o1,o6⟩|⟨q7,y6,o1,o6⟩|⟨q7,y6,o1,o6,t2⟩|⟨q7,y6,o1,o6,t2⟩
        ·exact _P fun z=>FQ.f17 _k12 11 z h.q.hi h.b0 h.so h.cz h.pay.pos high.eq g0x0 g0x1 y q0 q9 j6 q2 q1 q3 q4 q7
        ·rcases step53 r (2048) with q8|q8
         ·exact _P fun z=>FQ.f16 _k9 31 z h.q.hi h.q.hv.1 h.bi h.cz h.pay.pos h.pay.pole.1 high.w2 g0x0 g0x1 y q0 q9 j6 q2 q1 q8
         ·exact _P fun z=>FQ.f17 _k12 12 z h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y q0 q9 j6 q2 q3 q4 q8
        ·rcases step53 w (4096) with q8|q8
         ·exact _P fun z=>FQ.f17 _k12 13 z h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y q0 q9 j6 q2 q1 q3 o1 q8
         ·exact _P fun z=>FQ.f9 _k6 2 h.q.hv.1 h.b0 h.so high.eq g0x0 q0 q1 q4 y6 q8
        ·exact _P fun z=>FQ.f7 _k4 3 h.q.hv.1 ie lm high.eq q4 y6
        ·exact _P fun z=>FQ.f7 _k4 3 h.q.hv.1 ie lm high.eq q4 y6
       ·exact _P fun z=>FQ.f17 _k12 14 z h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y q0 q9 j6 q2 q3 j7 y5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·exact _P fun z=>FQ.f2 _k1 4 ay j7 q7
        ·rcases step53 k (2048) with q8|q8
         ·rcases step53 i (0) with j0|j0
          ·exact _P fun z=>FQ.f8 _k5 12 h.q.hv.1 h.b0 h.so high.eq g0x0 q0 j7 q8 j0
          ·exact _P fun z=>FQ.f16 _k10 0 z h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 g0x1 y q0 q9 j6 q2 q1 q3 j0
         ·exact _P fun z=>FQ.f17 _k12 15 z h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y q0 q9 j6 q2 q3 j7 q8
      ·rcases splitGap53 h.q.hp (by decide) (1024) with q4|q4
       ·exact _P fun z=>FQ.f7 _k4 4 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 q3 j5 q4
       ·exact _P fun z=>FQ.f17 _k12 16 z h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 g0x1 y q0 q9 j6 q2 q3 j5 q4
    ·rcases splitGap53 h.q.hp (by decide) (1024) with q1|q1
     ·exact _P fun z=>FQ.f6 _k3 5 h.q.he.2 h.q.hv.1 h.q.hv.2 lm g0x0 y1 q1
     ·exact _P fun z=>FQ.f16 _k10 1 z h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos uv g0x0 g0x1 y q0 q9 j6 q2 j1 q1
   ·exact _P fun z=>FQ.f17 _k12 17 z h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k12 18 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av cm lm la high.eq high.w2 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalP64At1024x65

section UnitLocalP64At256x65
namespace ProximityPrize.SubmissionBinaryLower
namespace _FC598_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def bb:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 18324967 (s v0 v1)) (m 17589418 v1)) (m (-16520460) v2)) (m 4260859 v3)) (m 9389746 (s v4 v5))) (m (-13650004) v6)) (m (-3550398) (s v7 v5))) (m 862866 v8)) (m 248347 v9)) (m 1969607 v10)) (m 1175326 v11)) (m 198474 v12)) (m 290045 v13)) (m 477100 v14)) z0
def c:=L z0 v8
def d:=L z0 v0
def g:=L v1 v0
def q:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def U:=L z0 v11
def h:=L z0 v9
def f:=L z0 v10
def b5:=L z0 v5
def bK:=L (a v6 v5) (a v4 v0)
def b1:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def b0:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def du:=E (a (s v3 v4) v7) z0
def b:=L z0 v12
def F:=L z0 v13
def b8:=L z0 v14
def D:=L (k 256) v11
def d5:=L (m 0 (k 256)) v14
def l:=L z0 v2
def bc:=L (a v0 v2) z1
def e:=L z0 v1
def dG:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v6)
def eR:=L (s (m 2 v6) (m 2 v0)) v7
def eT:=L v6 (a v4 v0)
def gm:=E (m 4 (a (s v3 v4) v6)) (k 256)
def eY:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def N:=L (n (k 256)) v12
def O:=L (m (-2) (k 256)) v13
def dK:=L z0 v4
def e6:=L z0 v15
def d9:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v15) v6) v9
def b4:=L (a (a v6 v0) v2) z1
def bM:=L v7 (a v4 v0)
def W:=E (m 4 (a (s v3 v4) v7)) (k 256)
def b2:=L (m (-3) (k 256)) v14
def dn:=L (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 18 v10)) (m 10 v5)) v9
def hK:=L (a v2 (m 3 v5)) v15
def dp:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def o:=L v6 z1
def bk:=L v15 (a (a (m 2 v4) v0) z1)
def fm:=L v3 (s v15 (m 2 v7))
def J:=L z0 v6
def B:=L (m 2 v5) v10
def bf:=L v10 z0
def fp:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def fq:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def fr:=L (a v4 (m 2 v7)) (m 2 v15)
def fs:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def bH:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def dP:=L v9 (k 1179)
def A:=L v2 z0
def bP:=L z0 v7
def ft:=L v15 (k 3)
def fu:=L (a (k 3) z1) v15
def fv:=L v7 (n z1)
def bA:=E v2 z1
def fw:=E v15 z1
def z:=L v5 z0
def fx:=E v6 z0
def fy:=L (k 2) v4
def fz:=L (a (k 1179) z1) v9
def fA:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bB:=L v5 z1
def ea:=L (s (m 5 (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0))) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def bY:=L (s (m 2 v7) (m 2 v0)) v15
def eb:=L (m 2 (k 256)) (m 4 (a (s v3 v4) v7))
def ec:=L (m (-6) (k 256)) v14
def bJ:=L v5 (a v3 v0)
def db:=L z0 (a (a v3 v7) v0)
def dQ:=E (m 4 (a (s v3 v4) v7)) (n (k 256))
def j:=L (n (k 256)) v13
def i:=L (m (-2) (k 256)) v14
def fB:=L (m 4 (a (s v3 v4) v7)) (m (-2) (k 256))
def fC:=L (a (m (-6) (k 256)) (m 1 (m 4 (a (s v3 v4) v7)))) v14
def w:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 18324967 (s v0 v1)) (m 17589418 v1)) (m (-16520460) v2)) (m 4260859 v3)) (m 9389746 (s v4 v5))) (m (-13650004) v6)) (m (-3550398) (s v7 v5))) (m 862866 v8)) (m 50 v6)) (m 248347 v9)) (m 1969607 v10)) (m (-4526584) v11)) (m 1175326 v12)) (m 198474 v13)) (m 290045 v14)) (m 477100 v15)) z0
def be:=L (a v2 v5) z1
def bg:=L (s v11 (k 256)) v8
def dR:=L (a (m (-6) (k 256)) (m 1 (m 4 (a (s v3 v4) v7)))) v15
def dq:=L (s (m 2 v11) v0) v4
def V:=L z0 v16
def M:=L (a v2 (m 3 v5)) v16
def fD:=L (m 4 (a (s v3 v4) v7)) z0
def bC:=L (a (m 2 v11) v16) (a v7 v4)
def ed:=L (m 4 (a (s v3 v4) v7)) (k 256)
def x:=L (m (-6) (k 256)) v15
def bp:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 256))
def fE:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def dS:=L (a (k 256) v6) v4
def y:=E v11 (k 256)
def hT:=L v3 (k 128)
def hU:=L (a (k 128) z1) v3
def bQ:=L (k 2) v10
def dr:=L (k 3) v16
def dc:=E v11 (m 2 (k 256))
def dd:=E v8 v11
def bl:=E v11 (m 3 (k 256))
def bm:=L (m 2 v11) (m 3 v8)
def fF:=L (m 4 (k 256)) v11
def dT:=L (m 4 (k 256)) v8
def ee:=L (k 256) v3
def fG:=E (m 4 (a (s v0 v1) v2)) (m 2 (k 256))
def fH:=L (a (m 2 v3) v4) (a v2 v1)
def ef:=E v4 z1
def eg:=L (k 4) (s (m 2 v0) v2)
def fJ:=L v1 (k 257)
def ds:=L v1 z1
def fK:=L (a (k 257) z1) v0
def fL:=L (s v0 v1) (m 2 (k 128))
def fM:=L (m 2 (a (k 128) z1)) (s v4 v6)
def bZ:=E v16 z1
def b6:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v16) v6) v9
def K:=L (a v0 v2) v6
def dU:=L v11 v4
def eh:=L v7 v4
def ej:=L (m 3 (k 256)) (m 4 (a (s v3 v4) v7))
def bD:=E v3 (s v4 v7)
def b7:=L (n (k 256)) v14
def ek:=L v17 (k 256)
def dt:=L (m (-4) (k 256)) v15
def bR:=L (m 4 (s (s (a v16 (m 2 v11)) v7) v4)) v17
def el:=L v16 (k 256)
def bS:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def em:=L v17 (m 2 (k 256))
def bT:=L (m 2 (k 256)) v13
def dv:=L (m 1 (k 256)) v15
def en:=L v16 (m 2 (k 256))
def ep:=L v17 (m 3 (k 256))
def dw:=L (k 256) v14
def bE:=L (m 6 (k 256)) v15
def er:=L v16 (m 3 (k 256))
def d3:=L (m 4 (k 256)) v13
def d4:=L (m 3 (k 256)) v14
def es:=L v3 z0
def bq:=L v0 z0
def dx:=L v6 v4
def bu:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def bU:=L (a z0 z1) v0
def dy:=L z1 v5
def fN:=L (k 2) (a v4 v0)
def fP:=L (a z0 z1) v3
def dz:=L (k 2) v0
def et:=L (s v0 v1) (m 2 z0)
def fQ:=L (m 2 (a z0 z1)) (s v4 v6)
def eu:=L (s v17 (k 256)) v13
def ev:=L (s v17 (m 2 (k 256))) v14
def dA:=L (m 2 (k 256)) v11
def ew:=L (a (m (-2) (k 256)) (m 2 v17)) v15
def dV:=L (m 2 v2) v4
def ex:=L (s v16 (k 256)) v13
def ey:=L (s v16 (m 2 (k 256))) v14
def ez:=L (a (m (-2) (k 256)) (m 2 v16)) v15
def bv:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v5)
def bF:=L (k 256) v6
def dW:=L (a v4 z1) v5
def bx:=E v5 (s (a (m 2 v6) v7) v4)
def fR:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 256))
def fS:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 256))
def eA:=E (m 4 (a (s v3 v4) v5)) (m 2 (k 256))
def fT:=L v4 (k 255)
def fU:=L (a (k 255) z1) v0
def fV:=L (s v0 v1) (m 2 (k 127))
def fW:=L (a v0 v2) v5
def fX:=L (a v4 z1) v6
def fY:=E (m 4 (a (s v3 v4) v6)) (m 2 (k 256))
def fZ:=L (m 2 (a (k 127) z1)) (s v4 v5)
def eB:=L (k 3) v7
def bV:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def r:=E v7 (s (a (m 2 v11) v16) v4)
def eC:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 256))
def eD:=L (m (-3) (k 256)) v15
def dB:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 256))
def b3:=L (m (-2) (k 256)) v15
def d6:=E (m 4 (a (s v3 v4) v5)) (m 5 (k 256))
def dX:=L v4 (k 179)
def g0:=L v4 (k 178)
def eE:=L (a (k 178) z1) v4
def eF:=L v3 (k 165)
def bn:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 256))
def bj:=L (m 0 (k 256)) v15
def eG:=L (a (k 165) z1) v3
def g1:=L (s v7 v8) v7
def g2:=L (m 2 (a z0 z1)) (s v7 v8)
def g3:=L (a (k 179) z1) v0
def g4:=L (s v0 v1) (m 2 (k 89))
def dC:=L (m 2 (a (k 89) z1)) (s v4 v6)
def g5:=L (a (k 179) z1) v4
def de:=L v16 z1
def g6:=L v0 (a z1 (s v0 v1))
def dD:=L (s v16 v17) v16
def dY:=L (m 2 (a z0 z1)) (s v16 v17)
def g7:=L v4 (k 180)
def eH:=L (a (k 180) z1) v4
def df:=L (s (a (a (s (m 2 v4) v7) z1) v6) v16) (s (a (m 3 v6) v2) (m 2 v0))
def eJ:=E v2 (s (a (m 2 v3) v4) v1)
def g8:=E (m 4 (a (s v0 v1) v2)) (m 5 (k 256))
def g9:=L v1 (k 180)
def br:=L (a (m 3 (s v16 v0)) v6) (m 2 (s (m 3 v4) (m 2 v11)))
def bs:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def eK:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 256))
def bd:=L (m 7 (k 256)) (m 4 (a (s v3 v4) v7))
def bh:=L (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 18 v10)) (m 10 v5)) v9
def d0:=L v3 z1
def bz:=L (a v0 v1) z1
def dE:=L (k 256) v4
def d7:=L (a (m 3 (s v5 v0)) v3) (m 2 (s (m 3 v2) (m 2 v4)))
def ga:=L (s v2 v3) (m 2 (k 84))
def dF:=L (a (m 3 (s v6 v0)) v3) (m 2 (s (m 3 v2) (m 2 v5)))
def d8:=E v4 (s (a (m 2 v5) v6) v2)
def eL:=E v5 (k 256)
def eM:=L (m 7 (k 256)) (m 4 (a (s v1 v2) v4))
def eN:=L z0 (s (a (s (m 2 v2) v4) v3) v6)
def eP:=L v1 (k 277)
def dg:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def d1:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v16))) (m 2 v9)
def eQ:=L (m 2 (a (k 84) z1)) (s v4 v6)
def bL:=L v1 z0
def dh:=L (a z0 z1) v1
def dZ:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v16)
def bt:=L (a (k 277) z1) v3
def gb:=L v4 z1
def e0:=L (a (m 3 (s v7 v0)) v4) (m 2 (s (m 3 v3) (m 2 v6)))
def e1:=E v5 (s (a (m 2 v6) v7) v3)
def dj:=E v6 (k 256)
def dH:=L (m 7 (k 256)) (m 4 (a (s v2 v3) v5))
def gc:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def e2:=L v2 (k 277)
def b9:=E (m 4 (a (s v3 v4) v7)) (m 7 (k 256))
def eS:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def e3:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def gd:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def e4:=E v1 z1
def gf:=E v5 z1
def eU:=L (s (a (a (s (m 2 v4) v7) z1) v6) v16) z0
def gg:=L (s (a (m 3 v6) v2) (m 2 v0)) z1
def eV:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def eW:=L (m 8 (k 256)) (m 4 (a (s v3 v4) v7))
def gh:=L (m 4 (a (s v3 v4) v7)) (m 9 (k 256))
def gj:=E (m 4 (a (s v3 v4) v7)) (m 10 (k 256))
def gk:=L (m 11 (k 256)) (m 4 (a (s v3 v4) v7))
def gl:=L (m 4 (a (s v3 v4) v7)) (m 15 (k 256))
def eX:=E v4 (m 3 (k 256))
def gn:=L (s v2 v3) (m 2 (k 255))
def gp:=L (k 2) v1
def gq:=L (s v1 (m 2 v0)) (m 4 z0)
def bG:=E (m 4 (a (s v3 v4) v7)) (m 16 (k 256))
def dk:=L (m 2 (a (k 255) z1)) (s v4 v6)
def gr:=L (m 4 (a z0 z1)) (s v10 (m 2 v5))
def gs:=L v4 (k 512)
def gu:=L (a (k 512) z1) v4
def gv:=L v7 (k 1024)
def gw:=E v6 (s (a (m 2 v7) v8) v4)
def gx:=E v7 (m 3 (k 256))
def gy:=E (m 4 (a (s v3 v4) v6)) (m 16 (k 256))
def gz:=L (m 2 (a (k 255) z1)) (s v4 v5)
def gA:=L v8 z1
def gB:=L (k 2) (s (a (m 3 v5) v2) (m 2 v0))
def gC:=L (a (k 1024) z1) v6
def e5:=L (a v0 v1) v3
def gD:=L (s (a (a (s (m 2 v2) v4) z1) v3) v6) z0
def dJ:=L (k 2) v16
def gE:=E v6 (m 3 (k 256))
def gF:=E (m 4 (a (s v3 v4) v5)) (m 16 (k 256))
def gG:=L (k 2) v7
def gH:=L v3 (k 512)
def gJ:=L (a (k 512) z1) v3
def eZ:=L (k 3) v5
def f0:=L (s v2 v3) (m 2 (k 256))
def f1:=L (m 2 (a (k 256) z1)) (s v4 v6)
def gK:=E v5 (m 3 (k 256))
def f2:=E v6 z1
def gL:=L (m 17 (k 256)) (m 4 (a (s v3 v4) v7))
def ba:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1804296850 (s v0 v1)) (m 1768336785 v1)) (m (-1660918710) v2)) (m 422333818 v3)) (m 949996320 (s v4 v5))) (m (-1372323118) v6)) (m (-378379284) (s v7 v5))) (m 15000000020 v8)) (m 24967287 v9)) (m 165928115 v10)) (m 15000010000 v11)) (m 14414262 v12)) (m 33294267 v13)) (m 46554255 v14)) z0
def gM:=L (s v15 v16) (a (m 2 v4) (m 2 v0))
def gN:=L v15 (a z1 (s v15 v16))
def gP:=L (m 2 (k 256)) (m 4 (a (s v3 v4) v6))
def t:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1804296850 (s v0 v1)) (m 1768336785 v1)) (m (-1660918710) v2)) (m 422333818 v3)) (m 949996320 (s v4 v5))) (m (-1372323118) v6)) (m (-378379284) (s v7 v5))) (m 15000000020 v8)) (m 1975028977 v6)) (m 24967287 v9)) (m 165928115 v10)) (m (-436857381) v11)) (m 15000010000 v12)) (m 14414262 v13)) (m 33294267 v14)) (m 46554255 v15)) z0
def f3:=L (m 2 v5) (a v4 v0)
def gQ:=L (a v4 z1) v7
def gR:=E (m 4 (a (s v3 v4) v5)) (m 4 (k 256))
def gS:=L v4 (k 204)
def gT:=L (s v4 v6) (m 2 (k 102))
def gU:=L (a (k 204) z1) v4
def gV:=L (m 2 (a (k 102) z1)) (s v4 v6)
def gW:=L (s v4 v6) (m 2 (k 89))
def f4:=L v2 (k 170)
def f5:=L (a v0 v1) v5
def gX:=L (a (m 3 (s v10 v0)) v5) (m 2 (s (m 3 v3) (m 2 v9)))
def f6:=E v6 (s (a (m 2 v9) v10) v3)
def f7:=E v9 (k 256)
def f8:=L (m 7 (k 256)) (m 4 (a (s v2 v3) v6))
def f9:=L (a (s (m 5 (a (a (s (m 8 v2) (m 4 v6)) v10) v5)) (m 18 v8)) (m 10 v4)) v7
def gY:=L v8 (k 191)
def gZ:=L (s v3 v5) (m 2 (k 85))
def h0:=L v7 (k 793)
def e7:=L (a v0 v1) v4
def h1:=L v2 (k 276)
def fa:=L z0 v3
def fb:=L (a (m 3 (s v9 v0)) v4) (m 2 (s (m 3 v2) (m 2 v8)))
def fc:=E v5 (s (a (m 2 v8) v9) v2)
def fd:=E v8 (k 256)
def fe:=L (m 7 (k 256)) (m 4 (a (s v1 v2) v5))
def ff:=L (a (s (m 5 (a (a (s (m 8 v1) (m 4 v5)) v9) v4)) (m 18 v7)) (m 10 v3)) v6
def h2:=L v7 (k 191)
def fg:=L (s v2 v4) (m 2 (k 85))
def e8:=L (a (k 170) z1) v2
def h3:=L v6 (k 848)
def dL:=L (s v2 v3) (m 2 (k 85))
def d2:=L v10 (k 191)
def bW:=L (s v4 v6) (m 2 (k 85))
def bw:=L (a (k 170) z1) v4
def bX:=L (a (k 276) z1) v3
def h4:=L (m 5 v6) (a (a (s (a (m 4 v9) (m 4 v3)) (m 2 v5)) (m 5 v0)) (k 2))
def h5:=L (m 2 (a (k 85) z1)) (s v3 v5)
def fh:=L v4 z0
def h6:=L v7 (k 816)
def h7:=L (s v8 (m 2 v4)) (m 4 (k 47))
def h8:=L v1 (k 191)
def h9:=L (m 4 (a (k 47) z1)) (s v1 (m 2 v0))
def ha:=L v7 (a z1 (s v7 v8))
def hb:=L (m 2 (a (k 85) z1)) (s v3 v4)
def hc:=L (s v7 v8) (m 2 z1)
def da:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dl:=L v3 (k 277)
def hd:=L (m 2 (a z1 z1)) (s v16 v17)
def he:=L (s v10 (m 2 v5)) (m 4 (k 47))
def bN:=L (m 2 (a (k 85) z1)) (s v4 v6)
def hf:=L (s v5 v6) v5
def hg:=L (m 2 (a (k 85) z1)) (s v2 v3)
def hh:=L (m 2 (a z1 z1)) (s v5 v6)
def hj:=L v2 (k 172)
def hk:=L (m 5 v5) (a (a (s (a (m 4 v6) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def hl:=L (a (k 172) z1) v3
def dm:=L (a (k 172) z1) v4
def hm:=L (a z0 z1) v6
def hn:=L v9 (k 823)
def hp:=L (a (k 823) z1) v9
def hq:=L (a (a (s (s (s (m 8 v1) (m 4 v4)) (k 34)) (m 31 v0)) v7) v3) v5
def hr:=E v4 (s (a (m 2 v6) v7) v2)
def hs:=L (m 5 v4) (a (a (s (a (m 4 v6) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def ht:=E (m 4 (a (s v1 v2) v4)) (m 7 (k 256))
def hu:=L (a (k 276) z1) v1
def hv:=L v5 (k 795)
def dM:=L v10 (k 192)
def hw:=L (a (k 192) z1) v1
def hx:=L (s v1 (m 2 v0)) (m 4 (k 48))
def e9:=L (m 4 (a (k 48) z1)) (s v10 (m 2 v5))
def hy:=L v7 (k 192)
def hz:=L v6 (k 830)
def dN:=L (a (k 191) z1) v10
def fj:=L (a (k 795) z1) v9
def hA:=L (a (k 191) z1) v0
def hB:=L v9 (k 816)
def hC:=L (a (k 816) z1) v9
def hD:=L v16 (a z1 (s v16 v17))
def hE:=L (s v16 v17) (m 2 z0)
def hF:=L v0 z1
def hG:=L (a (k 191) z1) v1
def hH:=L (s v1 (m 2 v0)) (m 4 (k 47))
def fk:=L (m 4 (a (k 47) z1)) (s v10 (m 2 v5))
def hJ:=E (m 4 (a (s v0 v1) v2)) (m 7 (k 256))
def hL:=L (k 3) v4
def hM:=L (a (k 277) z1) v0
def hN:=L v1 (k 172)
def fl:=L (k 256) v5
def hP:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 21)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v16))) (m 2 v9)
def hQ:=L v9 (k 2109)
def hR:=L (a (k 2109) z1) v9
def hS:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 21)) (m 15 v16)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
@[reducible] def c0:List FQ.C:=[p [dz,bq] [1,1],p [hA,bq] [1,1],p [bq,dz] [1,1]]
@[reducible] def c1:List FQ.C:=[p [ds,fK,fL] [1,1,1],p [ds,dz,et] [1,1,1],p [ds,fU,fV] [1,1,1],p [ds,g3,g4] [1,1,1],p [g6,dz,et] [1,1,1],p [bq,gp,gq] [2,1,1],p [d,h8,h9] [2,1,1],p [bq,hw,hx] [2,1,1],p [hF,hG,hH] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [ee,fG,fH,ef,eg,fJ] [12,1,6,-6,2,10],p [ee,eJ,g8,ef,eg,g9] [12,-6,1,-6,2,10],p [ee,eJ,hJ,hL,hM,hN] [8,-4,1,4,4,8]]
@[reducible] def c3:List FQ.C:=[p [l,bc,e,bv,d6,eE,eF] [28,12,4,4,-1,4,12],p [d0,e,bz,b5,dE,d7,ga] [5,3,3,3,4,1,6],p [d0,d,e3,gd,e4,gf] [2,1,1,1,-3,1],p [d0,e,bz,b5,d7,eX,gn] [5,3,3,3,1,-4,6],p [d0,e,bz,d7,eX,eZ,f0] [5,3,3,1,-4,3,6],p [e,bz,b5,dE,e5,d7,f4] [3,2,3,4,1,1,6],p [d0,e,bz,dE,d7,dL,eZ] [5,3,3,4,1,6,3]]
@[reducible] def c4:List FQ.C:=[p [l,bc,e,dG,fW,fX,fY,fZ] [14,4,2,2,2,6,1,2],p [J,dF,d8,eL,eM,eN,eP,bq] [4,8,28,24,9,8,36,24],p [e,e5,dF,d8,o,gD] [3,3,1,2,1,2],p [d0,bz,d8,e3,gK,e4,f2,f0] [3,1,-1,1,-2,-5,-1,3],p [dF,d8,eL,eM,dL,e8,bq,eP] [4,12,8,3,4,4,12,12],p [e,hf,dE,e5,d7,hg,hh,hj] [3,3,4,3,1,2,3,8],p [e,e7,hk,dj,dH,e2,hl,fh] [20,20,4,16,5,20,4,12],p [e,bz,J,fl,dF,d8,eN,f4] [3,3,5,6,1,-1,1,9],p [d0,bz,fl,d8,e3,dL,e4,f2] [3,1,2,-1,1,3,-5,-1]]
@[reducible] def c5:List FQ.C:=[p [b5,l,bc,e,dG,eR,eT,gm,eY] [1,51,43,2,2,1,4,-1,1],p [l,bc,bP,e,bv,bF,dW,bx,fR] [14,6,1,2,2,2,5,-1,1],p [l,bc,bP,e,bv,bF,dW,bx,fS] [14,6,1,2,2,2,5,-1,1],p [l,bc,bP,e,bv,bF,bx,eA,fT] [14,6,6,2,2,12,-6,1,10],p [l,bc,e,bv,bF,dW,bx,eA,eB] [14,6,2,2,2,5,-1,1,1],p [l,bP,e,bv,bF,bx,d6,dX,bq] [8,6,2,2,12,-6,1,10,6],p [l,bc,bP,e,bv,bF,bx,d6,g0] [14,6,6,2,2,12,-6,1,10],p [l,bc,e,bv,bF,bx,d6,dX,eB] [14,6,2,2,12,-6,1,10,6],p [gb,e0,e1,dj,dH,gc,bL,e2] [14,4,12,8,3,6,6,12],p [l,e,bv,bx,gE,gF,gG,gH,bq] [32,8,8,-4,-8,-1,4,20,24],p [b5,l,bc,e,dG,eR,eT,gP,eY] [1,51,43,2,2,1,4,1,1],p [l,bc,bP,e,bv,bF,bx,gR,gS] [14,6,6,2,2,12,-6,1,10],p [l,bc,bP,e,bv,bF,bx,d6,eF] [56,24,4,8,8,8,-4,-1,20],p [e,bz,e7,e0,e1,dj,dH,h1] [12,8,4,4,12,8,3,12],p [hq,hr,hs,dj,ht,dL,hu,hv,bq] [3,3,1,10,1,5,28,3,98]]
@[reducible] def c6:List FQ.C:=[p [l,bc,e,bv,g1,bF,bx,d6,dX,g2] [14,6,2,2,6,12,-6,1,10,6],p [l,e,dG,gw,gx,gy,gz,gA,gB,gC] [5,2,2,13,26,1,9,13,3,19],p [e,ha,e7,e0,e1,dj,dH,hb,e2,hc] [3,1,3,1,4,4,1,2,4,1]]
@[reducible] def c7:List FQ.C:=[p [fa,fb,fc,fd,fe,ff,h2,fg,e8,bq,h3] [30,55,180,140,30,3,54,70,40,165,3],p [fa,fb,fc,fd,fe,ff,fg,e8,bq,hy,hz] [30,55,180,140,30,3,70,40,165,54,3]]
@[reducible] def c8:List FQ.C:=[p [e,bz,dK,f5,gX,f6,f7,f8,f9,gY,gZ,h0] [165,125,30,40,55,180,140,30,3,54,30,3],p [e,bz,f5,f6,h4,f7,f8,f9,h5,fh,h6,h7] [55,27,28,5,11,54,10,1,1,26,1,18]]
@[reducible] def c9:List FQ.C:=[p [bb,c,d,g,q,U,h,f,b5,bK,b1,b0,du,b,F,b8] [2,1725732,8776173,1470497,601,2350652,496694,3939214,899148,10780750,898547,15620711,-8520516,396948,580090,954200],p [bb,c,d,g,q,h,f,b5,bK,b1,b0,du,b,F,D,d5] [2,1725732,8776173,1470497,601,496694,3939214,899148,10780750,898547,15620711,-8520516,396948,580090,2350652,954200],p [bb,c,N,d,g,q,U,h,f,B,bJ,b4,db,dQ,j,i] [2,1725732,396948,35177634,35870,1435228,2350652,496694,3758281,180933,11316830,27300008,13113924,4694873,580090,954200],p [bb,c,N,O,d,g,q,h,f,B,bJ,b4,db,dQ,D,d5] [2,1725732,396948,580090,35177634,35870,1435228,496694,3758281,180933,11316830,27300008,13113924,4694873,2350652,954200],p [bb,c,N,O,d,g,q,U,h,f,B,bJ,b4,db,fB,fC] [2,1725732,396948,580090,35177634,35870,1435228,2350652,496694,3758281,180933,11316830,27300008,13113924,3740673,954200],p [ba,c,d,g,q,U,h,f,b5,bK,b1,b0,du,b,F,b8] [1,15000000020,425756410,35956555,3510,15000010000,24967287,165928115,29753273,541870783,29749763,800702572,-422326798,14414262,33294267,46554255],p [ba,c,d,g,q,h,f,b5,bK,b1,b0,du,b,F,D,d5] [1,15000000020,425756410,35956555,3510,24967287,165928115,29753273,541870783,29749763,800702572,-422326798,14414262,33294267,15000010000,46554255],p [ba,c,N,o,d,e,q,U,h,B,bJ,b4,db,dQ,j,i] [3,45000000060,43242786,1378022408,3473894786,453072101,560952296,45000030000,74901861,497784345,719282418,2738946946,2275803404,712497240,99882801,139662765],p [ba,c,N,O,o,d,e,q,h,B,bJ,b4,db,dQ,D,d5] [3,45000000060,43242786,99882801,1378022408,3473894786,453072101,560952296,74901861,497784345,719282418,2738946946,2275803404,712497240,45000030000,139662765],p [ba,c,N,O,o,d,e,q,U,h,B,bJ,b4,db,fB,fC] [3,45000000060,43242786,99882801,1378022408,3473894786,453072101,560952296,45000030000,74901861,497784345,719282418,2738946946,2275803404,572834475,139662765]]
@[reducible] def c10:List FQ.C:=[p [bb,c,N,O,l,dK,e6,g,U,d9,b4,b1,b0,bM,W,b2,dn] [36,31063176,7145064,10441620,239275034,26014942,24697348,26479764,42311736,5001278,99393998,85412194,281896604,295676824,-87742427,17175600,3939214],p [bb,c,N,O,l,e6,g,U,hK,b4,b1,b0,bM,W,b2,dp,dn] [108,93189528,21435192,31324860,685800330,26096368,79439292,126935208,108011012,418212666,94220064,877673102,975077854,-283232393,51526800,5001278,11817642],p [bb,c,N,O,o,d,g,U,bk,f,b5,b4,b1,W,b2,dp,fm] [3,2588598,595422,870135,214531,24488709,2206647,3525978,34609386,5908821,2617224,29426112,10067634,-15262762,1431300,248347,38334591],p [bb,c,N,O,J,d,l,dK,g,U,bk,B,b0,W,b2,bf,fp] [4,3451464,793896,1160180,8930122,3350676,46077616,3489632,2942196,4701304,4966940,11678696,61046668,-9227799,1908400,3800268,496694],p [bb,c,N,O,o,d,l,g,U,bk,f,b5,b1,b0,W,b2,fq] [4,3451464,793896,1160180,7448006,13284556,23255240,2942196,4701304,14900820,7878428,23357392,23357392,21311148,-9227799,1908400,496694],p [bb,c,N,O,l,e6,g,U,f,B,bK,b1,b0,W,b2,fr,fs] [4,3451464,793896,1160180,31459516,4808,2942196,4701304,492688,7385740,3345868,2620022,46150656,-9227799,1908400,7448006,496694],p [bb,c,N,O,g,U,bk,B,b4,W,b2,bf,bH,dP,A,bP,ft] [348,300277368,69068952,100935660,255971052,409013448,6281464390,1016046552,4261919002,-1347259513,166030800,330623316,97656478,108888200,1487201078,3141071244,1531053850],p [bb,c,N,O,o,d,g,U,bk,B,b0,W,b2,bf,bH,A,fu] [4,3451464,793896,1160180,50673158,1605860,2942196,4701304,46447276,11678696,1443388,-9227799,1908400,3800268,496694,63195064,6711756],p [bb,c,N,O,o,g,U,bk,f,B,bK,b4,W,b2,bH,A,fv] [4,3451464,793896,1160180,32143750,2942196,4701304,39735520,3633182,4245246,14866900,5105896,-9227799,1908400,496694,60975944,1443388],p [bb,c,N,O,d,g,U,f,W,b2,bH,dP,bA,fw,z,fx,fy] [60,51771960,11908440,17402700,727292286,44132940,70519560,118176420,-142025455,28626000,7811257,721694,991227600,624900560,350360880,779943955,1443936860],p [bb,c,N,O,d,l,g,U,bk,f,b5,b1,b0,W,b2,bH,fz] [300,258859800,59542200,87013500,2933299252,3233840360,220664700,352597800,192320,590882100,1751708240,1751756320,2343232860,-319588465,143130000,2404,74499292],p [bb,c,N,O,o,d,g,U,bk,f,b5,b4,b1,b0,W,b2,fA] [4,3451464,793896,1160180,10835486,19830956,2942196,4701304,34768580,7878428,3489632,16480280,13423512,11377268,-9227799,1908400,496694],p [bb,c,N,O,l,g,d9,bB,ea,b4,b1,b0,bY,bM,W,D,d5] [24,20708784,4763376,6961080,67601696,17653176,51507,120049800,1969607,191004442,21864918,114679229,51507,191482429,-45364238,28207824,11450400],p [bb,c,N,O,l,g,U,d9,bB,ea,b4,b1,b0,bY,bM,eb,ec] [24,20708784,4763376,6961080,67601696,17653176,28207824,51507,120049800,1969607,191004442,21864918,114679229,51507,191482429,45364238,11450400],p [w,j,i,o,d,bc,e,q,b,h,f,be,bJ,bg,D,dR,dq] [1,198474,290045,13649954,10030747,6998383,906449,1641998,1175326,248347,1969607,2954085,2885263,862866,11298974,477100,7481346],p [w,j,i,o,d,bc,e,q,b,h,f,be,bg,D,ed,x,dq] [12,2381688,3480540,163799448,28040548,3193232,22418440,31245028,14103912,2980164,23635284,70072176,10354392,158669792,2839937,5725200,101317204],p [w,i,o,d,bc,e,q,b,h,f,be,bg,D,bp,F,x,dq] [12,3480540,163799448,28040548,3193232,22418440,31245028,14103912,2980164,23635284,70072176,10354392,158669792,2839937,2381688,5725200,101317204],p [w,c,i,d,e,b,h,f,fE,dS,bp,F,x,A,y,z,hT] [1,862866,290045,2703755,3169754,1175326,248347,1969607,3905303,9744651,-1065052,198474,477100,899248,4526584,5839348,7809955],p [w,c,i,o,d,g,b,h,f,dS,bp,F,x,A,y,z,hU] [2,1725732,580090,15621212,35178836,1471098,2350652,496694,3939214,11678696,1775199,396948,954200,33040920,9053168,11678696,15622514],p [w,c,i,o,d,e,q,b,h,f,bp,F,x,bA,z,y,fM] [12,10354392,3480540,62482244,126164520,22418440,31245028,14103912,2980164,23635284,2839937,2381688,5725200,73265408,70072176,54319008,101317204],p [w,c,l,e,q,b,h,f,b5,bK,bD,y,d3,d4,bE,es,bq] [1,862866,14721964,7075057,7810606,1175326,248347,1969607,7810606,13649954,-4260208,4526584,198474,290045,477100,15620561,18756805],p [w,c,o,e,q,b,h,f,dx,bu,y,d3,d4,bE,A,z,bU] [6,5177196,31241122,8369283,12782577,7051956,1490082,11817642,50658602,2839937,27159504,1190844,1740270,2862600,36632704,35036088,63082260],p [w,c,o,g,b,h,bJ,bD,y,d3,d4,bE,A,es,dy,bQ,fN] [1,862866,13649954,735549,1175326,248347,11750070,3550398,4526584,198474,290045,477100,16520460,3938813,5910722,1969607,5839348],p [w,c,o,d,g,b,h,f,bK,bD,y,d3,d4,bE,A,fP] [1,862866,7810606,11750070,735549,1175326,248347,1969607,5839348,3550398,4526584,198474,290045,477100,16520460,7811257],p [w,c,o,d,e,q,b,h,f,bu,y,d3,d4,bE,bA,z,fQ] [6,5177196,31241122,63082260,8369283,12782577,7051956,1490082,11817642,2839937,27159504,1190844,1740270,2862600,36632704,35036088,50658602],p [w,c,j,o,bc,g,b,h,f,y,bn,b8,bj,bU,eE,z,eG] [2,1725732,396948,27299908,33040920,1471098,2350652,496694,3939214,9053168,1775199,580090,954200,68219756,11678696,11678696,15622514],p [w,c,j,o,d,e,q,b,h,y,bn,b8,bj,A,z,bQ,dC] [12,10354392,2381688,62482244,126164520,22418440,31245028,14103912,2980164,54319008,2839937,3480540,5725200,73265408,70072176,23635284,101317204],p [w,c,j,o,d,e,q,b,h,f,y,bn,b8,bj,A,z,eH] [12,10354392,2381688,163799448,126164520,22418440,31245028,14103912,2980164,23635284,54319008,2839937,3480540,5725200,73265408,70072176,101317204],p [w,o,d,e,q,b,h,bl,bm,b3,bG,F,b7,dk,A,z,gr] [12,62482244,126164520,22418440,31245028,14103912,2980164,47416080,3451464,5725200,2839937,2381688,3480540,101317204,73265408,22801608,23635284],p [w,d,l,g,b,h,f,bs,bl,bm,b3,bG,F,b7,dk,z,gs] [4,39112644,58898272,2942196,4701304,993388,7878428,31245028,15805360,1150488,1908400,-4260859,793896,1160180,54599816,23357392,62487452],p [w,o,e,q,b,h,f,bl,bm,b3,bG,F,b7,dk,A,z,bU] [12,62482244,22418440,31245028,14103912,2980164,23635284,47416080,3451464,5725200,2839937,2381688,3480540,101317204,73265408,70072176,126164520],p [w,o,d,e,q,b,h,bB,bl,bm,b3,bG,F,b7,A,bQ,f1] [12,62482244,126164520,22418440,31245028,14103912,2980164,70072176,47416080,3451464,5725200,2839937,2381688,3480540,73265408,23635284,101317204]]
@[reducible] def c11:List FQ.C:=[p [ba,c,N,O,J,l,bc,dK,g,U,d9,b1,b0,bY,W,b2,dn] [18,270000000360,259456716,599296806,6270292347,34549664709,4728231799,3747946647,647281170,270000180000,283483051,4314912749,25544072096,1113123626,-4126749433,837976590,165928115],p [ba,c,N,O,l,g,U,dx,b4,b1,b0,bY,bM,W,b2,dp,dn] [54,810000001080,778370148,1797890418,20839830389,1941843510,810000540000,4440246717,20988288621,12944738247,31825837807,6741167490,44806378481,-13514180503,2513929770,283483051,497784345],p [ba,c,N,O,d,g,U,bk,f,b5,be,b4,b1,W,b2,dp,fm] [1,15000000020,14414262,33294267,827895288,35960065,15000010000,1175222407,165928115,80534867,8263571,1008766807,321944166,-513822455,46554255,8322429,1300058842],p [ba,c,N,O,d,l,g,U,bk,B,b1,b0,bM,W,b2,bf,fp] [2,30000000040,28828524,66588534,137602702,1418436442,71920130,30000020000,249672870,427074444,144542592,2475267209,624196215,-460839779,93108510,95218214,24967287],p [ba,c,N,O,d,l,g,U,f,B,b1,b0,bY,W,b2,fr,fs] [2,30000000040,28828524,66588534,137574622,1917782182,71920130,30000020000,29632261,302223969,269393067,2350416734,28080,-460839779,93108510,374495265,24967287],p [ba,c,N,O,g,U,bk,B,b4,W,b2,bf,bH,dP,A,bP,ft] [174,2610000003480,2508081588,5793202458,6257051310,2610001740000,315752308726,49730682132,214239274192,-67461417763,8100440370,20859190122,4908989668,5473671398,74760581348,155215300332,76966864714],p [ba,c,N,O,o,d,g,U,bk,B,b0,W,b2,bf,bH,A,fu] [2,30000000040,28828524,66588534,2516420817,65331406,71920130,30000020000,2319327126,571617036,103388984,-460839779,93108510,239760806,24967287,3115059452,321944166],p [ba,c,N,O,o,g,U,bk,f,B,bK,b4,W,b2,bH,A,fv] [2,30000000040,28828524,66588534,1615919725,71920130,30000020000,1997382960,133877852,197978378,747277316,256612760,-460839779,93108510,24967287,3065224660,103388984],p [ba,c,N,O,d,g,U,f,W,b2,bH,dP,bA,fw,z,fx,fy] [30,450000000600,432427860,998828010,36235128408,1078801950,450000300000,4977843450,-7171069145,1396627650,400356551,51694492,49827561300,32028524080,17148511080,39167910785,73198428220],p [ba,c,N,O,d,l,g,U,bk,f,b5,b1,b0,W,b2,bH,fz] [10,150000000200,144142620,332942670,9676178798,10837265900,359600650,150000100000,74880,1659281150,5716132920,5716151640,8007074860,-1055843905,465542550,936,249670998],p [ba,c,N,O,o,d,g,U,bk,f,b5,b4,b1,b0,W,b2,fA] [2,30000000040,28828524,66588534,544595437,966194010,71920130,30000020000,1747710090,331856230,144542592,828591308,643888332,602734724,-460839779,93108510,24967287],p [ba,c,N,O,l,g,d9,bB,ea,b4,b1,b0,bY,bM,W,D,d5] [24,360000000480,345942288,799062408,8993509856,863041560,101430543,8589424488,165928115,16813089682,3560260878,12460973729,101430543,17726133049,-4396145144,360000240000,1117302120],p [ba,c,N,O,l,g,U,d9,dx,b4,b1,b0,bY,bM,eb,ec,dn] [18,270000000360,259456716,599296806,5056723123,647281170,270000180000,283483051,3747946647,4728231799,4314912749,10797601303,1113123626,14746470793,4126749433,837976590,165928115],p [ba,c,N,O,l,g,U,f,dx,b4,b1,b0,bY,bM,eb,ec,dp] [2,30000000040,28828524,66588534,1245047972,71920130,30000020000,331856230,72271296,611415908,571617036,1406117706,249672870,694654238,377615489,93108510,16644858],p [t,j,i,d,e,q,b,h,f,B,be,bJ,bg,D,K,dR,dq] [2,28828524,66588534,1685020614,312404398,384324528,30000020000,49934574,274029299,57826931,579127590,448452620,30000000040,32181402478,1205411718,93108510,1527558600],p [t,j,i,J,d,e,q,b,h,B,be,bg,D,K,dU,ed,x] [6,86485572,199765602,1494992546,8142745096,1385665814,1601426204,90000060000,149803722,995568690,1438564836,90000000120,92409984254,2121242608,5031128420,167212375,279325530],p [t,i,J,d,e,q,b,h,B,be,bg,D,K,bp,F,x,dq] [6,199765602,1494992546,3111616676,1385665814,1601426204,90000060000,149803722,995568690,1438564836,90000000120,97441112674,2121242608,167212375,86485572,279325530,5031128420],p [t,c,J,d,e,q,b,h,f,b5,f3,bu,dV,y,d3,d4,bE] [3,45000000060,1808117577,1385138895,525620532,633500727,45000030000,74901861,497784345,1536373590,1625612349,167212375,889951861,1310572143,43242786,99882801,139662765],p [t,c,J,d,e,q,b,h,f,K,y,dB,F,b7,b3,gV,z] [6,90000000120,5087556130,9581309932,1385665814,1601426204,90000060000,149803722,995568690,3559807444,2621144286,167212375,86485572,199765602,279325530,5031128420,3429702216],p [t,c,j,J,d,e,q,b,h,K,y,bn,b8,bj,dC,z,bQ] [6,90000000120,86485572,5087556130,9581309932,1385665814,1601426204,90000060000,149803722,3559807444,2621144286,167212375,199765602,279325530,5031128420,3429702216,995568690],p [t,c,j,i,b,K,y,x,b9,dN,bw,A,z,bX,fj,bL,bU] [1,15000000020,14414262,33294267,15000010000,602705859,436857381,46554255,94594821,165928115,571617036,1058212851,571617036,800713102,24967287,35960065,2407002709],p [t,c,j,i,g,b,y,x,b9,dN,bW,bw,A,z,bX,fj,dh] [1,15000000020,14414262,33294267,1804296850,15000010000,436857381,46554255,94594821,165928115,602705859,1174322895,1660918710,571617036,800713102,24967287,1768336785],p [t,c,j,i,l,g,b,K,da,y,bd,x,dN,bN,z,hC,dl] [1,15000000020,14414262,33294267,3927393705,35960065,15000010000,5588312415,1471329840,6322176741,1744567479,46554255,165928115,2042946876,571617036,24967287,6555936098]]
@[reducible] def c12:List FQ.C:=[p [w,j,i,o,d,l,V,e,q,b,h,f,M,bg,D,fD,dR,bC] [60,11908440,17402700,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,51771960,388080144,36232287,28626000,303951612],p [w,j,i,o,d,l,V,e,q,b,h,f,M,bg,D,ed,x,bC] [60,11908440,17402700,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,51771960,388080144,64858287,28626000,303951612],p [w,c,i,o,d,e,b,h,bB,D,fE,bp,F,x,bC,A,bQ,dr] [28,24160248,8121260,296351264,169709284,65252076,32909128,6953716,163501744,122604840,85847448,13097711,5557272,13358800,124674596,119183088,55148996,124674596],p [w,i,o,d,l,V,e,q,b,h,f,M,bp,F,x,bC,dc,dd] [60,17402700,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,64858287,11908440,28626000,303951612,-388080144,-51771960],p [w,i,o,d,l,V,e,q,b,h,f,M,bp,F,x,bC,bl,bm] [60,17402700,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,64858287,11908440,28626000,303951612,-370822824,17257320],p [w,i,o,d,l,V,e,q,b,h,f,M,bp,F,x,bC,fF,dT] [60,17402700,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,64858287,11908440,28626000,303951612,336308184,51771960],p [w,i,o,d,e,q,b,h,f,bp,F,x,bC,bA,bZ,z,dc,dd] [20,5800900,272999080,108956996,71136468,85847448,23506520,4966940,39392140,21619429,3969480,9542000,101317204,-12980592,-101317204,116786960,-129360048,-17257320],p [w,i,o,d,e,q,b,h,f,bp,F,x,bC,bA,bZ,z,bl,bm] [20,5800900,272999080,108956996,71136468,85847448,23506520,4966940,39392140,21619429,3969480,9542000,101317204,-12980592,-101317204,116786960,-123607608,5752440],p [w,i,o,d,e,q,b,h,f,bp,F,x,bC,bA,bZ,z,fF,dT] [20,5800900,272999080,108956996,71136468,85847448,23506520,4966940,39392140,21619429,3969480,9542000,101317204,-12980592,-101317204,116786960,112102728,17257320],p [w,j,i,o,d,g,b,f,b6,be,M,bg,K,dU,dS,eh,ej,x] [4,793896,1160180,93588684,84273868,2942196,4701304,7878428,993388,20377228,993388,3451464,44711224,14654872,4728968,43165684,6247635,1908400],p [w,c,o,d,e,q,b,h,f,b5,be,D,bD,F,b7,el,dt,bS] [6,5177196,81899724,12423658,11209220,15622514,7051956,1490082,11817642,1596616,36632704,74157700,5679874,1190844,1740270,25329301,2862600,25329301],p [w,c,o,d,e,q,b,h,f,b5,be,D,bD,en,bT,b8,dv,bS] [6,5177196,81899724,12423658,11209220,15622514,7051956,1490082,11817642,1596616,36632704,74157700,5679874,25329301,1190844,1740270,2862600,25329301],p [w,c,o,d,e,q,b,h,f,b5,be,D,bD,er,bT,dw,bE,bS] [6,5177196,81899724,12423658,11209220,15622514,7051956,1490082,11817642,1596616,36632704,74157700,5679874,25329301,1190844,1740270,2862600,25329301],p [w,o,d,e,q,b,h,f,B,bK,bg,bD,dV,ex,ey,dA,ez,bS] [6,66870102,30740010,11209220,15622514,7051956,1490082,1814409,10003233,15029622,5177196,5679874,18316352,1190844,1740270,12642948,2862600,8656314],p [w,c,j,i,o,d,l,e,b,h,f,B,M,D,bV,r,eC,eD] [20,17257320,3969480,5800900,187151632,23109548,28450348,156983916,23506520,4966940,4203294,35188846,15469756,112102728,85847448,-101317204,21619429,9542000],p [w,c,o,d,l,e,b,h,f,B,M,D,bV,r,dB,F,b7,b3] [20,17257320,187151632,23109548,28450348,156983916,23506520,4966940,4203294,35188846,15469756,112102728,85847448,-101317204,21619429,3969480,5800900,9542000],p [w,c,j,d,g,b,h,f,r,y,bn,b8,bj,g5,A,z,de,dC] [4,3451464,793896,70357672,2942196,4701304,993388,7878428,31245028,80596392,-4260859,1160180,1908400,31247632,66081840,23357392,31245028,54599816],p [w,c,j,o,d,l,e,q,b,f,b6,D,r,bn,b8,bj,z,df] [4,3451464,793896,266174716,332544,167288128,81971332,84913528,4701304,7878428,993388,192475176,-105290756,36209129,1160180,1908400,23357392,106284144],p [w,c,j,o,d,l,e,q,b,h,bB,D,r,bn,b8,bj,bQ,dr] [20,17257320,3969480,272999080,108956996,12980592,71136468,85847448,23506520,4966940,116786960,112102728,-101317204,21619429,5800900,9542000,39392140,101317204],p [w,c,j,o,d,g,b,h,f,r,y,bn,b8,bj,bA,bZ,z,eH] [4,3451464,793896,54599816,70357672,2942196,4701304,993388,7878428,31245028,80596392,-4260859,1160180,1908400,66081840,31245028,23357392,85847448],p [w,c,i,o,g,b,f,b6,B,M,K,br,r,bs,y,eK,F,bj] [12,10354392,3480540,147846560,8826588,14103912,5106903,2980164,18528381,11005138,18834094,31806818,87395480,42101572,101882696,-18742905,2381688,5725200],p [w,c,j,i,o,g,b,b6,be,M,K,br,r,bs,y,bd,x,bh] [324,279568584,64305576,93974580,3696416070,238317876,380805624,45011502,655204074,294071806,966341656,1470234550,4338907976,859252876,4263490968,789681843,154580400,35452926],p [w,c,j,i,o,b,B,r,y,bd,x,bf,dg,d1,eQ,A,bL,bU] [4,3451464,793896,1160180,41176304,4701304,11678696,28039864,74186064,9227799,1908400,3800268,23072924,496694,36496436,66081840,2942196,52438720],p [w,c,j,i,o,g,b,B,r,y,bd,x,bf,dg,d1,eQ,A,dh] [4,3451464,793896,1160180,41176304,52438720,4701304,11678696,28039864,74186064,9227799,1908400,3800268,23072924,496694,36496436,66081840,49496524],p [w,c,j,i,o,d,V,g,b,B,r,y,x,bf,dZ,d1,A,bt] [6,5177196,1190844,1740270,50006908,42351970,18040838,4413294,7051956,17518044,5355980,37871464,2862600,5700402,15946408,745041,83176352,55366794],p [w,c,j,i,o,d,g,b,f,r,bs,y,bd,x,d1,bA,bZ,z] [12,10354392,2381688,3480540,163799448,42774364,8826588,14103912,23635284,47623156,105715208,149565320,27683397,5725200,1490082,-224615312,32722336,70072176],p [w,c,j,i,o,d,V,g,b,B,r,y,x,b9,bf,eS,A,bt] [4,3451464,793896,1160180,74467576,69364284,1744816,2942196,4701304,11678696,-6711756,4682824,1908400,7711807,3800268,496694,76015720,67758424],p [w,c,j,i,o,g,b,B,K,br,r,y,bd,x,bf,eU,gg,eV] [12,10354392,2381688,3480540,78439592,8826588,14103912,35036088,195395548,112728392,312815460,229036360,42584217,5725200,11400804,40270536,2849972,2980164],p [w,c,j,i,o,g,b,f,b6,B,M,K,br,r,bs,y,x,eW] [12,10354392,2381688,3480540,147846560,8826588,14103912,5106903,2980164,18528381,11005138,18834094,31806818,87395480,42101572,101882696,5725200,18742905],p [w,j,i,o,d,l,e,b,h,f,B,M,bV,r,dc,dd,b3,gh] [20,3969480,5800900,187151632,23109548,28450348,156983916,23506520,4966940,4203294,35188846,15469756,85847448,-101317204,-129360048,-17257320,9542000,21619429],p [w,i,o,d,l,e,b,h,f,B,M,bV,r,dc,dd,b3,gj,F] [20,5800900,187151632,23109548,28450348,156983916,23506520,4966940,4203294,35188846,15469756,85847448,-101317204,-129360048,-17257320,9542000,21619429,3969480],p [w,j,i,o,g,b,f,b6,B,M,K,br,r,bs,dc,dd,b3,gk] [12,2381688,3480540,147846560,8826588,14103912,5106903,2980164,18528381,11005138,18834094,31806818,87395480,42101572,91528304,-10354392,5725200,18742905]]
@[reducible] def c13:List FQ.C:=[p [w,j,i,o,d,l,e,b,h,f,B,M,bV,r,bl,bm,b3,gl] [20,3969480,5800900,187151632,23109548,28450348,156983916,23506520,4966940,4203294,35188846,15469756,85847448,-101317204,-123607608,5752440,9542000,21619429],p [w,d,e,q,b,h,r,bl,bm,b3,bG,F,b7,dk,A,z,de,bQ] [20,272756444,16536652,31247632,23506520,4966940,62482244,203991288,5752440,9542000,-5680479,3969480,5800900,272999080,205418672,116786960,62482244,39392140],p [w,o,d,g,b,h,f,r,bl,bm,b3,bG,F,b7,A,z,de,gu] [4,54599816,70357672,2942196,4701304,993388,7878428,31245028,78295416,1150488,1908400,-4260859,793896,1160180,66081840,23357392,31245028,85847448],p [w,d,g,b,h,f,r,bl,bm,b3,bG,F,b7,dk,A,z,df,gv] [4,70362880,2942196,4701304,993388,7878428,-2604,15800152,1150488,1908400,-4260859,793896,1160180,54605024,66084444,23357392,2604,31250236],p [w,d,g,q,b,h,f,r,bl,bm,b3,bG,F,b7,A,z,dJ,dZ] [20,70893832,10763256,3947724,23506520,4966940,39392140,7882428,94791656,5752440,9542000,-19330433,3969480,5800900,178118764,116786960,128617112,136499540],p [w,o,d,g,b,h,f,r,bl,bm,b3,bG,F,b7,A,z,dJ,gJ] [1,13649954,17589418,735549,1175326,248347,1969607,-2919674,-1888008,287622,477100,1617518,198474,290045,16520460,5839348,2919674,10730931],p [w,d,g,b,f,b6,K,r,bl,bm,b3,bG,F,b7,bA,bZ,z,f1] [4,91671424,2942196,4701304,7878428,993388,52108780,43165684,102136728,1150488,1908400,-6247635,793896,1160180,13973060,42172296,23357392,105715208],p [w,j,i,o,g,b,f,b6,B,M,K,br,r,bs,bl,bm,b3,gL] [12,2381688,3480540,147846560,8826588,14103912,5106903,2980164,18528381,11005138,18834094,31806818,87395480,42101572,94979768,3451464,5725200,18742905],p [w,j,i,o,d,e,b,h,f,B,M,bg,br,bV,r,bs,dT,b3] [42,8335908,12181890,445017724,221598150,148063020,49363692,10430574,21629574,61093920,41021592,6721876,38802305,89478039,-14092716,73731393,29518496,20038200],p [ba,c,N,O,o,l,g,U,f,gM,b5,gN,b4,b1,b0,W,b2,fq] [2,30000000040,28828524,66588534,262425097,1280861820,71920130,30000020000,331856230,749018610,1143234072,749018610,112070168,1143234072,1102080464,-460839779,93108510,24967287],p [t,j,i,J,d,l,V,e,q,b,h,f,M,bg,D,fD,dR,bC] [2,28828524,66588534,1205411718,1000941812,536109788,625147660,797297166,869217296,30000020000,49934574,331856230,381078024,30000000040,31138736646,130333229,93108510,1006225684],p [t,i,J,d,e,q,b,h,f,b5,M,bg,D,dU,bp,F,x,bC] [14,466119738,8437882026,10490365028,4419822714,4923263624,210000140000,349542018,2322993610,2676783828,3559807444,210000000280,216809899074,5806287240,983463449,201799668,651759570,3559807444],p [t,j,i,d,bc,g,b,b6,B,be,M,bg,D,K,dS,eh,ej,x] [2,28828524,66588534,4930886732,743342888,71920130,30000020000,49934574,331856230,329717890,49934574,30000000040,29126285278,2198842068,943495776,2200641092,311036057,93108510],p [t,c,J,d,e,q,b,h,B,be,D,K,bu,F,b7,el,dt,bS] [3,45000000060,747496273,1555808338,525620532,633500727,45000030000,74901861,497784345,719282418,3720556277,1060621304,167212375,43242786,99882801,1257782105,139662765,1257782105],p [t,c,J,d,e,q,b,h,B,be,D,K,bu,en,bT,b8,dv,bS] [3,45000000060,747496273,1555808338,525620532,633500727,45000030000,74901861,497784345,719282418,3720556277,1060621304,167212375,1257782105,43242786,99882801,139662765,1257782105],p [t,c,J,d,e,q,b,h,B,be,D,K,bu,er,bT,dw,bE,bS] [3,45000000060,747496273,1555808338,525620532,633500727,45000030000,74901861,497784345,719282418,3720556277,1060621304,167212375,1257782105,43242786,99882801,139662765,1257782105],p [t,J,d,g,b,h,f,bJ,f3,bg,K,bu,dV,ex,ey,dA,ez,bS] [1,129228415,1084825440,35960065,15000010000,24967287,165928115,422333818,74641609,15000000020,473477444,126126428,341467777,14414262,33294267,15126410795,46554255,140817039],p [t,c,i,l,V,e,q,b,h,f,M,D,K,gQ,r,bp,F,x] [6,90000000120,199765602,14049978638,2978619745,4598245028,4814005418,90000060000,149803722,995568690,1143234072,5622563348,3616235154,5515883825,-4121853817,1773501982,86485572,279325530],p [t,c,j,i,J,d,l,V,e,q,b,h,f,M,D,r,eC,eD] [2,30000000040,28828524,66588534,1205411718,1000941812,536109788,625147660,797297166,869217296,30000020000,49934574,331856230,381078024,1138736606,-1006225684,223441739,93108510],p [t,c,d,l,e,b,h,B,M,D,bV,r,dB,F,b7,b3,gT,gU] [6,90000000120,258180652,1081609800,5068039834,90000060000,149803722,995568690,479521612,3621699162,2641900112,-3121421724,687449329,86485572,199765602,279325530,6258135266,6086894146],p [t,c,J,d,l,e,q,b,h,bB,D,r,dB,F,b7,b3,bQ,dr] [2,30000000040,1205411718,1000941812,155031764,797297166,869217296,30000020000,49934574,1143234072,1138736606,-1006225684,223441739,28828524,66588534,93108510,331856230,1006225684],p [t,c,j,l,V,e,b,h,f,M,D,bV,r,bn,b8,bj,gW,eG] [8,120000000160,115314096,2671337216,3172979484,6929506880,120000080000,199738296,1327424920,1524312096,13116911512,3608593700,-8305885280,1931081463,266354136,372434040,8430240572,3885808996],p [t,c,j,J,d,g,b,h,f,K,r,y,bn,b8,bj,dC,z,de] [2,30000000040,28828524,2229660778,6858510990,71920130,30000020000,49934574,331856230,3321837420,1601426204,4076567170,-211166909,66588534,93108510,4346086480,1143234072,1601426204],p [t,c,j,J,d,l,e,q,b,h,f,D,r,bn,b8,bj,z,dJ] [2,30000000040,28828524,1205411718,1000941812,155031764,797297166,869217296,30000020000,49934574,331856230,1138736606,-1006225684,223441739,66588534,93108510,1143234072,1006225684],p [t,c,j,o,l,e,q,b,f,b6,D,K,r,bn,b8,bj,z,df] [1,15000000020,14414262,4698170450,4218595683,2082758118,2118718183,15000010000,165928115,24967287,4794009335,45042306,-2615433358,903841063,33294267,46554255,571617036,2640400645],p [t,c,j,J,d,l,e,q,b,h,bB,D,r,bn,b8,bj,bQ,dr] [2,30000000040,28828524,1205411718,1000941812,155031764,797297166,869217296,30000020000,49934574,1143234072,1138736606,-1006225684,223441739,66588534,93108510,331856230,1006225684],p [t,c,i,J,g,b,f,b6,B,M,K,br,r,bs,y,eK,F,bj] [12,180000000240,399531204,8774732488,431520780,180000120000,81875691,299607444,1909261689,1013627018,1985655470,3228310206,8970911044,4232935508,10270869836,-1866216342,172971144,558651060],p [t,c,j,i,d,V,b,y,x,b9,bh,d2,bW,bw,A,z,bL,bt] [1,15000000020,14414262,33294267,1804296850,124836435,15000010000,436857381,46554255,219431256,24967287,283483051,727542294,799813590,1660918710,321944166,35960065,2298750322],p [t,c,j,i,b,K,r,y,x,b9,bh,d2,bw,A,z,bX,bL,bU] [4,60000000080,57657048,133177068,60000040000,2910169176,499345740,2746121004,186217020,752888589,99869148,1133932204,1287776664,3733505664,1287776664,8695655548,143840260,10127356576],p [t,c,j,i,g,b,r,y,x,b9,bh,d2,bW,bw,A,z,bX,dh] [4,60000000080,57657048,133177068,7217187400,60000040000,499345740,2746121004,186217020,752888589,99869148,1133932204,2910169176,4197945840,6643674840,1287776664,8695655548,7073347140],p [t,c,j,i,J,d,g,b,r,y,x,b9,bh,d2,bN,z,A,bt] [4,60000000080,57657048,133177068,4197945840,7073347140,143840260,60000040000,499345740,2746121004,186217020,752888589,99869148,1133932204,1287776664,1287776664,6643674840,8695655548],p [t,c,j,i,g,b,be,K,r,da,y,bd,x,bh,d2,dy,dm,hm] [10,150000000200,144142620,332942670,359600650,150000100000,12553416080,4055771020,1248364350,4347827774,24256613606,3552563245,465542550,249672870,2834830510,9333974420,7567269434,11915307468]]
@[reducible] def c14:List FQ.C:=[p [t,c,j,i,J,d,g,b,be,r,y,x,b9,bh,d2,dy,hn,bt] [10,150000000200,144142620,332942670,8885143770,17683367850,359600650,150000100000,16609187100,2858085180,10084744170,465542550,3089512095,571617036,8629825498,16609187100,321944166,39446068000],p [t,c,j,i,l,g,b,bB,K,r,da,y,bd,x,bh,hp,dl,dm] [54,810000001080,778370148,1797890418,32362244105,1941843510,810000540000,25889476494,122051854445,2488921725,43508408167,202601774692,47410698581,2513929770,497784345,850449153,146925394352,69397884661],p [t,c,j,i,J,d,g,b,be,r,y,x,b9,bh,d2,dy,dr,bt] [1,15000000020,14414262,33294267,727542294,1768336785,35960065,15000010000,1660918710,-36135648,364586085,46554255,228465168,24967287,283483051,1338974544,160972083,2334885970],p [t,c,j,i,b,K,r,y,x,b9,bh,bw,A,z,bX,bL,bU,dM] [4,60000000080,57657048,133177068,60000040000,2910169176,499345740,2746121004,186217020,752888589,99869148,1287776664,3733505664,1287776664,8695655548,143840260,10127356576,1133932204],p [t,c,j,i,b,b6,K,r,y,x,b9,bw,A,z,bX,bL,bU,e9] [4,60000000080,57657048,133177068,60000040000,99869148,2510692584,99869148,1947167820,186217020,453281145,2086729848,4132982256,959043224,4301413036,143840260,6631936396,663712460],p [t,c,j,i,g,b,r,y,x,b9,bh,bW,bw,A,z,bX,dh,dM] [4,60000000080,57657048,133177068,7217187400,60000040000,499345740,2746121004,186217020,752888589,99869148,2910169176,4197945840,6643674840,1287776664,8695655548,7073347140,1133932204],p [t,c,j,i,g,b,b6,r,y,x,b9,bW,bw,A,z,bX,dh,e9] [4,60000000080,57657048,133177068,4121243812,60000040000,99869148,99869148,1947167820,186217020,453281145,2510692584,4597422432,6643674840,959043224,4301413036,3977403552,663712460],p [t,c,j,i,d,V,b,y,x,b9,bh,bW,bw,A,z,bL,dM,bt] [1,15000000020,14414262,33294267,1804296850,124836435,15000010000,436857381,46554255,219431256,24967287,727542294,799813590,1660918710,321944166,35960065,283483051,2298750322],p [t,c,j,i,d,V,b,b6,y,x,b9,bh,bW,bw,A,z,bL,bt] [18,270000000360,259456716,599296806,23689368719,1113123626,270000180000,283483051,7863432858,837976590,2815830404,165928115,11961829088,17798441232,29896536780,8629825498,647281170,27770319348],p [t,c,j,i,l,g,b,b6,K,r,da,y,bd,x,dN,z,dl,dm] [4,60000000080,57657048,133177068,192415168,143840260,60000040000,99869148,6836090008,99869148,2162698712,10597962668,2250092245,186217020,663712460,2286468144,6512080524,4249428560],p [t,c,j,i,g,b,b6,K,r,y,x,b9,bh,bN,A,z,hB,bt] [2304,34560000046080,33210459648,76709991168,82851989760,34560023040000,208552934660,2390893021820,314746928260,1636013262344,107261003520,454006663779,21238798720,687511794424,1435863686020,1104617663744,172267104132,5307059197868],p [t,c,j,i,l,g,b,b6,bB,K,r,da,y,bd,x,fk,dl,dm] [4,60000000080,57657048,133177068,192415168,143840260,60000040000,99869148,959043224,6836090008,99869148,2162698712,10597962668,2250092245,186217020,663712460,6512080524,4249428560],p [t,c,j,i,J,d,g,b,b6,bB,r,y,x,b9,A,fk,bt,dm] [4,60000000080,57657048,133177068,2510692584,3977403552,143840260,60000040000,99869148,959043224,99869148,1947167820,186217020,453281145,6643674840,663712460,4301413036,2086729848],p [t,c,j,i,V,g,b,B,r,y,bd,x,bf,dZ,d1,bW,bw,A] [2,30000000040,28828524,66588534,137602702,71920130,30000020000,571617036,1356093926,3585902614,460839779,93108510,239760806,1244023758,24967287,3693459234,5306165920,2077813662],p [t,c,j,i,J,d,g,b,B,r,y,bd,x,bf,d1,bN,A,de] [2,30000000040,28828524,66588534,6550189678,2488047516,71920130,30000020000,571617036,2600117684,6073950130,460839779,93108510,239760806,24967287,5344777960,3321837420,2350444814],p [t,c,j,i,g,b,B,K,r,y,bd,x,bf,dg,bN,A,hP,hQ] [62,930000001240,893684244,2064244554,2229524030,930000620000,17720128116,13954825890,98388598162,223862353946,35972770979,2886363810,7432584986,68962001362,45549063994,89022134130,2942659680,4337347566],p [t,c,j,i,d,g,b,B,r,y,bd,x,bf,dg,bN,A,dJ,hR] [4,60000000080,57657048,133177068,7073347140,143840260,60000040000,1143234072,427103309,2601636142,422333818,186217020,479521612,2775749099,364925663,6643674840,2348645790,99869148],p [t,c,j,i,d,g,b,B,r,y,bd,x,bf,dg,bN,A,df,hS] [2,30000000040,28828524,66588534,3720914216,71920130,30000020000,571617036,1424895277,3723505316,460839779,93108510,239760806,1791655757,1819110739,3938270770,117087610,24967287],p [t,c,j,i,d,g,b,f,K,r,y,bd,x,d1,bN,bA,bZ,z] [2,30000000040,28828524,66588534,9038237194,71920130,30000020000,331856230,6550189678,2600117684,6073950130,460839779,93108510,24967287,5344777960,-3228352258,2350444814,1143234072],p [t,c,j,i,d,V,g,b,B,r,y,x,b9,bf,df,eS,A,bt] [16,240000000320,230628192,532708272,29547673872,164729892,575361040,240000160000,4572936288,-2988993804,1011730488,744868080,3466177305,1918086448,826880952,199738296,31396346232,28611582148],p [t,c,j,i,J,d,g,b,B,K,br,r,y,bd,x,bf,eU,eV] [6,90000000120,86485572,199765602,7210141208,522841494,215760390,90000060000,1714851108,9965512260,5635604438,15724166928,11527060390,2131537947,279325530,719282418,1931664996,149803722],p [t,c,j,i,J,g,b,f,b6,B,M,K,br,r,bs,y,x,eW] [12,180000000240,172971144,399531204,8774732488,431520780,180000120000,81875691,299607444,1909261689,1013627018,1985655470,3228310206,8970911044,4232935508,10270869836,558651060,1866216342],p [t,j,i,J,d,l,V,e,q,b,h,f,M,br,bs,dc,dd,b3] [3,43242786,99882801,2115903362,2087393889,129412314,351740319,525620532,633500727,45000030000,74901861,497784345,571617036,307785785,501637125,-44920571057,-45000000060,139662765],p [t,j,i,J,d,l,V,e,q,b,h,f,M,br,bs,bl,bm,b3] [3,43242786,99882801,2115903362,2087393889,129412314,351740319,525620532,633500727,45000030000,74901861,497784345,571617036,307785785,501637125,-29920571037,15000000020,139662765],p [t,j,i,J,d,l,V,e,q,b,h,f,M,bg,br,bs,dT,b3] [3,43242786,99882801,2115903362,2087393889,129412314,351740319,525620532,633500727,45000030000,74901861,497784345,571617036,79429003,307785785,501637125,44920571057,139662765]]
@[reducible] def c15:List FQ.C:=[p [w,c,o,d,l,V,e,q,b,h,f,M,D,bD,F,b7,ek,dt,bR] [60,51771960,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,336308184,259433148,11908440,17402700,75987903,28626000,75987903],p [w,c,o,d,l,V,e,q,b,h,f,M,D,bD,em,bT,b8,dv,bR] [60,51771960,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,336308184,259433148,75987903,11908440,17402700,28626000,75987903],p [w,c,o,d,l,V,e,q,b,h,f,M,D,bD,ep,bT,dw,bE,bR] [60,51771960,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,336308184,259433148,75987903,11908440,17402700,28626000,75987903],p [w,o,d,l,V,e,q,b,h,f,M,bg,bu,b7,eu,ev,dA,ew,bR] [60,818997240,326870988,155728736,187164652,83692830,127825770,70519560,14900820,118176420,116786960,51771960,129716574,10575237,11908440,6827463,388080144,28626000,75987903],p [w,c,j,o,l,e,q,b,h,f,dD,D,r,bn,b8,bj,z,dY,g7] [12,10354392,2381688,163799448,94953952,64473280,73299868,14103912,2980164,23635284,126164520,198010032,-126164520,23867357,3480540,5725200,70072176,126164520,108956996],p [t,c,J,d,l,V,e,q,b,h,f,M,D,bu,F,b7,ek,dt,bR] [2,30000000040,1205411718,1000941812,536109788,625147660,350413688,422333818,30000020000,49934574,331856230,381078024,1138736606,446883478,28828524,66588534,251556421,93108510,251556421],p [t,c,J,d,l,V,e,q,b,h,f,M,D,bu,em,bT,b8,dv,bR] [2,30000000040,1205411718,1000941812,536109788,625147660,350413688,422333818,30000020000,49934574,331856230,381078024,1138736606,446883478,251556421,28828524,66588534,93108510,251556421],p [t,c,J,d,l,V,e,q,b,h,f,M,D,bu,ep,bT,dw,bE,bR] [2,30000000040,1205411718,1000941812,536109788,625147660,350413688,422333818,30000020000,49934574,331856230,381078024,1138736606,446883478,251556421,28828524,66588534,93108510,251556421],p [t,J,d,l,V,e,q,b,h,f,M,bg,bu,b7,eu,ev,dA,ew,bR] [2,1205411718,1000941812,536109788,625147660,350413688,422333818,30000020000,49934574,331856230,381078024,30000000040,446883478,30077657,28828524,36510877,31138736646,93108510,251556421],p [t,c,j,i,l,g,b,dD,K,r,da,y,bd,x,bh,z,dl,hd,he] [8,120000000160,115314096,266354136,5844343760,287680520,120000080000,4615615436,19131693440,-3616923956,6655677544,22883721312,5659915893,372434040,199738296,7111282144,11271461188,4615615436,2267864408],p [t,c,j,i,J,d,g,b,b6,hD,r,y,bd,x,bh,bN,A,z,hE] [18,270000000360,259456716,599296806,73339079928,23042087549,647281170,270000180000,283483051,26657195722,27770319348,63404071554,4126749433,837976590,165928115,61377250840,29896536780,8629825498,26657195722],p [t,c,j,i,J,d,g,b,dD,r,y,x,b9,bh,A,z,bt,dY,dM] [1,15000000020,14414262,33294267,727542294,1768336785,35960065,15000010000,160972083,-36135648,364586085,46554255,228465168,24967287,1660918710,321944166,2334885970,160972083,283483051],p [t,c,j,i,J,d,g,b,b6,dD,D,r,x,b9,A,z,bt,dY,e9] [1,15000000020,14414262,33294267,627673146,994350888,35960065,15000010000,24967287,260841231,34890507,-235873944,46554255,178530594,1660918710,239760806,1336194490,260841231,165928115]]
end _FC598_1
private theorem _k14:FQ.allOk 1 _FC598_1.c0=true:=by decide +kernel
private theorem _k15:FQ.allOk 2 _FC598_1.c1=true:=by decide +kernel
private theorem _k16:FQ.allOk 5 _FC598_1.c2=true:=by decide +kernel
private theorem _k17:FQ.allOk 6 _FC598_1.c3=true:=by decide +kernel
private theorem _k18:FQ.allOk 7 _FC598_1.c4=true:=by decide +kernel
private theorem _k19:FQ.allOk 8 _FC598_1.c5=true:=by decide +kernel
private theorem _k20:FQ.allOk 9 _FC598_1.c6=true:=by decide +kernel
private theorem _k21:FQ.allOk 10 _FC598_1.c7=true:=by decide +kernel
private theorem _k22:FQ.allOk 11 _FC598_1.c8=true:=by decide +kernel
private theorem _k23:FQ.allOk 15 _FC598_1.c9=true:=by decide +kernel
private theorem _k24:FQ.allOk 16 _FC598_1.c10=true:=by decide +kernel
private theorem _k25:FQ.allOk 16 _FC598_1.c11=true:=by decide +kernel
private theorem _k26:FQ.allOk 17 _FC598_1.c12=true:=by decide +kernel
private theorem _k27:FQ.allOk 17 _FC598_1.c13=true:=by decide +kernel
private theorem _k28:FQ.allOk 17 _FC598_1.c14=true:=by decide +kernel
private theorem _k29:FQ.allOk 18 _FC598_1.c15=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalP64At256x65_0:Rules53 .p 256 ⟨18324967,17589418,-16520460,4260859,9389746,-13650004,-3550398,0,862866,50,248347,1969607,-4526584,1175326,198474,290045,477100⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q5,q6,j3,o4⟩|⟨q5,q6,j3,o4,t1⟩|⟨q5,q6⟩|⟨q5,q6,j3⟩|⟨q5,q6⟩|⟨q5,q6,j3⟩|⟨q5,q6,j3⟩|⟨q5,q6⟩
  ·exact _P fun z=>FQ.f15 _k23 0 z h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz q5 q6 j3 o4
  ·exact _P fun z=>FQ.f15 _k23 1 z h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz q5 q6 j3 o4 t1
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exact _P fun z=>FQ.f8 _k19 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw q5 q0
   ·exact _P fun z=>FQ.f16 _k24 0 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.floor ez ezr erz hz.hw q5 q6 q9
   ·rcases h.zeros60 with ⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1,y1,j4⟩|⟨q2,j1,y1,j4⟩|⟨q2,j1,y1,j4⟩|⟨q2,j1,y1,j4⟩|⟨q2,j1,y1,j4⟩
    ·exact _P fun z=>FQ.f16 _k24 1 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz av ez ezr erz hz.hw q5 q6 q0 j1
    ·exact _P fun z=>FQ.f16 _k24 2 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr q5 q6 q0 j1
    ·exact _P fun z=>FQ.f16 _k24 3 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz q5 q6 q2 j4
    ·exact _P fun z=>FQ.f16 _k24 4 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz q5 q6 j4
    ·exact _P fun z=>FQ.f16 _k24 5 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 ut ue ezr erz q5 q6 y1 j4
    ·rcases step53 p (1179) with q1|q1
     ·rcases h.vCases with q3|⟨q3,j5,y2,y3,o2,o8⟩
      ·rcases h.neg hz with q4|⟨q4,j7⟩
       ·rcases step53 a (3) with q7|q7
        ·exact _P fun z=>FQ.f16 _k24 6 z h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut ez q5 q6 q2 j4 q1 q3 q4 q7
        ·exact _P fun z=>FQ.f16 _k24 7 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut erz q5 q6 q2 j4 q3 q7
       ·exact _P fun z=>FQ.f16 _k24 8 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 ut ue ez q5 q6 j4 q3 q4
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       exact _P fun z=>FQ.f16 _k24 9 z h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 q5 q6 j4 q1 q3 j5 o8 ve vr
     ·exact _P fun z=>FQ.f16 _k24 10 z h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz q5 q6 j4 q1
    ·exact _P fun z=>FQ.f16 _k24 11 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz q5 q6 j4
  ·exact _P fun z=>FQ.f16 _k24 12 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.pay.floor um rb ez ezr erz az hz.hw q5 q6 j3
  ·exact _P fun z=>FQ.f16 _k24 13 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor um rb ez ezr erz az hz.hw q5 q6
  ·exact _P fun z=>FQ.f15 _k23 2 z h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uk ez kwz q5 q6 j3
  ·exact _P fun z=>FQ.f15 _k23 3 z h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 ut uk ez kwz q5 q6 j3
  ·exact _P fun z=>FQ.f15 _k23 4 z h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uk ez kwz q5 q6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q5,q6⟩|⟨q5,q6,j3⟩|⟨q5,q6,j3⟩|⟨q5,q6⟩
  ·rcases hf with q0|q0
   ·exact _P fun z=>FQ.f16 _k24 14 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv uk cm hg q6 q0
   ·exact _P fun z=>FQ.f17 _k26 0 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg q5 q6 q0
  ·rcases hf with q0|q0
   ·exact _P fun z=>FQ.f16 _k24 15 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg q6 j3 q0
   ·exact _P fun z=>FQ.f17 _k26 1 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg q6 j3 q0
  ·rcases hf with q0|q0
   ·exact _P fun z=>FQ.f16 _k24 16 z h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg q5 q6 j3 q0
   ·rcases h.vCases with q2|⟨q2,j1,y1,j4,o5,y8⟩
    ·rcases h.bucket hg with q1|⟨q1,j9⟩|⟨q1,j9⟩|⟨q1,j9⟩
     ·rcases h.uCases with q3|⟨q3,j5,y2,y3,o2⟩
      ·rcases step53 k (128) with q4|q4
       ·exact _P fun z=>FQ.f16 _k24 17 z h.q.hc h.q.hX h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ef her q5 q6 j3 q2 q1 q3 q4
       ·exact _P fun z=>FQ.f16 _k24 18 z h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 her q5 q6 j3 q2 q1 q3 q4
      ·exact _P fun z=>FQ.f17 _k26 2 z h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um hg ef q5 q6 j3 q0 q2 j5 y2
     ·exact _P fun z=>FQ.f17 _k26 3 z h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av q5 q6 j3 q0 q1 j9
     ·exact _P fun z=>FQ.f17 _k26 4 z h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av q5 q6 j3 q0 q1 j9
     ·exact _P fun z=>FQ.f17 _k26 5 z h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av q5 q6 j3 q0 q1 j9
    ·rcases step53 r (257) with q1|q1
     ·exact _P fun z=>FQ.f5 _k16 0 hg q5 q0 j1 j4 q1
     ·rcases h.bucket hg with q3|⟨q3,j5⟩|⟨q3,j5⟩|⟨q3,j5⟩
      ·rcases splitGap53 h.q.hp (by decide) (128) with q4|q4
       ·exact _P fun z=>FQ.f2 _k15 0 h.q.he.2 q1 q4
       ·exact _P fun z=>FQ.f16 _k24 19 z h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 q5 q6 j3 q2 y8 q3 q4
      ·exact _P fun z=>FQ.f17 _k26 6 z h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 q5 q6 j3 q0 q2 j1 y8 q3 j5
      ·exact _P fun z=>FQ.f17 _k26 7 z h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 q5 q6 j3 q0 q2 j1 y8 q3 j5
      ·exact _P fun z=>FQ.f17 _k26 8 z h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 q5 q6 j3 q0 q2 j1 y8 q3 j5
  ·exact _P fun z=>FQ.f17 _k26 9 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw q5 q6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.pole.1;have t8:=h.pay.pos;have w0:=h.q.he.2;have w1:=h.q.hv.1;have w4:=h.q.hc;have w7:=h.q.hi;have m2:=h.cz;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact _P fun z=>FQ.f18 _k29 0 z w4 w0 w7 w1 h.q.ha m4 m5 m2 t8 t5 av hg hk hL hX wax0 wax1 q0
    ·exact _P fun z=>FQ.f17 _k26 10 z w4 w0 w7 m4 m5 m2 t8 t5 un uv hg hk hL hX wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact _P fun z=>FQ.f18 _k29 1 z w4 w0 w7 w1 h.q.ha m4 m5 m2 t8 t5 av hg hk wax0 wax1 wax2 wax3 q0
    ·exact _P fun z=>FQ.f17 _k26 11 z w4 w0 w7 m4 m5 m2 t8 t5 un uv hg hk wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact _P fun z=>FQ.f18 _k29 2 z w4 w0 w7 w1 h.q.ha m4 m5 m2 t8 t5 av hg hk wax0 wax1 wax2 wax3 q0
    ·exact _P fun z=>FQ.f17 _k26 12 z w4 w0 w7 m4 m5 m2 t8 t5 un uv hg hk wax0 wax1 wax2 wax3 q0
   ·rcases h.vCases with q0|⟨q0,q9,j6,y0,o3,t3⟩
    ·rcases step53 k (0) with q2|q2
     ·rcases h.uCases with q1|⟨q1,j9,y9,o0,o9⟩
      ·rcases step53 i (0) with q3|q3
       ·exact _P fun z=>FQ.f16 _k24 20 z w4 w1 m4 m5 m2 t8 t5 un ue hk g0x0 wax0 wax1 wax2 q2 q3
       ·exact _P fun z=>FQ.f16 _k24 21 z w4 w0 m4 m5 m2 t8 t5 re hs g0x0 wax0 wax1 wax2 q0 q1 q3
      ·exact _P fun z=>FQ.f16 _k24 22 z w4 w0 h.bi m2 t8 uk hk g0x0 wax0 wax1 wax2 q0 q2 q1 j9 o0
     ·exact _P fun z=>FQ.f16 _k24 23 z w4 w0 w7 h.bi m2 t8 t5 ue hk g0x0 wax0 wax1 wax2 q0 q2
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
     ·exact _P fun z=>FQ.f2 _k15 1 w0 vr q2
     ·exact _P fun z=>FQ.f16 _k24 24 z w4 w0 w7 m4 m5 m2 t8 t5 hs g0x0 wax0 wax1 wax2 q0 t3 q2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact _P fun z=>FQ.f18 _k29 3 z w0 w7 w1 h.q.ha m4 m5 m2 t8 t5 av cm hs hX lmu xmu g0x0 y q0
   ·exact _P fun z=>FQ.f17 _k26 13 z w0 w7 m4 m5 m2 t8 t5 ut ue cm hk rv lmu xmu g0x0 y q0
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
   ·exact _P fun z=>FQ.f8 _k19 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k19 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·rcases h.uCases with q0|⟨q0,q9,j6,y0,o3⟩
    ·rcases step53 r (255) with q2|q2
     ·exact _P fun z=>FQ.f8 _k19 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 q2
     ·rcases splitGap53 h.q.hp (by decide) (127) with q1|q1
      ·exact _P fun z=>FQ.f2 _k15 2 h.q.he.2 q2 q1
      ·exact _P fun z=>FQ.f7 _k18 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ie hw wax0 q1
    ·exact _P fun z=>FQ.f8 _k19 4 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 j6
   ·exact _P fun z=>FQ.f17 _k26 14 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·exact _P fun z=>FQ.f17 _k26 15 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (179) with q0|q0
    ·rcases step53 i (0) with q2|q2
     ·exact _P fun z=>FQ.f8 _k19 5 h.q.hv.1 h.q.ha h.b0 h.so hg high.eq wax0 q0 q2
     ·rcases step53 r (178) with q1|q1
      ·exact _P fun z=>FQ.f8 _k19 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 q1
      ·rcases h.uCases with q3|⟨q3,j5,y2,y3,o2⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
        ·rcases step53 k (165) with q7|q7
         ·exact _P fun z=>FQ.f6 _k17 0 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 q1 q7
         ·exact _P fun z=>FQ.f16 _k24 25 z h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 q2 q1 q3 q7
        ·exact _P fun z=>FQ.f9 _k20 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ya hg high.eq wax0 q0 q4
       ·exact _P fun z=>FQ.f8 _k19 7 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 q0 y2
    ·rcases h.vCases with q2|⟨q2,j1,y1,j4,o5,y8⟩
     ·rcases h.uCases with q1|⟨q1,j9,y9,o0,o9⟩
      ·rcases h.highCash64 high with ⟨q3,j5⟩|q3|⟨q3,j5,y2,y3⟩|⟨q3,j5,y2,y3⟩
       ·rcases splitGap53 h.q.hp (by decide) (89) with q4|q4
        ·exact _P fun z=>FQ.f2 _k15 3 h.q.he.2 q0 q4
        ·exact _P fun z=>FQ.f16 _k24 26 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 wax0 wax1 wax2 q2 q1 q3 q4
       ·rcases splitGap53 h.q.hp (by decide) (89) with q4|q4
        ·exact _P fun z=>FQ.f2 _k15 3 h.q.he.2 q0 q4
        ·exact _P fun z=>FQ.f17 _k26 16 z h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 q0 q2 q1 q3 q4
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
        ·exact _P fun z=>FQ.f2 _k15 4 ay j5 q4
        ·rcases step53 r (180) with q7|q7
         ·exact _P fun z=>FQ.f18 _k29 4 z h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ya hg high.eq wax0 wax1 wax2 q1 q4 q7
         ·exact _P fun z=>FQ.f16 _k24 27 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 q2 q1 q7
       ·exact _P fun z=>FQ.f17 _k26 17 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax1 wax2 q1 y2
      ·exact _P fun z=>FQ.f17 _k26 18 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 j9 y9
     ·rcases step53 r (180) with q1|q1
      ·exact _P fun z=>FQ.f5 _k16 1 hg high.eq wax0 j1 j4 q1
      ·exact _P fun z=>FQ.f17 _k26 19 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 q2 j1 y8 q1
   ·exact _P fun z=>FQ.f17 _k26 20 z h.q.hc h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j6,y0⟩|⟨q0,q9,j6,y0⟩|⟨q0,q9,j6,y0,o3⟩|⟨q0,q9,j6,y0,o3⟩
     ·exact _P fun z=>FQ.f17 _k26 21 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 wax1 q9
     ·rcases splitGap53 h.q.hp (by decide) (84) with q2|q2
      ·exact _P fun z=>FQ.f6 _k17 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm q2
      ·rcases h.vCases with q1|⟨q1,j9,y9,o0,o9,t0⟩
       ·rcases step53 k (277) with q3|q3
        ·rcases step53 b (0) with q4|q4
         ·rcases step53 i (0) with q7|q7
          ·exact _P fun z=>FQ.f7 _k18 1 h.q.ha lm high.eq g0x0 wax0 q9 q3 q7
          ·exact _P fun z=>FQ.f17 _k26 22 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz ut high.eq g0x0 wax0 wax1 q0 q9 y0 q2 q1 q4 q7
         ·exact _P fun z=>FQ.f17 _k26 23 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 q0 q9 y0 q2 q1 q4
        ·exact _P fun z=>FQ.f17 _k26 24 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax1 q0 j6 y0 q1 q3
       ·exact _P fun z=>FQ.f17 _k26 25 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 y0 q1 j9 t0
     ·rcases h.vCases with q2|⟨q2,j1,y1,j4,o5,y8⟩
      ·rcases step53 k (277) with q1|q1
       ·exact _P fun z=>FQ.f8 _k19 8 h.q.he.2 lm high.eq g0x0 wax0 q9 q2 q1
       ·exact _P fun z=>FQ.f17 _k26 26 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax1 eq7 q0 y0 q2 q1
      ·exact _P fun z=>FQ.f6 _k17 2 h.q.he.2 h.q.hi high.w2 j6 q2 j1
     ·exact _P fun z=>FQ.f17 _k26 27 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 q0 q9 j6 y0
     ·exact _P fun z=>FQ.f17 _k26 27 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 q0 q9 j6 y0
    ·exact _P fun z=>FQ.f17 _k26 28 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q0|⟨q0,q9⟩|q0
   ·exact _P fun z=>FQ.f17 _k26 29 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y q0
   ·exact _P fun z=>FQ.f17 _k26 30 z h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y q0 q9
   ·exact _P fun z=>FQ.f17 _k26 31 z h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q0|⟨q0,q9,j6⟩|q0
   ·exact _P fun z=>FQ.f17 _k27 0 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y q0
   ·rcases splitGap53 h.q.hp (by decide) (255) with q2|q2
    ·exact _P fun z=>FQ.f6 _k17 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 q2
    ·rcases h.vCases with q1|⟨q1,j9,y9,o0,o9,t0⟩
     ·rcases h.uCases with q3|⟨q3,j5,y2,y3,o2⟩
      ·rcases h.highCash64 high with ⟨q4,j7⟩|q4|⟨q4,j7,y5,y4⟩|⟨q4,j7,y5,y4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
        ·exact _P fun z=>FQ.f2 _k15 5 q3 q4 q7
        ·exact _P fun z=>FQ.f16 _k24 28 z h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 g0x1 y q0 q9 j6 q2 q1 q3 q7
       ·rcases h.mains60 high with ⟨q7,y6⟩|⟨q7,y6,o1,o6⟩|⟨q7,y6,o1,o6⟩|⟨q7,y6,o1,o6,t2⟩|⟨q7,y6,o1,o6,t2⟩
        ·exact _P fun z=>FQ.f17 _k27 1 z h.q.hi h.b0 h.so h.cz h.pay.pos high.eq g0x0 g0x1 y q0 q9 j6 q2 q1 q3 q4 q7
        ·rcases step53 r (512) with q8|q8
         ·exact _P fun z=>FQ.f16 _k24 29 z h.q.hi h.q.hv.1 h.bi h.cz h.pay.pos h.pay.pole.1 high.w2 g0x0 g0x1 y q0 q9 j6 q2 q3 q8
         ·exact _P fun z=>FQ.f17 _k27 2 z h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y q0 q9 j6 q1 q3 q4 q8
        ·rcases step53 w (1024) with q8|q8
         ·exact _P fun z=>FQ.f17 _k27 3 z h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y q0 q9 j6 q2 q1 q3 o1 q8
         ·exact _P fun z=>FQ.f9 _k20 1 h.q.hv.1 h.b0 h.so high.eq g0x0 q0 q2 q4 y6 q8
        ·exact _P fun z=>FQ.f7 _k18 2 h.q.hv.1 ie lm high.eq q4 y6
        ·exact _P fun z=>FQ.f7 _k18 2 h.q.hv.1 ie lm high.eq q4 y6
       ·exact _P fun z=>FQ.f17 _k27 4 z h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y q0 q9 j6 q1 q3 j7 y5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·exact _P fun z=>FQ.f2 _k15 4 ay j7 q7
        ·rcases step53 k (512) with q8|q8
         ·rcases step53 i (0) with j0|j0
          ·exact _P fun z=>FQ.f8 _k19 9 h.q.hv.1 h.b0 h.so high.eq g0x0 q0 j7 q8 j0
          ·exact _P fun z=>FQ.f16 _k24 30 z h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 g0x1 y q0 q9 j6 q2 q1 q3 j0
         ·exact _P fun z=>FQ.f17 _k27 5 z h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y q0 q9 j6 q1 q3 j7 q8
      ·rcases splitGap53 h.q.hp (by decide) (256) with q4|q4
       ·exact _P fun z=>FQ.f6 _k17 4 h.q.he.2 h.q.hv.1 h.q.hv.2 lm g0x0 y2 q4
       ·exact _P fun z=>FQ.f16 _k24 31 z h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um g0x0 g0x1 y q0 q9 j6 q1 j5 q4
     ·rcases splitGap53 h.q.hp (by decide) (256) with q3|q3
      ·exact _P fun z=>FQ.f7 _k18 3 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 q1 j9 q3
      ·exact _P fun z=>FQ.f17 _k27 6 z h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 g0x1 y q0 q9 j6 q1 j9 t0 q3
   ·exact _P fun z=>FQ.f17 _k27 7 z h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k27 8 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av cm lm la high.eq high.w2 g0x1 y
theorem cLocalP64At256x65_1:Rules53 .p 256 ⟨1804296850,1768336785,-1660918710,422333818,949996320,-1372323118,-378379284,0,15000000020,1975028977,24967287,165928115,-436857381,15000010000,14414262,33294267,46554255⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q5,q6,j3,o4⟩|⟨q5,q6,j3,o4,t1⟩|⟨q5,q6⟩|⟨q5,q6,j3⟩|⟨q5,q6⟩|⟨q5,q6,j3⟩|⟨q5,q6,j3⟩|⟨q5,q6⟩
  ·exact _P fun z=>FQ.f15 _k23 5 z h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz q5 q6 j3 o4
  ·exact _P fun z=>FQ.f15 _k23 6 z h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz q5 q6 j3 o4 t1
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exact _P fun z=>FQ.f8 _k19 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw q5 q0
   ·exact _P fun z=>FQ.f16 _k25 0 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor ezr erz az q5 q6 q9
   ·rcases h.zeros60 with ⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1,y1,j4⟩|⟨q2,j1,y1,j4⟩|⟨q2,j1,y1,j4⟩|⟨q2,j1,y1,j4⟩|⟨q2,j1,y1,j4⟩
    ·exact _P fun z=>FQ.f16 _k25 1 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz re ez ezr erz az hz.hw q5 q6 q0 j1
    ·exact _P fun z=>FQ.f16 _k25 2 z h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ez ezr q5 q6 q0 j1
    ·exact _P fun z=>FQ.f16 _k25 3 z h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit ut ezr erz hz.hw q5 q6 q2 j4
    ·exact _P fun z=>FQ.f17 _k27 9 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.oddLimit un ay ez ezr erz q5 q6 j4
    ·exact _P fun z=>FQ.f16 _k25 4 z h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ezr erz az q5 q6 y1 j4
    ·rcases step53 p (1179) with q1|q1
     ·rcases h.vCases with q3|⟨q3,j5,y2,y3,o2,o8⟩
      ·rcases h.neg hz with q4|⟨q4,j7⟩
       ·rcases step53 a (3) with q7|q7
        ·exact _P fun z=>FQ.f16 _k25 5 z h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut ez q5 q6 q2 j4 q1 q3 q4 q7
        ·exact _P fun z=>FQ.f16 _k25 6 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut erz q5 q6 q2 j4 q3 q7
       ·exact _P fun z=>FQ.f16 _k25 7 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 ut ue ez q5 q6 j4 q3 q4
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       exact _P fun z=>FQ.f16 _k25 8 z h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 q5 q6 j4 q1 q3 j5 o8 ve vr
     ·exact _P fun z=>FQ.f16 _k25 9 z h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz q5 q6 j4 q1
    ·exact _P fun z=>FQ.f16 _k25 10 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz q5 q6 j4
  ·exact _P fun z=>FQ.f16 _k25 11 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.pay.floor um rb ez ezr erz az hz.hw q5 q6 j3
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exact _P fun z=>FQ.f8 _k19 10 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw q5 q0
   ·exact _P fun z=>FQ.f16 _k25 12 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor re ez ezr erz az hz.hw q5 q6 q9
   ·exact _P fun z=>FQ.f16 _k25 13 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.pole.1 re ez ezr erz az hz.hw q5 q6 q0
  ·exact _P fun z=>FQ.f15 _k23 7 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz q5 q6 j3
  ·exact _P fun z=>FQ.f15 _k23 8 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk ez kwz q5 q6 j3
  ·exact _P fun z=>FQ.f15 _k23 9 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz q5 q6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q5,q6⟩|⟨q5,q6,j3⟩|⟨q5,q6,j3⟩|⟨q5,q6⟩
  ·rcases hf with q0|q0
   ·exact _P fun z=>FQ.f16 _k25 14 z h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv uk cm hg ie q6 q0
   ·exact _P fun z=>FQ.f17 _k27 10 z h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg q5 q6 q0
  ·exact _P fun z=>FQ.f16 _k25 15 z h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr q6 j3
  ·rcases hf with q0|q0
   ·exact _P fun z=>FQ.f16 _k25 16 z h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie q5 q6 j3 q0
   ·exact _P fun z=>FQ.f17 _k27 11 z h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg gr q5 q6 j3 q0
  ·exact _P fun z=>FQ.f17 _k27 12 z h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm hg ie her hw q5 q6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.pole.1;have t8:=h.pay.pos;have t9:=h.q.he.1;have w1:=h.q.hv.1;have w4:=h.q.hc;have w7:=h.q.hi;have m2:=h.cz;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact _P fun z=>FQ.f18 _k29 5 z w4 t9 w7 w1 h.q.ha m4 m5 m2 t8 t5 av hg hs hL hX wax0 wax1 q0
    ·exact _P fun z=>FQ.f17 _k27 13 z w4 t9 w7 m4 m5 m2 t8 ut uv hg ie hs hL hX wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact _P fun z=>FQ.f18 _k29 6 z w4 t9 w7 w1 h.q.ha m4 m5 m2 t8 t5 av hg hs wax0 wax1 wax2 wax3 q0
    ·exact _P fun z=>FQ.f17 _k27 14 z w4 t9 w7 m4 m5 m2 t8 ut uv hg ie hs wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact _P fun z=>FQ.f18 _k29 7 z w4 t9 w7 w1 h.q.ha m4 m5 m2 t8 t5 av hg hs wax0 wax1 wax2 wax3 q0
    ·exact _P fun z=>FQ.f17 _k27 15 z w4 t9 w7 m4 m5 m2 t8 ut uv hg ie hs wax0 wax1 wax2 wax3 q0
   ·exact _P fun z=>FQ.f16 _k25 17 z w4 t9 w7 m4 m5 m2 t8 t5 un ur hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact _P fun z=>FQ.f18 _k29 8 z t9 w7 w1 h.q.ha m4 m5 m2 t8 t5 av cm hs hX lmu xmu g0x0 y q0
   ·exact _P fun z=>FQ.f17 _k27 16 z t9 w7 h.bi m2 t8 t5 uk ur cm ie hs rv lmu xmu g0x0 y q0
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
   ·exact _P fun z=>FQ.f8 _k19 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k19 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact _P fun z=>FQ.f17 _k27 17 z h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·exact _P fun z=>FQ.f17 _k27 18 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1
   ·rcases splitGap53 h.q.hp (by decide) (102) with q0|q0
    ·rcases step53 r (204) with q2|q2
     ·exact _P fun z=>FQ.f8 _k19 11 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 q2
     ·exact _P fun z=>FQ.f17 _k27 19 z h.q.hc h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 wax3 q0 q2
    ·rcases h.uCases with q2|⟨q2,j1,y1,j4,o5⟩
     ·exact _P fun z=>FQ.f16 _k25 18 z h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 wax3 q0 q2
     ·exact _P fun z=>FQ.f17 _k27 20 z h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 wax3 j1 y1
   ·rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
    ·rcases step53 k (165) with q2|q2
     ·exact _P fun z=>FQ.f8 _k19 12 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 q2
     ·exact _P fun z=>FQ.f17 _k27 21 z h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax2 q0 q2
    ·rcases h.uCases with q2|⟨q2,j1,y1,j4,o5⟩
     ·rcases h.highCash64 high with ⟨q1,j9⟩|q1|⟨q1,j9,y9,o0⟩|⟨q1,j9,y9,o0⟩
      ·exact _P fun z=>FQ.f16 _k25 19 z h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ie g0x0 wax0 wax1 wax2 q0 q2 q1
      ·exact _P fun z=>FQ.f17 _k27 22 z h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 q0 q2 q1
      ·exact _P fun z=>FQ.f17 _k27 23 z h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 q2 j9
      ·exact _P fun z=>FQ.f17 _k27 24 z h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg ie high.eq wax0 wax1 wax2 q2 y9
     ·exact _P fun z=>FQ.f17 _k27 25 z h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 j1 y1
   ·exact _P fun z=>FQ.f17 _k27 26 z h.q.hc h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j6,y0⟩|⟨q0,q9,j6,y0⟩|⟨q0,q9,j6,y0,o3⟩|⟨q0,q9,j6,y0,o3⟩
     ·rcases step53 T (191) with q2|q2
      ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
       ·rcases step53 r (170) with q3|q3
        ·exact _P fun z=>FQ.f6 _k17 5 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm q3
        ·rcases h.vCases with q4|⟨q4,j7,y5,y4,o7,t4⟩
         ·rcases h.uCases with q7|⟨q7,y6,o1,o6,t2⟩
          ·rcases step53 p (793) with q8|q8
           ·exact _P fun z=>FQ.f11 _k22 0 h.q.hv.1 h.q.hv.2 un ie lm high.eq g0x0 wax0 q9 q2 q1 q8
           ·rcases step53 k (276) with j0|j0
            ·exact _P fun z=>FQ.f8 _k19 13 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 j0
            ·rcases step53 b (0) with j2|j2
             ·rcases step53 i (0) with j8|j8
              ·rcases step53 p (848) with d10x0|d10x0
               ·exact _P fun z=>FQ.f10 _k21 0 un lm high.eq g0x0 wax0 q9 q2 q1 q3 j8 d10x0
               ·rcases step53 k (277) with d11x0|d11x0
                ·exact _P fun z=>FQ.f7 _k18 4 lm high.eq g0x0 wax0 q1 q3 j8 d11x0
                ·exact _P fun z=>FQ.f17 _k27 27 z h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.cz g0x0 wax1 eq7 q9 q2 q1 q3 q4 q7 j2 d11x0
              ·exact _P fun z=>FQ.f17 _k27 28 z h.q.hc h.q.hL h.q.hX h.cz ie high.eq g0x0 wax1 eq7 q9 q2 q3 q4 q7 j0 j2 j8
             ·exact _P fun z=>FQ.f17 _k27 29 z h.q.hc h.q.hL h.q.hX h.bi h.cz high.eq g0x0 wax1 eq7 q9 q2 q1 q3 q4 q7 j0 j2
          ·exact _P fun z=>FQ.f6 _k17 6 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm q1 o1
         ·exact _P fun z=>FQ.f1 _k14 0 q0 o7
       ·rcases h.uCases with q3|⟨q3,j5,y2,y3,o2⟩
        ·rcases h.vCases with q4|⟨q4,j7,y5,y4,o7,t4⟩
         ·rcases step53 p (816) with q7|q7
          ·rcases splitGap53 h.modT (by decide) (47) with q8|q8
           ·exact _P fun z=>FQ.f11 _k22 1 h.q.hv.1 h.q.hv.2 ie high.eq high.w5 g0x0 wax0 q9 q1 q3 q7 q8
           ·exact _P fun z=>FQ.f2 _k15 6 un q2 q8
          ·rcases step53 k (277) with q8|q8
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j0|j0
            ·exact _P fun z=>FQ.f9 _k20 2 h.q.hv.1 ay ie lm high.eq g0x0 wax0 q1 q8 j0
            ·rcases splitGap53 h.modT (by decide) (47) with j2|j2
             ·exact _P fun z=>FQ.f18 _k29 9 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz ya ie high.eq high.w5 g0x0 wax0 wax1 q9 q3 q8 j0 j2
             ·exact _P fun z=>FQ.f2 _k15 6 un q2 j2
           ·exact _P fun z=>FQ.f17 _k27 30 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz high.eq g0x0 wax1 eq7 q9 q2 q1 q3 q4 q8
         ·exact _P fun z=>FQ.f1 _k14 0 q0 o7
        ·rcases step53 p (823) with q4|q4
         ·rcases step53 k (277) with q7|q7
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
           ·exact _P fun z=>FQ.f9 _k20 2 h.q.hv.1 ay ie lm high.eq g0x0 wax0 q1 q7 q8
           ·rcases step53 r (172) with j0|j0
            ·exact _P fun z=>FQ.f7 _k18 5 h.q.hv.1 ya hg ie lm q1 q8 j0
            ·rcases step53 e (0) with j2|j2
             ·exact _P fun z=>FQ.f7 _k18 6 h.q.hv.1 ie high.w5 g0x0 wax0 q7 j0 j2
             ·exact _P fun z=>FQ.f17 _k27 31 z h.q.hc h.q.hL h.q.hX h.bi h.cz uv ie high.eq high.w5 g0x0 wax0 wax1 q9 q2 q3 j0 j2
          ·exact _P fun z=>FQ.f17 _k28 0 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz uv high.eq g0x0 wax1 eq7 q9 q2 q3 q4 q7
         ·rcases step53 k (277) with q7|q7
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
           ·exact _P fun z=>FQ.f9 _k20 2 h.q.hv.1 ay ie lm high.eq g0x0 wax0 q1 q7 q8
           ·rcases step53 r (172) with j0|j0
            ·exact _P fun z=>FQ.f7 _k18 5 h.q.hv.1 ya hg ie lm q1 q8 j0
            ·exact _P fun z=>FQ.f17 _k28 1 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz um ie high.eq high.w5 g0x0 wax0 wax1 q9 q4 q7 j0
          ·exact _P fun z=>FQ.f17 _k28 2 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz uv high.eq g0x0 wax1 eq7 q9 q2 q3 y2 q7
      ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
       ·rcases step53 r (170) with q3|q3
        ·exact _P fun z=>FQ.f6 _k17 5 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm q3
        ·rcases h.vCases with q4|⟨q4,j7,y5,y4,o7,t4⟩
         ·rcases h.uCases with q7|⟨q7,y6,o1,o6,t2⟩
          ·rcases step53 k (276) with q8|q8
           ·exact _P fun z=>FQ.f8 _k19 13 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 q8
           ·rcases step53 p (795) with j0|j0
            ·rcases step53 b (0) with j2|j2
             ·rcases step53 i (0) with j8|j8
              ·exact _P fun z=>FQ.f8 _k19 14 h.pay.floor high.eq high.w5 g0x0 eq7 q1 q8 j0 j8
              ·rcases step53 T (192) with d10x0|d10x0
               ·exact _P fun z=>FQ.f17 _k28 3 z h.q.hc h.q.hL h.q.hX h.cz ie high.eq g0x0 wax1 eq7 q9 q3 q4 q7 q8 j2 j8 d10x0
               ·rcases splitGap53 h.modT (by decide) (48) with d11x0|d11x0
                ·exact _P fun z=>FQ.f2 _k15 7 q7 d10x0 d11x0
                ·exact _P fun z=>FQ.f17 _k28 4 z h.q.hc h.q.hL h.q.hX h.cz h.pay.floor ie high.eq g0x0 wax1 eq7 q3 q4 q7 q8 j2 j8 d11x0
             ·rcases step53 T (192) with j8|j8
              ·exact _P fun z=>FQ.f17 _k28 5 z h.q.hc h.q.hL h.q.hX h.bi h.cz high.eq g0x0 wax1 eq7 q9 q1 q3 q4 q7 q8 j2 j8
              ·rcases splitGap53 h.modT (by decide) (48) with d10x0|d10x0
               ·exact _P fun z=>FQ.f2 _k15 7 q7 j8 d10x0
               ·exact _P fun z=>FQ.f17 _k28 6 z h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.floor high.eq g0x0 wax1 eq7 q1 q3 q4 q7 q8 j2 d10x0
            ·rcases step53 b (0) with j2|j2
             ·rcases step53 i (0) with j8|j8
              ·rcases step53 T (192) with d10x0|d10x0
               ·rcases step53 p (830) with d11x0|d11x0
                ·exact _P fun z=>FQ.f10 _k21 1 un lm high.eq g0x0 wax0 q9 q1 q3 j8 d10x0 d11x0
                ·rcases step53 k (277) with d12x0|d12x0
                 ·exact _P fun z=>FQ.f7 _k18 4 lm high.eq g0x0 wax0 q1 q3 j8 d12x0
                 ·exact _P fun z=>FQ.f17 _k28 7 z h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.cz g0x0 wax1 eq7 q9 q1 q3 q4 q7 j2 d10x0 d12x0
               ·rcases step53 k (277) with d11x0|d11x0
                ·exact _P fun z=>FQ.f7 _k18 4 lm high.eq g0x0 wax0 q1 q3 j8 d11x0
                ·exact _P fun z=>FQ.f17 _k28 8 z h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.cz h.pay.floor g0x0 wax1 eq7 q9 q1 q3 q4 q7 j2 d11x0
              ·exact _P fun z=>FQ.f16 _k25 20 z h.q.hc h.q.hL h.q.hX h.cz ie g0x0 wax1 eq7 q2 q3 q4 q7 q8 j0 j2 j8
             ·exact _P fun z=>FQ.f16 _k25 21 z h.q.hc h.q.hL h.q.hX h.bi h.cz g0x0 wax1 eq7 q2 q1 q3 q4 q7 q8 j0 j2
          ·exact _P fun z=>FQ.f6 _k17 6 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm q1 o1
         ·exact _P fun z=>FQ.f1 _k14 1 q2 o7
       ·rcases h.vCases with q3|⟨q3,j5,y2,y3,o2,o8⟩
        ·rcases h.uCases with q4|⟨q4,j7,y5,y4,o7⟩
         ·rcases step53 p (816) with q7|q7
          ·rcases step53 k (277) with q8|q8
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j0|j0
            ·exact _P fun z=>FQ.f9 _k20 2 h.q.hv.1 ay ie lm high.eq g0x0 wax0 q1 q8 j0
            ·rcases step53 r (172) with j2|j2
             ·exact _P fun z=>FQ.f7 _k18 5 h.q.hv.1 ya hg ie lm q1 j0 j2
             ·exact _P fun z=>FQ.f17 _k28 9 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 q2 q4 q8 j2
           ·exact _P fun z=>FQ.f17 _k28 10 z h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.floor ie high.eq g0x0 wax1 eq7 q9 q1 q3 q4 q7 q8
          ·rcases step53 k (277) with q8|q8
           ·exact _P fun z=>FQ.f16 _k25 22 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz ie high.w5 g0x0 wax0 wax1 q2 q1 q4 q7 q8
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
            ·exact _P fun z=>FQ.f18 _k29 10 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ay high.eq g0x0 wax0 wax1 q9 q1 q3 q4 j0
            ·rcases step53 T (192) with j2|j2
             ·exact _P fun z=>FQ.f18 _k29 11 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ya high.eq g0x0 wax1 eq7 q9 q3 q4 q8 j0 j2
             ·rcases splitGap53 h.modT (by decide) (48) with j8|j8
              ·exact _P fun z=>FQ.f2 _k15 7 q4 j2 j8
              ·exact _P fun z=>FQ.f18 _k29 12 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ya hg high.eq wax1 eq7 q3 q4 q8 j0 j8
         ·rcases splitGap53 h.modT (by decide) (47) with q7|q7
          ·exact _P fun z=>FQ.f2 _k15 8 um q2 q7
          ·rcases step53 k (277) with q8|q8
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j0|j0
            ·exact _P fun z=>FQ.f9 _k20 2 h.q.hv.1 ay ie lm high.eq g0x0 wax0 q1 q8 j0
            ·rcases step53 r (172) with j2|j2
             ·exact _P fun z=>FQ.f7 _k18 5 h.q.hv.1 ya hg ie lm q1 j0 j2
             ·exact _P fun z=>FQ.f17 _k28 11 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 q7 q8 j2
           ·rcases step53 r (172) with j0|j0
            ·exact _P fun z=>FQ.f5 _k16 2 hg high.eq eq7 y5 q8 j0
            ·exact _P fun z=>FQ.f17 _k28 12 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor um high.eq g0x0 wax1 eq7 q3 q7 q8 j0
        ·exact _P fun z=>FQ.f1 _k14 1 q2 o2
     ·rcases splitGap53 h.q.hp (by decide) (85) with q2|q2
      ·rcases step53 r (170) with q1|q1
       ·exact _P fun z=>FQ.f7 _k18 7 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq q9 q1
       ·rcases h.vCases with q3|⟨q3,j5,y2,y3,o2,o8⟩
        ·exact _P fun z=>FQ.f17 _k28 13 z h.q.hc h.q.hL h.q.hX h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 q0 j6 y0 q2 q1 q3
        ·exact _P fun z=>FQ.f7 _k18 8 h.q.he.2 h.q.hv.2 hg high.eq high.w2 q2 q3 j5
      ·rcases h.vCases with q1|⟨q1,j9,y9,o0,o9,t0⟩
       ·rcases h.highCash64 high with ⟨q3,j5⟩|q3|⟨q3,j5,y2,y3⟩|⟨q3,j5,y2,y3⟩
        ·exact _P fun z=>FQ.f1 _k14 2 q0 q3
        ·exact _P fun z=>FQ.f17 _k28 14 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 q0 y0 q2 q1 q3
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
         ·exact _P fun z=>FQ.f2 _k15 4 ay j5 q4
         ·rcases step53 p (2109) with q7|q7
          ·exact _P fun z=>FQ.f17 _k28 15 z h.q.hc h.q.hL h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 q0 q9 q2 q1 y3 q7
          ·exact _P fun z=>FQ.f17 _k28 16 z h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 q0 q9 q2 q1 j5 q7
        ·exact _P fun z=>FQ.f17 _k28 17 z h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 q0 q9 q2 q1 y2 y3
       ·exact _P fun z=>FQ.f17 _k28 18 z h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 y0 q2 q1 j9 t0
     ·rcases h.vCases with q2|⟨q2,j1,y1,j4,o5,y8⟩
      ·rcases step53 k (277) with q1|q1
       ·exact _P fun z=>FQ.f8 _k19 8 h.q.he.2 lm high.eq g0x0 wax0 q9 q2 q1
       ·exact _P fun z=>FQ.f17 _k28 19 z h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax1 eq7 q0 j6 y0 q2 q1
      ·exact _P fun z=>FQ.f6 _k17 2 h.q.he.2 h.q.hi high.w2 j6 q2 j1
     ·exact _P fun z=>FQ.f17 _k28 20 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 q0 q9 y0
     ·exact _P fun z=>FQ.f17 _k28 20 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 q0 q9 y0
    ·exact _P fun z=>FQ.f17 _k28 21 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k28 22 z h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k28 23 z h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k28 24 z h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm lm high.w2 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalP64At256x65

section UnitLocalP64At512x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalP64At512x65_0:Rules53 .p 512 ⟨17961176,17710747,-16635241,4261056,9484000,-13744456,-3583826,0,886355,50,250064,1678883,-4550753,1114547,181469,345476,464750⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q5,q6,j3,o4⟩|⟨q5,q6,j3,o4,t1⟩|⟨q5,q6⟩|⟨q5,q6,j3⟩|⟨q5,q6⟩|⟨q5,q6,j3⟩|⟨q5,q6,j3⟩|⟨q5,q6⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,q5,q6,j3,o4]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,q5,q6,j3,o4,t1]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q5,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ez,ezr,erz,q5,q6,q9]
   ·rcases h.zeros60 with ⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1,y1,j4⟩|⟨q2,j1,y1,j4⟩|⟨q2,j1,y1,j4⟩|⟨q2,j1,y1,j4⟩|⟨q2,j1,y1,j4⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,av,ezr,erz,q5,q6,q0,j1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q5,q6,q0,j1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,q5,q6,q2,j4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q5,q6,j4]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,ezr,erz,q5,q6,q2,y1,j4]
    ·rcases step53 p (2459) with q1|q1
     ·rcases h.vCases with q3|⟨q3,j5,y2,y3,o2,o8⟩
      ·rcases h.neg hz with q4|⟨q4,j7⟩
       ·rcases step53 a (3) with q7|q7
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,ut,ez,q5,q6,q2,j4,q1,q3,q4,q7]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,erz,q5,q6,q2,j4,q3,q7]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,ez,q5,q6,j4,q3,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q5,q6,j4,q1,q3,j5,o8,ve,vr]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q5,q6,j4,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q5,q6,j4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,um,rb,ez,ezr,erz,az,q5,q6,j3]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q5,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,q5,q6,q9]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,av,ez,ezr,erz,q5,q6,q0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,q5,q6,j3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,ez,kz,kwz,q5,q6,j3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,q5,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q5,q6⟩|⟨q5,q6,j3⟩|⟨q5,q6,j3⟩|⟨q5,q6⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,cm,hg,ie,q6,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,q5,q6,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,q6,j3]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,q5,q6,j3,q0]
   ·rcases h.vCases with q2|⟨q2,j1,y1,j4,o5,y8⟩
    ·rcases h.bucket hg with q1|⟨q1,j9⟩|⟨q1,j9⟩|⟨q1,j9⟩
     ·rcases h.uCases with q3|⟨q3,j5,y2,y3,o2⟩
      ·rcases step53 k (256) with q4|q4
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ef,her,q5,q6,j3,q1,q3,q4]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,her,q5,q6,j3,q2,q1,q3,q4]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,um,hg,ef,q5,q6,j3,q0,q2,j5,y2]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,q5,q6,j3,q0,q1,j9]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,q5,q6,j3,q0,q1,j9]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,q5,q6,j3,q0,q1,j9]
    ·rcases step53 r (513) with q1|q1
     ·linarith only[hg,q5,q0,j1,j4,q1]
     ·rcases h.bucket hg with q3|⟨q3,j5⟩|⟨q3,j5⟩|⟨q3,j5⟩
      ·rcases splitGap53 h.q.hp (by decide) (256) with q4|q4
       ·linarith only[h.q.he.2,q1,q4]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,q5,q6,j3,q2,y8,q3,q4]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,q5,q6,j3,q0,q2,j1,y8,q3,j5]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,q5,q6,j3,q0,q2,j1,y8,q3,j5]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,q5,q6,j3,q0,q2,j1,y8,q3,j5]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q5,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.pole.1;have t8:=h.pay.pos;have w0:=h.q.he.2;have w1:=h.q.hv.1;have w4:=h.q.hc;have w7:=h.q.hi;have m2:=h.cz;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[w4,w0,w7,w1,h.q.ha,m4,m5,m2,t8,t5,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[w4,w0,w7,m4,m5,m2,t8,ut,uv,hg,ie,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[w4,w0,w7,w1,h.q.ha,m4,m5,m2,t8,t5,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[w4,w0,w7,m4,m5,m2,t8,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[w4,w0,w7,w1,h.q.ha,m4,m5,m2,t8,t5,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[w4,w0,w7,m4,m5,m2,t8,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q9,j6,y0,o3,t3⟩
    ·rcases step53 w (0) with q2|q2
     ·linarith only[w4,w7,h.bi,m2,t8,t5,un,uk,ue,hk,g0x0,wax0,wax1,wax2,q0,q2]
     ·rcases h.uCases with q1|⟨q1,j9,y9,o0,o9⟩
      ·rcases step53 i (0) with q3|q3
       ·rcases step53 k (0) with q4|q4
        ·linarith only[w1,m4,m5,q2,q3,q4]
        ·linarith only[w4,w0,w7,h.bi,m2,t8,t5,hk,g0x0,wax0,wax1,wax2,q0,q2,q1,q4]
       ·linarith only[w4,w0,m4,m5,m2,t8,t5,re,hk,g0x0,wax0,wax1,wax2,q0,q1,q3]
      ·linarith only[w4,w0,w7,h.bi,m2,t8,uk,ur,hk,g0x0,wax0,wax1,wax2,q0,q1,j9]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
     ·linarith only[w0,vr,q2]
     ·linarith only[w4,w0,w7,m4,m5,m2,t8,t5,hs,g0x0,wax0,wax1,wax2,q0,t3,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[w0,w7,w1,h.q.ha,m4,m5,m2,t8,t5,av,cm,hs,hL,lmu,xmu,g0x0,y,q0]
   ·linarith only[w0,w7,m4,m5,m2,t8,ut,uv,ue,cm,hs,rv,lmu,xmu,g0x0,y,q0]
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
   ·rcases h.uCases with q0|⟨q0,q9,j6,y0,o3⟩
    ·rcases step53 r (511) with q2|q2
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q2]
     ·rcases splitGap53 h.q.hp (by decide) (255) with q1|q1
      ·linarith only[h.q.he.2,q2,q1]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,hw,wax0,q1]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,j6]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1]
   ·rcases h.uCases with q0|⟨q0,q9,j6,y0,o3⟩
    ·rcases splitGap53 h.q.hp (by decide) (204) with q2|q2
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,wax3,q0,q2]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,g0x0,wax0,wax1,wax2,wax3,q2]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,wax3,q9,j6]
   ·rcases h.uCases with q0|⟨q0,q9,j6,y0,o3⟩
    ·rcases step53 r (358) with q2|q2
     ·rcases splitGap53 h.q.hp (by decide) (178) with q1|q1
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,q2,q1]
     ·rcases h.vCases with q1|⟨q1,j9,y9,o0,o9,t0⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,q0,q2,q1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,q0,q1,j9]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,q9,j6]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j6,y0⟩|⟨q0,q9,j6,y0⟩|⟨q0,q9,j6,y0,o3⟩|⟨q0,q9,j6,y0,o3⟩
     ·rcases h.vCases with q2|⟨q2,j1,y1,j4,o5,y8⟩
      ·rcases splitGap53 h.modT (by decide) (95) with q1|q1
       ·rcases h.uCases with q3|⟨q3,j5,y2,y3,o2⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,lm,high.eq,high.w2,g0x0,wax0,wax1,q9,q1,q3]
        ·rcases step53 r (342) with q4|q4
         ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,y2,q4]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,high.eq,high.w5,g0x0,wax0,wax1,q9,q2,q4]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,q1]
      ·linarith only[q0,o5]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,q0,j6,y0]
     ·rcases h.vCases with q2|⟨q2,j1,y1,j4,o5,y8⟩
      ·rcases step53 r (341) with q1|q1
       ·linarith only[h.q.he.2,h.q.ha,hg,lm,q9,q2,q1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,q0,y0,q2,q1]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,j6,q2,j1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q0,q9,j6,y0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,q0,q9,j6,y0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q0|⟨q0,q9⟩|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0,q9]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q0|⟨q0,q9,j6⟩|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,q0]
   ·rcases h.uCases with q2|⟨q2,j1,y1,j4,o5⟩
    ·rcases splitGap53 h.q.hp (by decide) (511) with q1|q1
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q1]
     ·rcases h.vCases with q3|⟨q3,j5,y2,y3,o2,o8⟩
      ·rcases h.highCash64 high with ⟨q4,j7⟩|q4|⟨q4,j7,y5,y4⟩|⟨q4,j7,y5,y4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
        ·linarith only[q2,q4,q7]
        ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,g0x1,y,q0,q9,j6,q2,q1,q3,q7]
       ·rcases h.mains60 high with ⟨q7,y6⟩|⟨q7,y6,o1,o6⟩|⟨q7,y6,o1,o6⟩|⟨q7,y6,o1,o6,t2⟩|⟨q7,y6,o1,o6,t2⟩
        ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,high.eq,g0x0,g0x1,y,q0,q9,j6,q2,q1,q3,q4,q7]
        ·rcases step53 r (1024) with q8|q8
         ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.w2,g0x0,g0x1,y,q0,q9,j6,q2,q1,q8]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,q0,q9,j6,q2,q3,q4,q8]
        ·rcases step53 k (1024) with q8|q8
         ·linarith only[h.q.hv.1,h.b0,h.so,high.eq,g0x0,q0,q1,q4,y6,q8]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,g0x1,y,q0,q9,j6,q2,q1,q3,q8]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,q4,y6]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,q4,y6]
       ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,q0,q9,j6,q2,q3,j7,y5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·linarith only[ay,j7,q7]
        ·rcases step53 k (1024) with q8|q8
         ·rcases step53 i (0) with j0|j0
          ·linarith only[h.q.hv.1,h.b0,h.so,high.eq,g0x0,q0,j7,q8,j0]
          ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,g0x1,y,q0,q9,j6,q2,q1,q3,j0]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,q0,q9,j6,q2,q3,j7,q8]
      ·rcases splitGap53 h.q.hp (by decide) (512) with q4|q4
       ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,q3,j5,q4]
       ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,g0x1,y,q0,q9,j6,q2,q3,j5,q4]
    ·rcases splitGap53 h.q.hp (by decide) (512) with q1|q1
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,g0x0,y1,q1]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,g0x0,g0x1,y,q0,q9,j6,q2,j1,q1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalP64At512x65

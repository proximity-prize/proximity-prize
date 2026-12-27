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
  have m3:=h.pay.pole.1;have m6:=h.pay.pos;have m8:=h.q.he.2;have m9:=h.q.hv.1;have x1:=h.q.hc;have x3:=h.q.hi;have u0:=h.bi;have u2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q0|q0|q0
  ·rcases h.zeros60 with ⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1,o4,y8⟩|⟨q2,y1,o4,y8⟩|⟨q2,y1,o4,y8⟩|⟨q2,y1,o4,y8⟩|⟨q2,y1,o4,y8⟩
   ·linarith only[x1,x3,m9,u0,u2,m6,un,yn,ay,erz,az,q0,q2]
   ·rcases step53 w (0) with q1|q1
    ·linarith only[x1,x3,m9,u0,m6,m3,un,yn,ezr,kz,q0,q1]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·linarith only[x1,m9,u2,m6,m3,un,ay,ez,erz,kz,y1,q1,q3]
     ·linarith only[x1,m8,x3,m9,u2,m6,m3,un,ay,erz,q0,y1,q3]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·linarith only[x1,x3,m9,u0,m6,m3,un,ay,erz,az,q0,y1,q1]
    ·linarith only[x1,m8,x3,m9,u0,u2,m6,m3,un,erz,q0,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·linarith only[x1,x3,m9,u0,m6,m3,un,ay,erz,az,q0,y1,q1]
    ·linarith only[x1,m8,x3,m9,u2,m6,m3,un,ya,erz,q0,y1,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·linarith only[x1,x3,m9,u0,m6,m3,un,ay,erz,az,q0,y1,q1]
    ·linarith only[x1,m8,x3,m9,u0,u2,m6,m3,un,erz,q0,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·linarith only[x1,m9,u0,m6,m3,un,ay,ez,erz,az,y1,y8,q1]
    ·linarith only[x1,m8,x3,m9,h.b0,u2,m6,m3,un,ya,erz,y1,q1]
   ·linarith only[x1,m9,h.b0,u2,m6,m3,un,ay,ez,erz,q0,y1,y8]
  ·linarith only[x1,m9,h.b0,u2,m6,m3,h.pay.floor,un,ay,erz,az,hz.hw,q0]
  ·linarith only[x1,m8,x3,m9,h.b0,u2,m6,m3,un,yn,kwz,q0]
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
  have m3:=h.pay.pole.1;have m5:=h.pay.floor;have m6:=h.pay.pos;have m7:=h.q.he.1;have m8:=h.q.he.2;have m9:=h.q.hv.1;have x0:=h.q.hv.2;have x1:=h.q.hc;have x3:=h.q.hi;have x5:=h.q.ha;have u0:=h.bi;have u1:=h.b0;have u2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
  ·rcases step53 w (38) with q2|q2
   ·rcases splitMultiple53 hb0 (by decide) (1) with q1|q1
    ·linarith only[m9,x5,u1,u2,m6,m3,un,yn,cm,hg,ie,hw,high.eq,q1]
    ·linarith only[x3,x5,u0,m6,m3,un,av,yn,cm,hg,ie,high.eq,q2,q1]
   ·rcases h.highCash64 high.toHigh53 with ⟨q1,o2⟩|q1|⟨q1,o2,t6,t4⟩|⟨q1,o2,t6,t4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
     ·linarith only[m7,x3,m9,u1,u2,m6,av,ay,cm,hg,high.eq,q0,q1,q3]
     ·linarith only[m7,m9,u1,u2,m6,un,ay,cm,hg,ie,high.eq,q0,q2,q3]
    ·rcases h.bucket hg with q3|⟨q3,y4⟩|⟨q3,y4⟩|⟨q3,y4⟩
     ·rcases step53 e (0) with q5|q5
      ·linarith only[m9,u1,u2,ie,high.eq,q0,q2,q1,q3,q5]
      ·linarith only[x1,m9,x5,u1,u2,m6,m3,un,yn,hg,high.eq,q0,q2,q5]
     ·linarith only[m9,x5,u1,u2,m6,m3,un,yn,ie,hw,high.eq,q0,q3,y4]
     ·linarith only[m9,x0,x5,u1,u2,hw,high.eq,q0,q3]
     ·linarith only[m9,x0,x5,u1,u2,hw,high.eq,q0,q3]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·linarith only[ay,o2,q3]
     ·rcases splitGap53 h.q.hp (by decide) (13) with q5|q5
      ·linarith only[m9,u1,u2,m6,m3,un,cm,hg,ie,high.eq,q0,o2,q3,q5]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
       ·linarith only[m7,x3,m9,u1,u2,m6,m3,un,ay,cm,high.eq,q0,q5,q8]
       ·linarith only[m7,x3,m9,u1,u2,m6,m3,un,cm,hg,q0,q5,q8]
    ·linarith only[m8,m9,u1,u2,m6,m3,m5,un,ay,cm,hg,high.eq,q0,t6]
  ·rcases h.bucket hg with q2|⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1⟩
   ·rcases h.vCases with q1|⟨q1,o2,t6,t4,w3,w4⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q3,y4⟩|q3|⟨q3,y4,o6,t0⟩|⟨q3,y4,o6,t0⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
      ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
       ·rcases step53 k (26) with q9|q9
        ·linarith only[x1,m9,u0,m6,un,ay,ie,lm,high.eq,q0,q2,y4,q5,q9]
        ·rcases step53 w (43) with y5|y5
         ·linarith only[x1,m7,x3,u0,m5,un,yn,lm,high.eq,q2,q1,y4,q9,y5]
         ·linarith only[x1,u0,m6,un,ay,ie,lm,high.eq,q2,q1,y4,q8,q9,y5]
       ·linarith only[x1,m7,x3,u0,m5,un,ay,high.eq,q0,q2,q1,y4,q5,q8]
      ·rcases step53 T (10) with q8|q8
       ·rcases splitGap53 h.modT (by decide) (2) with q9|q9
        ·rcases splitGap53 h.q.hp (by decide) (11) with y5|y5
         ·linarith only[x1,u0,m6,ya,ie,lm,high.w5,q0,q2,q1,y4,q5,q9,y5]
         ·rcases step53 k (26) with o0|o0
          ·linarith only[m9,x0,ie,high.w5,q0,q2,y5,o0]
          ·linarith only[x1,m7,u0,um,ay,ie,high.eq,high.w5,q0,q2,q1,y4,q9,o0]
        ·linarith only[un,q8,q9]
       ·rcases splitGap53 h.q.hp (by decide) (11) with q9|q9
        ·linarith only[x1,x0,u0,m6,un,ya,lm,high.w5,q0,q2,q1,q5,q8,q9]
        ·rcases splitGap53 h.modT (by decide) (2) with y5|y5
         ·linarith only[um,q8,y5]
         ·rcases step53 p (4) with o0|o0
          ·rcases step53 a (5) with o1|o1
           ·linarith only[x1,m9,u0,m5,un,ie,high.eq,q0,q2,y4,q5,q9,o0,o1]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with o7|o7
            ·linarith only[ay,o1,o7]
            ·rcases step53 r (24) with o5|o5
             ·linarith only[m9,hg,ie,high.eq,high.w5,q9,o1,o5]
             ·rcases splitGap53 h.q.hp (by decide) (12) with o8|o8
              ·linarith only[x1,u0,m6,m5,un,high.eq,high.w5,q0,q2,q1,y5,o7,o5,o8]
              ·linarith only[x1,m9,u0,m5,un,ay,ie,high.eq,high.w5,q0,q2,y5,o0,o8]
          ·rcases step53 k (26) with o1|o1
           ·linarith only[m9,x0,ie,high.w5,q0,q2,q9,o1]
           ·rcases step53 p (6) with o7|o7
            ·rcases step53 w (45) with o5|o5
             ·linarith only[x1,m9,u0,m5,un,ay,ie,high.eq,q0,q2,q9,y5,o7,o5]
             ·rcases splitGap53 h.q.hp (by decide) (12) with o8|o8
              ·linarith only[x1,u0,un,ay,ie,high.eq,high.w5,q2,q1,y5,o0,o1,o5,o8]
              ·linarith only[x1,m7,u0,m5,un,ay,ie,high.eq,high.w5,q0,q2,q1,y5,o8]
            ·rcases step53 w (45) with o5|o5
             ·linarith only[x1,m7,x3,u0,un,hg,q1,q5,q9,y5,o1,o7,o5]
             ·rcases splitGap53 h.q.hp (by decide) (12) with o8|o8
              ·linarith only[x1,u0,un,ay,ie,high.eq,high.w5,q2,q1,y5,o1,o7,o5,o8]
              ·linarith only[x1,m7,x3,u0,un,ay,high.eq,high.w5,q0,q2,q1,y5,o7,o8]
     ·rcases h.mains60 high.toHigh53 with ⟨q5,y6⟩|⟨q5,y6,t2,o9⟩|⟨q5,y6,t2,o9⟩|⟨q5,y6,t2,o9,w8⟩|⟨q5,y6,t2,o9,w8⟩
      ·rcases step53 p (7) with q8|q8
       ·rcases step53 k (26) with q9|q9
        ·linarith only[x1,m9,u0,m6,un,yn,ie,lm,high.eq,q0,q2,q3,y6,q9]
        ·linarith only[x1,u0,m5,un,yn,ie,lm,high.eq,q2,q1,q3,y6,q8,q9]
       ·rcases step53 k (26) with q9|q9
        ·linarith only[x1,m9,u0,un,yn,ie,lm,high.eq,q0,q2,q3,y6,q8,q9]
        ·linarith only[x1,m7,x3,u0,m5,un,yn,lm,high.eq,q2,q1,q3,y6,q9]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q8|q8
       ·linarith only[x1,m8,m9,x0,u0,m3,un,yn,high.eq,high.w2,q0,q2,o9,q8]
       ·rcases step53 p (79) with q9|q9
        ·linarith only[x1,m9,u0,m3,un,yn,ie,high.eq,q0,q2,q3,o9,q8,q9]
        ·linarith only[x1,m7,x3,u0,m3,un,yn,high.eq,q0,q2,q1,y6,q8,q9]
      ·linarith only[x1,x3,u0,m3,un,yn,lm,high.eq,q0,q2,q1,q3,y6,o9]
      ·linarith only[m9,ie,lm,high.eq,q3,y6]
      ·linarith only[m9,ie,lm,high.eq,q3,y6]
     ·rcases h.mains60 high.toHigh53 with ⟨q5,y6⟩|⟨q5,y6,t2,o9⟩|⟨q5,y6,t2,o9⟩|⟨q5,y6,t2,o9,w8⟩|⟨q5,y6,t2,o9,w8⟩
      ·linarith only[q3,q5]
      ·linarith only[x1,x3,u0,m3,un,ay,high.eq,q0,q2,q1,y4,o6,t0,y6]
      ·linarith only[x1,x3,u0,m3,un,ay,high.eq,q0,q2,q1,y4,o6,t0,y6]
      ·linarith only[x1,m7,m9,u0,m3,un,ay,ie,high.eq,q0,q2,y4,o6,o9]
      ·linarith only[x1,m7,m9,u0,m3,un,ay,ie,high.eq,q0,q2,y4,o6,o9]
     ·rcases h.mains60 high.toHigh53 with ⟨q5,y6⟩|⟨q5,y6,t2,o9⟩|⟨q5,y6,t2,o9⟩|⟨q5,y6,t2,o9,w8⟩|⟨q5,y6,t2,o9,w8⟩
      ·linarith only[q3,q5]
      ·linarith only[x1,x3,u0,m3,un,ay,high.eq,q0,q2,q1,y4,t0,y6,t2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with q8|q8
       ·rcases step53 k (27) with q9|q9
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with y5|y5
         ·rcases step53 b (0) with o0|o0
          ·rcases step53 i (0) with o1|o1
           ·rcases splitGap53 h.q.hp (by decide) (11) with o7|o7
            ·rcases step53 a (2) with o5|o5
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o8|o8
              ·linarith only[ay,y4,o8]
              ·rcases step53 r (22) with w6|w6
               ·linarith only[hg,lm,q1,y4,y6,o1,w6]
               ·linarith only[high.eq,q0,q2,q9,o5,w6]
             ·rcases step53 p (54) with o8|o8
              ·linarith only[m8,lm,high.w5,q0,q2,q1,t0,o1,o7,o8]
              ·linarith only[x1,m3,un,ay,lm,high.w5,q0,q2,q1,o0,o1,o7,o5,o8]
            ·linarith only[high.w5,q0,q2,q1,y6,q9,o1,o7]
           ·linarith only[m8,q1,y6,o1]
          ·linarith only[m8,u0,q1,y6,o0]
         ·rcases step53 b (0) with o0|o0
          ·rcases step53 i (0) with o1|o1
           ·linarith only[ya,high.eq,high.w5,q0,q2,q1,y6,q9,y5,o1]
           ·linarith only[m8,q1,y6,o1]
          ·linarith only[m8,u0,q1,y6,o0]
        ·rcases step53 e (0) with y5|y5
         ·linarith only[x3,q1,y6,y5]
         ·rcases splitGap53 h.q.hp (by decide) (12) with o0|o0
          ·linarith only[x1,x3,u0,m3,un,ay,high.eq,high.w5,q2,q1,t0,q9,y5,o0]
          ·linarith only[x1,x3,u0,m3,un,ay,high.eq,q0,q2,q1,t0,q8,y5,o0]
       ·rcases step53 k (27) with q9|q9
        ·linarith only[m8,ya,high.eq,high.w5,q0,q2,q1,y6,q8,q9]
        ·rcases step53 e (0) with y5|y5
         ·linarith only[x3,q1,y6,y5]
         ·rcases step53 p (12) with o0|o0
          ·rcases step53 w (47) with o1|o1
           ·linarith only[x1,u0,m3,m5,un,ya,hg,high.eq,q1,q8,q9,y5,o0,o1]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with o7|o7
            ·linarith only[m8,ay,high.eq,high.w5,q2,q1,y6,o1,o7]
            ·rcases splitGap53 h.q.hp (by decide) (13) with o5|o5
             ·linarith only[m8,ya,hg,high.eq,high.w5,q1,y6,o7,o5]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with o8|o8
              ·linarith only[x1,u0,m3,m5,un,ay,high.eq,q0,q2,q1,y5,o0,o5,o8]
              ·rcases step53 b (0) with w6|w6
               ·rcases step53 i (0) with m2|m2
                ·linarith only[x1,m3,m5,un,ya,high.eq,high.w5,q0,q2,q1,y5,o8,w6,m2]
                ·linarith only[m8,q1,y6,m2]
               ·linarith only[m8,u0,q1,y6,w6]
          ·rcases step53 r (26) with o1|o1
           ·linarith only[m8,ya,hg,high.eq,high.w5,q1,y6,q8,o1]
           ·rcases step53 w (47) with o7|o7
            ·linarith only[x1,x3,u0,m3,un,hg,q1,q8,q9,y5,o0,o1,o7]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with o5|o5
             ·linarith only[m8,ay,high.eq,high.w5,q2,q1,y6,o7,o5]
             ·rcases splitGap53 h.q.hp (by decide) (13) with o8|o8
              ·linarith only[m8,ya,hg,high.eq,high.w5,q1,y6,o5,o8]
              ·linarith only[x1,x3,u0,m3,un,ay,high.eq,high.w5,q0,q2,q1,y5,o0,o8]
      ·linarith only[x1,m7,u0,m3,un,ay,ie,lm,high.eq,high.w5,q0,q2,q1,o9]
      ·linarith only[x1,m7,u0,m3,un,ay,ie,lm,high.eq,high.w5,q0,q2,q1,o9]
    ·linarith only[x1,x3,u0,m3,m5,un,yn,ie,high.eq,high.w2,q0,q2,q1,o2]
   ·linarith only[m7,x3,m9,u1,u2,m6,m3,un,yn,lm,high.eq,high.w2,q2,y1]
   ·linarith only[m7,x3,m9,u1,u2,m6,m3,un,yn,lm,high.eq,high.w2,q2,y1]
   ·linarith only[m7,x3,m9,u1,u2,m6,m3,un,yn,cm,lm,high.eq,high.w2,y1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalE32At32x65
section UnitLocalP64At1024x65
namespace ProximityPrize.SubmissionBinaryLower
namespace _F629_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def hp:=m 4 (a (s v3 v4) v7)
def hq:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def hr:=a (a (a (a (a (a (a (m 17952226 (s v0 v1)) (m 17713731 v1)) (m (-16638065) v2)) (m 4236130 v3)) (m 9511250 (s v4 v5))) (m (-13746780) v6)) (m (-3593074) (s v7 v5))) (m 912448 v8)
def hs:=m 2 (k 1024)
def ht:=s (m 8 v3) (m 4 v7)
def hu:=m 3 (k 1024)
def hv:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def hw:=m 4 (a (s v3 v4) v5)
def hx:=s (a (m 3 v6) v2) (m 2 v0)
def hy:=m (-2) (k 1024)
def hz:=s (s (s (a (m 5 (a (a ht v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def hA:=m 4 (a (s v3 v4) v6)
def hB:=m 4 (k 1024)
def hC:=m 7 (k 1024)
def hD:=a (s (m 4 v2) (m 3 v0)) v1
def hE:=s (s ht (k 34)) (m 31 v0)
def hF:=s v0 v1
def hG:=a z0 z1
def hH:=m (-6) (k 1024)
def hI:=s v4 v6
def hJ:=s v10 (m 2 v5)
def hK:=s v1 (m 2 v0)
def hL:=m 2 (a (k 340) z1)
def hM:=m 2 v11
def hN:=s v2 v3
def b1:=T (a (a (a (a (a (a hr (m 250106 v9)) (m 1679983 v10)) (m 1075819 v11)) (m 176268 v12)) (m 368158 v13)) (m 457494 v14)) z0
def e:=L z0 v8
def g:=L z0 v0
def i:=L v1 v0
def o:=L hD (s (m 2 v3) v7)
def be:=L z0 v11
def h:=L z0 v9
def j:=L z0 v10
def b7:=L z0 v5
def cp:=L (a v6 v5) (a v4 v0)
def bA:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def bk:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def e4:=E (a (s v3 v4) v7) z0
def b:=L z0 v12
def t:=L z0 v13
def du:=L z0 v14
def b6:=L (k 1024) v11
def dL:=L (m 0 (k 1024)) v14
def q:=L z0 v2
def bb:=L (a v0 v2) z1
def f:=L z0 v1
def dx:=L hD (s (m 2 v3) v6)
def el:=L (s (m 2 v6) (m 2 v0)) v7
def en:=L v6 (a v4 v0)
def g3:=E hA (k 1024)
def et:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def bc:=L (n (k 1024)) v12
def bd:=L hy v13
def dE:=L z0 v4
def dU:=L (a (a hE v15) v6) v9
def bq:=L (a (a v6 v0) v2) z1
def cW:=L (s (m 2 v7) (m 2 v0)) v15
def cX:=L v7 (a v4 v0)
def bl:=E hp (k 1024)
def br:=L (m (-3) (k 1024)) v14
def dV:=L (a (s (m 5 (a (a ht v15) v6)) (m 18 v10)) (m 10 v5)) v9
def dW:=L (s (a (s (m 5 (a (a ht v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def d:=L v6 z1
def ca:=L v15 (a (a (m 2 v4) v0) z1)
def h1:=L v3 (s v15 (m 2 v7))
def eI:=L z0 v6
def D:=L (m 2 v5) v10
def bF:=L v10 z0
def h2:=L (s hq (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def h3:=L (s hq (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def h4:=L z0 v15
def eJ:=L v6 v4
def h5:=L (a v4 (m 2 v7)) (m 2 v15)
def h6:=L (s hq (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def cY:=L (s hq (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def eK:=L v9 (k 5019)
def y:=L v2 z0
def cA:=L z0 v7
def h7:=L v15 (k 3)
def h8:=L (a (k 3) z1) v15
def h9:=L v7 (n z1)
def bS:=E v2 z1
def ha:=E v15 z1
def x:=L v5 z0
def hb:=E v6 z0
def hc:=L (k 2) v4
def hd:=L (a (k 5019) z1) v9
def he:=L (s v15 v16) (a (m 2 v4) (m 2 v0))
def hf:=L v15 (a z1 (s v15 v16))
def hg:=L (s hq (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def cZ:=L v5 z1
def hh:=L (s (m 5 hE) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def hi:=L hs hA
def eL:=L hs hp
def eM:=L hH v14
def d0:=L v5 (a v3 v0)
def dX:=L z0 (a (a v3 v7) v0)
def eN:=E hp (n (k 1024))
def B:=L (n (k 1024)) v13
def l:=L hy v14
def hj:=L hp hy
def hk:=L (a hH (m 1 hp)) v14
def c:=T (a (a (a (a (a (a (a (a hr (m 50 v6)) (m 250106 v9)) (m 1679983 v10)) (m (-4554459) v11)) (m 1075819 v12)) (m 176268 v13)) (m 368158 v14)) (m 457494 v15)) z0
def bT:=L (a v2 v5) z1
def cb:=L (s v11 (k 1024)) v8
def eO:=L (a hH (m 1 hp)) v15
def eP:=L (s hM v0) v4
def bs:=L z0 v16
def b8:=L (a v2 (m 3 v5)) v16
def hl:=L hp z0
def cc:=L (a hM v16) (a v7 v4)
def cd:=L (a v0 v2) v6
def eQ:=L v11 v4
def dF:=L (a (k 1024) v6) v4
def hm:=L hp (k 1024)
def z:=L hH v15
def bB:=E hp hs
def eR:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def A:=E v11 (k 1024)
def hn:=L v3 (k 512)
def ho:=L (a (k 512) z1) v3
def cB:=L (k 2) v10
def eS:=L (k 3) v16
def d1:=E v11 hs
def d2:=E v8 v11
def bi:=E v11 hu
def bj:=L hM (m 3 v8)
def e0:=L hB v11
def dH:=L hB v8
def e1:=L (k 1024) v3
def eT:=E (m 4 (a hF v2)) hs
def eU:=L (a (m 2 v3) v4) (a v2 v1)
def e2:=E v4 z1
def e3:=L (k 4) (s (m 2 v0) v2)
def eV:=L v1 (k 1025)
def dp:=L v1 z1
def eW:=L (a (k 1025) z1) v0
def eX:=L hF (m 2 (k 512))
def eY:=L (m 2 (a (k 512) z1)) hI
def cv:=E v16 z1
def bp:=L (a (a hE v16) v6) v9
def eZ:=L v7 v4
def f0:=L hu hp
def bO:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def W:=L (n (k 1024)) v14
def f1:=L v17 (k 1024)
def e5:=L (m (-4) (k 1024)) v15
def dq:=L (m 4 (s (s (a v16 hM) v7) v4)) v17
def f2:=L v16 (k 1024)
def dr:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def f3:=L v17 hs
def ds:=L hs v13
def e6:=L (m 1 (k 1024)) v15
def f4:=L v16 hs
def f5:=L v17 hu
def e7:=L (k 1024) v14
def cj:=L (m 6 (k 1024)) v15
def f6:=L v16 hu
def dt:=E v3 (s v4 v7)
def cS:=L hB v13
def cT:=L hu v14
def e8:=L v3 z0
def bV:=L v0 z0
def cw:=L hG v0
def e9:=L z1 v5
def f7:=L (k 2) (a v4 v0)
def f8:=L hG v3
def dI:=L (k 2) v0
def dJ:=L hF (m 2 z0)
def f9:=L (m 2 hG) hI
def fa:=L (s v17 hs) v14
def ea:=L hs v11
def fb:=L (a hy (m 2 v17)) v15
def fc:=L (m 2 v2) v4
def fd:=L (s v16 (k 1024)) v13
def fe:=L (s v16 hs) v14
def ff:=L (a hy (m 2 v16)) v15
def bP:=L hD (s (m 2 v3) v5)
def ck:=L (k 1024) v6
def dK:=L (a v4 z1) v5
def bW:=E v5 (s (a (m 2 v6) v7) v4)
def fg:=E hw (m 0 (k 1024))
def fh:=E hw (m 1 (k 1024))
def eb:=E hw hs
def fi:=L v4 (k 1023)
def fj:=L (a (k 1023) z1) v0
def fk:=L hF (m 2 (k 511))
def fl:=L (a v0 v2) v5
def fm:=L (a v4 z1) v6
def fo:=E hA hs
def fp:=L (m 2 (a (k 511) z1)) (s v4 v5)
def fq:=L (k 3) v7
def cx:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def r:=E v7 (s (a hM v16) v4)
def fr:=E hp hu
def fs:=L (m (-3) (k 1024)) v15
def dv:=E hw hB
def ec:=L v4 (k 819)
def ft:=L v4 (k 818)
def ed:=L (a (k 818) z1) v4
def fu:=L v3 (k 613)
def bX:=E hp hB
def U:=L hy v15
def fv:=L (a (k 613) z1) v3
def fw:=L (s v7 v8) v7
def fx:=L (m 2 hG) (s v7 v8)
def fy:=L (a (k 819) z1) v0
def fz:=L hF (m 2 (k 409))
def ee:=L (m 2 (a (k 409) z1)) hI
def dM:=L v16 z1
def ef:=L v0 (a z1 hF)
def fA:=L (s v16 v17) v16
def fB:=L (m 2 hG) (s v16 v17)
def fC:=L v4 (k 820)
def eg:=L (a (k 820) z1) v4
def eh:=L hv hx
def fD:=E v2 (s (a (m 2 v3) v4) v1)
def fE:=E (m 4 (a hF v2)) hB
def fF:=L v1 (k 820)
def fG:=E hp (m 5 (k 1024))
def ei:=L (m 0 (k 1024)) v15
def bQ:=L (a (m 3 (s v16 v0)) v6) (m 2 (s (m 3 v4) hM))
def cl:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def fH:=E hp (m 6 (k 1024))
def cm:=L v3 z1
def cn:=L (a v0 v1) z1
def ej:=L (k 1024) v4
def dw:=L (a (m 3 (s v5 v0)) v3) (m 2 (s (m 3 v2) (m 2 v4)))
def fI:=L hN (m 2 (k 340))
def fJ:=L (a v0 v1) v5
def fK:=L (a (m 3 (s v10 v0)) v5) (m 2 (s (m 3 v3) (m 2 v9)))
def fL:=E v6 (s (a (m 2 v9) v10) v3)
def fM:=E v9 (k 1024)
def fN:=L hC (m 4 (a hN v6))
def fO:=L (a (s (m 5 (a (a (s (m 8 v2) (m 4 v6)) v10) v5)) (m 18 v8)) (m 10 v4)) v7
def fP:=L hL (s v3 v5)
def fQ:=L v8 (k 760)
def fR:=L v7 (k 3351)
def fS:=L v10 z1
def fT:=L (a z1 z1) v0
def ek:=L (a v0 v1) v4
def dN:=L (a (m 3 (s v7 v0)) v4) (m 2 (s (m 3 v3) (m 2 v6)))
def dO:=E v5 (s (a (m 2 v6) v7) v3)
def dy:=E v6 (k 1024)
def dP:=L hC (m 4 (a hN v5))
def em:=L v2 (k 1108)
def dz:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def bR:=E hp hC
def cy:=L (a (s (m 5 (a (a ht v16) v6)) (m 18 v10)) (m 10 v5)) v9
def dA:=L v10 (k 760)
def fU:=L v9 (k 3351)
def co:=L (a (k 1108) z1) v3
def fV:=L hL (s v3 v4)
def fW:=L v5 (k 1366)
def dQ:=L z0 v3
def dR:=L (a (m 3 (s v6 v0)) v3) (m 2 (s (m 3 v2) (m 2 v5)))
def dB:=E v4 (s (a (m 2 v5) v6) v2)
def eo:=E v5 (k 1024)
def ep:=L hC (m 4 (a (s v1 v2) v4))
def fX:=L v1 (k 1109)
def fY:=E v4 (s (a (m 2 v7) v8) v1)
def fZ:=E v7 (k 1024)
def g0:=E (m 4 (a hF v4)) hC
def g1:=L (a (s (m 5 (a (a (s (m 8 v0) (m 4 v4)) v8) v3)) (m 18 v6)) (m 10 v2)) v5
def g2:=L v6 (k 760)
def g4:=L v4 (k 1366)
def g5:=L v5 (k 3406)
def g6:=L (a (k 1109) z1) v0
def bY:=L hL hI
def cz:=L v1 z0
def dC:=L (a (k 1109) z1) v3
def er:=L v7 (k 1366)
def dS:=L hG v1
def g7:=L (a (k 1366) z1) v4
def es:=L hN (m 2 (k 341))
def bZ:=L hC hp
def g8:=L (a (k 3351) z1) v9
def dT:=L (m 2 (a (k 341) z1)) hI
def g9:=L (a (a (s (s (s (m 8 v1) (m 4 v4)) (k 34)) (m 31 v0)) v7) v3) v5
def ga:=E v4 (s (a (m 2 v6) v7) v2)
def gb:=L (m 5 v4) (a (a (s (a (m 4 v6) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def gc:=L (a (k 1108) z1) v1
def gd:=L v5 (k 3355)
def eu:=L (a (k 760) z1) v1
def gf:=L hK (m 4 (k 190))
def cU:=L (m 4 (a (k 190) z1)) hJ
def ev:=L (a (k 3355) z1) v9
def ew:=L (k 3) v5
def gg:=L hJ (m 4 (k 189))
def gh:=L z1 v0
def gi:=L v1 (k 760)
def gj:=L (m 4 (a (k 189) z1)) hK
def gk:=L v0 z1
def gl:=L hK (m 4 (k 189))
def gm:=L (m 4 (a (k 189) z1)) hJ
def dD:=L (s hz (m 20 hv)) (m 2 v9)
def gn:=L v3 (k 1109)
def go:=L v16 z0
def gp:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def ey:=L hx hv
def gq:=L hG v16
def gr:=L v4 z1
def gs:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def gu:=L v2 (k 1109)
def gv:=L (s hz (m 20 hx)) (m 2 v9)
def ez:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def gw:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def eA:=E v1 z1
def gx:=E v5 z1
def eB:=L hv z0
def eC:=L hx z1
def eD:=L (s (s (a (m 5 (a (a ht v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def gy:=L (m 8 (k 1024)) hp
def gz:=L hp (m 9 (k 1024))
def gA:=E hp (m 10 (k 1024))
def gB:=L (m 11 (k 1024)) hp
def gC:=L hp (m 15 (k 1024))
def eE:=E v4 hu
def gD:=L hN (m 2 (k 1023))
def gE:=L (k 2) v1
def gF:=L hK (m 4 z0)
def bE:=E hp (m 16 (k 1024))
def cV:=L (m 2 (a (k 1023) z1)) hI
def gG:=L (m 4 hG) hJ
def gH:=L v4 (k 2048)
def gI:=L (a (k 2048) z1) v4
def gJ:=L v7 (k 4096)
def gK:=E v6 (s (a (m 2 v7) v8) v4)
def gL:=E v7 hu
def gM:=E hA (m 16 (k 1024))
def gN:=L (m 2 (a (k 1023) z1)) (s v4 v5)
def gO:=L v8 z1
def gP:=L (k 2) (s (a (m 3 v5) v2) (m 2 v0))
def gQ:=L (a (k 4096) z1) v6
def gR:=L (a v0 v1) v3
def gS:=L (s (a (a (s (m 2 v2) v4) z1) v3) v6) z0
def eF:=L (k 2) v16
def gT:=E v6 hu
def gU:=E hw (m 16 (k 1024))
def gV:=L (k 2) v7
def gW:=L v3 (k 2048)
def gX:=L (a (k 2048) z1) v3
def gY:=E v5 hu
def gZ:=E v6 z1
def eG:=L hN hs
def eH:=L (m 2 (a (k 1024) z1)) hI
def h0:=L (m 17 (k 1024)) hp
def w:Int:=1824896
def I:Int:=2151638
def J:Int:=352536
def M:Int:=736316
def N:Int:=914988
def V:Int:=500212
def b0:Int:=476990
def b2:Int:=1057608
def b3:Int:=2208948
def b4:Int:=2744964
def b5:Int:=6454914
def b9:Int:=250106
def ba:Int:=3359966
def bf:Int:=1500636
def bg:Int:=10079898
def bh:Int:=15658408
def bm:Int:=1475009
def bn:Int:=32958777
def bo:Int:=7503180
def bt:Int:=11044740
def bu:Int:=11836352
def bv:Int:=13724820
def bw:Int:=32274570
def bx:Int:=50399490
def bz:Int:=5288040
def bC:Int:=1430970
def bD:Int:=5474688
def bG:Int:=1075819
def bH:Int:=1679983
def bI:Int:=176268
def bJ:Int:=35509056
def bK:Int:=368158
def bL:Int:=457494
def bM:Int:=51167464
def bN:Int:=912448
def bU:Int:=33276130
def ce:Int:=127920292
def cf:Int:=14227438
def cg:Int:=25582100
def ch:Int:=44278166
def ci:Int:=60738132
def cq:Int:=19187799
def cr:Int:=37194758
def cs:Int:=5039949
def ct:Int:=5116420
def cu:Int:=750318
def cC:=-153502392
def cD:=-4619125
def cE:Int:=1104474
def cF:Int:=12791866
def cG:Int:=129459504
def cH:Int:=1372482
def cI:Int:=16638065
def cJ:Int:=17754528
def cK:Int:=2737344
def cL:Int:=3227457
def cM:Int:=412401900
def cN:Int:=43153168
def cO:Int:=528804
def cP:Int:=5918176
def cQ:Int:=82480380
def cR:Int:=9124480
def d3:Int:=122304654
def d4:Int:=150188268
def d5:Int:=153502392
def d6:Int:=1539212
def d7:Int:=16137285
def d8:Int:=18597379
def d9:Int:=22267976
def da:Int:=2501060
def db:Int:=250224946
def dc:Int:=25199745
def dd:Int:=2558210
def de:Int:=2644020
def df:Int:=27373440
def dg:Int:=2821925
def dh:Int:=284481608
def di:Int:=31312916
def dj:Int:=3751590
def dk:Int:=5638710
def dl:Int:=6354195
def dm:Int:=6862410
def dn:Int:=9108918
def dG:Int:=206200950
def dY:=-188619974
def dZ:=-197744454
@[reducible] def c0:List FQ.C:=[p [dI,bV] [1,1]]
@[reducible] def c1:List FQ.C:=[p [dp,eW,eX] [1,1,1],p [dp,dI,dJ] [1,1,1],p [dp,fj,fk] [1,1,1],p [dp,fy,fz] [1,1,1],p [ef,dI,dJ] [1,1,1],p [ef,fT,dJ] [1,1,1],p [bV,eu,gf] [2,1,1],p [gh,gi,gj] [2,1,1],p [gk,eu,gl] [2,1,1],p [bV,gE,gF] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [e1,eT,eU,e2,e3,eV] [12,1,6,-6,2,10],p [e1,fD,fE,e2,e3,fF] [12,-6,1,-6,2,10]]
@[reducible] def c3:List FQ.C:=[p [q,bb,f,bP,dv,ed,fu] [28,12,4,4,-1,4,12],p [cm,f,cn,b7,ej,dw,fI] [5,3,3,3,4,1,6],p [cm,f,cn,ej,dw,ew,es] [5,3,3,4,1,3,6],p [cm,g,ez,gw,eA,gx] [2,1,1,1,-3,1],p [cm,f,cn,b7,dw,eE,gD] [5,3,3,3,1,-4,6],p [cm,f,cn,dw,eE,ew,eG] [5,3,3,1,-4,3,6]]
@[reducible] def c4:List FQ.C:=[p [q,bb,f,dx,fl,fm,fo,fp] [14,4,2,2,2,6,1,2],p [dQ,dR,dB,eo,ep,bV,fX] [4,4,12,8,3,12,12],p [cm,f,cn,dR,dB,eo,g7,es] [2,3,3,1,3,2,3,3],p [f,gR,dR,dB,d,gS] [3,3,1,2,1,2],p [cm,cn,dB,ez,gY,eA,gZ,eG] [3,1,-1,1,-2,-5,-1,3]]
@[reducible] def c5:List FQ.C:=[p [b7,q,bb,f,dx,el,en,g3,et] [1,51,43,2,2,1,4,-1,1],p [b7,q,bb,f,dx,el,en,hi,et] [1,51,43,2,2,1,4,1,1],p [q,bb,cA,f,bP,ck,dK,bW,fg] [14,6,1,2,2,2,5,-1,1],p [q,bb,cA,f,bP,ck,dK,bW,fh] [14,6,1,2,2,2,5,-1,1],p [q,bb,cA,f,bP,ck,bW,eb,fi] [14,6,6,2,2,12,-6,1,10],p [q,bb,f,bP,ck,dK,bW,eb,fq] [14,6,2,2,2,5,-1,1,1],p [q,cA,f,bP,ck,bW,dv,ec,bV] [8,6,2,2,12,-6,1,10,6],p [q,bb,cA,f,bP,ck,bW,dv,ft] [14,6,6,2,2,12,-6,1,10],p [f,cn,ek,dN,dO,dy,dP,em] [12,8,4,4,12,8,3,12],p [f,ek,dN,dO,dy,dP,fV,fW,em] [12,12,4,12,8,5,8,8,20],p [dQ,g9,ga,gb,dy,ep,gc,gd,bV] [20,4,4,8,40,7,4,4,164],p [gr,dN,dO,dy,dP,gs,cz,gu] [14,4,12,8,3,6,6,12],p [q,f,bP,bW,gT,gU,gV,gW,bV] [32,8,8,-4,-8,-1,4,20,24]]
@[reducible] def c6:List FQ.C:=[p [q,bb,f,bP,fw,ck,bW,dv,ec,fx] [14,6,2,2,6,12,-6,1,10,6],p [dQ,q,fY,fZ,g0,g1,g2,g4,g5,g6] [20,40,20,40,5,4,72,40,4,180],p [q,f,dx,gK,gL,gM,gN,gO,gP,gQ] [5,2,2,13,26,1,9,13,3,19]]
@[reducible] def c7:List FQ.C:=[p [f,dE,fJ,fK,fL,fM,fN,fO,fP,fQ,fR,fS] [315,80,315,105,480,540,80,8,170,144,8,125]]
@[reducible] def c8:List FQ.C:=[p [b1,e,g,i,o,be,h,j,b7,cp,bA,bk,e4,b,t,du] [2,w,8912959,476390,600,I,V,ba,980857,10856695,980257,15656608,-8471060,J,M,N],p [b1,e,g,i,o,h,j,b7,cp,bA,bk,e4,b,t,b6,dL] [2,w,8912959,476390,600,V,ba,980857,10856695,980257,15656608,-8471060,J,M,I,N],p [b1,e,bc,d,g,f,o,be,h,D,d0,bq,dX,eN,B,l] [2,w,J,8273414,24115842,3037006,3513996,I,V,ba,ct,19220146,15350348,4755625,M,N],p [b1,e,bc,bd,d,g,f,o,h,D,d0,bq,dX,eN,b6,dL] [2,w,J,M,8273414,24115842,3037006,3513996,V,ba,ct,19220146,15350348,4755625,I,N],p [b1,e,bc,bd,d,g,f,o,be,h,D,d0,bq,dX,hj,hk] [2,w,J,M,8273414,24115842,3037006,3513996,I,V,ba,ct,19220146,15350348,3840637,N]]
@[reducible] def c9:List FQ.C:=[p [b1,e,bc,bd,q,dE,i,be,dU,bq,bA,bk,cW,cX,bl,br,dV] [18,16424064,3172824,6626844,128734961,39219819,4292910,19364742,dg,44220269,44863669,147136262,11221840,106007810,-41506265,8234892,bH],p [b1,e,bc,bd,q,i,be,b7,bq,bA,bk,cW,cX,bl,br,dW,dV] [54,49272192,9518472,19880532,307190983,12878730,58094226,99866514,200387007,184524264,318105479,67528620,441326737,-135806495,24704676,dg,cs],p [b1,e,bc,bd,d,g,i,be,ca,j,b7,bq,bA,bl,br,dW,h1] [6,bD,b2,b3,653926,49100904,bC,b5,69484764,bg,5496336,58822998,20502696,-30603301,b4,V,76987944],p [b1,e,bc,bd,eI,g,q,dE,i,be,ca,D,bk,bl,br,bF,h2] [2,w,J,M,4421738,1761422,23051286,1832112,b0,I,da,cP,30664768,cD,N,dd,b9],p [b1,e,bc,bd,d,g,q,i,be,ca,j,b7,bA,bk,bl,br,h3] [2,w,J,M,3750390,6763542,11709150,b0,I,bo,ba,bu,bu,10656288,cD,N,b9],p [b1,e,bc,bd,q,h4,i,be,eJ,D,cp,bk,bl,br,bF,h5,h6] [2,w,J,M,13051846,2400,b0,I,1320020,5038665,1759022,23163988,cD,N,1678699,3750390,b9],p [b1,e,bc,bd,i,be,ca,D,bq,bl,br,bF,cY,eK,y,cA,h7] [58,52921984,10223544,21353164,13832710,62397502,1054322580,171627104,715357170,-225336025,26534652,74188090,16391214,18276280,249650600,529379008,256974540],p [b1,e,bc,bd,d,g,i,be,ca,D,bk,bl,br,bF,cY,y,h8] [2,w,J,M,25590982,845366,b0,I,23425596,cP,652048,cD,N,dd,b9,31972034,3417116],p [b1,e,bc,bd,d,i,be,ca,j,D,cp,bq,bl,br,cY,y,h9] [2,w,J,M,16185000,b0,I,20008480,1184930,2175036,7486280,2571750,cD,N,b9,30704380,652048],p [b1,e,bc,bd,g,i,be,j,bl,br,cY,eK,bS,ha,x,hb,hc] [30,df,bz,bt,366998646,7154850,bw,bx,-70916995,bv,3914602,326024,499141950,313168160,177545280,392830390,725589560],p [b1,e,bc,bd,g,q,i,be,ca,j,b7,bA,bk,bl,br,cY,hd] [2,w,J,M,19768062,21710830,b0,I,1280,ba,11835712,11836032,15657448,-2118225,N,16,500180],p [b1,e,bc,bd,q,i,dU,cZ,hh,bq,bA,bk,cW,cX,bl,b6,dL] [24,21898752,4230432,8835792,93247408,5723880,962595,83571912,bH,165359282,39312054,124288789,962595,174037037,-44141800,25819656,10979856],p [b1,e,bc,bd,q,dE,i,be,dU,bq,bA,bk,cW,cX,eL,eM,dV] [18,16424064,3172824,6626844,128734961,39219819,4292910,19364742,dg,44220269,44863669,147136262,11221840,106007810,41506265,8234892,bH],p [b1,e,bc,bd,q,i,be,j,b7,bq,bA,bk,cW,cX,eL,eM,dW] [6,bD,b2,b3,42905576,bC,b5,bg,5496336,17225274,20502696,42251650,bo,19729934,11356315,b4,V],p [c,B,l,d,g,f,o,b,h,j,b7,bT,d0,cb,b6,eO,eP] [1,bI,bK,13746730,2441748,1524603,1763098,bG,b9,bH,6207407,9585673,2539910,bN,11720537,bL,7681274],p [c,B,l,d,g,f,o,b,h,D,bT,cb,cd,eQ,dF,hm,z] [6,b2,b3,75010480,82583630,cf,bh,b5,bf,bg,15349260,bD,21845498,21852066,29315398,bm,b4],p [c,l,d,g,f,o,b,h,j,b7,bT,cb,b6,bB,t,z,eP] [6,b3,cQ,9570668,cf,bh,b5,bf,bg,1685702,cr,bD,80482862,bm,b2,b4,bM],p [c,e,l,q,f,o,b,h,j,eR,dF,bB,t,z,A,x,hn] [1,bN,bK,3609279,4823341,2295118,bG,b9,bH,2766718,10980012,-1058870,bI,bL,4554459,cP,10123022],p [c,e,l,d,g,i,b,h,j,dF,bB,t,z,y,A,x,ho] [2,w,M,15657108,35427462,b0,I,V,ba,bu,1796537,J,N,bU,dn,bu,bh],p [c,e,l,d,g,f,o,b,h,j,bB,t,z,bS,x,A,eY] [6,bD,b3,di,ci,cf,bh,b5,bf,bg,bm,b2,b4,cr,bJ,27326754,bM],p [c,e,q,f,o,b,h,j,b7,cp,dt,A,cS,cT,cj,e8,bV] [1,bN,14676151,7590059,7828554,bG,b9,bH,7828554,13746730,-4235480,4554459,bI,bK,bL,15656458,19280166],p [c,e,d,f,o,b,h,j,eJ,dt,A,cS,cT,cj,y,x,cw] [3,cK,15656458,7113719,7829204,cL,cu,cs,25583732,2950018,13663377,cO,cE,cH,d8,cJ,30369066],p [c,e,d,i,b,h,d0,dt,A,cS,cT,cj,y,e8,e9,cB,f7] [1,bN,13746730,238495,bG,b9,11795555,3593074,4554459,bI,bK,bL,cI,3966351,5877379,bH,cP],p [c,e,d,g,i,b,h,j,cp,dt,A,cS,cT,cj,y,f8] [1,bN,7828554,11795555,238495,bG,b9,bH,cP,3593074,4554459,bI,bK,bL,cI,7829204],p [c,e,d,g,f,o,b,h,j,bO,A,cS,cT,cj,bS,x,f9] [3,cK,15656458,30369066,dk,dl,cL,cu,cs,bm,13663377,cO,cE,cH,d8,cJ,25583732],p [c,e,d,bb,i,b,h,j,A,bX,t,W,U,x,cw,ed,fv] [2,w,27493460,bU,b0,I,V,ba,dn,1796537,J,M,N,bu,68703592,bu,bh],p [c,e,d,g,f,o,b,h,A,bX,t,W,U,x,y,cB,ee] [6,bD,di,ci,cf,bh,b5,bf,27326754,bm,b2,b3,b4,bJ,cr,bg,bM],p [c,e,d,g,f,o,b,h,j,A,bX,t,W,U,x,y,eg] [6,bD,cQ,ci,cf,bh,b5,bf,bg,27326754,bm,b2,b3,b4,bJ,cr,bM],p [c,e,B,l,d,b,A,z,bR,y,bY,x,co,ev,cz,cw,cU] [2,w,J,M,15657108,I,dn,N,1796537,bU,bu,ct,bh,V,b0,35904452,ba],p [c,e,B,l,d,i,b,A,z,bR,y,bY,x,co,ev,dS,cU] [2,w,J,M,15657108,35904452,I,dn,N,1796537,bU,bu,ct,bh,V,35427462,ba],p [c,d,g,f,o,b,h,bi,bj,U,bE,t,W,x,cV,y,gG] [6,di,ci,cf,bh,b5,bf,23676962,w,b4,bm,b2,b3,15349260,bM,cr,bg],p [c,g,q,i,b,h,j,cl,bi,bj,U,bE,t,W,x,cV,gH] [6,59307162,88072506,bC,b5,bf,bg,46975224,23676962,w,b4,-6354195,b2,b3,bJ,cQ,93946548]]
@[reducible] def c10:List FQ.C:=[p [c,d,f,o,b,h,j,bi,bj,U,bE,t,W,x,cV,y,cw] [6,di,cf,bh,b5,bf,bg,23676962,w,b4,bm,b2,b3,bJ,bM,cr,ci],p [c,d,g,f,o,b,h,bT,bi,bj,U,bE,t,W,e9,cB,eH] [6,di,ci,cf,bh,b5,bf,cr,23676962,w,b4,bm,b2,b3,1685702,bg,bM]]
@[reducible] def c11:List FQ.C:=[p [b1,e,bc,bd,d,i,be,ca,j,he,b7,hf,bq,bA,bk,bl,br,hg] [2,w,J,M,5455300,b0,I,7446668,ba,10060752,1832112,10060752,8299330,6834232,5654168,cD,N,b9],p [c,B,l,d,g,q,bs,f,o,b,h,j,b8,cb,b6,hl,eO,cc] [30,bz,bt,cM,d4,77877826,94320632,d3,cG,bw,bo,bx,59181760,df,197744454,19233957,bv,d5],p [c,e,l,d,g,f,b,h,cZ,b6,eR,bB,t,z,cc,y,cB,eS] [14,12774272,5154212,149301052,78718492,39814238,15061466,3501484,82854464,62245206,cN,6750129,2467752,6404916,63003816,60320238,23519762,63003816],p [c,l,d,g,q,bs,f,o,b,h,D,b8,bB,t,z,cc,d1,d2] [30,bt,cM,d4,ch,ce,d3,cG,bw,bo,bx,cg,bn,bz,bv,d5,dZ,-27373440],p [c,l,d,g,q,bs,f,o,b,h,D,b8,bB,t,z,cc,bi,bj] [30,bt,cM,d4,ch,ce,d3,cG,bw,bo,bx,cg,bn,bz,bv,d5,dY,cR],p [c,l,d,g,q,bs,f,o,b,h,D,b8,bB,t,z,cc,e0,dH] [30,bt,cM,d4,ch,ce,d3,cG,bw,bo,bx,cg,bn,bz,bv,d5,170371014,df],p [c,l,d,g,f,o,b,h,j,bB,t,z,cc,bS,cv,x,d1,d2] [10,3681580,137467300,50062756,40768218,cN,10758190,da,16799830,10986259,1762680,4574940,bM,-6232022,-51167464,59181760,-65914818,-9124480],p [c,l,d,g,f,o,b,h,j,bB,t,z,cc,bS,cv,x,bi,bj] [30,bt,cM,d4,d3,cG,bw,bo,bx,bn,bz,bv,d5,-18696066,cC,177545280,dY,cR],p [c,l,d,g,f,o,b,h,j,bB,t,z,cc,bS,cv,x,e0,dH] [10,3681580,137467300,50062756,40768218,cN,10758190,da,16799830,10986259,1762680,4574940,bM,-6232022,-51167464,59181760,56790338,cR],p [c,B,l,d,g,i,b,bp,D,bT,b8,cb,cd,eQ,dF,eZ,f0,z] [2,J,M,53601900,49081024,b0,I,V,ba,3615784,V,w,29160134,7284022,2551482,21660952,3118489,N],p [c,e,d,g,f,o,b,h,j,b7,bT,b6,bO,t,W,f2,e5,dr] [3,cK,41240190,4785334,dk,dl,cL,cu,cs,842851,d8,37504087,bm,cO,cE,cF,cH,cF],p [c,e,d,g,f,o,b,h,j,b7,bT,b6,bO,f4,ds,du,e6,dr] [3,cK,41240190,4785334,dk,dl,cL,cu,cs,842851,d8,37504087,bm,cF,cO,cE,cH,cF],p [c,e,d,g,f,o,b,h,j,b7,bT,b6,bO,f6,ds,e7,cj,dr] [3,cK,41240190,4785334,dk,dl,cL,cu,cs,842851,d8,37504087,bm,cF,cO,cE,cH,cF],p [c,d,g,f,o,b,h,D,bT,cp,cb,bO,fc,fd,fe,ea,ff,dr] [3,33662941,14035333,dk,dl,cL,cu,cs,97381,7577249,cK,bm,9249999,cO,cE,6586935,cH,4378242],p [c,e,B,l,d,g,q,f,o,b,h,D,b8,b6,cx,r,fr,fs] [30,df,bz,bt,dh,d9,ch,db,d6,bw,bo,bx,cg,170371014,ce,cC,bn,bv],p [c,e,eI,g,i,b,h,j,r,A,bX,t,W,U,x,y,dM,ee] [2,w,15659708,35427462,b0,I,V,ba,bh,40425734,-2118065,J,M,N,bu,bU,bh,cN],p [c,e,d,q,bb,f,o,b,j,bp,b6,r,bX,t,W,U,x,eh] [2,w,134330296,85148590,762860,42355606,42832596,I,ba,V,97227706,-53168312,18297809,J,M,N,bu,53668524],p [c,e,d,g,i,b,h,j,r,A,bX,t,W,U,x,bS,cv,eg] [2,w,27493460,35427462,b0,I,V,ba,bh,40425734,-2118065,J,M,N,bu,bU,bh,cN],p [c,e,d,g,q,f,o,b,h,cZ,b6,r,bX,t,W,U,cB,eS] [10,cR,137467300,50062756,6232022,40768218,cN,10758190,da,59181760,56790338,-51167464,10986259,1762680,3681580,4574940,16799830,bM],p [c,e,B,d,g,q,f,o,b,h,D,b8,b6,cx,r,fG,du,ei] [30,df,bz,dh,d9,ch,db,d6,bw,bo,bx,cg,170371014,ce,cC,bn,bt,bv],p [c,e,l,d,i,b,j,bp,D,b8,cd,bQ,r,cl,A,fH,t,ei] [2,w,M,24791494,b0,I,268648,V,3091318,1884572,3124422,5326176,14594168,7066784,16992550,-3118489,J,N],p [c,e,B,l,d,i,b,b7,r,dz,A,z,bR,cy,y,dA,fU,co] [200,182489600,35253600,73631600,386155300,47699000,215163800,708549240,946092220,708549240,5637273200,91498800,3536315,189218444,3327613000,3069935392,139197244,8430109020],p [c,e,B,l,d,g,bs,b,A,z,bR,cy,y,bY,x,dA,cz,dC] [2,w,J,M,23160288,35904452,da,I,dn,N,4297597,V,bU,1832112,6834232,5643850,b0,45671128],p [c,e,B,l,d,b,r,A,z,cy,y,bY,x,dA,er,co,cz,cw] [1,bN,bI,bK,1734420,bG,1250530,7055519,bL,b9,cI,10761780,3417116,dg,7344664,14240370,238495,17952226],p [c,e,B,l,d,i,b,r,A,z,cy,y,bY,x,dA,er,co,dS] [1,bN,bI,bK,1734420,17952226,bG,1250530,7055519,bL,b9,cI,10761780,3417116,dg,7344664,14240370,17713731],p [c,e,B,l,i,b,bp,cd,r,dz,A,bZ,z,cy,y,x,g8,dT] [468,427025664,82493424,172297944,111615660,503483292,54430983,62518340,272828773,1333036795,8009291538,1041284756,214107192,43679558,7724096080,2332910788,18939067,3557085617],p [c,e,B,l,d,b,bp,r,A,z,bR,y,bY,x,co,cz,cw,cU] [1,bN,bI,bK,8078660,bG,b9,b9,5054671,bL,1085848,cI,5417964,dd,10580370,238495,10198940,bH],p [c,e,B,l,d,i,b,bp,r,A,z,bR,y,bY,x,co,dS,cU] [1,bN,bI,bK,8078660,10198940,bG,b9,b9,5054671,bL,1085848,cI,5417964,dd,10580370,9960445,bH],p [c,e,B,l,d,g,bs,b,bp,b6,r,z,bR,y,x,cz,cU,dC] [2,w,J,M,26993248,20397880,5417964,I,V,726586,-4917752,N,3526187,bU,ct,b0,ba,26578704],p [c,e,B,l,i,b,cZ,cd,bQ,r,dz,A,bZ,z,cy,y,dT,gg] [4,3649792,705072,1472632,953980,4303276,36243864,15485212,3167,5011621,17266127,97292918,14240370,1829976,1000424,51067048,30934591,11287700],p [c,e,B,l,d,bb,i,b,bp,cZ,r,dz,A,bZ,z,y,dT,gm] [2,w,J,M,3460876,1239850,b0,I,V,ct,V,4232148,27037934,3118489,N,32036280,15068076,ba],p [c,e,B,l,i,b,D,bQ,r,A,bZ,z,bF,dD,bY,y,gn,go] [8,7299584,1410144,2945264,1907960,8606552,23672704,33230680,134399396,172311744,26413701,3659952,10232840,1000424,76743160,133104520,31748804,24703116]]
@[reducible] def c12:List FQ.C:=[p [c,e,B,l,bb,i,b,D,r,A,bZ,z,bF,gp,ey,dD,y,gq] [6,bD,b2,b3,15656162,bC,b5,cJ,23830536,74987826,13857375,b4,7674630,7944812,45212596,cu,38959632,36830052],p [c,e,B,l,d,g,bs,i,b,D,r,A,z,bR,bF,dD,y,dC] [2,w,J,M,27493460,24923010,3417116,b0,I,cP,-916056,7276806,N,2025551,dd,b9,bU,26578704],p [c,e,B,l,d,g,i,b,j,r,cl,A,bZ,z,dD,bS,cv,x] [2,w,J,M,27493460,7203874,b0,I,ba,7943512,17719136,24995942,4619125,N,b9,-37600414,5442452,bu],p [c,e,B,l,d,g,bs,i,b,D,r,A,z,bR,bF,gv,y,dC] [1,bN,bI,bK,18748850,17463625,458028,238495,bG,2959088,-1708558,1137343,bL,1950673,1279105,125053,19139125,17040942],p [c,e,B,l,d,i,b,D,cd,bQ,r,A,bZ,z,bF,eB,eC,eD] [6,bD,b2,b3,39499670,bC,b5,cJ,98467782,56838532,157516080,115004786,21360555,b4,7674630,20502696,1360608,bf],p [c,e,B,l,bb,i,b,D,cd,bQ,r,A,bZ,z,bF,eB,eC,eD] [6,bD,b2,b3,39499670,bC,b5,cJ,58968112,56838532,157516080,115004786,21360555,b4,7674630,20502696,1360608,bf],p [c,e,B,l,d,bb,i,b,j,bp,D,b8,bQ,r,cl,A,z,gy] [2,w,J,M,21667072,3124422,b0,I,268648,V,3091318,1884572,5326176,14594168,7066784,16992550,N,3118489],p [c,B,l,d,g,q,f,o,b,h,D,b8,cx,r,d1,d2,U,gz] [30,bz,bt,dh,d9,ch,db,d6,bw,bo,bx,cg,ce,cC,dZ,-27373440,bv,bn],p [c,l,d,g,q,f,o,b,h,D,b8,cx,r,d1,d2,U,gA,t] [30,bt,dh,d9,ch,db,d6,bw,bo,bx,cg,ce,cC,dZ,-27373440,bv,bn,bz],p [c,B,l,d,bb,i,b,j,bp,D,b8,bQ,r,cl,d1,d2,U,gB] [2,J,M,21667072,3124422,b0,I,268648,V,3091318,1884572,5326176,14594168,7066784,15167654,-1824896,N,3118489],p [c,B,l,d,g,q,f,o,b,h,D,b8,cx,r,bi,bj,U,gC] [30,bz,bt,dh,d9,ch,db,d6,bw,bo,bx,cg,ce,cC,dY,cR,bv,bn],p [c,g,f,o,b,h,r,bi,bj,U,bE,t,W,x,cV,y,dM,cB] [30,397629408,39824274,46979124,bw,bo,93938748,306262306,cR,bv,-8281413,bz,bt,177545280,cM,311225454,93938748,bx],p [c,d,g,i,b,h,j,r,bi,bj,U,bE,t,W,x,y,dM,gI] [6,cQ,106282386,bC,b5,bf,bg,46975224,117627410,w,b4,-6354195,b2,b3,bJ,99828390,46975224,cG],p [c,g,i,b,h,j,r,bi,bj,U,bE,t,W,x,cV,y,eh,gJ] [6,106290186,bC,b5,bf,bg,-3900,23669162,w,b4,-6354195,b2,b3,bJ,82488180,99832290,3900,46983024],p [c,g,i,o,b,h,j,r,bi,bj,U,bE,t,W,x,y,eF,ey] [15,53766081,707958,2869467,d7,dj,dc,5729184,70650773,4562240,dm,-14450754,de,5522370,88772640,134992632,97371291,103100475],p [c,d,g,i,b,h,j,r,bi,bj,U,bE,t,W,x,y,eF,gX] [6,cQ,106282386,bC,b5,bf,bg,-17754528,-11832094,w,b4,9828243,b2,b3,bJ,99828390,cJ,64729752],p [c,g,i,b,j,bp,cd,r,bi,bj,U,bE,t,W,x,bS,cv,eH] [6,138255150,bC,b5,bg,bf,78492480,64982856,153642674,w,b4,-9355467,b2,b3,bJ,21335910,63482220,159472224],p [c,B,l,d,bb,i,b,j,bp,D,b8,bQ,r,cl,bi,bj,U,h0] [6,b2,b3,65001216,9373266,bC,b5,805944,bf,9273954,5653716,15978528,43782504,21200352,47327858,w,b4,9355467],p [c,B,l,d,g,f,b,h,j,D,b8,cb,bQ,cx,r,cl,dH,U] [42,7403256,15462636,449094614,205041630,167900670,45184398,10504452,9589341,60969945,42207834,7572782,39309316,88958730,-13238616,75188994,30750034,19214748]]
@[reducible] def c13:List FQ.C:=[p [c,e,d,g,q,bs,f,o,b,h,j,b8,b6,bO,t,W,f1,e5,dq] [15,13686720,dG,75094134,38938913,47160316,28193550,31770975,d7,dj,dc,29590880,85185507,bn,de,5522370,cq,dm,cq],p [c,e,d,g,q,bs,f,o,b,h,j,b8,b6,bO,f3,ds,du,e6,dq] [15,13686720,dG,75094134,38938913,47160316,28193550,31770975,d7,dj,dc,29590880,85185507,bn,cq,de,5522370,dm,cq],p [c,e,d,g,q,bs,f,o,b,h,j,b8,b6,bO,f5,ds,e7,cj,dq] [15,13686720,dG,75094134,38938913,47160316,28193550,31770975,d7,dj,dc,29590880,85185507,bn,cq,de,5522370,dm,cq],p [c,d,g,q,bs,f,o,b,h,j,b8,cb,bO,t,W,fa,ea,fb,dq] [15,dG,75094134,38938913,47160316,28193550,31770975,d7,dj,dc,29590880,13686720,bn,de,59391,5462979,98872227,dm,cq],p [c,e,d,q,f,o,b,h,j,fA,b6,r,bX,t,W,U,x,fB,fC] [6,bD,cQ,43789418,34473482,35904452,b5,bf,bg,ci,94149510,-60738132,11598031,b2,b3,b4,bJ,ci,50062756]]
end _F629_0
private theorem _k0:FQ.allOk 1 _F629_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F629_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 5 _F629_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 6 _F629_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 7 _F629_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 8 _F629_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 9 _F629_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 11 _F629_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 15 _F629_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 16 _F629_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 16 _F629_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 17 _F629_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 17 _F629_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 18 _F629_0.c13=true:=by decide +kernel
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
  have m3:=h.pay.pole.1;have m5:=h.pay.floor;have m6:=h.pay.pos;have m8:=h.q.he.2;have m9:=h.q.hv.1;have x1:=h.q.hc;have x2:=h.q.hL;have x3:=h.q.hi;have x6:=h.q.hX;have x8:=h.limit;have x9:=h.cz;have u0:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q6,q7,y2,t9⟩|⟨q6,q7,y2,t9,w9⟩|⟨q6,q7⟩|⟨q6,q7,y2⟩|⟨q6,q7⟩|⟨q6,q7,y2⟩|⟨q6,q7,y2⟩|⟨q6,q7⟩
  ·exact FQ.g15 _k8 0 x1 x3 u0 h.so x9 m6 m3 un ue ezr erz q6 q7 y2 t9
  ·exact FQ.g15 _k8 1 x1 x3 u0 h.so m6 m3 un ue ezr erz q6 q7 y2 t9 w9
  ·rcases h.noGPay with q0|⟨q0,y0⟩|q0
   ·exact _P fun z=>FQ.f8 _k5 0 h.q.he.1 m9 h.q.hv.2 h.b0 h.so az hz.hw q6 q0
   ·exact FQ.g16 _k9 0 x1 x2 x6 m9 h.q.hr u0 x9 m5 ez ezr erz az hz.hw q6 q7 y0
   ·rcases h.zeros60 with ⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1,o4,y8⟩|⟨q2,y1,o4,y8⟩|⟨q2,y1,o4,y8⟩|⟨q2,y1,o4,y8⟩|⟨q2,y1,o4,y8⟩
    ·exact FQ.g16 _k9 1 x1 x2 x6 m9 u0 x9 un ez ezr erz az hz.hw q6 q7 q0 y1
    ·exact FQ.g16 _k9 2 x1 x2 x6 m8 x3 u0 x9 x8 m3 un ez ezr q6 q7 q0 y1
    ·exact FQ.g16 _k9 3 x1 x2 x6 h.q.he.1 x3 m9 h.q.hr u0 x9 x8 ut erz q6 q7 q2 y8
    ·exact FQ.g16 _k9 4 x1 x2 x6 m8 x3 m9 u0 x9 x8 m3 un ezr erz q6 q7 y8
    ·exact FQ.g16 _k9 5 x1 x2 x6 m9 h.q.ha u0 x9 re ut ue erz q6 q7 q2 o4 y8
    ·rcases step53 p (5019) with q1|q1
     ·rcases h.vCases with q3|⟨q3,y4,o6,t0,w0,w7⟩
      ·rcases h.neg hz with q5|⟨q5,y6⟩
       ·rcases step53 a (3) with q8|q8
        ·exact FQ.g16 _k9 6 x1 x2 x6 u0 x9 x8 ut ez q6 q7 q2 y8 q1 q3 q5 q8
        ·exact FQ.g16 _k9 7 x1 x2 x6 m8 x3 u0 x9 x8 ut erz q6 q7 q2 y8 q3 q8
       ·exact FQ.g16 _k9 8 x1 x2 x6 m8 u0 x9 x8 m3 ut ue ez q6 q7 y8 q3 q5
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       exact FQ.g16 _k9 9 x1 x2 x6 x3 u0 x9 m3 q6 q7 y8 q1 q3 y4 w7 ve vr
     ·exact FQ.g16 _k9 10 x1 x2 x6 x3 m9 u0 x9 x8 m3 un ezr erz q6 q7 y8 q1
    ·exact FQ.g17 _k11 0 x1 x2 x6 m8 u0 x9 x8 m3 h.oddLimit un ay ez ezr erz q6 q7 y8
  ·exact FQ.g16 _k9 11 x1 x2 x6 m9 u0 m5 um rb ez ezr erz az hz.hw q6 q7 y2
  ·rcases h.noGPay with q0|⟨q0,y0⟩|q0
   ·exact _P fun z=>FQ.f8 _k5 1 h.q.he.1 m9 h.q.hv.2 h.b0 h.so az hz.hw q6 q0
   ·exact FQ.g16 _k9 12 x1 x2 x6 m9 h.q.hr u0 x9 m5 ez ezr erz az hz.hw q6 q7 y0
   ·exact FQ.g16 _k9 13 x1 x2 x6 m9 u0 x9 m3 un ez ezr erz az hz.hw q6 q7 q0
  ·exact FQ.g15 _k8 2 x1 x2 m8 x3 h.b0 h.so x9 m6 ut uk ez kwz q6 q7 y2
  ·exact FQ.g15 _k8 3 x1 x2 x6 m8 x3 h.b0 h.so m6 ut uk ez kwz q6 q7 y2
  ·exact FQ.g15 _k8 4 x1 x2 x6 m8 x3 h.b0 h.so x9 m6 ut uk ez kwz q6 q7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m3:=h.pay.pole.1;have m6:=h.pay.pos;have m8:=h.q.he.2;have m9:=h.q.hv.1;have x3:=h.q.hi;have x6:=h.q.hX;have x9:=h.cz;have u1:=h.b0;have u2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q6,q7⟩|⟨q6,q7,y2⟩|⟨q6,q7,y2⟩|⟨q6,q7⟩
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k9 14 h.q.hL x6 m8 x3 u1 u2 x9 m6 m3 un uv uk cm hg q7 q0
   ·exact FQ.g17 _k11 1 h.q.hL x6 m8 x3 m9 h.q.ha u1 u2 x9 m6 m3 av cm hg q6 q7 q0
  ·exact FQ.g16 _k9 15 h.q.hL x6 m8 x3 u1 u2 x9 m6 ut uv cm ie gr her q7 y2
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k9 16 x6 m8 x3 u1 u2 x9 m6 m3 un uv cm hg q6 q7 y2 q0
   ·rcases h.vCases with q2|⟨q2,y1,o4,y8,t8,t3⟩
    ·rcases h.bucket hg with q1|⟨q1,o2⟩|⟨q1,o2⟩|⟨q1,o2⟩
     ·rcases h.uCases with q3|⟨q3,y4,o6,t0,w0⟩
      ·rcases step53 k (512) with q5|q5
       ·exact FQ.g16 _k9 17 h.q.hc x6 m9 u1 u2 x9 m6 m3 ef her q6 q7 y2 q1 q3 q5
       ·exact FQ.g16 _k9 18 h.q.hc x6 m8 x3 h.bi x9 m6 m3 her q6 q7 y2 q2 q1 q3 q5
      ·exact FQ.g17 _k11 2 h.q.hc x6 m8 x3 u1 x9 m6 um hg ef q6 q7 y2 q0 q2 y4 o6
     ·exact FQ.g17 _k11 3 x6 m8 x3 m9 h.q.ha u1 u2 x9 m6 ut av q6 q7 y2 q0 q1 o2
     ·exact FQ.g17 _k11 4 x6 m8 x3 m9 h.q.ha u1 u2 x9 m6 ut av q6 q7 y2 q0 q1 o2
     ·exact FQ.g17 _k11 5 x6 m8 x3 m9 h.q.ha u1 u2 x9 m6 ut av q6 q7 y2 q0 q1 o2
    ·rcases step53 r (1025) with q1|q1
     ·exact _P fun z=>FQ.f5 _k2 0 hg q6 q0 y1 y8 q1
     ·rcases h.bucket hg with q3|⟨q3,y4⟩|⟨q3,y4⟩|⟨q3,y4⟩
      ·rcases splitGap53 h.q.hp (by decide) (512) with q5|q5
       ·exact _P fun z=>FQ.f2 _k1 0 m8 q1 q5
       ·exact FQ.g16 _k9 19 h.q.hc x6 m8 x3 u1 u2 x9 m6 m3 q6 q7 y2 q2 t3 q3 q5
      ·exact FQ.g17 _k11 6 x6 m8 x3 u1 u2 x9 m6 m3 q6 q7 y2 q0 q2 y1 t3 q3 y4
      ·exact FQ.g17 _k11 7 x6 m8 x3 u1 u2 x9 m6 m3 q6 q7 y2 q0 q2 y1 t3 q3 y4
      ·exact FQ.g17 _k11 8 x6 m8 x3 u1 u2 x9 m6 m3 q6 q7 y2 q0 q2 y1 t3 q3 y4
  ·exact FQ.g17 _k11 9 h.q.hL x6 m8 x3 h.bi x9 h.pay.floor ut uv av cm ie gr her hw q6 q7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m3:=h.pay.pole.1;have m6:=h.pay.pos;have m8:=h.q.he.2;have m9:=h.q.hv.1;have x1:=h.q.hc;have x3:=h.q.hi;have x9:=h.cz;have u1:=h.b0;have u2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k13 0 x1 m8 x3 m9 h.q.ha u1 u2 x9 m6 m3 av hg hs hL hX wax0 wax1 q0
    ·exact FQ.g17 _k11 10 x1 m8 x3 u1 u2 x9 m6 m3 un uv hg hs hL hX wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k13 1 x1 m8 x3 m9 h.q.ha u1 u2 x9 m6 m3 av hg hs wax0 wax1 wax2 wax3 q0
    ·exact FQ.g17 _k11 11 x1 m8 x3 u1 u2 x9 m6 m3 un uv hg hs wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k13 2 x1 m8 x3 m9 h.q.ha u1 u2 x9 m6 m3 av hg hs wax0 wax1 wax2 wax3 q0
    ·exact FQ.g17 _k11 12 x1 m8 x3 u1 u2 x9 m6 m3 un uv hg hs wax0 wax1 wax2 wax3 q0
   ·rcases h.vCases with q0|⟨q0,y0,y3,o3,t5,m0⟩
    ·rcases step53 k (0) with q2|q2
     ·rcases h.uCases with q1|⟨q1,o2,t6,t4,w3⟩
      ·rcases step53 i (0) with q3|q3
       ·exact FQ.g16 _k9 20 x1 m9 u1 u2 x9 m6 m3 un ue hk q4 wax0 wax1 wax2 q2 q3
       ·exact FQ.g16 _k9 21 x1 m8 u1 u2 x9 m6 m3 re hk q4 wax0 wax1 wax2 q0 q1 q3
      ·exact FQ.g16 _k9 22 x1 m8 h.bi x9 m6 uk hk q4 wax0 wax1 wax2 q0 q2 q1 o2 t4
     ·exact FQ.g16 _k9 23 x1 m8 x3 h.bi x9 m6 m3 ue hk q4 wax0 wax1 wax2 q0 q2
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
     ·exact _P fun z=>FQ.f2 _k1 1 m8 vr q2
     ·exact FQ.g16 _k9 24 x1 m8 x3 u1 u2 x9 m6 m3 hs q4 wax0 wax1 wax2 q0 m0 q2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g18 _k13 3 m8 x3 m9 h.q.ha u1 u2 x9 m6 m3 av cm hs hL hX xmu q4 y q0
   ·exact FQ.g17 _k11 13 m8 x3 u1 u2 x9 m6 ut uv ue cm hs rv lmu xmu q4 y q0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m3:=h.pay.pole.1;have m5:=h.pay.floor;have m6:=h.pay.pos;have m7:=h.q.he.1;have m8:=h.q.he.2;have m9:=h.q.hv.1;have x0:=h.q.hv.2;have x1:=h.q.hc;have x2:=h.q.hL;have x3:=h.q.hi;have x5:=h.q.ha;have x6:=h.q.hX;have x9:=h.cz;have u0:=h.bi;have u1:=h.b0;have u2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q4|⟨q4,y9⟩|⟨q4,y9⟩|⟨q4,y9⟩
  ·specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k5 2 m9 x0 x5 u1 u2 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k5 3 m9 x0 x5 u1 u2 hg hw high.eq wax0
   ·rcases h.uCases with q0|⟨q0,y0,y3,o3,t5⟩
    ·rcases step53 r (1023) with q2|q2
     ·exact _P fun z=>FQ.f8 _k5 4 m9 x0 x5 u1 u2 hg high.eq wax0 q2
     ·rcases splitGap53 h.q.hp (by decide) (511) with q1|q1
      ·exact _P fun z=>FQ.f2 _k1 2 m8 q2 q1
      ·exact _P fun z=>FQ.f7 _k4 0 m9 x0 u1 u2 ie hw wax0 q1
    ·exact _P fun z=>FQ.f8 _k5 5 m9 x0 u1 u2 hg hw high.eq wax0 y3
   ·exact FQ.g17 _k11 14 x1 x2 x6 m8 x3 m9 u1 u2 x9 m6 ut av hg la high.eq wax0 wax1
   ·rcases h.uCases with q0|⟨q0,y0,y3,o3,t5⟩
    ·rcases step53 r (819) with q2|q2
     ·rcases step53 i (0) with q1|q1
      ·exact _P fun z=>FQ.f8 _k5 6 m9 x5 u1 u2 hg high.eq wax0 q2 q1
      ·rcases step53 r (818) with q3|q3
       ·exact _P fun z=>FQ.f8 _k5 7 m9 x0 x5 u1 u2 hg high.eq wax0 q3
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
        ·rcases step53 k (613) with q8|q8
         ·exact _P fun z=>FQ.f6 _k3 0 m9 x0 u1 u2 wax0 q3 q8
         ·exact FQ.g16 _k9 25 x1 m8 x0 u0 x9 m6 m3 q4 wax0 wax1 wax2 wax3 q0 q1 q3 q8
        ·exact _P fun z=>FQ.f9 _k6 0 m9 x0 u1 u2 ya hg high.eq wax0 q2 q5
     ·rcases h.vCases with q1|⟨q1,o2,t6,t4,w3,w4⟩
      ·rcases h.highCash64 high with ⟨q3,y4⟩|q3|⟨q3,y4,o6,t0⟩|⟨q3,y4,o6,t0⟩
       ·rcases splitGap53 h.q.hp (by decide) (409) with q5|q5
        ·exact _P fun z=>FQ.f2 _k1 3 m8 q2 q5
        ·exact FQ.g16 _k9 26 x1 m8 x3 u1 u2 x9 m6 q4 wax0 wax1 wax2 wax3 q0 q1 q3 q5
       ·rcases splitGap53 h.q.hp (by decide) (409) with q5|q5
        ·exact _P fun z=>FQ.f2 _k1 3 m8 q2 q5
        ·exact FQ.g17 _k11 15 x1 m7 x3 u0 x9 m6 m3 high.eq q4 wax0 wax1 wax2 wax3 q0 q1 q3 q5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
        ·exact _P fun z=>FQ.f2 _k1 4 ay y4 q5
        ·rcases step53 r (820) with q8|q8
         ·exact FQ.g18 _k13 4 x1 m8 m9 u1 u2 x9 m6 m3 ya hg high.eq wax0 wax1 wax2 wax3 q0 q5 q8
         ·exact FQ.g16 _k9 27 x1 m8 x3 u1 u2 x9 m6 m3 q4 wax0 wax1 wax2 wax3 q0 q1 q8
       ·exact FQ.g17 _k11 16 x1 m8 m9 x0 u1 u2 x9 m3 m5 hg high.eq wax0 wax1 wax2 wax3 q0 o6
      ·rcases step53 r (820) with q3|q3
       ·exact _P fun z=>FQ.f5 _k2 1 hg high.eq wax0 o2 t4 q3
       ·exact FQ.g17 _k11 17 x1 m8 x3 u0 x9 m6 m3 high.eq q4 wax0 wax1 wax2 wax3 q0 q1 o2 q3
    ·exact FQ.g17 _k11 18 x1 m8 x3 m9 u1 u2 x9 m6 um hg high.eq wax0 wax1 wax2 wax3 y0 y3
   ·exact FQ.g17 _k11 19 x1 x2 m8 x3 m9 u1 u2 x9 m6 ut av hg la high.eq wax0 wax1 wax2
   ·exact FQ.g17 _k11 20 x1 x6 m8 u0 x9 m3 m5 ut av ie lm high.eq high.w2 q4 wax0 wax1 wax2
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,y0⟩|⟨q0,y0,y3,o3⟩|⟨q0,y0,y3,o3⟩|⟨q0,y0,y3,o3,t5⟩|⟨q0,y0,y3,o3,t5⟩
     ·rcases h.vCases with q2|⟨q2,y1,o4,y8,t8,t3⟩
      ·rcases splitGap53 h.q.hp (by decide) (340) with q1|q1
       ·exact _P fun z=>FQ.f6 _k3 1 m8 m9 x0 x5 hg lm q1
       ·rcases h.uCases with q3|⟨q3,y4,o6,t0,w0⟩
        ·rcases step53 T (760) with q5|q5
         ·rcases step53 p (3351) with q8|q8
          ·rcases step53 a (1) with q9|q9
           ·exact _P fun z=>FQ.f11 _k7 0 m9 un ie lm high.eq q4 wax0 y0 q1 q5 q8 q9
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y5|y5
            ·exact _P fun z=>FQ.f2 _k1 5 ay q9 y5
            ·rcases step53 k (1108) with o0|o0
             ·exact _P fun z=>FQ.f8 _k5 8 m9 x0 ie lm high.eq q4 wax0 o0
             ·exact FQ.g17 _k11 21 x1 x2 x6 m8 u0 x9 un high.eq high.w5 q4 wax1 eq7 y0 q2 q5 q8 o0
          ·rcases step53 w (1366) with q9|q9
           ·rcases step53 k (1108) with y5|y5
            ·exact _P fun z=>FQ.f8 _k5 9 m9 ie lm high.eq q4 wax0 q1 q9 y5
            ·rcases step53 b (0) with o0|o0
             ·rcases step53 i (0) with o1|o1
              ·rcases step53 p (3406) with o7|o7
               ·rcases step53 k (1109) with o5|o5
                ·exact _P fun z=>FQ.f7 _k4 1 m7 lm high.eq q4 wax0 o1 o5
                ·exact _P fun z=>FQ.f9 _k6 1 m7 un high.eq q4 eq7 y0 q5 q9 o7 o5
               ·rcases step53 k (1109) with o5|o5
                ·exact _P fun z=>FQ.f7 _k4 1 m7 lm high.eq q4 wax0 o1 o5
                ·exact FQ.g17 _k11 22 x1 x2 x6 m8 x3 x5 x9 q4 wax1 eq7 y0 q2 q1 q3 q5 o0 o5
              ·exact FQ.g17 _k11 23 x1 x2 x6 m8 x9 high.eq q4 wax1 y0 q2 q1 q3 q5 q9 y5 o0 o1
             ·exact FQ.g17 _k11 24 x1 x2 x6 m8 u0 x9 high.eq q4 wax1 y0 q2 q1 q3 q5 q9 y5 o0
           ·rcases splitGap53 h.q.hp (by decide) (341) with y5|y5
            ·exact _P fun z=>FQ.f7 _k4 2 m8 m9 x0 lm high.eq q4 q9 y5
            ·exact FQ.g17 _k11 25 x1 x2 x6 u0 x9 m5 ie high.eq high.w5 q4 wax0 wax1 y0 q2 q3 q8 y5
         ·rcases step53 k (1108) with q8|q8
          ·exact _P fun z=>FQ.f8 _k5 8 m9 x0 ie lm high.eq q4 wax0 q8
          ·rcases step53 p (3355) with q9|q9
           ·rcases step53 b (0) with y5|y5
            ·rcases step53 i (0) with o0|o0
             ·exact _P fun z=>FQ.f8 _k5 10 m7 m5 high.eq high.w5 q4 wax0 q8 q9 o0
             ·rcases splitGap53 h.modT (by decide) (190) with o1|o1
              ·exact _P fun z=>FQ.f2 _k1 6 q3 q5 o1
              ·exact FQ.g17 _k11 26 x1 x2 x6 m8 x9 m5 high.eq q4 wax1 eq7 q2 q1 q3 q8 y5 o0 o1
            ·rcases splitGap53 h.modT (by decide) (190) with o0|o0
             ·exact _P fun z=>FQ.f2 _k1 6 q3 q5 o0
             ·exact FQ.g17 _k11 27 x1 x2 x6 m8 u0 x9 m5 high.eq q4 wax1 eq7 q2 q1 q3 q8 y5 o0
           ·rcases step53 b (0) with y5|y5
            ·rcases step53 i (0) with o0|o0
             ·rcases splitGap53 h.modT (by decide) (190) with o1|o1
              ·exact _P fun z=>FQ.f2 _k1 6 q3 q5 o1
              ·rcases step53 k (1109) with o7|o7
               ·exact _P fun z=>FQ.f7 _k4 1 m7 lm high.eq q4 wax0 o0 o7
               ·exact FQ.g17 _k11 28 x1 x2 x6 m8 x3 x5 x9 m5 hg high.eq wax1 eq7 q2 q3 y5 o1 o7
             ·rcases splitGap53 h.modT (by decide) (190) with o1|o1
              ·exact _P fun z=>FQ.f2 _k1 6 q3 q5 o1
              ·exact FQ.g16 _k9 28 x1 x2 x6 m8 x9 q4 wax1 eq7 q2 q1 q3 q8 q9 y5 o0 o1
            ·rcases splitGap53 h.modT (by decide) (190) with o0|o0
             ·exact _P fun z=>FQ.f2 _k1 6 q3 q5 o0
             ·exact FQ.g16 _k9 29 x1 x2 x6 m8 u0 x9 q4 wax1 eq7 q2 q1 q3 q8 q9 y5 o0
        ·rcases splitGap53 h.q.hp (by decide) (341) with q5|q5
         ·exact _P fun z=>FQ.f6 _k3 2 m8 m9 x0 hg lm o6 q5
         ·rcases step53 T (760) with q8|q8
          ·rcases splitGap53 h.modT (by decide) (189) with q9|q9
           ·exact FQ.g17 _k11 29 x1 x2 x6 u0 x9 um ie lm high.eq high.w5 q4 wax0 wax1 y0 q2 q5 q9
           ·exact _P fun z=>FQ.f2 _k1 7 q3 q8 q9
          ·rcases splitGap53 h.modT (by decide) (189) with q9|q9
           ·exact _P fun z=>FQ.f2 _k1 8 um q8 q9
           ·exact FQ.g17 _k11 30 x1 x2 x6 m8 x0 u0 x9 m5 um high.eq high.w5 q4 wax0 wax1 q2 q5 q9
      ·exact _P fun z=>FQ.f1 _k0 0 q0 t8
     ·rcases splitGap53 h.q.hp (by decide) (340) with q2|q2
      ·exact _P fun z=>FQ.f6 _k3 1 m8 m9 x0 x5 hg lm q2
      ·rcases h.vCases with q1|⟨q1,o2,t6,t4,w3,w4⟩
       ·rcases step53 k (1109) with q3|q3
        ·rcases step53 a (0) with q5|q5
         ·exact FQ.g17 _k11 31 x1 x2 x6 u0 x9 ut lm high.eq q4 wax0 wax1 q0 o3 q2 q1 q3 q5
         ·exact FQ.g17 _k12 0 x1 x2 x6 x0 u0 x9 ut high.eq q4 wax0 wax1 q0 y0 y3 o3 q1 q5
        ·exact FQ.g17 _k12 1 x1 x2 x6 m8 x3 x5 u0 x9 ut high.eq q4 wax1 eq7 q0 o3 q1 q3
       ·exact FQ.g17 _k12 2 x1 x2 x6 m8 x3 u0 x9 m3 high.eq high.w2 q4 wax0 wax1 o3 q1 o2 w4
     ·rcases h.vCases with q2|⟨q2,y1,o4,y8,t8,t3⟩
      ·rcases step53 k (1109) with q1|q1
       ·exact _P fun z=>FQ.f8 _k5 11 m8 lm high.eq q4 wax0 y0 q2 q1
       ·exact FQ.g17 _k12 3 x1 x2 x6 m8 x3 x5 u0 x9 ut high.eq q4 wax1 eq7 q0 o3 q2 q1
      ·exact _P fun z=>FQ.f6 _k3 3 m8 x3 high.w2 y3 q2 y1
     ·exact FQ.g17 _k12 4 x1 x2 x6 m8 u0 x9 ut ie lm high.eq q4 wax0 wax1 q0 y0 y3 o3
     ·exact FQ.g17 _k12 5 x1 x2 x6 x0 u0 x9 ut ie lm high.eq q4 wax0 wax1 q0 y0 y3 o3
    ·exact FQ.g17 _k12 6 x1 x2 x6 m8 x0 u0 x9 m3 m5 ut av lm high.eq high.w2 q4 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q4 with q0|⟨q0,y0⟩|q0
   ·exact FQ.g17 _k12 7 x2 x6 m8 x3 m9 u1 u2 x9 m6 ut av la high.eq q4 y9 y q0
   ·exact FQ.g17 _k12 8 x6 m8 x3 m9 u1 u2 x9 m6 ut av la high.eq q4 y9 y q0 y0
   ·exact FQ.g17 _k12 9 x2 x6 m8 x0 u0 x9 m3 m5 ut av lm high.eq high.w2 q4 y9 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q4 with q0|⟨q0,y0,y3⟩|q0
   ·exact FQ.g17 _k12 10 x2 x6 m8 x3 m9 u1 u2 x9 m6 ut av la high.eq q4 y9 y q0
   ·rcases h.uCases with q2|⟨q2,y1,o4,y8,t8⟩
    ·rcases splitGap53 h.q.hp (by decide) (1023) with q1|q1
     ·exact _P fun z=>FQ.f6 _k3 4 m8 m9 x0 x5 lm q4 q1
     ·rcases h.vCases with q3|⟨q3,y4,o6,t0,w0,w7⟩
      ·rcases h.highCash64 high with ⟨q5,y6⟩|q5|⟨q5,y6,t2,o9⟩|⟨q5,y6,t2,o9⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
        ·exact _P fun z=>FQ.f2 _k1 9 q2 q5 q8
        ·exact FQ.g16 _k9 30 m8 x3 u1 u2 x9 m6 q4 y9 y q0 y0 y3 q2 q1 q3 q8
       ·rcases h.mains60 high with ⟨q8,t1⟩|⟨q8,t1,t7,w1⟩|⟨q8,t1,t7,w1⟩|⟨q8,t1,t7,w1,m1⟩|⟨q8,t1,t7,w1,m1⟩
        ·exact FQ.g17 _k12 11 x3 u1 u2 x9 m6 high.eq q4 y9 y q0 y0 y3 q2 q1 q3 q5 q8
        ·rcases step53 r (2048) with q9|q9
         ·exact FQ.g16 _k9 31 x3 m9 u0 x9 m6 m3 high.w2 q4 y9 y q0 y0 y3 q2 q1 q9
         ·exact FQ.g17 _k12 12 m8 x3 u0 x9 m6 m3 high.eq q4 y9 y q0 y0 y3 q2 q3 q5 q9
        ·rcases step53 w (4096) with q9|q9
         ·exact FQ.g17 _k12 13 x3 u0 x9 m6 m3 high.eq q4 y9 y q0 y0 y3 q2 q1 q3 t7 q9
         ·exact _P fun z=>FQ.f9 _k6 2 m9 u1 u2 high.eq q4 q0 q1 q5 t1 q9
        ·exact _P fun z=>FQ.f7 _k4 3 m9 ie lm high.eq q5 t1
        ·exact _P fun z=>FQ.f7 _k4 3 m9 ie lm high.eq q5 t1
       ·exact FQ.g17 _k12 14 x3 u0 u2 x9 m6 m3 high.eq q4 y9 y q0 y0 y3 q2 q3 y6 t2
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
        ·exact _P fun z=>FQ.f2 _k1 4 ay y6 q8
        ·rcases step53 k (2048) with q9|q9
         ·rcases step53 i (0) with y5|y5
          ·exact _P fun z=>FQ.f8 _k5 12 m9 u1 u2 high.eq q4 q0 y6 q9 y5
          ·exact FQ.g16 _k10 0 m8 u1 u2 x9 m6 m3 q4 y9 y q0 y0 y3 q2 q1 q3 y5
         ·exact FQ.g17 _k12 15 m8 x3 u0 x9 m6 m3 high.eq q4 y9 y q0 y0 y3 q2 q3 y6 q9
      ·rcases splitGap53 h.q.hp (by decide) (1024) with q5|q5
       ·exact _P fun z=>FQ.f7 _k4 4 m8 x0 high.eq high.w2 q4 q3 y4 q5
       ·exact FQ.g17 _k12 16 x3 u0 x9 m3 m5 ie high.eq q4 y9 y q0 y0 y3 q2 q3 y4 q5
    ·rcases splitGap53 h.q.hp (by decide) (1024) with q1|q1
     ·exact _P fun z=>FQ.f6 _k3 5 m8 m9 x0 lm q4 o4 q1
     ·exact FQ.g16 _k10 1 m8 x3 u1 u2 x9 m6 uv q4 y9 y q0 y0 y3 q2 y1 q1
   ·exact FQ.g17 _k12 17 x2 x6 m8 x0 u0 x9 m3 m5 ut av lm high.eq high.w2 q4 y9 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k12 18 x2 x6 m8 x3 u1 x9 m6 m3 ut av cm lm la high.eq high.w2 y9 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalP64At1024x65
section UnitLocalP64At256x65
namespace ProximityPrize.SubmissionBinaryLower
namespace _F629_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def jM:=m 4 (a (s v3 v4) v7)
def jN:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def jO:=s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)
def jP:=a (a (a (a (a (a (a (m 1804296850 (s v0 v1)) (m 1768336785 v1)) (m (-1660918710) v2)) (m 422333818 v3)) (m 949996320 (s v4 v5))) (m (-1372323118) v6)) (m (-378379284) (s v7 v5))) (m 15000000020 v8)
def jQ:=a (a (a (a (a (a (a (m 18324967 (s v0 v1)) (m 17589418 v1)) (m (-16520460) v2)) (m 4260859 v3)) (m 9389746 (s v4 v5))) (m (-13650004) v6)) (m (-3550398) (s v7 v5))) (m 862866 v8)
def jR:=m 2 (k 256)
def jS:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def jT:=s (m 8 v3) (m 4 v7)
def jU:=s (a (m 3 v6) v2) (m 2 v0)
def jV:=m 4 (a (s v3 v4) v5)
def jW:=m 3 (k 256)
def jX:=m 7 (k 256)
def jY:=m (-2) (k 256)
def jZ:=s v4 v6
def l0:=m 4 (a (s v3 v4) v6)
def l1:=a (s (m 4 v2) (m 3 v0)) v1
def l2:=m 2 (a (k 85) z1)
def l3:=s (s jT (k 34)) (m 31 v0)
def l4:=s v0 v1
def l5:=a z0 z1
def l6:=m 4 (k 256)
def l7:=m (-6) (k 256)
def l8:=s v2 v3
def l9:=s v10 (m 2 v5)
def la:=s v1 (m 2 v0)
def lb:=s v16 v17
def lc:=a v4 v0
def ld:=m 2 v11
def bj:=T (a (a (a (a (a (a jQ (m 248347 v9)) (m 1969607 v10)) (m 1175326 v11)) (m 198474 v12)) (m 290045 v13)) (m 477100 v14)) z0
def c:=L z0 v8
def d:=L z0 v0
def g:=L v1 v0
def q:=L l1 (s (m 2 v3) v7)
def W:=L z0 v11
def h:=L z0 v9
def f:=L z0 v10
def b7:=L z0 v5
def cB:=L (a v6 v5) lc
def b3:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def b2:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def fa:=E (a (s v3 v4) v7) z0
def b:=L z0 v12
def I:=L z0 v13
def bg:=L z0 v14
def D:=L (k 256) v11
def dZ:=L (m 0 (k 256)) v14
def l:=L z0 v2
def bk:=L (a v0 v2) z1
def e:=L z0 v1
def fm:=L l1 (s (m 2 v3) v6)
def gT:=L (s (m 2 v6) (m 2 v0)) v7
def gV:=L v6 lc
def ij:=E l0 (k 256)
def h0:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def U:=L (n (k 256)) v12
def V:=L jY v13
def fq:=L z0 v4
def g8:=L z0 v15
def e3:=L (a (a l3 v15) v6) v9
def b6:=L (a (a v6 v0) v2) z1
def cS:=L v7 lc
def b1:=E jM (k 256)
def b4:=L (m (-3) (k 256)) v14
def eE:=L (a (s (m 5 (a (a jT v15) v6)) (m 18 v10)) (m 10 v5)) v9
def jC:=L (a v2 (m 3 v5)) v15
def eF:=L (s (a (s (m 5 (a (a jT v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def o:=L v6 z1
def bz:=L v15 (a (a (m 2 v4) v0) z1)
def hn:=L v3 (s v15 (m 2 v7))
def J:=L z0 v6
def B:=L (m 2 v5) v10
def bn:=L v10 z0
def ho:=L (s jN (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def hp:=L (s jN (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def hq:=L (a v4 (m 2 v7)) (m 2 v15)
def hr:=L (s jN (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def cz:=L (s jN (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def fu:=L v9 (k 1179)
def A:=L v2 z0
def cU:=L z0 v7
def hs:=L v15 (k 3)
def ht:=L (a (k 3) z1) v15
def hu:=L v7 (n z1)
def cj:=E v2 z1
def hv:=E v15 z1
def z:=L v5 z0
def hw:=E v6 z0
def hx:=L (k 2) v4
def hy:=L (a (k 1179) z1) v9
def hz:=L (s jN (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def ck:=L v5 z1
def gc:=L (s (m 5 l3) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def di:=L (s (m 2 v7) (m 2 v0)) v15
def gd:=L jR jM
def gf:=L l7 v14
def cA:=L v5 (a v3 v0)
def e5:=L z0 (a (a v3 v7) v0)
def fv:=E jM (n (k 256))
def j:=L (n (k 256)) v13
def i:=L jY v14
def hA:=L jM jY
def hB:=L (a l7 (m 1 jM)) v14
def w:=T (a (a (a (a (a (a (a (a jQ (m 50 v6)) (m 248347 v9)) (m 1969607 v10)) (m (-4526584) v11)) (m 1175326 v12)) (m 198474 v13)) (m 290045 v14)) (m 477100 v15)) z0
def bm:=L (a v2 v5) z1
def bo:=L (s v11 (k 256)) v8
def fw:=L (a l7 (m 1 jM)) v15
def eG:=L (s ld v0) v4
def b0:=L z0 v16
def N:=L (a v2 (m 3 v5)) v16
def hC:=L jM z0
def cl:=L (a ld v16) (a v7 v4)
def gg:=L jM (k 256)
def x:=L l7 v15
def bL:=E jM jR
def hD:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def fx:=L (a (k 256) v6) v4
def y:=E v11 (k 256)
def jK:=L v3 (k 128)
def jL:=L (a (k 128) z1) v3
def cV:=L (k 2) v10
def eH:=L (k 3) v16
def e6:=E v11 jR
def e7:=E v8 v11
def bA:=E v11 jW
def bB:=L ld (m 3 v8)
def hE:=L l6 v11
def fy:=L l6 v8
def gh:=L (k 256) v3
def hF:=E (m 4 (a l4 v2)) jR
def hG:=L (a (m 2 v3) v4) (a v2 v1)
def gl:=E v4 z1
def gm:=L (k 4) (s (m 2 v0) v2)
def hH:=L v1 (k 257)
def f8:=L v1 z1
def hI:=L (a (k 257) z1) v0
def hJ:=L l4 (m 2 (k 128))
def hK:=L (m 2 (a (k 128) z1)) jZ
def dt:=E v16 z1
def be:=L (a (a l3 v16) v6) v9
def M:=L (a v0 v2) v6
def fW:=L v11 v4
def gn:=L v7 v4
def go:=L jW jM
def cv:=E v3 (s v4 v7)
def bf:=L (n (k 256)) v14
def gp:=L v17 (k 256)
def f9:=L (m (-4) (k 256)) v15
def db:=L (m 4 (s (s (a v16 ld) v7) v4)) v17
def gq:=L v16 (k 256)
def dc:=L (s (m 4 v11) (m 2 lc)) v16
def gr:=L v17 jR
def dd:=L jR v13
def fb:=L (m 1 (k 256)) v15
def gs:=L v16 jR
def gu:=L v17 jW
def fc:=L (k 256) v14
def cw:=L (m 6 (k 256)) v15
def gv:=L v16 jW
def dX:=L l6 v13
def dY:=L jW v14
def gw:=L v3 z0
def bQ:=L v0 z0
def fd:=L v6 v4
def ca:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def de:=L l5 v0
def fe:=L z1 v5
def hL:=L (k 2) lc
def hM:=L l5 v3
def ff:=L (k 2) v0
def gx:=L l4 (m 2 z0)
def hN:=L (m 2 l5) jZ
def gy:=L (s v17 (k 256)) v13
def gz:=L (s v17 jR) v14
def fg:=L jR v11
def gA:=L (a jY (m 2 v17)) v15
def fX:=L (m 2 v2) v4
def gB:=L (s v16 (k 256)) v13
def gC:=L (s v16 jR) v14
def gD:=L (a jY (m 2 v16)) v15
def cb:=L l1 (s (m 2 v3) v5)
def cx:=L (k 256) v6
def fY:=L (a v4 z1) v5
def ch:=E v5 (s (a (m 2 v6) v7) v4)
def hO:=E jV (m 0 (k 256))
def hP:=E jV (m 1 (k 256))
def gE:=E jV jR
def hQ:=L v4 (k 255)
def hR:=L (a (k 255) z1) v0
def hS:=L l4 (m 2 (k 127))
def hT:=L (a v0 v2) v5
def hU:=L (a v4 z1) v6
def hV:=E l0 jR
def hW:=L (m 2 (a (k 127) z1)) (s v4 v5)
def gF:=L (k 3) v7
def df:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def r:=E v7 (s (a ld v16) v4)
def gG:=E jM jW
def gH:=L (m (-3) (k 256)) v15
def fh:=E jM l6
def b5:=L jY v15
def e0:=E jV (m 5 (k 256))
def fZ:=L v4 (k 179)
def hX:=L v4 (k 178)
def gI:=L (a (k 178) z1) v4
def gJ:=L v3 (k 165)
def bK:=E jM (m 5 (k 256))
def bv:=L (m 0 (k 256)) v15
def gK:=L (a (k 165) z1) v3
def hY:=L (s v7 v8) v7
def hZ:=L (m 2 l5) (s v7 v8)
def i0:=L (a (k 179) z1) v0
def i1:=L l4 (m 2 (k 89))
def fi:=L (m 2 (a (k 89) z1)) jZ
def i2:=L (a (k 179) z1) v4
def ev:=L v16 z1
def i3:=L v0 (a z1 l4)
def fj:=L lb v16
def g0:=L (m 2 l5) lb
def i4:=L v4 (k 180)
def gL:=L (a (k 180) z1) v4
def ew:=L jS jU
def gM:=E v2 (s (a (m 2 v3) v4) v1)
def i5:=E (m 4 (a l4 v2)) (m 5 (k 256))
def i6:=L v1 (k 180)
def bR:=L (a (m 3 (s v16 v0)) v6) (m 2 (s (m 3 v4) ld))
def bS:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def gN:=E jM (m 6 (k 256))
def bl:=L jX jM
def bp:=L (a (s (m 5 (a (a jT v16) v6)) (m 18 v10)) (m 10 v5)) v9
def du:=L v3 z1
def ci:=L (a v0 v1) z1
def fk:=L (k 256) v4
def e1:=L (a (m 3 (s v5 v0)) v3) (m 2 (s (m 3 v2) (m 2 v4)))
def i7:=L l8 (m 2 (k 84))
def fl:=L (a (m 3 (s v6 v0)) v3) (m 2 (s (m 3 v2) (m 2 v5)))
def e2:=E v4 (s (a (m 2 v5) v6) v2)
def gO:=E v5 (k 256)
def gP:=L jX (m 4 (a (s v1 v2) v4))
def gQ:=L z0 (s (a (s (m 2 v2) v4) v3) v6)
def gR:=L v1 (k 277)
def ey:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def dv:=L (s (s (s jO (k 31)) (m 15 v16)) (m 20 jS)) (m 2 v9)
def gS:=L (m 2 (a (k 84) z1)) jZ
def cR:=L v1 z0
def ez:=L l5 v1
def g1:=L jU jS
def bT:=L (a (k 277) z1) v3
def i8:=L v4 z1
def g2:=L (a (m 3 (s v7 v0)) v4) (m 2 (s (m 3 v3) (m 2 v6)))
def g3:=E v5 (s (a (m 2 v6) v7) v3)
def eA:=E v6 (k 256)
def fo:=L jX (m 4 (a l8 v5))
def i9:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def g4:=L v2 (k 277)
def bh:=E jM jX
def gU:=L (s (s (s jO (k 31)) (m 15 v16)) (m 20 jU)) (m 2 v9)
def g5:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def ia:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def g6:=E v1 z1
def ib:=E v5 z1
def gW:=L jS z0
def ic:=L jU z1
def gX:=L (s (s (a (m 5 (a (a jT v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def gY:=L (m 8 (k 256)) jM
def ie:=L jM (m 9 (k 256))
def ig:=E jM (m 10 (k 256))
def ih:=L (m 11 (k 256)) jM
def ii:=L jM (m 15 (k 256))
def gZ:=E v4 jW
def ik:=L l8 (m 2 (k 255))
def il:=L (k 2) v1
def im:=L la (m 4 z0)
def cy:=E jM (m 16 (k 256))
def eB:=L (m 2 (a (k 255) z1)) jZ
def io:=L (m 4 l5) l9
def ip:=L v4 (k 512)
def iq:=L (a (k 512) z1) v4
def ir:=L v7 (k 1024)
def it:=E v6 (s (a (m 2 v7) v8) v4)
def iu:=E v7 jW
def iv:=E l0 (m 16 (k 256))
def iw:=L (m 2 (a (k 255) z1)) (s v4 v5)
def ix:=L v8 z1
def iy:=L (k 2) (s (a (m 3 v5) v2) (m 2 v0))
def iz:=L (a (k 1024) z1) v6
def g7:=L (a v0 v1) v3
def iA:=L (s (a (a (s (m 2 v2) v4) z1) v3) v6) z0
def fp:=L (k 2) v16
def iB:=E v6 jW
def iC:=E jV (m 16 (k 256))
def iD:=L (k 2) v7
def iE:=L v3 (k 512)
def iF:=L (a (k 512) z1) v3
def h1:=L (k 3) v5
def h2:=L l8 jR
def h3:=L (m 2 (a (k 256) z1)) jZ
def iG:=E v5 jW
def h4:=E v6 z1
def iH:=L (m 17 (k 256)) jM
def bi:=T (a (a (a (a (a (a jP (m 24967287 v9)) (m 165928115 v10)) (m 15000010000 v11)) (m 14414262 v12)) (m 33294267 v13)) (m 46554255 v14)) z0
def iI:=L (s v15 v16) (a (m 2 v4) (m 2 v0))
def iJ:=L v15 (a z1 (s v15 v16))
def iK:=L jR l0
def t:=T (a (a (a (a (a (a (a (a jP (m 1975028977 v6)) (m 24967287 v9)) (m 165928115 v10)) (m (-436857381) v11)) (m 15000010000 v12)) (m 14414262 v13)) (m 33294267 v14)) (m 46554255 v15)) z0
def h5:=L (m 2 v5) lc
def iL:=L (a v4 z1) v7
def iM:=E jV l6
def iN:=L v4 (k 204)
def iO:=L jZ (m 2 (k 102))
def iP:=L (a (k 204) z1) v4
def iQ:=L (m 2 (a (k 102) z1)) jZ
def iR:=L jZ (m 2 (k 89))
def h6:=L v2 (k 170)
def h7:=L (a v0 v1) v5
def iS:=L (a (m 3 (s v10 v0)) v5) (m 2 (s (m 3 v3) (m 2 v9)))
def h8:=E v6 (s (a (m 2 v9) v10) v3)
def h9:=E v9 (k 256)
def ha:=L jX (m 4 (a l8 v6))
def hb:=L (a (s (m 5 (a (a (s (m 8 v2) (m 4 v6)) v10) v5)) (m 18 v8)) (m 10 v4)) v7
def iT:=L v8 (k 191)
def iU:=L (s v3 v5) (m 2 (k 85))
def iV:=L v7 (k 793)
def g9:=L (a v0 v1) v4
def iW:=L v2 (k 276)
def hc:=L z0 v3
def hd:=L (a (m 3 (s v9 v0)) v4) (m 2 (s (m 3 v2) (m 2 v8)))
def he:=E v5 (s (a (m 2 v8) v9) v2)
def hf:=E v8 (k 256)
def hg:=L jX (m 4 (a (s v1 v2) v5))
def hh:=L (a (s (m 5 (a (a (s (m 8 v1) (m 4 v5)) v9) v4)) (m 18 v7)) (m 10 v3)) v6
def iX:=L v7 (k 191)
def hi:=L (s v2 v4) (m 2 (k 85))
def ga:=L (a (k 170) z1) v2
def iY:=L v6 (k 848)
def fr:=L l8 (m 2 (k 85))
def dw:=L v10 (k 191)
def dg:=L jZ (m 2 (k 85))
def cc:=L (a (k 170) z1) v4
def dh:=L (a (k 276) z1) v3
def iZ:=L (m 5 v6) (a (a (s (a (m 4 v9) (m 4 v3)) (m 2 v5)) (m 5 v0)) (k 2))
def j0:=L l2 (s v3 v5)
def hj:=L v4 z0
def j1:=L v7 (k 816)
def j2:=L (s v8 (m 2 v4)) (m 4 (k 47))
def j3:=L v1 (k 191)
def j4:=L (m 4 (a (k 47) z1)) la
def j5:=L v7 (a z1 (s v7 v8))
def j6:=L l2 (s v3 v4)
def j7:=L (s v7 v8) (m 2 z1)
def e4:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def eC:=L v3 (k 277)
def j8:=L (m 2 (a z1 z1)) lb
def j9:=L l9 (m 4 (k 47))
def cT:=L l2 jZ
def ja:=L (s v5 v6) v5
def jb:=L l2 l8
def jc:=L (m 2 (a z1 z1)) (s v5 v6)
def jd:=L v2 (k 172)
def je:=L (m 5 v5) (a (a (s (a (m 4 v6) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def jf:=L (a (k 172) z1) v3
def eD:=L (a (k 172) z1) v4
def jg:=L l5 v6
def jh:=L v9 (k 823)
def ji:=L (a (k 823) z1) v9
def jj:=L (a (a (s (s (s (m 8 v1) (m 4 v4)) (k 34)) (m 31 v0)) v7) v3) v5
def jk:=E v4 (s (a (m 2 v6) v7) v2)
def jl:=L (m 5 v4) (a (a (s (a (m 4 v6) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def jm:=E (m 4 (a (s v1 v2) v4)) jX
def jn:=L (a (k 276) z1) v1
def jo:=L v5 (k 795)
def fs:=L v10 (k 192)
def jp:=L (a (k 192) z1) v1
def jq:=L la (m 4 (k 48))
def gb:=L (m 4 (a (k 48) z1)) l9
def jr:=L v7 (k 192)
def js:=L v6 (k 830)
def ft:=L (a (k 191) z1) v10
def hk:=L (a (k 795) z1) v9
def jt:=L (a (k 191) z1) v0
def ju:=L v9 (k 816)
def jv:=L (a (k 816) z1) v9
def jw:=L v16 (a z1 lb)
def jx:=L lb (m 2 z0)
def jy:=L v0 z1
def jz:=L (a (k 191) z1) v1
def jA:=L la (m 4 (k 47))
def hl:=L (m 4 (a (k 47) z1)) l9
def jB:=E (m 4 (a l4 v2)) jX
def jD:=L (k 3) v4
def jE:=L (a (k 277) z1) v0
def jF:=L v1 (k 172)
def hm:=L (k 256) v5
def jG:=L (s (s (s jO (k 21)) (m 15 v16)) (m 20 jS)) (m 2 v9)
def jH:=L v9 (k 2109)
def jI:=L (a (k 2109) z1) v9
def jJ:=L (s (s (s jO (k 21)) (m 15 v16)) (m 20 jU)) (m 2 v9)
def b8:Int:=28828524
def b9:Int:=30000000040
def ba:Int:=30000020000
def bb:Int:=93108510
def bc:Int:=24967287
def bd:Int:=66588534
def bq:Int:=1160180
def br:Int:=1908400
def bs:Int:=3451464
def bt:Int:=4701304
def bu:Int:=793896
def bw:Int:=496694
def bx:Int:=99869148
def bC:Int:=116786960
def bD:Int:=14103912
def bE:Int:=2381688
def bF:Int:=2942196
def bG:Int:=31245028
def bH:Int:=331856230
def bI:Int:=3480540
def bJ:Int:=5725200
def bM:Int:=15000000020
def bN:Int:=165928115
def bO:Int:=2980164
def bP:Int:=571617036
def bU:Int:=14414262
def bV:Int:=15000010000
def bW:Int:=33294267
def bX:Int:=46554255
def bY:Int:=49934574
def bZ:Int:=71920130
def cd:Int:=101317204
def ce:Int:=4966940
def cf:Int:=497784345
def cg:Int:=85847448
def cm:Int:=133177068
def cn:Int:=186217020
def co:Int:=23506520
def cp:Int:=3969480
def cq:Int:=57657048
def cr:Int:=5800900
def cs:Int:=60000000080
def ct:Int:=60000040000
def cu:Int:=9542000
def cC:Int:=10354392
def cD:Int:=118176420
def cE:Int:=11908440
def cF:Int:=1205411718
def cG:Int:=139662765
def cH:Int:=14900820
def cI:Int:=23635284
def cJ:Int:=2839937
def cK:Int:=28626000
def cL:Int:=43242786
def cM:Int:=45000030000
def cN:Int:=70519560
def cO:Int:=74901861
def cP:Int:=7878428
def cQ:Int:=99882801
def cW:=-101317204
def cX:Int:=1000941812
def cY:Int:=1143234072
def cZ:Int:=11678696
def d0:Int:=155728736
def d1:Int:=17402700
def d2:Int:=187164652
def d3:Int:=21619429
def d4:Int:=23357392
def d5:Int:=283483051
def d6:Int:=326870988
def d7:Int:=35960065
def d8:Int:=70072176
def d9:Int:=818997240
def da:Int:=993388
def dj:Int:=126164520
def dk:Int:=1287776664
def dl:Int:=143840260
def dm:Int:=167212375
def dn:Int:=1969607
def dp:Int:=213409404
def dq:Int:=22418440
def dr:Int:=257542344
def ds:Int:=51771960
def dx:Int:=1138736606
def dy:Int:=1190844
def dz:Int:=1490082
def dA:Int:=149803722
def dB:Int:=1725732
def dC:Int:=1740270
def dD:Int:=199765602
def dE:Int:=2350652
def dF:Int:=248347
def dG:Int:=251556421
def dH:Int:=279325530
def dI:Int:=2862600
def dJ:Int:=396948
def dK:Int:=45000000060
def dL:Int:=5177196
def dM:Int:=525620532
def dN:Int:=580090
def dO:Int:=62482244
def dP:Int:=633500727
def dQ:Int:=7051956
def dR:Int:=719282418
def dS:Int:=75987903
def dT:Int:=86485572
def dU:Int:=90000000120
def dV:Int:=90000060000
def dW:Int:=954200
def e8:=-460839779
def e9:=-9227799
def ea:Int:=1175326
def eb:Int:=11817642
def ec:Int:=1257782105
def ed:Int:=15622514
def ee:Int:=1601426204
def ef:Int:=1660918710
def eg:Int:=198474
def eh:Int:=25329301
def ei:Int:=290045
def ej:Int:=321944166
def ek:Int:=381078024
def el:Int:=39392140
def em:Int:=422333818
def en:Int:=477100
def eo:Int:=536109788
def ep:Int:=625147660
def er:Int:=6643674840
def es:Int:=73265408
def et:Int:=8826588
def eu:Int:=995568690
def eI:=-4260859
def eJ:Int:=108956996
def eK:Int:=1133932204
def eL:Int:=15469756
def eM:Int:=156983916
def eN:Int:=163799448
def eO:Int:=17257320
def eP:Int:=187151632
def eQ:Int:=23109548
def eR:Int:=239760806
def eS:Int:=272999080
def eT:Int:=2746121004
def eU:Int:=28450348
def eV:Int:=303951612
def eW:Int:=35188846
def eX:Int:=36632704
def eY:Int:=3800268
def eZ:Int:=3939214
def f0:Int:=4203294
def f1:Int:=499345740
def f2:Int:=66081840
def f3:Int:=663712460
def f4:Int:=752888589
def f5:Int:=797297166
def f6:Int:=869217296
def f7:Int:=8695655548
def fz:=-1006225684
def fA:Int:=1006225684
def fB:Int:=112102728
def fC:Int:=1385665814
def fD:Int:=147846560
def fE:Int:=223441739
def fF:Int:=259456716
def fG:Int:=270000000360
def fH:Int:=270000180000
def fI:Int:=2910169176
def fJ:Int:=336308184
def fK:Int:=350413688
def fL:Int:=3559807444
def fM:Int:=436857381
def fN:Int:=446883478
def fO:Int:=460839779
def fP:Int:=5031128420
def fQ:Int:=599296806
def fR:Int:=647281170
def fS:Int:=7073347140
def fT:Int:=727542294
def fU:Int:=837976590
def fV:Int:=959043224
def gi:=-129360048
def gj:Int:=150000000200
def gk:Int:=150000100000
@[reducible] def c0:List FQ.C:=[p [ff,bQ] [1,1],p [jt,bQ] [1,1],p [bQ,ff] [1,1]]
@[reducible] def c1:List FQ.C:=[p [f8,hI,hJ] [1,1,1],p [f8,ff,gx] [1,1,1],p [f8,hR,hS] [1,1,1],p [f8,i0,i1] [1,1,1],p [i3,ff,gx] [1,1,1],p [bQ,il,im] [2,1,1],p [d,j3,j4] [2,1,1],p [bQ,jp,jq] [2,1,1],p [jy,jz,jA] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [gh,hF,hG,gl,gm,hH] [12,1,6,-6,2,10],p [gh,gM,i5,gl,gm,i6] [12,-6,1,-6,2,10],p [gh,gM,jB,jD,jE,jF] [8,-4,1,4,4,8]]
@[reducible] def c3:List FQ.C:=[p [l,bk,e,cb,e0,gI,gJ] [28,12,4,4,-1,4,12],p [du,e,ci,b7,fk,e1,i7] [5,3,3,3,4,1,6],p [du,d,g5,ia,g6,ib] [2,1,1,1,-3,1],p [du,e,ci,b7,e1,gZ,ik] [5,3,3,3,1,-4,6],p [du,e,ci,e1,gZ,h1,h2] [5,3,3,1,-4,3,6],p [e,ci,b7,fk,g7,e1,h6] [3,2,3,4,1,1,6],p [du,e,ci,fk,e1,fr,h1] [5,3,3,4,1,6,3]]
@[reducible] def c4:List FQ.C:=[p [l,bk,e,fm,hT,hU,hV,hW] [14,4,2,2,2,6,1,2],p [J,fl,e2,gO,gP,gQ,gR,bQ] [4,8,28,24,9,8,36,24],p [e,g7,fl,e2,o,iA] [3,3,1,2,1,2],p [du,ci,e2,g5,iG,g6,h4,h2] [3,1,-1,1,-2,-5,-1,3],p [fl,e2,gO,gP,fr,ga,bQ,gR] [4,12,8,3,4,4,12,12],p [e,ja,fk,g7,e1,jb,jc,jd] [3,3,4,3,1,2,3,8],p [e,g9,je,eA,fo,g4,jf,hj] [20,20,4,16,5,20,4,12],p [e,ci,J,hm,fl,e2,gQ,h6] [3,3,5,6,1,-1,1,9],p [du,ci,hm,e2,g5,fr,g6,h4] [3,1,2,-1,1,3,-5,-1]]
@[reducible] def c5:List FQ.C:=[p [b7,l,bk,e,fm,gT,gV,ij,h0] [1,51,43,2,2,1,4,-1,1],p [l,bk,cU,e,cb,cx,fY,ch,hO] [14,6,1,2,2,2,5,-1,1],p [l,bk,cU,e,cb,cx,fY,ch,hP] [14,6,1,2,2,2,5,-1,1],p [l,bk,cU,e,cb,cx,ch,gE,hQ] [14,6,6,2,2,12,-6,1,10],p [l,bk,e,cb,cx,fY,ch,gE,gF] [14,6,2,2,2,5,-1,1,1],p [l,cU,e,cb,cx,ch,e0,fZ,bQ] [8,6,2,2,12,-6,1,10,6],p [l,bk,cU,e,cb,cx,ch,e0,hX] [14,6,6,2,2,12,-6,1,10],p [l,bk,e,cb,cx,ch,e0,fZ,gF] [14,6,2,2,12,-6,1,10,6],p [i8,g2,g3,eA,fo,i9,cR,g4] [14,4,12,8,3,6,6,12],p [l,e,cb,ch,iB,iC,iD,iE,bQ] [32,8,8,-4,-8,-1,4,20,24],p [b7,l,bk,e,fm,gT,gV,iK,h0] [1,51,43,2,2,1,4,1,1],p [l,bk,cU,e,cb,cx,ch,iM,iN] [14,6,6,2,2,12,-6,1,10],p [l,bk,cU,e,cb,cx,ch,e0,gJ] [56,24,4,8,8,8,-4,-1,20],p [e,ci,g9,g2,g3,eA,fo,iW] [12,8,4,4,12,8,3,12],p [jj,jk,jl,eA,jm,fr,jn,jo,bQ] [3,3,1,10,1,5,28,3,98]]
@[reducible] def c6:List FQ.C:=[p [l,bk,e,cb,hY,cx,ch,e0,fZ,hZ] [14,6,2,2,6,12,-6,1,10,6],p [l,e,fm,it,iu,iv,iw,ix,iy,iz] [5,2,2,13,26,1,9,13,3,19],p [e,j5,g9,g2,g3,eA,fo,j6,g4,j7] [3,1,3,1,4,4,1,2,4,1]]
@[reducible] def c7:List FQ.C:=[p [hc,hd,he,hf,hg,hh,iX,hi,ga,bQ,iY] [30,55,180,140,30,3,54,70,40,165,3],p [hc,hd,he,hf,hg,hh,hi,ga,bQ,jr,js] [30,55,180,140,30,3,70,40,165,54,3]]
@[reducible] def c8:List FQ.C:=[p [e,ci,fq,h7,iS,h8,h9,ha,hb,iT,iU,iV] [165,125,30,40,55,180,140,30,3,54,30,3],p [e,ci,h7,h8,iZ,h9,ha,hb,j0,hj,j1,j2] [55,27,28,5,11,54,10,1,1,26,1,18]]
@[reducible] def c9:List FQ.C:=[p [bj,c,d,g,q,W,h,f,b7,cB,b3,b2,fa,b,I,bg] [2,dB,8776173,1470497,601,dE,bw,eZ,899148,10780750,898547,15620711,-8520516,dJ,dN,dW],p [bj,c,d,g,q,h,f,b7,cB,b3,b2,fa,b,I,D,dZ] [2,dB,8776173,1470497,601,bw,eZ,899148,10780750,898547,15620711,-8520516,dJ,dN,dE,dW],p [bj,c,U,d,g,q,W,h,f,B,cA,b6,e5,fv,j,i] [2,dB,dJ,35177634,35870,1435228,dE,bw,3758281,180933,11316830,27300008,13113924,4694873,dN,dW],p [bj,c,U,V,d,g,q,h,f,B,cA,b6,e5,fv,D,dZ] [2,dB,dJ,dN,35177634,35870,1435228,bw,3758281,180933,11316830,27300008,13113924,4694873,dE,dW],p [bj,c,U,V,d,g,q,W,h,f,B,cA,b6,e5,hA,hB] [2,dB,dJ,dN,35177634,35870,1435228,dE,bw,3758281,180933,11316830,27300008,13113924,3740673,dW],p [bi,c,d,g,q,W,h,f,b7,cB,b3,b2,fa,b,I,bg] [1,bM,425756410,35956555,3510,bV,bc,bN,29753273,541870783,29749763,800702572,-422326798,bU,bW,bX],p [bi,c,d,g,q,h,f,b7,cB,b3,b2,fa,b,I,D,dZ] [1,bM,425756410,35956555,3510,bc,bN,29753273,541870783,29749763,800702572,-422326798,bU,bW,bV,bX],p [bi,c,U,o,d,e,q,W,h,B,cA,b6,e5,fv,j,i] [3,dK,cL,1378022408,3473894786,453072101,560952296,cM,cO,cf,dR,2738946946,2275803404,712497240,cQ,cG],p [bi,c,U,V,o,d,e,q,h,B,cA,b6,e5,fv,D,dZ] [3,dK,cL,cQ,1378022408,3473894786,453072101,560952296,cO,cf,dR,2738946946,2275803404,712497240,cM,cG],p [bi,c,U,V,o,d,e,q,W,h,B,cA,b6,e5,hA,hB] [3,dK,cL,cQ,1378022408,3473894786,453072101,560952296,cM,cO,cf,dR,2738946946,2275803404,572834475,cG]]
@[reducible] def c10:List FQ.C:=[p [bj,c,U,V,l,fq,g8,g,W,e3,b6,b3,b2,cS,b1,b4,eE] [36,31063176,7145064,10441620,239275034,26014942,24697348,26479764,42311736,5001278,99393998,85412194,281896604,295676824,-87742427,17175600,eZ],p [bj,c,U,V,l,g8,g,W,jC,b6,b3,b2,cS,b1,b4,eF,eE] [108,93189528,21435192,31324860,685800330,26096368,79439292,126935208,108011012,418212666,94220064,877673102,975077854,-283232393,51526800,5001278,eb],p [bj,c,U,V,o,d,g,W,bz,f,b7,b6,b3,b1,b4,eF,hn] [3,2588598,595422,870135,214531,24488709,2206647,3525978,34609386,5908821,2617224,29426112,10067634,-15262762,1431300,dF,38334591],p [bj,c,U,V,J,d,l,fq,g,W,bz,B,b2,b1,b4,bn,ho] [4,bs,bu,bq,8930122,3350676,46077616,3489632,bF,bt,ce,cZ,61046668,e9,br,eY,bw],p [bj,c,U,V,o,d,l,g,W,bz,f,b7,b3,b2,b1,b4,hp] [4,bs,bu,bq,7448006,13284556,23255240,bF,bt,cH,cP,d4,d4,21311148,e9,br,bw],p [bj,c,U,V,l,g8,g,W,f,B,cB,b3,b2,b1,b4,hq,hr] [4,bs,bu,bq,31459516,4808,bF,bt,492688,7385740,3345868,2620022,46150656,e9,br,7448006,bw],p [bj,c,U,V,g,W,bz,B,b6,b1,b4,bn,cz,fu,A,cU,hs] [348,300277368,69068952,100935660,255971052,409013448,6281464390,1016046552,4261919002,-1347259513,166030800,330623316,97656478,108888200,1487201078,3141071244,1531053850],p [bj,c,U,V,o,d,g,W,bz,B,b2,b1,b4,bn,cz,A,ht] [4,bs,bu,bq,50673158,1605860,bF,bt,46447276,cZ,1443388,e9,br,eY,bw,63195064,6711756],p [bj,c,U,V,o,g,W,bz,f,B,cB,b6,b1,b4,cz,A,hu] [4,bs,bu,bq,32143750,bF,bt,39735520,3633182,4245246,14866900,5105896,e9,br,bw,60975944,1443388],p [bj,c,U,V,d,g,W,f,b1,b4,cz,fu,cj,hv,z,hw,hx] [60,ds,cE,d1,727292286,44132940,cN,cD,-142025455,cK,7811257,721694,991227600,624900560,350360880,779943955,1443936860],p [bj,c,U,V,d,l,g,W,bz,f,b7,b3,b2,b1,b4,cz,hy] [300,258859800,59542200,87013500,2933299252,3233840360,220664700,352597800,192320,590882100,1751708240,1751756320,2343232860,-319588465,143130000,2404,74499292],p [bj,c,U,V,o,d,g,W,bz,f,b7,b6,b3,b2,b1,b4,hz] [4,bs,bu,bq,10835486,19830956,bF,bt,34768580,cP,3489632,16480280,13423512,11377268,e9,br,bw],p [bj,c,U,V,l,g,e3,ck,gc,b6,b3,b2,di,cS,b1,D,dZ] [24,20708784,4763376,6961080,67601696,17653176,51507,120049800,dn,191004442,21864918,114679229,51507,191482429,-45364238,28207824,11450400],p [bj,c,U,V,l,g,W,e3,ck,gc,b6,b3,b2,di,cS,gd,gf] [24,20708784,4763376,6961080,67601696,17653176,28207824,51507,120049800,dn,191004442,21864918,114679229,51507,191482429,45364238,11450400],p [w,j,i,o,d,bk,e,q,b,h,f,bm,cA,bo,D,fw,eG] [1,eg,ei,13649954,10030747,6998383,906449,1641998,ea,dF,dn,2954085,2885263,862866,11298974,en,7481346],p [w,j,i,o,d,bk,e,q,b,h,f,bm,bo,D,gg,x,eG] [12,bE,bI,eN,28040548,3193232,dq,bG,bD,bO,cI,d8,cC,158669792,cJ,bJ,cd],p [w,i,o,d,bk,e,q,b,h,f,bm,bo,D,bL,I,x,eG] [12,bI,eN,28040548,3193232,dq,bG,bD,bO,cI,d8,cC,158669792,cJ,bE,bJ,cd],p [w,c,i,d,e,b,h,f,hD,fx,bL,I,x,A,y,z,jK] [1,862866,ei,2703755,3169754,ea,dF,dn,3905303,9744651,-1065052,eg,en,899248,4526584,5839348,7809955],p [w,c,i,o,d,g,b,h,f,fx,bL,I,x,A,y,z,jL] [2,dB,dN,15621212,35178836,1471098,dE,bw,eZ,cZ,1775199,dJ,dW,33040920,9053168,cZ,ed],p [w,c,i,o,d,e,q,b,h,f,bL,I,x,cj,z,y,hK] [12,cC,bI,dO,dj,dq,bG,bD,bO,cI,cJ,bE,bJ,es,d8,54319008,cd],p [w,c,l,e,q,b,h,f,b7,cB,cv,y,dX,dY,cw,gw,bQ] [1,862866,14721964,7075057,7810606,ea,dF,dn,7810606,13649954,-4260208,4526584,eg,ei,en,15620561,18756805],p [w,c,o,e,q,b,h,f,fd,ca,y,dX,dY,cw,A,z,de] [6,dL,31241122,8369283,12782577,dQ,dz,eb,50658602,cJ,27159504,dy,dC,dI,eX,35036088,63082260],p [w,c,o,g,b,h,cA,cv,y,dX,dY,cw,A,gw,fe,cV,hL] [1,862866,13649954,735549,ea,dF,11750070,3550398,4526584,eg,ei,en,16520460,3938813,5910722,dn,5839348],p [w,c,o,d,g,b,h,f,cB,cv,y,dX,dY,cw,A,hM] [1,862866,7810606,11750070,735549,ea,dF,dn,5839348,3550398,4526584,eg,ei,en,16520460,7811257],p [w,c,o,d,e,q,b,h,f,ca,y,dX,dY,cw,cj,z,hN] [6,dL,31241122,63082260,8369283,12782577,dQ,dz,eb,cJ,27159504,dy,dC,dI,eX,35036088,50658602],p [w,c,j,o,bk,g,b,h,f,y,bK,bg,bv,de,gI,z,gK] [2,dB,dJ,27299908,33040920,1471098,dE,bw,eZ,9053168,1775199,dN,dW,68219756,cZ,cZ,ed],p [w,c,j,o,d,e,q,b,h,y,bK,bg,bv,A,z,cV,fi] [12,cC,bE,dO,dj,dq,bG,bD,bO,54319008,cJ,bI,bJ,es,d8,cI,cd],p [w,c,j,o,d,e,q,b,h,f,y,bK,bg,bv,A,z,gL] [12,cC,bE,eN,dj,dq,bG,bD,bO,cI,54319008,cJ,bI,bJ,es,d8,cd],p [w,o,d,e,q,b,h,bA,bB,b5,cy,I,bf,eB,A,z,io] [12,dO,dj,dq,bG,bD,bO,47416080,bs,bJ,cJ,bE,bI,cd,es,22801608,cI],p [w,d,l,g,b,h,f,bS,bA,bB,b5,cy,I,bf,eB,z,ip] [4,39112644,58898272,bF,bt,da,cP,bG,15805360,1150488,br,eI,bu,bq,54599816,d4,62487452],p [w,o,e,q,b,h,f,bA,bB,b5,cy,I,bf,eB,A,z,de] [12,dO,dq,bG,bD,bO,cI,47416080,bs,bJ,cJ,bE,bI,cd,es,d8,dj],p [w,o,d,e,q,b,h,ck,bA,bB,b5,cy,I,bf,A,cV,h3] [12,dO,dj,dq,bG,bD,bO,d8,47416080,bs,bJ,cJ,bE,bI,es,cI,cd]]
@[reducible] def c11:List FQ.C:=[p [bi,c,U,V,J,l,bk,fq,g,W,e3,b3,b2,di,b1,b4,eE] [18,fG,fF,fQ,6270292347,34549664709,4728231799,3747946647,fR,fH,d5,4314912749,25544072096,1113123626,-4126749433,fU,bN],p [bi,c,U,V,l,g,W,fd,b6,b3,b2,di,cS,b1,b4,eF,eE] [54,810000001080,778370148,1797890418,20839830389,1941843510,810000540000,4440246717,20988288621,12944738247,31825837807,6741167490,44806378481,-13514180503,2513929770,d5,cf],p [bi,c,U,V,d,g,W,bz,f,b7,bm,b6,b3,b1,b4,eF,hn] [1,bM,bU,bW,827895288,d7,bV,1175222407,bN,80534867,8263571,1008766807,ej,-513822455,bX,8322429,1300058842],p [bi,c,U,V,d,l,g,W,bz,B,b3,b2,cS,b1,b4,bn,ho] [2,b9,b8,bd,137602702,1418436442,bZ,ba,249672870,427074444,144542592,2475267209,624196215,e8,bb,95218214,bc],p [bi,c,U,V,d,l,g,W,f,B,b3,b2,di,b1,b4,hq,hr] [2,b9,b8,bd,137574622,1917782182,bZ,ba,29632261,302223969,269393067,2350416734,28080,e8,bb,374495265,bc],p [bi,c,U,V,g,W,bz,B,b6,b1,b4,bn,cz,fu,A,cU,hs] [174,2610000003480,2508081588,5793202458,6257051310,2610001740000,315752308726,49730682132,214239274192,-67461417763,8100440370,20859190122,4908989668,5473671398,74760581348,155215300332,76966864714],p [bi,c,U,V,o,d,g,W,bz,B,b2,b1,b4,bn,cz,A,ht] [2,b9,b8,bd,2516420817,65331406,bZ,ba,2319327126,bP,103388984,e8,bb,eR,bc,3115059452,ej],p [bi,c,U,V,o,g,W,bz,f,B,cB,b6,b1,b4,cz,A,hu] [2,b9,b8,bd,1615919725,bZ,ba,1997382960,133877852,197978378,747277316,256612760,e8,bb,bc,3065224660,103388984],p [bi,c,U,V,d,g,W,f,b1,b4,cz,fu,cj,hv,z,hw,hx] [30,450000000600,432427860,998828010,36235128408,1078801950,450000300000,4977843450,-7171069145,1396627650,400356551,51694492,49827561300,32028524080,17148511080,39167910785,73198428220],p [bi,c,U,V,d,l,g,W,bz,f,b7,b3,b2,b1,b4,cz,hy] [10,gj,144142620,332942670,9676178798,10837265900,359600650,gk,74880,1659281150,5716132920,5716151640,8007074860,-1055843905,465542550,936,249670998],p [bi,c,U,V,o,d,g,W,bz,f,b7,b6,b3,b2,b1,b4,hz] [2,b9,b8,bd,544595437,966194010,bZ,ba,1747710090,bH,144542592,828591308,643888332,602734724,e8,bb,bc],p [bi,c,U,V,l,g,e3,ck,gc,b6,b3,b2,di,cS,b1,D,dZ] [24,360000000480,345942288,799062408,8993509856,863041560,101430543,8589424488,bN,16813089682,3560260878,12460973729,101430543,17726133049,-4396145144,360000240000,1117302120],p [bi,c,U,V,l,g,W,e3,fd,b6,b3,b2,di,cS,gd,gf,eE] [18,fG,fF,fQ,5056723123,fR,fH,d5,3747946647,4728231799,4314912749,10797601303,1113123626,14746470793,4126749433,fU,bN],p [bi,c,U,V,l,g,W,f,fd,b6,b3,b2,di,cS,gd,gf,eF] [2,b9,b8,bd,1245047972,bZ,ba,bH,72271296,611415908,bP,1406117706,249672870,694654238,377615489,bb,16644858],p [t,j,i,d,e,q,b,h,f,B,bm,cA,bo,D,M,fw,eG] [2,b8,bd,1685020614,312404398,384324528,ba,bY,274029299,57826931,579127590,448452620,b9,32181402478,cF,bb,1527558600],p [t,j,i,J,d,e,q,b,h,B,bm,bo,D,M,fW,gg,x] [6,dT,dD,1494992546,8142745096,fC,ee,dV,dA,eu,1438564836,dU,92409984254,2121242608,fP,dm,dH],p [t,i,J,d,e,q,b,h,B,bm,bo,D,M,bL,I,x,eG] [6,dD,1494992546,3111616676,fC,ee,dV,dA,eu,1438564836,dU,97441112674,2121242608,dm,dT,dH,fP],p [t,c,J,d,e,q,b,h,f,b7,h5,ca,fX,y,dX,dY,cw] [3,dK,1808117577,1385138895,dM,dP,cM,cO,cf,1536373590,1625612349,dm,889951861,1310572143,cL,cQ,cG],p [t,c,J,d,e,q,b,h,f,M,y,fh,I,bf,b5,iQ,z] [6,dU,5087556130,9581309932,fC,ee,dV,dA,eu,fL,2621144286,dm,dT,dD,dH,fP,3429702216],p [t,c,j,J,d,e,q,b,h,M,y,bK,bg,bv,fi,z,cV] [6,dU,dT,5087556130,9581309932,fC,ee,dV,dA,fL,2621144286,dm,dD,dH,fP,3429702216,eu],p [t,c,j,i,b,M,y,x,bh,ft,cc,A,z,dh,hk,cR,de] [1,bM,bU,bW,bV,602705859,fM,bX,94594821,bN,bP,1058212851,bP,800713102,bc,d7,2407002709],p [t,c,j,i,g,b,y,x,bh,ft,dg,cc,A,z,dh,hk,ez] [1,bM,bU,bW,1804296850,bV,fM,bX,94594821,bN,602705859,1174322895,ef,bP,800713102,bc,1768336785],p [t,c,j,i,l,g,b,M,e4,y,bl,x,ft,cT,z,jv,eC] [1,bM,bU,bW,3927393705,d7,bV,5588312415,1471329840,6322176741,1744567479,bX,bN,2042946876,bP,bc,6555936098]]
@[reducible] def c12:List FQ.C:=[p [w,j,i,o,d,l,b0,e,q,b,h,f,N,bo,D,hC,fw,cl] [60,cE,d1,d9,d6,d0,d2,dp,dr,cN,cH,cD,bC,ds,388080144,36232287,cK,eV],p [w,j,i,o,d,l,b0,e,q,b,h,f,N,bo,D,gg,x,cl] [60,cE,d1,d9,d6,d0,d2,dp,dr,cN,cH,cD,bC,ds,388080144,64858287,cK,eV],p [w,c,i,o,d,e,b,h,ck,D,hD,bL,I,x,cl,A,cV,eH] [28,24160248,8121260,296351264,169709284,65252076,32909128,6953716,163501744,122604840,cg,13097711,5557272,13358800,124674596,119183088,55148996,124674596],p [w,i,o,d,l,b0,e,q,b,h,f,N,bL,I,x,cl,e6,e7] [60,d1,d9,d6,d0,d2,dp,dr,cN,cH,cD,bC,64858287,cE,cK,eV,-388080144,-51771960],p [w,i,o,d,l,b0,e,q,b,h,f,N,bL,I,x,cl,bA,bB] [60,d1,d9,d6,d0,d2,dp,dr,cN,cH,cD,bC,64858287,cE,cK,eV,-370822824,eO],p [w,i,o,d,l,b0,e,q,b,h,f,N,bL,I,x,cl,hE,fy] [60,d1,d9,d6,d0,d2,dp,dr,cN,cH,cD,bC,64858287,cE,cK,eV,fJ,ds],p [w,i,o,d,e,q,b,h,f,bL,I,x,cl,cj,dt,z,e6,e7] [20,cr,eS,eJ,71136468,cg,co,ce,el,d3,cp,cu,cd,-12980592,cW,bC,gi,-17257320],p [w,i,o,d,e,q,b,h,f,bL,I,x,cl,cj,dt,z,bA,bB] [20,cr,eS,eJ,71136468,cg,co,ce,el,d3,cp,cu,cd,-12980592,cW,bC,-123607608,5752440],p [w,i,o,d,e,q,b,h,f,bL,I,x,cl,cj,dt,z,hE,fy] [20,cr,eS,eJ,71136468,cg,co,ce,el,d3,cp,cu,cd,-12980592,cW,bC,fB,eO],p [w,j,i,o,d,g,b,f,be,bm,N,bo,M,fW,fx,gn,go,x] [4,bu,bq,93588684,84273868,bF,bt,cP,da,20377228,da,bs,44711224,14654872,4728968,43165684,6247635,br],p [w,c,o,d,e,q,b,h,f,b7,bm,D,cv,I,bf,gq,f9,dc] [6,dL,81899724,12423658,11209220,ed,dQ,dz,eb,1596616,eX,74157700,5679874,dy,dC,eh,dI,eh],p [w,c,o,d,e,q,b,h,f,b7,bm,D,cv,gs,dd,bg,fb,dc] [6,dL,81899724,12423658,11209220,ed,dQ,dz,eb,1596616,eX,74157700,5679874,eh,dy,dC,dI,eh],p [w,c,o,d,e,q,b,h,f,b7,bm,D,cv,gv,dd,fc,cw,dc] [6,dL,81899724,12423658,11209220,ed,dQ,dz,eb,1596616,eX,74157700,5679874,eh,dy,dC,dI,eh],p [w,o,d,e,q,b,h,f,B,cB,bo,cv,fX,gB,gC,fg,gD,dc] [6,66870102,30740010,11209220,ed,dQ,dz,1814409,10003233,15029622,dL,5679874,18316352,dy,dC,12642948,dI,8656314],p [w,c,j,i,o,d,l,e,b,h,f,B,N,D,df,r,gG,gH] [20,eO,cp,cr,eP,eQ,eU,eM,co,ce,f0,eW,eL,fB,cg,cW,d3,cu],p [w,c,o,d,l,e,b,h,f,B,N,D,df,r,fh,I,bf,b5] [20,eO,eP,eQ,eU,eM,co,ce,f0,eW,eL,fB,cg,cW,d3,cp,cr,cu],p [w,c,j,d,g,b,h,f,r,y,bK,bg,bv,i2,A,z,ev,fi] [4,bs,bu,70357672,bF,bt,da,cP,bG,80596392,eI,bq,br,31247632,f2,d4,bG,54599816],p [w,c,j,o,d,l,e,q,b,f,be,D,r,bK,bg,bv,z,ew] [4,bs,bu,266174716,332544,167288128,81971332,84913528,bt,cP,da,192475176,-105290756,36209129,bq,br,d4,106284144],p [w,c,j,o,d,l,e,q,b,h,ck,D,r,bK,bg,bv,cV,eH] [20,eO,cp,eS,eJ,12980592,71136468,cg,co,ce,bC,fB,cW,d3,cr,cu,el,cd],p [w,c,j,o,d,g,b,h,f,r,y,bK,bg,bv,cj,dt,z,gL] [4,bs,bu,54599816,70357672,bF,bt,da,cP,bG,80596392,eI,bq,br,f2,bG,d4,cg],p [w,c,i,o,g,b,f,be,B,N,M,bR,r,bS,y,gN,I,bv] [12,cC,bI,fD,et,bD,5106903,bO,18528381,11005138,18834094,31806818,87395480,42101572,101882696,-18742905,bE,bJ],p [w,c,j,i,o,g,b,be,bm,N,M,bR,r,bS,y,bl,x,bp] [324,279568584,64305576,93974580,3696416070,238317876,380805624,45011502,655204074,294071806,966341656,1470234550,4338907976,859252876,4263490968,789681843,154580400,35452926],p [w,c,j,i,o,b,B,r,y,bl,x,bn,ey,dv,gS,A,cR,de] [4,bs,bu,bq,41176304,bt,cZ,28039864,74186064,9227799,br,eY,23072924,bw,36496436,f2,bF,52438720],p [w,c,j,i,o,g,b,B,r,y,bl,x,bn,ey,dv,gS,A,ez] [4,bs,bu,bq,41176304,52438720,bt,cZ,28039864,74186064,9227799,br,eY,23072924,bw,36496436,f2,49496524],p [w,c,j,i,o,d,b0,g,b,B,r,y,x,bn,g1,dv,A,bT] [6,dL,dy,dC,50006908,42351970,18040838,4413294,dQ,17518044,5355980,37871464,dI,5700402,15946408,745041,83176352,55366794],p [w,c,j,i,o,d,g,b,f,r,bS,y,bl,x,dv,cj,dt,z] [12,cC,bE,bI,eN,42774364,et,bD,cI,47623156,105715208,149565320,27683397,bJ,dz,-224615312,32722336,d8],p [w,c,j,i,o,d,b0,g,b,B,r,y,x,bh,bn,gU,A,bT] [4,bs,bu,bq,74467576,69364284,1744816,bF,bt,cZ,-6711756,4682824,br,7711807,eY,bw,76015720,67758424],p [w,c,j,i,o,g,b,B,M,bR,r,y,bl,x,bn,gW,ic,gX] [12,cC,bE,bI,78439592,et,bD,35036088,195395548,112728392,312815460,229036360,42584217,bJ,11400804,40270536,2849972,bO],p [w,c,j,i,o,g,b,f,be,B,N,M,bR,r,bS,y,x,gY] [12,cC,bE,bI,fD,et,bD,5106903,bO,18528381,11005138,18834094,31806818,87395480,42101572,101882696,bJ,18742905],p [w,j,i,o,d,l,e,b,h,f,B,N,df,r,e6,e7,b5,ie] [20,cp,cr,eP,eQ,eU,eM,co,ce,f0,eW,eL,cg,cW,gi,-17257320,cu,d3],p [w,i,o,d,l,e,b,h,f,B,N,df,r,e6,e7,b5,ig,I] [20,cr,eP,eQ,eU,eM,co,ce,f0,eW,eL,cg,cW,gi,-17257320,cu,d3,cp],p [w,j,i,o,g,b,f,be,B,N,M,bR,r,bS,e6,e7,b5,ih] [12,bE,bI,fD,et,bD,5106903,bO,18528381,11005138,18834094,31806818,87395480,42101572,91528304,-10354392,bJ,18742905]]
@[reducible] def c13:List FQ.C:=[p [w,j,i,o,d,l,e,b,h,f,B,N,df,r,bA,bB,b5,ii] [20,cp,cr,eP,eQ,eU,eM,co,ce,f0,eW,eL,cg,cW,-123607608,5752440,cu,d3],p [w,d,e,q,b,h,r,bA,bB,b5,cy,I,bf,eB,A,z,ev,cV] [20,272756444,16536652,31247632,co,ce,dO,203991288,5752440,cu,-5680479,cp,cr,eS,205418672,bC,dO,el],p [w,o,d,g,b,h,f,r,bA,bB,b5,cy,I,bf,A,z,ev,iq] [4,54599816,70357672,bF,bt,da,cP,bG,78295416,1150488,br,eI,bu,bq,f2,d4,bG,cg],p [w,d,g,b,h,f,r,bA,bB,b5,cy,I,bf,eB,A,z,ew,ir] [4,70362880,bF,bt,da,cP,-2604,15800152,1150488,br,eI,bu,bq,54605024,66084444,d4,2604,31250236],p [w,d,g,q,b,h,f,r,bA,bB,b5,cy,I,bf,A,z,fp,g1] [20,70893832,10763256,3947724,co,ce,el,7882428,94791656,5752440,cu,-19330433,cp,cr,178118764,bC,128617112,136499540],p [w,o,d,g,b,h,f,r,bA,bB,b5,cy,I,bf,A,z,fp,iF] [1,13649954,17589418,735549,ea,dF,dn,-2919674,-1888008,287622,en,1617518,eg,ei,16520460,5839348,2919674,10730931],p [w,d,g,b,f,be,M,r,bA,bB,b5,cy,I,bf,cj,dt,z,h3] [4,91671424,bF,bt,cP,da,52108780,43165684,102136728,1150488,br,-6247635,bu,bq,13973060,42172296,d4,105715208],p [w,j,i,o,g,b,f,be,B,N,M,bR,r,bS,bA,bB,b5,iH] [12,bE,bI,fD,et,bD,5106903,bO,18528381,11005138,18834094,31806818,87395480,42101572,94979768,bs,bJ,18742905],p [w,j,i,o,d,e,b,h,f,B,N,bo,bR,df,r,bS,fy,b5] [42,8335908,12181890,445017724,221598150,148063020,49363692,10430574,21629574,61093920,41021592,6721876,38802305,89478039,-14092716,73731393,29518496,20038200],p [bi,c,U,V,o,l,g,W,f,iI,b7,iJ,b6,b3,b2,b1,b4,hp] [2,b9,b8,bd,262425097,1280861820,bZ,ba,bH,749018610,cY,749018610,112070168,cY,1102080464,e8,bb,bc],p [t,j,i,J,d,l,b0,e,q,b,h,f,N,bo,D,hC,fw,cl] [2,b8,bd,cF,cX,eo,ep,f5,f6,ba,bY,bH,ek,b9,31138736646,130333229,bb,fA],p [t,i,J,d,e,q,b,h,f,b7,N,bo,D,fW,bL,I,x,cl] [14,466119738,8437882026,10490365028,4419822714,4923263624,210000140000,349542018,2322993610,2676783828,fL,210000000280,216809899074,5806287240,983463449,201799668,651759570,fL],p [t,j,i,d,bk,g,b,be,B,bm,N,bo,D,M,fx,gn,go,x] [2,b8,bd,4930886732,743342888,bZ,ba,bY,bH,329717890,bY,b9,29126285278,2198842068,943495776,2200641092,311036057,bb],p [t,c,J,d,e,q,b,h,B,bm,D,M,ca,I,bf,gq,f9,dc] [3,dK,747496273,1555808338,dM,dP,cM,cO,cf,dR,3720556277,1060621304,dm,cL,cQ,ec,cG,ec],p [t,c,J,d,e,q,b,h,B,bm,D,M,ca,gs,dd,bg,fb,dc] [3,dK,747496273,1555808338,dM,dP,cM,cO,cf,dR,3720556277,1060621304,dm,ec,cL,cQ,cG,ec],p [t,c,J,d,e,q,b,h,B,bm,D,M,ca,gv,dd,fc,cw,dc] [3,dK,747496273,1555808338,dM,dP,cM,cO,cf,dR,3720556277,1060621304,dm,ec,cL,cQ,cG,ec],p [t,J,d,g,b,h,f,cA,h5,bo,M,ca,fX,gB,gC,fg,gD,dc] [1,129228415,1084825440,d7,bV,bc,bN,em,74641609,bM,473477444,126126428,341467777,bU,bW,15126410795,bX,140817039],p [t,c,i,l,b0,e,q,b,h,f,N,D,M,iL,r,bL,I,x] [6,dU,dD,14049978638,2978619745,4598245028,4814005418,dV,dA,eu,cY,5622563348,3616235154,5515883825,-4121853817,1773501982,dT,dH],p [t,c,j,i,J,d,l,b0,e,q,b,h,f,N,D,r,gG,gH] [2,b9,b8,bd,cF,cX,eo,ep,f5,f6,ba,bY,bH,ek,dx,fz,fE,bb],p [t,c,d,l,e,b,h,B,N,D,df,r,fh,I,bf,b5,iO,iP] [6,dU,258180652,1081609800,5068039834,dV,dA,eu,479521612,3621699162,2641900112,-3121421724,687449329,dT,dD,dH,6258135266,6086894146],p [t,c,J,d,l,e,q,b,h,ck,D,r,fh,I,bf,b5,cV,eH] [2,b9,cF,cX,155031764,f5,f6,ba,bY,cY,dx,fz,fE,b8,bd,bb,bH,fA],p [t,c,j,l,b0,e,b,h,f,N,D,df,r,bK,bg,bv,iR,gK] [8,120000000160,115314096,2671337216,3172979484,6929506880,120000080000,199738296,1327424920,1524312096,13116911512,3608593700,-8305885280,1931081463,266354136,372434040,8430240572,3885808996],p [t,c,j,J,d,g,b,h,f,M,r,y,bK,bg,bv,fi,z,ev] [2,b9,b8,2229660778,6858510990,bZ,ba,bY,bH,3321837420,ee,4076567170,-211166909,bd,bb,4346086480,cY,ee],p [t,c,j,J,d,l,e,q,b,h,f,D,r,bK,bg,bv,z,fp] [2,b9,b8,cF,cX,155031764,f5,f6,ba,bY,bH,dx,fz,fE,bd,bb,cY,fA],p [t,c,j,o,l,e,q,b,f,be,D,M,r,bK,bg,bv,z,ew] [1,bM,bU,4698170450,4218595683,2082758118,2118718183,bV,bN,bc,4794009335,45042306,-2615433358,903841063,bW,bX,bP,2640400645],p [t,c,j,J,d,l,e,q,b,h,ck,D,r,bK,bg,bv,cV,eH] [2,b9,b8,cF,cX,155031764,f5,f6,ba,bY,cY,dx,fz,fE,bd,bb,bH,fA],p [t,c,i,J,g,b,f,be,B,N,M,bR,r,bS,y,gN,I,bv] [12,180000000240,399531204,8774732488,431520780,180000120000,81875691,299607444,1909261689,1013627018,1985655470,3228310206,8970911044,4232935508,10270869836,-1866216342,172971144,558651060],p [t,c,j,i,d,b0,b,y,x,bh,bp,dw,dg,cc,A,z,cR,bT] [1,bM,bU,bW,1804296850,124836435,bV,fM,bX,219431256,bc,d5,fT,799813590,ef,ej,d7,2298750322],p [t,c,j,i,b,M,r,y,x,bh,bp,dw,cc,A,z,dh,cR,de] [4,cs,cq,cm,ct,fI,f1,eT,cn,f4,bx,eK,dk,3733505664,dk,f7,dl,10127356576],p [t,c,j,i,g,b,r,y,x,bh,bp,dw,dg,cc,A,z,dh,ez] [4,cs,cq,cm,7217187400,ct,f1,eT,cn,f4,bx,eK,fI,4197945840,er,dk,f7,fS],p [t,c,j,i,J,d,g,b,r,y,x,bh,bp,dw,cT,z,A,bT] [4,cs,cq,cm,4197945840,fS,dl,ct,f1,eT,cn,f4,bx,eK,dk,dk,er,f7],p [t,c,j,i,g,b,bm,M,r,e4,y,bl,x,bp,dw,fe,eD,jg] [10,gj,144142620,332942670,359600650,gk,12553416080,4055771020,1248364350,4347827774,24256613606,3552563245,465542550,249672870,2834830510,9333974420,7567269434,11915307468]]
@[reducible] def c14:List FQ.C:=[p [t,c,j,i,J,d,g,b,bm,r,y,x,bh,bp,dw,fe,jh,bT] [10,gj,144142620,332942670,8885143770,17683367850,359600650,gk,16609187100,2858085180,10084744170,465542550,3089512095,bP,8629825498,16609187100,ej,39446068000],p [t,c,j,i,l,g,b,ck,M,r,e4,y,bl,x,bp,ji,eC,eD] [54,810000001080,778370148,1797890418,32362244105,1941843510,810000540000,25889476494,122051854445,2488921725,43508408167,202601774692,47410698581,2513929770,cf,850449153,146925394352,69397884661],p [t,c,j,i,J,d,g,b,bm,r,y,x,bh,bp,dw,fe,eH,bT] [1,bM,bU,bW,fT,1768336785,d7,bV,ef,-36135648,364586085,bX,228465168,bc,d5,1338974544,160972083,2334885970],p [t,c,j,i,b,M,r,y,x,bh,bp,cc,A,z,dh,cR,de,fs] [4,cs,cq,cm,ct,fI,f1,eT,cn,f4,bx,dk,3733505664,dk,f7,dl,10127356576,eK],p [t,c,j,i,b,be,M,r,y,x,bh,cc,A,z,dh,cR,de,gb] [4,cs,cq,cm,ct,bx,2510692584,bx,1947167820,cn,453281145,2086729848,4132982256,fV,4301413036,dl,6631936396,f3],p [t,c,j,i,g,b,r,y,x,bh,bp,dg,cc,A,z,dh,ez,fs] [4,cs,cq,cm,7217187400,ct,f1,eT,cn,f4,bx,fI,4197945840,er,dk,f7,fS,eK],p [t,c,j,i,g,b,be,r,y,x,bh,dg,cc,A,z,dh,ez,gb] [4,cs,cq,cm,4121243812,ct,bx,bx,1947167820,cn,453281145,2510692584,4597422432,er,fV,4301413036,3977403552,f3],p [t,c,j,i,d,b0,b,y,x,bh,bp,dg,cc,A,z,cR,fs,bT] [1,bM,bU,bW,1804296850,124836435,bV,fM,bX,219431256,bc,fT,799813590,ef,ej,d7,d5,2298750322],p [t,c,j,i,d,b0,b,be,y,x,bh,bp,dg,cc,A,z,cR,bT] [18,fG,fF,fQ,23689368719,1113123626,fH,d5,7863432858,fU,2815830404,bN,11961829088,17798441232,29896536780,8629825498,fR,27770319348],p [t,c,j,i,l,g,b,be,M,r,e4,y,bl,x,ft,z,eC,eD] [4,cs,cq,cm,192415168,dl,ct,bx,6836090008,bx,2162698712,10597962668,2250092245,cn,f3,2286468144,6512080524,4249428560],p [t,c,j,i,g,b,be,M,r,y,x,bh,bp,cT,A,z,ju,bT] [2304,34560000046080,33210459648,76709991168,82851989760,34560023040000,208552934660,2390893021820,314746928260,1636013262344,107261003520,454006663779,21238798720,687511794424,1435863686020,1104617663744,172267104132,5307059197868],p [t,c,j,i,l,g,b,be,ck,M,r,e4,y,bl,x,hl,eC,eD] [4,cs,cq,cm,192415168,dl,ct,bx,fV,6836090008,bx,2162698712,10597962668,2250092245,cn,f3,6512080524,4249428560],p [t,c,j,i,J,d,g,b,be,ck,r,y,x,bh,A,hl,bT,eD] [4,cs,cq,cm,2510692584,3977403552,dl,ct,bx,fV,bx,1947167820,cn,453281145,er,f3,4301413036,2086729848],p [t,c,j,i,b0,g,b,B,r,y,bl,x,bn,g1,dv,dg,cc,A] [2,b9,b8,bd,137602702,bZ,ba,bP,1356093926,3585902614,fO,bb,eR,1244023758,bc,3693459234,5306165920,2077813662],p [t,c,j,i,J,d,g,b,B,r,y,bl,x,bn,dv,cT,A,ev] [2,b9,b8,bd,6550189678,2488047516,bZ,ba,bP,2600117684,6073950130,fO,bb,eR,bc,5344777960,3321837420,2350444814],p [t,c,j,i,g,b,B,M,r,y,bl,x,bn,ey,cT,A,jG,jH] [62,930000001240,893684244,2064244554,2229524030,930000620000,17720128116,13954825890,98388598162,223862353946,35972770979,2886363810,7432584986,68962001362,45549063994,89022134130,2942659680,4337347566],p [t,c,j,i,d,g,b,B,r,y,bl,x,bn,ey,cT,A,fp,jI] [4,cs,cq,cm,fS,dl,ct,cY,427103309,2601636142,em,cn,479521612,2775749099,364925663,er,2348645790,bx],p [t,c,j,i,d,g,b,B,r,y,bl,x,bn,ey,cT,A,ew,jJ] [2,b9,b8,bd,3720914216,bZ,ba,bP,1424895277,3723505316,fO,bb,eR,1791655757,1819110739,3938270770,117087610,bc],p [t,c,j,i,d,g,b,f,M,r,y,bl,x,dv,cT,cj,dt,z] [2,b9,b8,bd,9038237194,bZ,ba,bH,6550189678,2600117684,6073950130,fO,bb,bc,5344777960,-3228352258,2350444814,cY],p [t,c,j,i,d,b0,g,b,B,r,y,x,bh,bn,ew,gU,A,bT] [16,240000000320,230628192,532708272,29547673872,164729892,575361040,240000160000,4572936288,-2988993804,1011730488,744868080,3466177305,1918086448,826880952,199738296,31396346232,28611582148],p [t,c,j,i,J,d,g,b,B,M,bR,r,y,bl,x,bn,gW,gX] [6,dU,dT,dD,7210141208,522841494,215760390,dV,1714851108,9965512260,5635604438,15724166928,11527060390,2131537947,dH,dR,1931664996,dA],p [t,c,j,i,J,g,b,f,be,B,N,M,bR,r,bS,y,x,gY] [12,180000000240,172971144,399531204,8774732488,431520780,180000120000,81875691,299607444,1909261689,1013627018,1985655470,3228310206,8970911044,4232935508,10270869836,558651060,1866216342],p [t,j,i,J,d,l,b0,e,q,b,h,f,N,bR,bS,e6,e7,b5] [3,cL,cQ,2115903362,2087393889,129412314,351740319,dM,dP,cM,cO,cf,bP,307785785,501637125,-44920571057,-45000000060,cG],p [t,j,i,J,d,l,b0,e,q,b,h,f,N,bR,bS,bA,bB,b5] [3,cL,cQ,2115903362,2087393889,129412314,351740319,dM,dP,cM,cO,cf,bP,307785785,501637125,-29920571037,bM,cG],p [t,j,i,J,d,l,b0,e,q,b,h,f,N,bo,bR,bS,fy,b5] [3,cL,cQ,2115903362,2087393889,129412314,351740319,dM,dP,cM,cO,cf,bP,79429003,307785785,501637125,44920571057,cG]]
@[reducible] def c15:List FQ.C:=[p [w,c,o,d,l,b0,e,q,b,h,f,N,D,cv,I,bf,gp,f9,db] [60,ds,d9,d6,d0,d2,dp,dr,cN,cH,cD,bC,fJ,259433148,cE,d1,dS,cK,dS],p [w,c,o,d,l,b0,e,q,b,h,f,N,D,cv,gr,dd,bg,fb,db] [60,ds,d9,d6,d0,d2,dp,dr,cN,cH,cD,bC,fJ,259433148,dS,cE,d1,cK,dS],p [w,c,o,d,l,b0,e,q,b,h,f,N,D,cv,gu,dd,fc,cw,db] [60,ds,d9,d6,d0,d2,dp,dr,cN,cH,cD,bC,fJ,259433148,dS,cE,d1,cK,dS],p [w,o,d,l,b0,e,q,b,h,f,N,bo,ca,bf,gy,gz,fg,gA,db] [60,d9,d6,d0,d2,83692830,127825770,cN,cH,cD,bC,ds,129716574,10575237,cE,6827463,388080144,cK,dS],p [w,c,j,o,l,e,q,b,h,f,fj,D,r,bK,bg,bv,z,g0,i4] [12,cC,bE,eN,94953952,64473280,73299868,bD,bO,cI,dj,198010032,-126164520,23867357,bI,bJ,d8,dj,eJ],p [t,c,J,d,l,b0,e,q,b,h,f,N,D,ca,I,bf,gp,f9,db] [2,b9,cF,cX,eo,ep,fK,em,ba,bY,bH,ek,dx,fN,b8,bd,dG,bb,dG],p [t,c,J,d,l,b0,e,q,b,h,f,N,D,ca,gr,dd,bg,fb,db] [2,b9,cF,cX,eo,ep,fK,em,ba,bY,bH,ek,dx,fN,dG,b8,bd,bb,dG],p [t,c,J,d,l,b0,e,q,b,h,f,N,D,ca,gu,dd,fc,cw,db] [2,b9,cF,cX,eo,ep,fK,em,ba,bY,bH,ek,dx,fN,dG,b8,bd,bb,dG],p [t,J,d,l,b0,e,q,b,h,f,N,bo,ca,bf,gy,gz,fg,gA,db] [2,cF,cX,eo,ep,fK,em,ba,bY,bH,ek,b9,fN,30077657,b8,36510877,31138736646,bb,dG],p [t,c,j,i,l,g,b,fj,M,r,e4,y,bl,x,bp,z,eC,j8,j9] [8,120000000160,115314096,266354136,5844343760,287680520,120000080000,4615615436,19131693440,-3616923956,6655677544,22883721312,5659915893,372434040,199738296,7111282144,11271461188,4615615436,2267864408],p [t,c,j,i,J,d,g,b,be,jw,r,y,bl,x,bp,cT,A,z,jx] [18,fG,fF,fQ,73339079928,23042087549,fR,fH,d5,26657195722,27770319348,63404071554,4126749433,fU,bN,61377250840,29896536780,8629825498,26657195722],p [t,c,j,i,J,d,g,b,fj,r,y,x,bh,bp,A,z,bT,g0,fs] [1,bM,bU,bW,fT,1768336785,d7,bV,160972083,-36135648,364586085,bX,228465168,bc,ef,ej,2334885970,160972083,d5],p [t,c,j,i,J,d,g,b,be,fj,D,r,x,bh,A,z,bT,g0,gb] [1,bM,bU,bW,627673146,994350888,d7,bV,bc,260841231,34890507,-235873944,bX,178530594,ef,eR,1336194490,260841231,bN]]
end _F629_1
private theorem _k14:FQ.allOk 1 _F629_1.c0=true:=by decide +kernel
private theorem _k15:FQ.allOk 2 _F629_1.c1=true:=by decide +kernel
private theorem _k16:FQ.allOk 5 _F629_1.c2=true:=by decide +kernel
private theorem _k17:FQ.allOk 6 _F629_1.c3=true:=by decide +kernel
private theorem _k18:FQ.allOk 7 _F629_1.c4=true:=by decide +kernel
private theorem _k19:FQ.allOk 8 _F629_1.c5=true:=by decide +kernel
private theorem _k20:FQ.allOk 9 _F629_1.c6=true:=by decide +kernel
private theorem _k21:FQ.allOk 10 _F629_1.c7=true:=by decide +kernel
private theorem _k22:FQ.allOk 11 _F629_1.c8=true:=by decide +kernel
private theorem _k23:FQ.allOk 15 _F629_1.c9=true:=by decide +kernel
private theorem _k24:FQ.allOk 16 _F629_1.c10=true:=by decide +kernel
private theorem _k25:FQ.allOk 16 _F629_1.c11=true:=by decide +kernel
private theorem _k26:FQ.allOk 17 _F629_1.c12=true:=by decide +kernel
private theorem _k27:FQ.allOk 17 _F629_1.c13=true:=by decide +kernel
private theorem _k28:FQ.allOk 17 _F629_1.c14=true:=by decide +kernel
private theorem _k29:FQ.allOk 18 _F629_1.c15=true:=by decide +kernel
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
  have m3:=h.pay.pole.1;have m5:=h.pay.floor;have m6:=h.pay.pos;have m8:=h.q.he.2;have m9:=h.q.hv.1;have x1:=h.q.hc;have x2:=h.q.hL;have x3:=h.q.hi;have x6:=h.q.hX;have x8:=h.limit;have x9:=h.cz;have u0:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q6,q7,y2,t9⟩|⟨q6,q7,y2,t9,w9⟩|⟨q6,q7⟩|⟨q6,q7,y2⟩|⟨q6,q7⟩|⟨q6,q7,y2⟩|⟨q6,q7,y2⟩|⟨q6,q7⟩
  ·exact FQ.g15 _k23 0 x1 x3 u0 h.so x9 m6 m3 un ue ezr erz q6 q7 y2 t9
  ·exact FQ.g15 _k23 1 x1 x3 u0 h.so m6 m3 un ue ezr erz q6 q7 y2 t9 w9
  ·rcases h.noGPay with q0|⟨q0,y0⟩|q0
   ·exact _P fun z=>FQ.f8 _k19 0 h.q.he.1 m9 h.q.hv.2 h.b0 h.so az hz.hw q6 q0
   ·exact FQ.g16 _k24 0 x1 x2 x6 m9 h.q.hr h.q.ha u0 x9 m5 ez ezr erz hz.hw q6 q7 y0
   ·rcases h.zeros60 with ⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1,o4,y8⟩|⟨q2,y1,o4,y8⟩|⟨q2,y1,o4,y8⟩|⟨q2,y1,o4,y8⟩|⟨q2,y1,o4,y8⟩
    ·exact FQ.g16 _k24 1 x1 x2 x6 m9 h.q.ha u0 x9 av ez ezr erz hz.hw q6 q7 q0 y1
    ·exact FQ.g16 _k24 2 x1 x2 x6 m8 x3 u0 x9 x8 m3 un ez ezr q6 q7 q0 y1
    ·exact FQ.g16 _k24 3 x1 x2 x6 h.q.he.1 x3 m9 h.q.hr u0 x9 x8 ut erz q6 q7 q2 y8
    ·exact FQ.g16 _k24 4 x1 x2 x6 m8 x3 m9 u0 x9 x8 m3 un ezr erz q6 q7 y8
    ·exact FQ.g16 _k24 5 x1 x2 x6 m9 h.q.ha u0 x9 m3 ut ue ezr erz q6 q7 o4 y8
    ·rcases step53 p (1179) with q1|q1
     ·rcases h.vCases with q3|⟨q3,y4,o6,t0,w0,w7⟩
      ·rcases h.neg hz with q5|⟨q5,y6⟩
       ·rcases step53 a (3) with q8|q8
        ·exact FQ.g16 _k24 6 x1 x2 x6 u0 x9 x8 ut ez q6 q7 q2 y8 q1 q3 q5 q8
        ·exact FQ.g16 _k24 7 x1 x2 x6 m8 x3 u0 x9 x8 ut erz q6 q7 q2 y8 q3 q8
       ·exact FQ.g16 _k24 8 x1 x2 x6 m8 u0 x9 x8 m3 ut ue ez q6 q7 y8 q3 q5
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       exact FQ.g16 _k24 9 x1 x2 x6 x3 u0 x9 m3 q6 q7 y8 q1 q3 y4 w7 ve vr
     ·exact FQ.g16 _k24 10 x1 x2 x6 x3 m9 u0 x9 x8 m3 un ezr erz q6 q7 y8 q1
    ·exact FQ.g16 _k24 11 x1 x2 x6 m8 x3 u0 x9 x8 m3 un ez ezr erz q6 q7 y8
  ·exact FQ.g16 _k24 12 x1 x2 x6 m9 u0 m5 um rb ez ezr erz az hz.hw q6 q7 y2
  ·exact FQ.g16 _k24 13 x1 x2 x6 m9 u0 x9 m5 um rb ez ezr erz az hz.hw q6 q7
  ·exact FQ.g15 _k23 2 x1 x2 x3 u0 h.so x9 m6 m3 ut uk ez kwz q6 q7 y2
  ·exact FQ.g15 _k23 3 x1 x2 x6 x3 u0 h.so m6 m3 ut uk ez kwz q6 q7 y2
  ·exact FQ.g15 _k23 4 x1 x2 x6 x3 u0 h.so x9 m6 m3 ut uk ez kwz q6 q7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m3:=h.pay.pole.1;have m6:=h.pay.pos;have m8:=h.q.he.2;have m9:=h.q.hv.1;have x2:=h.q.hL;have x3:=h.q.hi;have x5:=h.q.ha;have x6:=h.q.hX;have x9:=h.cz;have u1:=h.b0;have u2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q6,q7⟩|⟨q6,q7,y2⟩|⟨q6,q7,y2⟩|⟨q6,q7⟩
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k24 14 x2 x6 m8 x3 h.q.hv.2 u1 u2 x9 m6 m3 uv uk cm hg q7 q0
   ·exact FQ.g17 _k26 0 x2 x6 m8 x3 m9 x5 u1 u2 x9 m6 m3 av cm hg q6 q7 q0
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k24 15 x2 x6 m8 x3 h.q.hv.2 u1 u2 x9 m6 m3 uv cm hg q7 y2 q0
   ·exact FQ.g17 _k26 1 x2 x6 m8 x3 m9 x5 u1 u2 x9 m6 m3 av cm hg q7 y2 q0
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k24 16 x6 m8 x3 h.q.hv.2 u1 u2 x9 m6 m3 uv cm hg q6 q7 y2 q0
   ·rcases h.vCases with q2|⟨q2,y1,o4,y8,t8,t3⟩
    ·rcases h.bucket hg with q1|⟨q1,o2⟩|⟨q1,o2⟩|⟨q1,o2⟩
     ·rcases h.uCases with q3|⟨q3,y4,o6,t0,w0⟩
      ·rcases step53 k (128) with q5|q5
       ·exact FQ.g16 _k24 17 h.q.hc x6 x3 u1 x9 m6 m3 ef her q6 q7 y2 q2 q1 q3 q5
       ·exact FQ.g16 _k24 18 h.q.hc x6 m8 x3 h.bi x9 m6 m3 her q6 q7 y2 q2 q1 q3 q5
      ·exact FQ.g17 _k26 2 h.q.hc x6 m8 x3 u1 x9 m6 um hg ef q6 q7 y2 q0 q2 y4 o6
     ·exact FQ.g17 _k26 3 x6 m8 x3 m9 x5 u1 u2 x9 m6 m3 av q6 q7 y2 q0 q1 o2
     ·exact FQ.g17 _k26 4 x6 m8 x3 m9 x5 u1 u2 x9 m6 m3 av q6 q7 y2 q0 q1 o2
     ·exact FQ.g17 _k26 5 x6 m8 x3 m9 x5 u1 u2 x9 m6 m3 av q6 q7 y2 q0 q1 o2
    ·rcases step53 r (257) with q1|q1
     ·exact _P fun z=>FQ.f5 _k16 0 hg q6 q0 y1 y8 q1
     ·rcases h.bucket hg with q3|⟨q3,y4⟩|⟨q3,y4⟩|⟨q3,y4⟩
      ·rcases splitGap53 h.q.hp (by decide) (128) with q5|q5
       ·exact _P fun z=>FQ.f2 _k15 0 m8 q1 q5
       ·exact FQ.g16 _k24 19 h.q.hc x6 m8 x3 u1 u2 x9 m6 m3 q6 q7 y2 q2 t3 q3 q5
      ·exact FQ.g17 _k26 6 x6 m8 x3 u1 u2 x9 m6 m3 q6 q7 y2 q0 q2 y1 t3 q3 y4
      ·exact FQ.g17 _k26 7 x6 m8 x3 u1 u2 x9 m6 m3 q6 q7 y2 q0 q2 y1 t3 q3 y4
      ·exact FQ.g17 _k26 8 x6 m8 x3 u1 u2 x9 m6 m3 q6 q7 y2 q0 q2 y1 t3 q3 y4
  ·exact FQ.g17 _k26 9 x2 x6 m8 x3 h.bi x9 m3 h.pay.floor uv av cm ie gr her hw q6 q7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m3:=h.pay.pole.1;have m6:=h.pay.pos;have m8:=h.q.he.2;have m9:=h.q.hv.1;have x1:=h.q.hc;have x3:=h.q.hi;have x9:=h.cz;have u1:=h.b0;have u2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k29 0 x1 m8 x3 m9 h.q.ha u1 u2 x9 m6 m3 av hg hk hL hX wax0 wax1 q0
    ·exact FQ.g17 _k26 10 x1 m8 x3 u1 u2 x9 m6 m3 un uv hg hk hL hX wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k29 1 x1 m8 x3 m9 h.q.ha u1 u2 x9 m6 m3 av hg hk wax0 wax1 wax2 wax3 q0
    ·exact FQ.g17 _k26 11 x1 m8 x3 u1 u2 x9 m6 m3 un uv hg hk wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k29 2 x1 m8 x3 m9 h.q.ha u1 u2 x9 m6 m3 av hg hk wax0 wax1 wax2 wax3 q0
    ·exact FQ.g17 _k26 12 x1 m8 x3 u1 u2 x9 m6 m3 un uv hg hk wax0 wax1 wax2 wax3 q0
   ·rcases h.vCases with q0|⟨q0,y0,y3,o3,t5,m0⟩
    ·rcases step53 k (0) with q2|q2
     ·rcases h.uCases with q1|⟨q1,o2,t6,t4,w3⟩
      ·rcases step53 i (0) with q3|q3
       ·exact FQ.g16 _k24 20 x1 m9 u1 u2 x9 m6 m3 un ue hk q4 wax0 wax1 wax2 q2 q3
       ·exact FQ.g16 _k24 21 x1 m8 u1 u2 x9 m6 m3 re hs q4 wax0 wax1 wax2 q0 q1 q3
      ·exact FQ.g16 _k24 22 x1 m8 h.bi x9 m6 uk hk q4 wax0 wax1 wax2 q0 q2 q1 o2 t4
     ·exact FQ.g16 _k24 23 x1 m8 x3 h.bi x9 m6 m3 ue hk q4 wax0 wax1 wax2 q0 q2
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
     ·exact _P fun z=>FQ.f2 _k15 1 m8 vr q2
     ·exact FQ.g16 _k24 24 x1 m8 x3 u1 u2 x9 m6 m3 hs q4 wax0 wax1 wax2 q0 m0 q2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g18 _k29 3 m8 x3 m9 h.q.ha u1 u2 x9 m6 m3 av cm hs hX lmu xmu q4 y q0
   ·exact FQ.g17 _k26 13 m8 x3 u1 u2 x9 m6 m3 ut ue cm hk rv lmu xmu q4 y q0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m3:=h.pay.pole.1;have m5:=h.pay.floor;have m6:=h.pay.pos;have m8:=h.q.he.2;have m9:=h.q.hv.1;have x0:=h.q.hv.2;have x1:=h.q.hc;have x2:=h.q.hL;have x3:=h.q.hi;have x5:=h.q.ha;have x6:=h.q.hX;have x9:=h.cz;have u0:=h.bi;have u1:=h.b0;have u2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q4|⟨q4,y9⟩|⟨q4,y9⟩|⟨q4,y9⟩
  ·specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k19 1 m9 x0 x5 u1 u2 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k19 2 m9 x0 x5 u1 u2 hg hw high.eq wax0
   ·rcases h.uCases with q0|⟨q0,y0,y3,o3,t5⟩
    ·rcases step53 r (255) with q2|q2
     ·exact _P fun z=>FQ.f8 _k19 3 m9 x0 x5 u1 u2 hg high.eq wax0 q2
     ·rcases splitGap53 h.q.hp (by decide) (127) with q1|q1
      ·exact _P fun z=>FQ.f2 _k15 2 m8 q2 q1
      ·exact _P fun z=>FQ.f7 _k18 0 m9 x0 u1 u2 ie hw wax0 q1
    ·exact _P fun z=>FQ.f8 _k19 4 m9 x0 u1 u2 hg hw high.eq wax0 y3
   ·exact FQ.g17 _k26 14 x1 x2 x6 m8 x3 m9 u1 x9 m6 m3 ut av hg la high.eq wax0 wax1
   ·exact FQ.g17 _k26 15 x1 m8 x3 m9 u1 x9 m6 m3 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (179) with q0|q0
    ·rcases step53 i (0) with q2|q2
     ·exact _P fun z=>FQ.f8 _k19 5 m9 x5 u1 u2 hg high.eq wax0 q0 q2
     ·rcases step53 r (178) with q1|q1
      ·exact _P fun z=>FQ.f8 _k19 6 m9 x0 x5 u1 u2 hg high.eq wax0 q1
      ·rcases h.uCases with q3|⟨q3,y4,o6,t0,w0⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
        ·rcases step53 k (165) with q8|q8
         ·exact _P fun z=>FQ.f6 _k17 0 m9 x0 u1 u2 wax0 q1 q8
         ·exact FQ.g16 _k24 25 x1 x2 m8 x0 u0 x9 m6 m3 q4 wax0 wax1 wax2 q2 q1 q3 q8
        ·exact _P fun z=>FQ.f9 _k20 0 m9 x0 u1 u2 ya hg high.eq wax0 q0 q5
       ·exact _P fun z=>FQ.f8 _k19 7 m9 x0 u1 u2 hg high.eq wax0 q0 o6
    ·rcases h.vCases with q2|⟨q2,y1,o4,y8,t8,t3⟩
     ·rcases h.uCases with q1|⟨q1,o2,t6,t4,w3⟩
      ·rcases h.highCash64 high with ⟨q3,y4⟩|q3|⟨q3,y4,o6,t0⟩|⟨q3,y4,o6,t0⟩
       ·rcases splitGap53 h.q.hp (by decide) (89) with q5|q5
        ·exact _P fun z=>FQ.f2 _k15 3 m8 q0 q5
        ·exact FQ.g16 _k24 26 x1 x2 m8 x3 u1 u2 x9 m6 q4 wax0 wax1 wax2 q2 q1 q3 q5
       ·rcases splitGap53 h.q.hp (by decide) (89) with q5|q5
        ·exact _P fun z=>FQ.f2 _k15 3 m8 q0 q5
        ·exact FQ.g17 _k26 16 x1 x2 x3 u0 x9 m6 m3 high.eq q4 wax0 wax1 wax2 q0 q2 q1 q3 q5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
        ·exact _P fun z=>FQ.f2 _k15 4 ay y4 q5
        ·rcases step53 r (180) with q8|q8
         ·exact FQ.g18 _k29 4 x1 x2 m8 m9 u1 u2 x9 m6 m3 ya hg high.eq wax0 wax1 wax2 q1 q5 q8
         ·exact FQ.g16 _k24 27 x1 x2 m8 x3 u1 u2 x9 m6 m3 q4 wax0 wax1 wax2 q2 q1 q8
       ·exact FQ.g17 _k26 17 x1 x2 m8 x3 m9 u1 u2 x9 m3 m5 hg high.eq wax0 wax1 wax2 q1 o6
      ·exact FQ.g17 _k26 18 x1 x2 m8 x3 m9 u1 u2 x9 m6 um hg high.eq wax0 wax1 wax2 o2 t6
     ·rcases step53 r (180) with q1|q1
      ·exact _P fun z=>FQ.f5 _k16 1 hg high.eq wax0 y1 y8 q1
      ·exact FQ.g17 _k26 19 x1 x2 m8 x3 u0 x9 m6 m3 high.eq q4 wax0 wax1 wax2 q2 y1 t3 q1
   ·exact FQ.g17 _k26 20 x1 x6 m8 u0 x9 m3 m5 ut av ie lm high.eq high.w2 q4 wax0 wax1 wax2
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,y0⟩|⟨q0,y0,y3,o3⟩|⟨q0,y0,y3,o3⟩|⟨q0,y0,y3,o3,t5⟩|⟨q0,y0,y3,o3,t5⟩
     ·exact FQ.g17 _k26 21 x1 x2 x6 m8 u0 x9 m5 uv av ie lm high.eq high.w2 q4 wax0 wax1 y0
     ·rcases splitGap53 h.q.hp (by decide) (84) with q2|q2
      ·exact _P fun z=>FQ.f6 _k17 1 m8 m9 x0 x5 hg lm q2
      ·rcases h.vCases with q1|⟨q1,o2,t6,t4,w3,w4⟩
       ·rcases step53 k (277) with q3|q3
        ·rcases step53 b (0) with q5|q5
         ·rcases step53 i (0) with q8|q8
          ·exact _P fun z=>FQ.f7 _k18 1 x5 lm high.eq q4 wax0 y0 q3 q8
          ·exact FQ.g17 _k26 22 x1 x2 x6 m8 x9 ut high.eq q4 wax0 wax1 q0 y0 o3 q2 q1 q5 q8
         ·exact FQ.g17 _k26 23 x1 x2 x6 m8 u0 x9 ut high.eq q4 wax0 wax1 q0 y0 o3 q2 q1 q5
        ·exact FQ.g17 _k26 24 x1 x2 x6 m8 x3 x5 u0 x9 ut high.eq q4 wax1 q0 y3 o3 q1 q3
       ·exact FQ.g17 _k26 25 x1 x2 x6 m8 x3 u0 x9 m3 high.eq high.w2 q4 wax0 wax1 o3 q1 o2 w4
     ·rcases h.vCases with q2|⟨q2,y1,o4,y8,t8,t3⟩
      ·rcases step53 k (277) with q1|q1
       ·exact _P fun z=>FQ.f8 _k19 8 m8 lm high.eq q4 wax0 y0 q2 q1
       ·exact FQ.g17 _k26 26 x1 x2 x6 m8 x3 x5 u0 x9 ut high.eq q4 wax1 eq7 q0 o3 q2 q1
      ·exact _P fun z=>FQ.f6 _k17 2 m8 x3 high.w2 y3 q2 y1
     ·exact FQ.g17 _k26 27 x1 x2 x6 m8 u0 x9 ut ie lm high.eq q4 wax0 wax1 q0 y0 y3 o3
     ·exact FQ.g17 _k26 27 x1 x2 x6 m8 u0 x9 ut ie lm high.eq q4 wax0 wax1 q0 y0 y3 o3
    ·exact FQ.g17 _k26 28 x1 x2 x6 m8 u0 x9 m3 m5 ut av ie lm high.eq high.w2 q4 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q4 with q0|⟨q0,y0⟩|q0
   ·exact FQ.g17 _k26 29 x2 x6 m8 x3 m9 u1 x9 m6 m3 ut av la high.eq q4 y9 y q0
   ·exact FQ.g17 _k26 30 x6 m8 x3 m9 u1 x9 m6 m3 ut av la high.eq q4 y9 y q0 y0
   ·exact FQ.g17 _k26 31 x2 x6 m8 u0 x9 m3 m5 ut av ie lm high.eq high.w2 q4 y9 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q4 with q0|⟨q0,y0,y3⟩|q0
   ·exact FQ.g17 _k27 0 x2 x6 m8 x3 m9 u1 x9 m6 m3 ut av la high.eq q4 y9 y q0
   ·rcases splitGap53 h.q.hp (by decide) (255) with q2|q2
    ·exact _P fun z=>FQ.f6 _k17 3 m8 m9 x0 x5 lm q4 q2
    ·rcases h.vCases with q1|⟨q1,o2,t6,t4,w3,w4⟩
     ·rcases h.uCases with q3|⟨q3,y4,o6,t0,w0⟩
      ·rcases h.highCash64 high with ⟨q5,y6⟩|q5|⟨q5,y6,t2,o9⟩|⟨q5,y6,t2,o9⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
        ·exact _P fun z=>FQ.f2 _k15 5 q3 q5 q8
        ·exact FQ.g16 _k24 28 m8 x3 u1 u2 x9 m6 q4 y9 y q0 y0 y3 q2 q1 q3 q8
       ·rcases h.mains60 high with ⟨q8,t1⟩|⟨q8,t1,t7,w1⟩|⟨q8,t1,t7,w1⟩|⟨q8,t1,t7,w1,m1⟩|⟨q8,t1,t7,w1,m1⟩
        ·exact FQ.g17 _k27 1 x3 u1 u2 x9 m6 high.eq q4 y9 y q0 y0 y3 q2 q1 q3 q5 q8
        ·rcases step53 r (512) with q9|q9
         ·exact FQ.g16 _k24 29 x3 m9 u0 x9 m6 m3 high.w2 q4 y9 y q0 y0 y3 q2 q3 q9
         ·exact FQ.g17 _k27 2 m8 x3 u0 x9 m6 m3 high.eq q4 y9 y q0 y0 y3 q1 q3 q5 q9
        ·rcases step53 w (1024) with q9|q9
         ·exact FQ.g17 _k27 3 x3 u0 x9 m6 m3 high.eq q4 y9 y q0 y0 y3 q2 q1 q3 t7 q9
         ·exact _P fun z=>FQ.f9 _k20 1 m9 u1 u2 high.eq q4 q0 q2 q5 t1 q9
        ·exact _P fun z=>FQ.f7 _k18 2 m9 ie lm high.eq q5 t1
        ·exact _P fun z=>FQ.f7 _k18 2 m9 ie lm high.eq q5 t1
       ·exact FQ.g17 _k27 4 x3 u0 u2 x9 m6 m3 high.eq q4 y9 y q0 y0 y3 q1 q3 y6 t2
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
        ·exact _P fun z=>FQ.f2 _k15 4 ay y6 q8
        ·rcases step53 k (512) with q9|q9
         ·rcases step53 i (0) with y5|y5
          ·exact _P fun z=>FQ.f8 _k19 9 m9 u1 u2 high.eq q4 q0 y6 q9 y5
          ·exact FQ.g16 _k24 30 m8 u1 u2 x9 m6 m3 q4 y9 y q0 y0 y3 q2 q1 q3 y5
         ·exact FQ.g17 _k27 5 m8 x3 u0 x9 m6 m3 high.eq q4 y9 y q0 y0 y3 q1 q3 y6 q9
      ·rcases splitGap53 h.q.hp (by decide) (256) with q5|q5
       ·exact _P fun z=>FQ.f6 _k17 4 m8 m9 x0 lm q4 o6 q5
       ·exact FQ.g16 _k24 31 m8 x3 u1 u2 x9 m6 um q4 y9 y q0 y0 y3 q1 y4 q5
     ·rcases splitGap53 h.q.hp (by decide) (256) with q3|q3
      ·exact _P fun z=>FQ.f7 _k18 3 m8 x0 high.eq high.w2 q4 q1 o2 q3
      ·exact FQ.g17 _k27 6 x3 u0 x9 m3 m5 ie high.eq q4 y9 y q0 y0 y3 q1 o2 w4 q3
   ·exact FQ.g17 _k27 7 x2 x6 m8 u0 x9 m3 m5 ut av ie lm high.eq high.w2 q4 y9 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k27 8 x2 x6 m8 x3 u1 x9 m6 m3 ut av cm lm la high.eq high.w2 y9 y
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
  have m3:=h.pay.pole.1;have m5:=h.pay.floor;have m6:=h.pay.pos;have m7:=h.q.he.1;have m8:=h.q.he.2;have m9:=h.q.hv.1;have x1:=h.q.hc;have x2:=h.q.hL;have x3:=h.q.hi;have x6:=h.q.hX;have x8:=h.limit;have x9:=h.cz;have u0:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q6,q7,y2,t9⟩|⟨q6,q7,y2,t9,w9⟩|⟨q6,q7⟩|⟨q6,q7,y2⟩|⟨q6,q7⟩|⟨q6,q7,y2⟩|⟨q6,q7,y2⟩|⟨q6,q7⟩
  ·linarith only[x1,x3,u0,x9,m6,m3,un,ue,ezr,erz,kwz,q6,q7,y2,t9]
  ·linarith only[x1,x3,u0,m6,m3,un,ue,ezr,erz,kwz,q6,q7,y2,t9,w9]
  ·rcases h.noGPay with q0|⟨q0,y0⟩|q0
   ·linarith only[m7,m9,h.q.hv.2,h.b0,h.so,az,hz.hw,q6,q0]
   ·linarith only[x1,x2,x6,m7,m9,h.q.hr,h.q.ha,u0,x9,m5,ez,ezr,erz,q6,q7,y0]
   ·rcases h.zeros60 with ⟨q2,y1⟩|⟨q2,y1⟩|⟨q2,y1,o4,y8⟩|⟨q2,y1,o4,y8⟩|⟨q2,y1,o4,y8⟩|⟨q2,y1,o4,y8⟩|⟨q2,y1,o4,y8⟩
    ·linarith only[x1,x2,x6,m7,m9,h.q.hv.2,h.q.ha,u0,x9,av,ezr,erz,q6,q7,q0,y1]
    ·linarith only[x1,x2,x6,m8,x3,u0,x9,x8,m3,un,ez,ezr,q6,q7,q0,y1]
    ·linarith only[x1,x2,x6,m7,x3,m9,h.q.hr,u0,x9,x8,ut,erz,q6,q7,q2,y8]
    ·linarith only[x1,x2,x6,m8,x3,m9,u0,x9,x8,m3,un,ezr,erz,q6,q7,y8]
    ·linarith only[x1,x2,x6,m9,h.q.hr,u0,x9,ut,ue,ezr,erz,q6,q7,q2,o4,y8]
    ·rcases step53 p (2459) with q1|q1
     ·rcases h.vCases with q3|⟨q3,y4,o6,t0,w0,w7⟩
      ·rcases h.neg hz with q5|⟨q5,y6⟩
       ·rcases step53 a (3) with q8|q8
        ·linarith only[x1,x2,x6,u0,x9,x8,ut,ez,q6,q7,q2,y8,q1,q3,q5,q8]
        ·linarith only[x1,x2,x6,m8,x3,u0,x9,x8,ut,erz,q6,q7,q2,y8,q3,q8]
       ·linarith only[x1,x2,x6,m8,u0,x9,x8,m3,ut,ue,ez,q6,q7,y8,q3,q5]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[x1,x2,x6,x3,u0,x9,m3,q6,q7,y8,q1,q3,y4,w7,ve,vr]
     ·linarith only[x1,x2,x6,x3,m9,u0,x9,x8,m3,un,ezr,erz,q6,q7,y8,q1]
    ·linarith only[x1,x2,x6,m8,x3,u0,x9,x8,m3,un,ez,ezr,erz,q6,q7,y8]
  ·linarith only[x1,x2,x6,m7,m9,u0,m5,um,rb,ez,ezr,erz,az,q6,q7,y2]
  ·rcases h.noGPay with q0|⟨q0,y0⟩|q0
   ·linarith only[m7,m9,h.q.hv.2,h.b0,h.so,az,hz.hw,q6,q0]
   ·linarith only[x1,x2,x6,m7,m9,h.q.hr,u0,x9,m5,av,ez,ezr,erz,q6,q7,y0]
   ·linarith only[x1,x2,x6,m7,m9,u0,x9,m3,ut,av,ez,ezr,erz,q6,q7,q0]
  ·linarith only[x1,x2,m8,x3,u0,x9,m6,ut,uk,ez,kz,kwz,q6,q7,y2]
  ·linarith only[x1,x2,x6,m8,x3,u0,m6,ut,uk,ez,kz,kwz,q6,q7,y2]
  ·linarith only[x1,x2,x6,m8,x3,u0,x9,m6,ut,uk,ez,kz,kwz,q6,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m3:=h.pay.pole.1;have m6:=h.pay.pos;have m8:=h.q.he.2;have m9:=h.q.hv.1;have x3:=h.q.hi;have x6:=h.q.hX;have x9:=h.cz;have u1:=h.b0;have u2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q6,q7⟩|⟨q6,q7,y2⟩|⟨q6,q7,y2⟩|⟨q6,q7⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,x6,m8,x3,u1,u2,x9,m6,m3,ut,uk,cm,hg,ie,q7,q0]
   ·linarith only[h.q.hL,x6,m8,x3,m9,h.q.ha,u1,u2,x9,m6,m3,av,cm,hg,q6,q7,q0]
  ·linarith only[h.q.hL,x6,m8,x3,h.q.hv.2,u1,u2,x9,m6,ut,uv,cm,gr,her,q7,y2]
  ·rcases hf with q0|q0
   ·linarith only[x6,m8,x3,u1,u2,x9,m6,ut,uv,cm,hg,ie,q6,q7,y2,q0]
   ·rcases h.vCases with q2|⟨q2,y1,o4,y8,t8,t3⟩
    ·rcases h.bucket hg with q1|⟨q1,o2⟩|⟨q1,o2⟩|⟨q1,o2⟩
     ·rcases h.uCases with q3|⟨q3,y4,o6,t0,w0⟩
      ·rcases step53 k (256) with q5|q5
       ·linarith only[h.q.hc,x6,m9,u1,u2,x9,m6,m3,ef,her,q6,q7,y2,q1,q3,q5]
       ·linarith only[h.q.hc,x6,m8,x3,h.bi,x9,m6,m3,her,q6,q7,y2,q2,q1,q3,q5]
      ·linarith only[h.q.hc,x6,m8,x3,u1,x9,m6,um,hg,ef,q6,q7,y2,q0,q2,y4,o6]
     ·linarith only[x6,m8,x3,m9,h.q.ha,u1,u2,x9,m6,ut,av,q6,q7,y2,q0,q1,o2]
     ·linarith only[x6,m8,x3,m9,h.q.ha,u1,u2,x9,m6,ut,av,q6,q7,y2,q0,q1,o2]
     ·linarith only[x6,m8,x3,m9,h.q.ha,u1,u2,x9,m6,ut,av,q6,q7,y2,q0,q1,o2]
    ·rcases step53 r (513) with q1|q1
     ·linarith only[hg,q6,q0,y1,y8,q1]
     ·rcases h.bucket hg with q3|⟨q3,y4⟩|⟨q3,y4⟩|⟨q3,y4⟩
      ·rcases splitGap53 h.q.hp (by decide) (256) with q5|q5
       ·linarith only[m8,q1,q5]
       ·linarith only[h.q.hc,x6,m8,x3,u1,u2,x9,m6,m3,q6,q7,y2,q2,t3,q3,q5]
      ·linarith only[x6,m8,x3,u1,u2,x9,m6,m3,q6,q7,y2,q0,q2,y1,t3,q3,y4]
      ·linarith only[x6,m8,x3,u1,u2,x9,m6,m3,q6,q7,y2,q0,q2,y1,t3,q3,y4]
      ·linarith only[x6,m8,x3,u1,u2,x9,m6,m3,q6,q7,y2,q0,q2,y1,t3,q3,y4]
  ·linarith only[h.q.hL,x6,m8,x3,h.bi,x9,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q6,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m3:=h.pay.pole.1;have m6:=h.pay.pos;have m8:=h.q.he.2;have m9:=h.q.hv.1;have x1:=h.q.hc;have x3:=h.q.hi;have x9:=h.cz;have u1:=h.b0;have u2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[x1,m8,x3,m9,h.q.ha,u1,u2,x9,m6,m3,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[x1,m8,x3,u1,u2,x9,m6,ut,uv,hg,ie,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[x1,m8,x3,m9,h.q.ha,u1,u2,x9,m6,m3,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[x1,m8,x3,u1,u2,x9,m6,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[x1,m8,x3,m9,h.q.ha,u1,u2,x9,m6,m3,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[x1,m8,x3,u1,u2,x9,m6,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,y0,y3,o3,t5,m0⟩
    ·rcases step53 w (0) with q2|q2
     ·linarith only[x1,x3,h.bi,x9,m6,m3,un,uk,ue,hk,q4,wax0,wax1,wax2,q0,q2]
     ·rcases h.uCases with q1|⟨q1,o2,t6,t4,w3⟩
      ·rcases step53 i (0) with q3|q3
       ·rcases step53 k (0) with q5|q5
        ·linarith only[m9,u1,u2,q2,q3,q5]
        ·linarith only[x1,m8,x3,h.bi,x9,m6,m3,hk,q4,wax0,wax1,wax2,q0,q2,q1,q5]
       ·linarith only[x1,m8,u1,u2,x9,m6,m3,re,hk,q4,wax0,wax1,wax2,q0,q1,q3]
      ·linarith only[x1,m8,x3,h.bi,x9,m6,uk,ur,hk,q4,wax0,wax1,wax2,q0,q1,o2]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
     ·linarith only[m8,vr,q2]
     ·linarith only[x1,m8,x3,u1,u2,x9,m6,m3,hs,q4,wax0,wax1,wax2,q0,m0,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[m8,x3,m9,h.q.ha,u1,u2,x9,m6,m3,av,cm,hs,hL,lmu,xmu,q4,y,q0]
   ·linarith only[m8,x3,u1,u2,x9,m6,ut,uv,ue,cm,hs,rv,lmu,xmu,q4,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m3:=h.pay.pole.1;have m5:=h.pay.floor;have m6:=h.pay.pos;have m8:=h.q.he.2;have m9:=h.q.hv.1;have x0:=h.q.hv.2;have x1:=h.q.hc;have x2:=h.q.hL;have x3:=h.q.hi;have x5:=h.q.ha;have x6:=h.q.hX;have x9:=h.cz;have u0:=h.bi;have u1:=h.b0;have u2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q4|⟨q4,y9⟩|⟨q4,y9⟩|⟨q4,y9⟩
  ·specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[m9,x0,x5,u1,u2,hg,hw,high.eq,wax0]
   ·linarith only[m9,x0,x5,u1,u2,hg,hw,high.eq,wax0]
   ·rcases h.uCases with q0|⟨q0,y0,y3,o3,t5⟩
    ·rcases step53 r (511) with q2|q2
     ·linarith only[m9,x0,x5,u1,u2,hg,high.eq,wax0,q2]
     ·rcases splitGap53 h.q.hp (by decide) (255) with q1|q1
      ·linarith only[m8,q2,q1]
      ·linarith only[m9,x0,u1,u2,ie,hw,wax0,q1]
    ·linarith only[m9,x0,u1,u2,hg,hw,high.eq,wax0,y3]
   ·linarith only[x1,x2,x6,m8,x3,m9,u1,u2,x9,m6,ut,av,hg,la,high.eq,wax0,wax1]
   ·rcases h.uCases with q0|⟨q0,y0,y3,o3,t5⟩
    ·rcases splitGap53 h.q.hp (by decide) (204) with q2|q2
     ·linarith only[x1,m8,m9,x5,u1,u2,x9,m6,m3,hg,high.eq,wax0,wax1,wax2,wax3,q0,q2]
     ·linarith only[x1,m8,x3,u1,u2,x9,m6,m3,un,uv,q4,wax0,wax1,wax2,wax3,q2]
    ·linarith only[x1,m8,x3,m9,u1,u2,x9,m6,um,hg,high.eq,wax0,wax1,wax2,wax3,y0,y3]
   ·rcases h.uCases with q0|⟨q0,y0,y3,o3,t5⟩
    ·rcases step53 r (358) with q2|q2
     ·rcases splitGap53 h.q.hp (by decide) (178) with q1|q1
      ·linarith only[m8,m9,x0,x5,u1,u2,hg,high.eq,wax0,q1]
      ·linarith only[m9,x5,u1,u2,hg,ie,high.eq,wax0,q2,q1]
     ·rcases h.vCases with q1|⟨q1,o2,t6,t4,w3,w4⟩
      ·linarith only[x1,x2,m8,x3,u1,u2,x9,m6,m3,q4,wax0,wax1,wax2,q0,q2,q1]
      ·linarith only[x1,x2,m8,x3,u1,u2,x9,m6,m3,hg,high.eq,wax0,wax1,wax2,q0,q1,o2]
    ·linarith only[x1,x2,m8,x3,m9,u1,u2,x9,m6,um,hg,high.eq,wax0,wax1,wax2,y0,y3]
   ·linarith only[x1,x6,m8,u0,x9,m3,m5,ut,av,ie,lm,high.eq,high.w2,q4,wax0,wax1,wax2]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,y0⟩|⟨q0,y0,y3,o3⟩|⟨q0,y0,y3,o3⟩|⟨q0,y0,y3,o3,t5⟩|⟨q0,y0,y3,o3,t5⟩
     ·rcases h.vCases with q2|⟨q2,y1,o4,y8,t8,t3⟩
      ·rcases splitGap53 h.modT (by decide) (95) with q1|q1
       ·rcases h.uCases with q3|⟨q3,y4,o6,t0,w0⟩
        ·linarith only[x1,x2,x6,m8,m9,x0,u0,x9,lm,high.eq,high.w2,q4,wax0,wax1,y0,q1,q3]
        ·rcases step53 r (342) with q5|q5
         ·linarith only[m9,x0,hg,ie,lm,o6,q5]
         ·linarith only[x1,x2,x6,m8,x0,u0,x9,m5,um,high.eq,high.w5,q4,wax0,wax1,y0,q2,q5]
       ·linarith only[x1,x2,x6,m8,m9,x0,u0,x9,m5,av,lm,high.eq,high.w2,q4,wax0,wax1,q1]
      ·linarith only[q0,t8]
     ·linarith only[x1,x2,x6,m8,m9,x5,u0,x9,ut,high.eq,high.w2,q4,wax0,wax1,q0,y3,o3]
     ·rcases h.vCases with q2|⟨q2,y1,o4,y8,t8,t3⟩
      ·rcases step53 r (341) with q1|q1
       ·linarith only[m8,x5,hg,lm,y0,q2,q1]
       ·linarith only[x1,x2,x6,m8,x3,u0,x9,ut,lm,high.eq,q4,wax0,wax1,q0,o3,q2,q1]
      ·linarith only[m8,x3,high.w2,y3,q2,y1]
     ·linarith only[x1,x2,x6,m8,u0,x9,ut,ie,lm,high.eq,q4,wax0,wax1,q0,y0,y3,o3]
     ·linarith only[x1,x2,x6,x0,u0,x9,ut,ie,lm,high.eq,q4,wax0,wax1,q0,y0,y3,o3]
    ·linarith only[x1,x2,x6,m8,u0,x9,m3,m5,ut,av,ie,lm,high.eq,high.w2,q4,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q4 with q0|⟨q0,y0⟩|q0
   ·linarith only[x2,x6,m8,x3,m9,u1,u2,x9,m6,ut,av,la,high.eq,q4,y9,y,q0]
   ·linarith only[x6,m8,x3,m9,u1,u2,x9,m6,ut,av,la,high.eq,q4,y9,y,q0,y0]
   ·linarith only[x2,x6,m8,u0,x9,m3,m5,ut,av,ie,lm,high.eq,high.w2,q4,y9,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q4 with q0|⟨q0,y0,y3⟩|q0
   ·linarith only[x2,x6,m8,x3,m9,u1,u2,x9,m6,ut,av,la,high.eq,q4,y9,y,q0]
   ·rcases h.uCases with q2|⟨q2,y1,o4,y8,t8⟩
    ·rcases splitGap53 h.q.hp (by decide) (511) with q1|q1
     ·linarith only[m8,m9,x0,x5,lm,q4,q1]
     ·rcases h.vCases with q3|⟨q3,y4,o6,t0,w0,w7⟩
      ·rcases h.highCash64 high with ⟨q5,y6⟩|q5|⟨q5,y6,t2,o9⟩|⟨q5,y6,t2,o9⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
        ·linarith only[q2,q5,q8]
        ·linarith only[m8,x3,u1,u2,x9,m6,q4,y9,y,q0,y0,y3,q2,q1,q3,q8]
       ·rcases h.mains60 high with ⟨q8,t1⟩|⟨q8,t1,t7,w1⟩|⟨q8,t1,t7,w1⟩|⟨q8,t1,t7,w1,m1⟩|⟨q8,t1,t7,w1,m1⟩
        ·linarith only[x3,u1,u2,x9,m6,high.eq,q4,y9,y,q0,y0,y3,q2,q1,q3,q5,q8]
        ·rcases step53 r (1024) with q9|q9
         ·linarith only[x3,m9,u0,x9,m6,m3,high.w2,q4,y9,y,q0,y0,y3,q2,q1,q9]
         ·linarith only[m8,x3,u0,x9,m6,m3,high.eq,q4,y9,y,q0,y0,y3,q2,q3,q5,q9]
        ·rcases step53 k (1024) with q9|q9
         ·linarith only[m9,u1,u2,high.eq,q4,q0,q1,q5,t1,q9]
         ·linarith only[m8,x3,u0,x9,m6,m3,q4,y9,y,q0,y0,y3,q2,q1,q3,q9]
        ·linarith only[m9,ie,lm,high.eq,q5,t1]
        ·linarith only[m9,ie,lm,high.eq,q5,t1]
       ·linarith only[x3,u0,u2,x9,m6,m3,high.eq,q4,y9,y,q0,y0,y3,q2,q3,y6,t2]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
        ·linarith only[ay,y6,q8]
        ·rcases step53 k (1024) with q9|q9
         ·rcases step53 i (0) with y5|y5
          ·linarith only[m9,u1,u2,high.eq,q4,q0,y6,q9,y5]
          ·linarith only[m8,u1,u2,x9,m6,m3,q4,y9,y,q0,y0,y3,q2,q1,q3,y5]
         ·linarith only[m8,x3,u0,x9,m6,m3,high.eq,q4,y9,y,q0,y0,y3,q2,q3,y6,q9]
      ·rcases splitGap53 h.q.hp (by decide) (512) with q5|q5
       ·linarith only[m8,x0,high.eq,high.w2,q4,q3,y4,q5]
       ·linarith only[x3,u0,x9,m3,m5,ie,high.eq,q4,y9,y,q0,y0,y3,q2,q3,y4,q5]
    ·rcases splitGap53 h.q.hp (by decide) (512) with q1|q1
     ·linarith only[m8,m9,x0,lm,q4,o4,q1]
     ·linarith only[m8,x3,u1,u2,x9,m6,uv,q4,y9,y,q0,y0,y3,q2,y1,q1]
   ·linarith only[x2,x6,m8,u0,x9,m3,m5,ut,av,ie,lm,high.eq,high.w2,q4,y9,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[x2,x6,m8,x3,u1,x9,m6,m3,ut,av,cm,lm,la,high.eq,high.w2,y9,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalP64At512x65

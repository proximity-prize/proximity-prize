import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 7200
theorem joined71x757h32:EvenRules53 32 ⟨233979526530,30036126392,-400472138467,121300362699,78935728534,-23435075389,-112679138830,18725364100,23849893854,10,0,-35597070228,848207729,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.q.he.1;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have t5:=h.bi;have t7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q5|q5|q5
  ·rcases h.zeros60 with ⟨q4,j5⟩|⟨q4,j5⟩|⟨q4,j5,j8,f2⟩|⟨q4,j5,j8,f2⟩|⟨q4,j5,j8,f2⟩|⟨q4,j5,j8,f2⟩|⟨q4,j5,j8,f2⟩
   ·rcases splitGap53 h.modT (by decide) (0) with j1|j1
    ·linarith only[o6,o2,o4,o5,t5,t7,av,ay,ezr,q5,q4,j1]
    ·rcases step53 k (-1) with q2|q2
     ·linarith only[o6,o4,o5,h.q.hr,t7,yn,ezr,erz,q5,j1,q2]
     ·rcases h.vCases with q0|⟨q0,j3,y1,y2,g5,y3⟩
      ·rcases h.uCases with q1|⟨q1,j7,g1,g2,g6⟩
       ·rcases step53 e (0) with q7|q7
        ·rcases step53 r (1) with q6|q6
         ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
          ·linarith only[o6,h.q.hi,t5,yn,q5,j1,q2,q0,q1,q7,q3]
          ·linarith only[o2,q6,q3]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
          ·linarith only[o6,o5,t5,ay,az,q5,j1,q0,q1,q7,q6,q3]
          ·linarith only[o6,o5,t5,t7,q5,j1,q2,q0,q1,q7,q3]
        ·linarith only[o6,o4,t5,yn,ay,ez,erz,az,q5,j1,q1,q7]
       ·linarith only[o6,o2,o4,o5,t5,t7,ay,ezr,q5,j1,q1,g1]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       linarith only[q4,g5]
   ·rcases step53 k (-1) with j1|j1
    ·linarith only[o6,o4,o5,h.q.hr,t7,re,ut,yn,q5,q4,j1]
    ·rcases h.vCases with q2|⟨q2,f7,g7,g3,g8,f8⟩
     ·rcases step53 r (0) with q0|q0
      ·linarith only[o6,h.q.hi,t5,re,ut,yn,q5,q4,j1,q2,q0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
       ·linarith only[o6,h.q.hi,t5,ut,ay,erz,q5,q4,j5,q2,q0,q1]
       ·linarith only[o6,t5,t7,ut,ay,ez,q5,q4,j5,j1,q2,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith only[o6,h.q.hi,t5,h.pay.pole.1,yn,q5,j5,q2,f7,f8,ve,vr]
   ·linarith only[o6,o4,o5,t5,t7,ut,ay,ez,q5,q4,j5,j8]
   ·linarith only[o6,o4,o5,t5,t7,ut,ay,ez,q5,q4,j5,j8]
   ·linarith only[o6,o4,o5,t5,t7,ut,ay,ez,q5,q4,j5,j8]
   ·linarith only[o6,o4,o5,t5,t7,ut,ay,ez,q5,q4,j5,j8]
   ·linarith only[o6,o4,o5,t5,t7,ut,ay,ez,q5,q4,j5,j8]
  ·linarith only[o6,o2,o5,t5,ut,yn,ay,ezr,erz,az,hz.hw,q5]
  ·linarith only[o6,o4,o5,t5,t7,ut,uk,yn,ez,kwz,q5]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have o8:=h.q.hi;have t5:=h.bi;have t7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q5|q5
  ·rcases h.vCases with q4|⟨q4,j5,j8,f2,g9,f9⟩
   ·rcases h.uCases with j1|⟨j1,j0,f0,f6,g4⟩
    ·rcases splitMultiple53 hb0 (by decide) (0) with q2|q2
     ·rcases step53 w (1) with q0|q0
      ·rcases step53 k (-1) with q1|q1
       ·rcases splitMultiple53 hb0 (by decide) (-1) with q7|q7
        ·linarith only[o6,o3,o5,h.q.hK,t5,t7,y8,yn,hg,q4,j1,q7]
        ·linarith only[o4,h.q.hs,re,ie,q0,q1,q7]
       ·rcases step53 b (0) with q7|q7
        ·linarith only[o6,o8,t7,y8,re,yn,hg,hw,q4,j1,q1,q7]
        ·linarith only[o6,t5,y8,re,yn,hg,ie,q4,j1,q0,q1,q7]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
       ·linarith only[o3,o4,o5,h.b0,t7,q2,q0,q1]
       ·linarith only[o6,o4,o5,t5,t7,y8,yn,hg,ie,j1,q2,q1]
     ·linarith only[o4,o5,hw,q5,q2]
    ·rcases h.cash67 with q2|⟨q2,f7⟩
     ·linarith only[j0,q2]
     ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
      ·linarith only[o6,o3,o5,t5,t7,uk,ay,hg,q4,j1,j0,f0,q0]
      ·linarith only[o4,o5,hw,q5,q0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with j1|j1
    ·rcases step53 w (-1) with q2|q2
     ·rcases step53 k (1) with q0|q0
      ·linarith only[o6,o3,o8,t5,y8,yn,hg,q4,j8,f2,f9,q0]
      ·linarith only[o6,o3,o8,t5,y8,yn,hg,q4,j8,f9,q2,q0]
     ·linarith only[o6,o3,o5,t5,t7,y8,yn,hg,q4,f9,j1,q2]
    ·linarith only[o5,hw,q5,q4,j1]
  ·rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
   ·rcases splitMultiple53 hb0 (by decide) (0) with j1|j1
    ·linarith only[o6,o3,o8,t5,un,ut,uv,yn,hg,q5,q4,j1]
    ·linarith only[o6,o3,o8,o5,t5,ut,av,yn,ay,hg,hw,q4,j1]
   ·rcases step53 k (3) with j1|j1
    ·rcases h.vCases with q2|⟨q2,f7,g7,g3,g8,f8⟩
     ·linarith only[o6,o3,o5,t5,t7,ut,av,yn,ay,hg,hw,q5,q2]
     ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
      ·linarith only[o6,o3,o8,t5,y8,yn,hg,q5,q2,g3,f8,q0]
      ·linarith only[o5,hw,j1,q2,q0]
    ·rcases splitGap53 h.q.hp (by decide) (1) with q2|q2
     ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
      ·linarith only[o6,o3,o8,t5,un,ut,uv,yn,hg,j1,q2,q0]
      ·linarith only[o6,o3,o8,o5,t5,ut,av,yn,ay,hg,hw,q2,q0]
     ·rcases step53 k (4) with q0|q0
      ·rcases h.vCases with q1|⟨q1,j7,g1,g2,g6,y0⟩
       ·linarith only[o6,o3,o5,t5,t7,ut,av,yn,ay,hg,hw,j1,q1]
       ·linarith only[o6,o8,t5,y8,yn,hg,ie,q2,q0,q1,g2,y0]
      ·linarith only[o6,o3,o8,t5,t7,ut,av,yn,ay,hg,ie,hw,q0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o2:=h.q.he.1;have o3:=h.q.he.2;have o4:=h.q.hv.1;have o5:=h.q.hv.2;have o6:=h.q.hc;have o8:=h.q.hi;have t0:=h.q.ha;have t5:=h.bi;have t6:=h.b0;have t7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q5|⟨q5,f3,y4,y5,y6,f5⟩
  ·rcases h.uCases with q4|⟨q4,j5,j8,f2,g9⟩
   ·rcases h.mains60 high.toHigh53 with ⟨j1,j0⟩|⟨j1,j0,f0,f6⟩|⟨j1,j0,f0,f6⟩|⟨j1,j0,f0,f6,g4⟩|⟨j1,j0,f0,f6,g4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
     ·linarith only[q4,j1,q2]
     ·rcases step53 r (21) with q0|q0
      ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
       ·linarith only[o4,o5,t0,t6,t7,hg,high.eq,q0,q1]
       ·linarith only[o3,o4,o5,t5,yn,cm,hg,high.w2,q4,q2,q0,q1]
      ·rcases h.bucket hg with q1|⟨q1,j7⟩|⟨q1,j7⟩|⟨q1,j7⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with q7|q7
        ·linarith only[o3,q0,q7]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
         ·rcases step53 k (21) with q3|q3
          ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
           ·rcases splitGap53 h.q.hp (by decide) (12) with q8|q8
            ·linarith only[o6,o3,o4,o5,t7,yn,hg,la,high.eq,q4,q2,q9,q8]
            ·linarith only[o6,o4,o5,t5,t7,ay,ie,high.eq,q4,q2,q1,q9,q8]
           ·linarith only[o4,o5,ie,high.w5,q1,q7,q3,q9]
          ·rcases step53 r (22) with q9|q9
           ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
            ·linarith only[t0,hg,high.eq,q3,q9,q8]
            ·linarith only[o6,t5,ay,ie,lm,high.eq,q5,q4,q2,q1,q7,q9,q8]
           ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
            ·linarith only[o6,o3,o8,t5,yn,ay,high.eq,q5,q4,q2,q1,q3,q8]
            ·linarith only[o6,o3,t5,ay,high.eq,high.w5,q5,q4,q2,q1,q6,q9,q8]
         ·rcases step53 k (21) with q3|q3
          ·rcases splitGap53 h.q.hp (by decide) (11) with q9|q9
           ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
            ·linarith only[o3,o4,o5,t6,t7,ya,hg,high.eq,q6,q9,q8]
            ·linarith only[o4,o5,ie,high.w5,q1,q7,q3,q8]
           ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
            ·linarith only[o6,o3,o4,o5,t5,t7,ya,hg,high.eq,q4,q2,q6,q8]
            ·linarith only[o4,o5,ie,high.w5,q1,q3,q9,q8]
          ·rcases h.cash67 with q9|⟨q9,y7⟩
           ·linarith only[j1,q9]
           ·rcases step53 r (23) with q8|q8
            ·rcases splitMultiple53 hb0 (by decide) (2) with j4|j4
             ·linarith only[ya,hg,high.eq,q6,q3,q8,j4]
             ·linarith only[o6,o5,t5,ya,ie,lm,high.w5,q5,q4,q2,q1,q6,j4]
            ·rcases splitGap53 h.q.hp (by decide) (11) with j4|j4
             ·linarith only[o3,q8,j4]
             ·rcases step53 w (46) with j2|j2
              ·rcases splitMultiple53 hb0 (by decide) (2) with j6|j6
               ·linarith only[o6,o3,o8,t5,ay,high.eq,q5,q4,q2,q1,q6,q3,j6]
               ·linarith only[o6,t5,ay,ie,high.eq,high.w5,q5,q4,q2,q1,j4,j2,j6]
              ·rcases step53 k (22) with j6|j6
               ·rcases step53 r (25) with j9|j9
                ·linarith only[o4,o5,ie,high.w5,q1,j2,j9]
                ·rcases splitGap53 h.q.hp (by decide) (12) with f1|f1
                 ·linarith only[o3,j9,f1]
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with f4|f4
                  ·linarith only[o4,t6,t7,ay,ie,high.eq,q1,j2,j6,f1,f4]
                  ·rcases splitMultiple53 hb0 (by decide) (2) with g0|g0
                   ·linarith only[o6,o3,o4,o5,t7,ay,high.eq,q4,q2,q1,j2,j6,g0]
                   ·linarith only[o4,o5,ie,high.w5,q1,j6,f1,g0]
               ·rcases step53 r (25) with j9|j9
                ·linarith only[o4,o5,ie,high.w5,q1,j2,j9]
                ·rcases splitGap53 h.q.hp (by decide) (12) with f1|f1
                 ·linarith only[o3,j9,f1]
                 ·rcases splitMultiple53 hb0 (by decide) (2) with f4|f4
                  ·linarith only[o6,o3,t5,t7,ay,high.eq,q5,q4,q2,q1,j2,j6,f4]
                  ·linarith only[o6,o5,t5,ay,ie,high.eq,high.w5,q5,q4,q2,q1,f1,f4]
       ·linarith only[o5,t5,t7,yn,ie,lm,la,high.eq,q5,q4,q2,q1,j7]
       ·rcases splitGap53 h.q.hp (by decide) (31) with q7|q7
        ·linarith only[o3,o4,o5,t0,lm,q1,q7]
        ·rcases step53 a (2) with q6|q6
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
          ·rcases step53 r (64) with q9|q9
           ·linarith only[o4,t5,yn,ie,lm,la,high.w2,q4,q2,q1,j7,q7,q9]
           ·rcases splitMultiple53 hb0 (by decide) (7) with q8|q8
            ·linarith only[o4,o5,t5,t7,yn,ie,la,high.eq,q4,q2,q1,j7,q8]
            ·linarith only[o3,o8,t5,ay,high.eq,q5,q4,q2,q1,j7,q3,q9,q8]
          ·rcases step53 r (64) with q9|q9
           ·linarith only[o4,ya,ie,lm,q1,q7,q3,q9]
           ·rcases step53 k (63) with q8|q8
            ·linarith only[o3,o4,o5,t5,t7,ya,high.eq,q4,q2,q1,j7,q3,q8]
            ·linarith only[o3,t5,t7,high.eq,q5,q4,q2,q1,j7,q6,q3,q9,q8]
         ·rcases step53 w (129) with q3|q3
          ·linarith only[o3,o5,t5,t7,ay,high.eq,q5,q4,q2,q1,j7,q6,q3]
          ·rcases step53 r (65) with q9|q9
           ·linarith only[o4,o5,ie,lm,high.w5,q6,q3,q9]
           ·rcases splitGap53 h.q.hp (by decide) (32) with q8|q8
            ·linarith only[o3,q9,q8]
            ·linarith only[o5,t5,t7,ay,ie,high.eq,high.w5,q5,q4,q2,q1,j7,q8]
       ·linarith only[o5,t5,t7,yn,cm,ie,lm,la,high.eq,q5,q4,q2,j7]
    ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
     ·rcases splitGap53 h.q.hp (by decide) (12) with q0|q0
      ·linarith only[o3,o4,o5,t7,y8,yn,cm,hg,la,high.eq,q4,q2,q0]
      ·rcases h.bucket hg with q1|⟨q1,j7⟩|⟨q1,j7⟩|⟨q1,j7⟩
       ·linarith only[o6,o4,o5,t5,t7,y8,ay,ie,high.eq,q4,q2,q0,q1]
       ·linarith only[o4,o5,t7,y8,yn,ie,la,hw,high.eq,q4,q2,q1,j7]
       ·linarith only[o4,o5,t0,t6,t7,hw,high.eq,q2,q1]
       ·linarith only[o4,o5,t0,t6,t7,hw,high.eq,q2,q1]
     ·rcases h.bucket hg with q0|⟨q0,j3⟩|⟨q0,j3⟩|⟨q0,j3⟩
      ·linarith only[o6,o3,o5,t5,y8,yn,high.eq,high.w2,q5,q4,j0,q2,q0]
      ·linarith only[o3,o5,t5,t7,y8,yn,la,high.eq,q5,q4,j0,q0,j3]
      ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
       ·linarith only[o3,o4,o5,t0,lm,q0,q1]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·rcases step53 r (64) with q6|q6
         ·linarith only[o4,t5,y8,yn,ie,lm,la,high.w2,q4,q0,j3,q1,q6]
         ·rcases splitMultiple53 hb0 (by decide) (7) with q3|q3
          ·linarith only[o4,o5,t5,t7,y8,yn,ie,la,high.eq,q4,q0,j3,q3]
          ·linarith only[o3,o8,t5,y8,ay,high.eq,q5,q4,q0,j3,q7,q6,q3]
        ·rcases step53 k (63) with q6|q6
         ·linarith only[o3,o4,o5,t5,t7,y8,ya,high.eq,q4,q0,j3,q7,q6]
         ·linarith only[o3,t5,y8,high.eq,q5,q4,j0,f0,q0,j3,q1,q7,q6]
      ·linarith only[o3,o5,t5,t7,y8,yn,cm,la,high.eq,q5,q4,j0,j3]
    ·rcases step53 b (0) with q2|q2
     ·rcases step53 r (21) with q0|q0
      ·linarith only[o3,t0,hg,lm,q5,j0,q0]
      ·rcases h.bucket hg with q1|⟨q1,j7⟩|⟨q1,j7⟩|⟨q1,j7⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with q7|q7
        ·linarith only[o3,q0,q7]
        ·rcases step53 a (2) with q6|q6
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
          ·linarith only[o8,ay,high.eq,q5,j0,f0,q1,q7,q3]
          ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
           ·linarith only[o3,o8,o4,t6,t7,hg,high.eq,f0,q6,q9]
           ·linarith only[o6,o8,y8,high.eq,q5,q4,j0,q2,q1,q7,q6,q3,q9]
         ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
          ·linarith only[o6,o3,o8,o4,t6,t7,y8,ay,hg,high.eq,q4,f0,q3]
          ·linarith only[o6,o8,y8,ay,lm,high.eq,q5,q4,j0,q2,q1,q6,q3]
       ·linarith only[o3,t7,y8,yn,lm,la,high.eq,q5,q4,j0,q2,q1,j7]
       ·rcases step53 a (0) with q7|q7
        ·linarith only[o3,y8,yn,lm,la,high.eq,q5,q4,j0,q2,q1,j7,q7]
        ·linarith only[o3,t7,y8,yn,lm,high.eq,q5,q4,j0,q2,q1,j7,q7]
       ·linarith only[o3,t7,y8,yn,cm,lm,la,high.eq,q5,q4,j0,q2,j7]
     ·linarith only[o3,t5,q5,j0,q2]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
     ·linarith only[o4,o5,hg,ie,lm,high.eq,j0,q2]
     ·rcases h.bucket hg with q0|⟨q0,j3⟩|⟨q0,j3⟩|⟨q0,j3⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
       ·rcases step53 k (21) with q7|q7
        ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
         ·linarith only[o4,o5,t6,t7,ay,hg,ie,high.eq,j0,q1,q6]
         ·linarith only[o4,o5,ie,high.w5,q2,q0,q7,q6]
        ·rcases step53 r (22) with q6|q6
         ·linarith only[o4,hg,ie,lm,high.eq,j0,q2,q6]
         ·rcases splitGap53 h.q.hp (by decide) (11) with q3|q3
          ·linarith only[ay,high.eq,j0,q0,q1,q6,q3]
          ·linarith only[o2,ay,high.eq,j0,q0,q1,q3]
       ·rcases step53 k (21) with q7|q7
        ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
         ·linarith only[o4,o5,t6,t7,hg,ie,high.eq,j0,q7,q6]
         ·linarith only[o4,o5,ie,high.w5,q2,q0,q7,q6]
        ·rcases step53 r (23) with q6|q6
         ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
          ·linarith only[o2,hg,high.eq,j0,q7,q6,q3]
          ·linarith only[o6,o5,t5,y8,ya,ie,lm,high.w5,q5,q4,q0,q1,q3]
         ·rcases splitGap53 h.q.hp (by decide) (11) with q3|q3
          ·linarith only[o3,q6,q3]
          ·rcases step53 w (46) with q9|q9
           ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
            ·linarith only[o2,hg,high.eq,j0,q7,q9,q8]
            ·linarith only[o6,t5,y8,ay,ie,high.eq,high.w5,q5,q4,q0,q3,q9,q8]
           ·rcases step53 k (22) with q8|q8
            ·rcases step53 r (25) with j4|j4
             ·linarith only[o4,o5,ie,high.w5,q0,q9,j4]
             ·rcases splitGap53 h.q.hp (by decide) (12) with j2|j2
              ·linarith only[o3,j4,j2]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j6|j6
               ·linarith only[o4,t6,t7,ay,ie,high.eq,q0,q9,q8,j2,j6]
               ·rcases splitMultiple53 hb0 (by decide) (2) with j9|j9
                ·linarith only[o4,o5,t6,t7,hg,ie,high.eq,j0,q8,j9]
                ·linarith only[o4,o5,ie,high.w5,q0,q8,j2,j9]
            ·rcases step53 r (25) with j4|j4
             ·linarith only[o4,o5,ie,high.w5,q0,q9,j4]
             ·rcases splitGap53 h.q.hp (by decide) (12) with j2|j2
              ·linarith only[o3,j4,j2]
              ·rcases splitMultiple53 hb0 (by decide) (2) with j6|j6
               ·linarith only[o6,o4,o5,t6,t7,y8,ay,hg,ie,high.eq,q4,j0,j6]
               ·linarith only[o6,o5,t5,y8,ay,ie,high.eq,high.w5,q5,q4,q0,j2,j6]
      ·linarith only[o4,o5,t5,t7,y8,ay,ie,lm,high.eq,q4,j0,q0,j3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
       ·linarith only[o4,ay,ie,lm,high.eq,j0,q1]
       ·rcases step53 k (63) with q7|q7
        ·linarith only[o4,o5,t6,t7,ya,ie,high.eq,j0,q0,q1,q7]
        ·rcases step53 w (129) with q6|q6
         ·linarith only[t5,t7,y8,ya,ie,high.eq,q5,q4,j0,q0,j3,q1,q6]
         ·rcases step53 r (65) with q3|q3
          ·linarith only[o4,o5,ie,lm,high.eq,q0,q6,q3]
          ·rcases splitGap53 h.q.hp (by decide) (32) with q9|q9
           ·linarith only[o3,q3,q9]
           ·linarith only[o5,t5,t7,y8,ay,ie,high.eq,high.w5,q5,q4,q0,j3,q9]
      ·linarith only[o4,o5,t5,t7,y8,ay,cm,ie,lm,high.eq,q4,j0,j3]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
     ·linarith only[o4,o5,hg,ie,lm,high.eq,j0,q2]
     ·rcases h.bucket hg with q0|⟨q0,j3⟩|⟨q0,j3⟩|⟨q0,j3⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
       ·rcases step53 k (21) with q7|q7
        ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
         ·linarith only[o4,o5,t6,t7,ay,hg,ie,high.eq,j0,q1,q6]
         ·linarith only[o4,o5,ie,high.w5,q2,q0,q7,q6]
        ·rcases step53 r (22) with q6|q6
         ·linarith only[o4,hg,ie,lm,high.eq,j0,q2,q6]
         ·rcases splitGap53 h.q.hp (by decide) (11) with q3|q3
          ·linarith only[ay,high.eq,j0,q0,q1,q6,q3]
          ·linarith only[o2,ay,high.eq,j0,q0,q1,q3]
       ·rcases step53 k (21) with q7|q7
        ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
         ·linarith only[o4,o5,t6,t7,hg,ie,high.eq,j0,q7,q6]
         ·linarith only[o4,o5,ie,high.w5,q2,q0,q7,q6]
        ·rcases step53 r (23) with q6|q6
         ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
          ·linarith only[o2,hg,high.eq,j0,q7,q6,q3]
          ·linarith only[o6,o5,t5,y8,ya,ie,lm,high.w5,q5,q4,q0,q1,q3]
         ·rcases splitGap53 h.q.hp (by decide) (11) with q3|q3
          ·linarith only[o3,q6,q3]
          ·rcases step53 w (46) with q9|q9
           ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
            ·linarith only[o2,hg,high.eq,j0,q7,q9,q8]
            ·linarith only[o6,t5,y8,ay,ie,high.eq,high.w5,q5,q4,q0,q3,q9,q8]
           ·rcases step53 k (22) with q8|q8
            ·rcases step53 r (25) with j4|j4
             ·linarith only[o4,o5,ie,high.w5,q0,q9,j4]
             ·rcases splitGap53 h.q.hp (by decide) (12) with j2|j2
              ·linarith only[o3,j4,j2]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j6|j6
               ·linarith only[o4,t6,t7,ay,ie,high.eq,q0,q9,q8,j2,j6]
               ·rcases splitMultiple53 hb0 (by decide) (2) with j9|j9
                ·linarith only[o4,o5,t6,t7,hg,ie,high.eq,j0,q8,j9]
                ·linarith only[o4,o5,ie,high.w5,q0,q8,j2,j9]
            ·rcases step53 r (25) with j4|j4
             ·linarith only[o4,o5,ie,high.w5,q0,q9,j4]
             ·rcases splitGap53 h.q.hp (by decide) (12) with j2|j2
              ·linarith only[o3,j4,j2]
              ·rcases splitMultiple53 hb0 (by decide) (2) with j6|j6
               ·linarith only[o6,o4,o5,t6,t7,y8,ay,hg,ie,high.eq,q4,j0,j6]
               ·linarith only[o6,o5,t5,y8,ay,ie,high.eq,high.w5,q5,q4,q0,j2,j6]
      ·linarith only[o4,o5,t5,t7,y8,ay,ie,lm,high.eq,q4,j0,q0,j3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
       ·linarith only[o4,ay,ie,lm,high.eq,j0,q1]
       ·rcases step53 k (63) with q7|q7
        ·linarith only[o4,o5,t6,t7,ya,ie,high.eq,j0,q0,q1,q7]
        ·rcases step53 w (129) with q6|q6
         ·linarith only[t5,t7,y8,ya,ie,high.eq,q5,q4,j0,q0,j3,q1,q6]
         ·rcases step53 r (65) with q3|q3
          ·linarith only[o4,o5,ie,lm,high.eq,q0,q6,q3]
          ·rcases splitGap53 h.q.hp (by decide) (32) with q9|q9
           ·linarith only[o3,q3,q9]
           ·linarith only[o5,t5,t7,y8,ay,ie,high.eq,high.w5,q5,q4,q0,j3,q9]
      ·linarith only[o4,o5,t5,t7,y8,ay,cm,ie,lm,high.eq,q4,j0,j3]
   ·rcases h.cash67 with j1|⟨j1,j0⟩
    ·linarith only[j5,j1]
    ·rcases step53 r (22) with q2|q2
     ·linarith only[o4,o5,hg,ie,lm,j8,q2]
     ·rcases h.bucket hg with q0|⟨q0,j3⟩|⟨q0,j3⟩|⟨q0,j3⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
       ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
        ·linarith only[o6,o3,o4,o5,t5,t7,um,ay,hg,high.eq,j5,j8,q7]
        ·linarith only[o6,o3,o8,t5,um,ay,high.eq,q5,j5,q2,q0,q1,q7]
       ·rcases step53 k (21) with q7|q7
        ·rcases splitGap53 h.q.hp (by decide) (11) with q6|q6
         ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
          ·linarith only[o3,o4,o5,t6,t7,ya,hg,high.eq,q1,q6,q3]
          ·linarith only[o4,o5,ie,high.w5,q2,q0,q7,q3]
         ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
          ·linarith only[o6,o3,o4,o5,t5,t7,um,ya,hg,high.eq,j5,q1,q3]
          ·linarith only[o4,o5,ie,high.w5,q0,q7,q6,q3]
        ·rcases step53 r (23) with q6|q6
         ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
          ·linarith only[hg,high.eq,j8,q7,q6,q3]
          ·linarith only[o6,o5,t5,um,ie,lm,high.eq,q5,j5,q0,q1,q6,q3]
         ·rcases splitGap53 h.q.hp (by decide) (11) with q3|q3
          ·linarith only[o3,q6,q3]
          ·rcases step53 w (46) with q9|q9
           ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
            ·linarith only[o6,o3,o8,t5,um,ay,high.eq,q5,j5,q0,q1,q7,q8]
            ·linarith only[o6,t5,um,ay,ie,high.eq,high.w5,q5,j5,q0,q3,q9,q8]
           ·rcases step53 k (22) with q8|q8
            ·rcases step53 r (25) with j4|j4
             ·linarith only[o4,o5,ie,high.w5,q0,q9,j4]
             ·rcases splitGap53 h.q.hp (by decide) (12) with j2|j2
              ·linarith only[o3,j4,j2]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j6|j6
               ·linarith only[o4,t6,t7,ay,ie,high.eq,q0,q9,q8,j2,j6]
               ·rcases splitMultiple53 hb0 (by decide) (2) with j9|j9
                ·linarith only[o6,o3,o4,o5,t7,um,ay,high.eq,j5,q0,q9,q8,j9]
                ·linarith only[o4,o5,ie,high.w5,q0,q8,j2,j9]
            ·rcases step53 r (25) with j4|j4
             ·linarith only[o4,o5,ie,high.w5,q0,q9,j4]
             ·rcases splitGap53 h.q.hp (by decide) (12) with j2|j2
              ·linarith only[o3,j4,j2]
              ·rcases splitMultiple53 hb0 (by decide) (2) with j6|j6
               ·linarith only[o6,o3,t5,t7,um,ay,high.eq,q5,j5,q0,q9,q8,j6]
               ·linarith only[o6,o5,t5,um,ay,ie,high.eq,high.w5,q5,j5,q0,j2,j6]
      ·linarith only[o3,o5,t5,t7,um,ay,lm,high.eq,q5,j5,j8,q0,j3]
      ·rcases step53 w (129) with q1|q1
       ·linarith only[o3,o5,t5,t7,um,ay,high.eq,q5,j5,j8,q0,j3,q1]
       ·rcases step53 p (3) with q7|q7
        ·rcases step53 r (65) with q6|q6
         ·linarith only[o4,o5,ie,lm,high.w5,j8,q1,q6]
         ·rcases splitGap53 h.q.hp (by decide) (32) with q3|q3
          ·linarith only[o3,q6,q3]
          ·linarith only[o5,t5,t7,ay,ie,high.eq,high.w5,q5,q4,j0,q0,j3,q7,q3]
        ·rcases step53 r (65) with q6|q6
         ·linarith only[o4,o5,ie,lm,high.w5,j8,q1,q6]
         ·rcases splitGap53 h.q.hp (by decide) (32) with q3|q3
          ·linarith only[o3,q6,q3]
          ·linarith only[o5,t5,t7,um,ay,ie,high.eq,high.w5,q5,j5,q0,j3,q3]
      ·linarith only[o3,o5,t5,t7,um,ay,cm,lm,high.eq,q5,j5,j8,j3]
  ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
   ·linarith only[o3,o5,t5,t7,y8,yn,cm,hg,high.eq,q5,f3,f5,q4]
   ·rcases h.bucket hg with j1|⟨j1,j0⟩|⟨j1,j0⟩|⟨j1,j0⟩
    ·linarith only[o6,o3,o5,t5,y8,yn,high.eq,high.w2,q5,f3,f5,q4,j1]
    ·linarith only[o3,o5,t5,t7,y8,yn,high.eq,high.w2,q5,f3,f5,j1,j0]
    ·rcases splitGap53 h.q.hp (by decide) (32) with q2|q2
     ·linarith only[o3,o5,high.eq,high.w2,q5,f3,j1,q2]
     ·linarith only[o8,t5,t7,y8,yn,ie,high.eq,q5,f3,f5,j1,j0,q2]
    ·linarith only[o3,o5,t5,t7,y8,yn,cm,high.eq,high.w2,q5,f3,f5,j0]

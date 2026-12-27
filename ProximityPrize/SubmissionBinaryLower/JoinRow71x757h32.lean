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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q5|q5|q5
  ·rcases h.zeros60 with ⟨q4,j2⟩|⟨q4,j2⟩|⟨q4,j2,j4,j6⟩|⟨q4,j2,j4,j6⟩|⟨q4,j2,j4,j6⟩|⟨q4,j2,j4,j6⟩|⟨q4,j2,j4,j6⟩
   ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,av,ay,ezr,q5,q4,j0]
    ·rcases step53 k (-1) with q2|q2
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,yn,ezr,erz,q5,j0,q2]
     ·rcases h.vCases with q0|⟨q0,j1,g3,g4,f7,g5⟩
      ·rcases h.uCases with q1|⟨q1,j3,f3,f4,f8⟩
       ·rcases step53 e (0) with q7|q7
        ·rcases step53 r (1) with q6|q6
         ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
          ·linarith only[h.q.hc,h.q.hi,h.bi,yn,q5,j0,q2,q0,q1,q7,q3]
          ·linarith only[h.q.he.1,q6,q3]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,ay,az,q5,j0,q0,q1,q7,q6,q3]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,q5,j0,q2,q0,q1,q7,q3]
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,yn,ay,ez,erz,az,q5,j0,q1,q7]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,ay,ezr,q5,j0,q1,f3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       linarith only[q4,f7]
   ·rcases step53 k (-1) with j0|j0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,re,ut,yn,q5,q4,j0]
    ·rcases h.vCases with q2|⟨q2,f0,f9,f5,g0,f1⟩
     ·rcases step53 r (0) with q0|q0
      ·linarith only[h.q.hc,h.q.hi,h.bi,re,ut,yn,q5,q4,j0,q2,q0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
       ·linarith only[h.q.hc,h.q.hi,h.bi,ut,ay,erz,q5,q4,j2,q2,q0,q1]
       ·linarith only[h.q.hc,h.bi,h.so,ut,ay,ez,q5,q4,j2,j0,q2,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,q5,j2,q2,f0,f1,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,ut,ay,ez,q5,q4,j2,j4]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,ut,ay,ez,q5,q4,j2,j4]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,ut,ay,ez,q5,q4,j2,j4]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,ut,ay,ez,q5,q4,j2,j4]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,ut,ay,ez,q5,q4,j2,j4]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,ut,yn,ay,ezr,erz,az,hz.hw,q5]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,ut,uk,yn,ez,kwz,q5]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y0:=h.pay.pole.1;have y5:=h.q.he.2;have y6:=h.q.hv.1;have y7:=h.q.hv.2;have y8:=h.q.hc;have o0:=h.q.hi;have o6:=h.bi;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q5|q5
  ·rcases h.vCases with q4|⟨q4,j2,j4,j6,g1,f2⟩
   ·rcases h.uCases with j0|⟨j0,q9,j5,j9,f6⟩
    ·rcases splitMultiple53 hb0 (by decide) (0) with q2|q2
     ·rcases step53 w (1) with q0|q0
      ·rcases step53 k (-1) with q1|q1
       ·rcases splitMultiple53 hb0 (by decide) (-1) with q7|q7
        ·linarith only[y8,y5,y7,h.q.hK,o6,o8,y0,yn,hg,q4,j0,q7]
        ·linarith only[y6,h.q.hs,re,ie,q0,q1,q7]
       ·rcases step53 b (0) with q7|q7
        ·linarith only[y8,o0,o8,y0,re,yn,hg,hw,q4,j0,q1,q7]
        ·linarith only[y8,o6,y0,re,yn,hg,ie,q4,j0,q0,q1,q7]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
       ·linarith only[y5,y6,y7,h.b0,o8,q2,q0,q1]
       ·linarith only[y8,y6,y7,o6,o8,y0,yn,hg,ie,j0,q2,q1]
     ·linarith only[y6,y7,hw,q5,q2]
    ·rcases h.cash67 with q2|⟨q2,f0⟩
     ·linarith only[q9,q2]
     ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
      ·linarith only[y8,y5,y7,o6,o8,uk,ay,hg,q4,j0,q9,j5,q0]
      ·linarith only[y6,y7,hw,q5,q0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with j0|j0
    ·rcases step53 w (-1) with q2|q2
     ·rcases step53 k (1) with q0|q0
      ·linarith only[y8,y5,o0,o6,y0,yn,hg,q4,j4,j6,f2,q0]
      ·linarith only[y8,y5,o0,o6,y0,yn,hg,q4,j4,f2,q2,q0]
     ·linarith only[y8,y5,y7,o6,o8,y0,yn,hg,q4,f2,j0,q2]
    ·linarith only[y7,hw,q5,q4,j0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
   ·rcases splitMultiple53 hb0 (by decide) (0) with j0|j0
    ·linarith only[y8,y5,o0,o6,un,ut,uv,yn,hg,q5,q4,j0]
    ·linarith only[y8,y5,o0,y7,o6,ut,av,yn,ay,hg,hw,q4,j0]
   ·rcases step53 k (3) with j0|j0
    ·rcases h.vCases with q2|⟨q2,f0,f9,f5,g0,f1⟩
     ·linarith only[y8,y5,y7,o6,o8,ut,av,yn,ay,hg,hw,q5,q2]
     ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
      ·linarith only[y8,y5,o0,o6,y0,yn,hg,q5,q2,f5,f1,q0]
      ·linarith only[y7,hw,j0,q2,q0]
    ·rcases splitGap53 h.q.hp (by decide) (1) with q2|q2
     ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
      ·linarith only[y8,y5,o0,o6,un,ut,uv,yn,hg,j0,q2,q0]
      ·linarith only[y8,y5,o0,y7,o6,ut,av,yn,ay,hg,hw,q2,q0]
     ·rcases step53 k (4) with q0|q0
      ·rcases h.vCases with q1|⟨q1,j3,f3,f4,f8,g2⟩
       ·linarith only[y8,y5,y7,o6,o8,ut,av,yn,ay,hg,hw,j0,q1]
       ·linarith only[y8,o0,o6,y0,yn,hg,ie,q2,q0,q1,f4,g2]
      ·linarith only[y8,y5,o0,o6,o8,ut,av,yn,ay,hg,ie,hw,q0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q5|⟨q5,j7,g6,g7,g8,j8⟩
  ·rcases h.uCases with q4|⟨q4,j2,j4,j6,g1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨j0,q9⟩|⟨j0,q9,j5,j9⟩|⟨j0,q9,j5,j9⟩|⟨j0,q9,j5,j9,f6⟩|⟨j0,q9,j5,j9,f6⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
     ·linarith only[q4,j0,q2]
     ·rcases step53 r (21) with q0|q0
      ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q0,q1]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,yn,cm,hg,high.w2,q4,q2,q0,q1]
      ·rcases h.bucket hg with q1|⟨q1,j3⟩|⟨q1,j3⟩|⟨q1,j3⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with q7|q7
        ·linarith only[h.q.he.2,q0,q7]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
         ·rcases step53 k (21) with q3|q3
          ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
           ·rcases splitGap53 h.q.hp (by decide) (12) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,yn,hg,la,high.eq,q4,q2,q8,d10x0]
            ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,ay,ie,high.eq,q4,q2,q1,q8,d10x0]
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q7,q3,q8]
          ·rcases step53 r (22) with q8|q8
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.ha,hg,high.eq,q3,q8,d10x0]
            ·linarith only[h.q.hc,h.bi,ay,ie,lm,high.eq,q5,q4,q2,q1,q7,q8,d10x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,yn,ay,high.eq,q5,q4,q2,q1,q3,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.bi,ay,high.eq,high.w5,q5,q4,q2,q1,q6,q8,d10x0]
         ·rcases step53 k (21) with q3|q3
          ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,q6,q8,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q7,q3,d10x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,ya,hg,high.eq,q4,q2,q6,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q3,q8,d10x0]
          ·rcases h.cash67 with q8|⟨q8,g9⟩
           ·linarith only[j0,q8]
           ·rcases step53 r (23) with d10x0|d10x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[ya,hg,high.eq,q6,q3,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,ya,ie,lm,high.w5,q5,q4,q2,q1,q6,d11x0]
            ·rcases splitGap53 h.q.hp (by decide) (11) with d11x0|d11x0
             ·linarith only[h.q.he.2,d10x0,d11x0]
             ·rcases step53 w (46) with d12x0|d12x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,ay,high.eq,q5,q4,q2,q1,q6,q3,d13x0]
               ·linarith only[h.q.hc,h.bi,ay,ie,high.eq,high.w5,q5,q4,q2,q1,d11x0,d12x0,d13x0]
              ·rcases step53 k (22) with d13x0|d13x0
               ·rcases step53 r (25) with d14x0|d14x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,d12x0,d14x0]
                ·rcases splitGap53 h.q.hp (by decide) (12) with d15x0|d15x0
                 ·linarith only[h.q.he.2,d14x0,d15x0]
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d16x0|d16x0
                  ·linarith only[h.q.hv.1,h.b0,h.so,ay,ie,high.eq,q1,d12x0,d13x0,d15x0,d16x0]
                  ·rcases splitMultiple53 hb0 (by decide) (2) with d17x0|d17x0
                   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,ay,high.eq,q4,q2,q1,d12x0,d13x0,d17x0]
                   ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,d13x0,d15x0,d17x0]
               ·rcases step53 r (25) with d14x0|d14x0
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,d12x0,d14x0]
                ·rcases splitGap53 h.q.hp (by decide) (12) with d15x0|d15x0
                 ·linarith only[h.q.he.2,d14x0,d15x0]
                 ·rcases splitMultiple53 hb0 (by decide) (2) with d16x0|d16x0
                  ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,ay,high.eq,q5,q4,q2,q1,d12x0,d13x0,d16x0]
                  ·linarith only[h.q.hc,h.q.hv.2,h.bi,ay,ie,high.eq,high.w5,q5,q4,q2,q1,d15x0,d16x0]
       ·linarith only[h.q.hv.2,h.bi,h.so,yn,ie,lm,la,high.eq,q5,q4,q2,q1,j3]
       ·rcases splitGap53 h.q.hp (by decide) (31) with q7|q7
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q1,q7]
        ·rcases step53 a (2) with q6|q6
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
          ·rcases step53 r (64) with q8|q8
           ·linarith only[h.q.hv.1,h.bi,yn,ie,lm,la,high.w2,q4,q2,q1,j3,q7,q8]
           ·rcases splitMultiple53 hb0 (by decide) (7) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,yn,ie,la,high.eq,q4,q2,q1,j3,d10x0]
            ·linarith only[h.q.he.2,h.q.hi,h.bi,ay,high.eq,q5,q4,q2,q1,j3,q3,q8,d10x0]
          ·rcases step53 r (64) with q8|q8
           ·linarith only[h.q.hv.1,ya,ie,lm,q1,q7,q3,q8]
           ·rcases step53 k (63) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,ya,high.eq,q4,q2,q1,j3,q3,d10x0]
            ·linarith only[h.q.he.2,h.bi,h.so,high.eq,q5,q4,q2,q1,j3,q6,q3,q8,d10x0]
         ·rcases step53 w (129) with q3|q3
          ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,ay,high.eq,q5,q4,q2,q1,j3,q6,q3]
          ·rcases step53 r (65) with q8|q8
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.w5,q6,q3,q8]
           ·rcases splitGap53 h.q.hp (by decide) (32) with d10x0|d10x0
            ·linarith only[h.q.he.2,q8,d10x0]
            ·linarith only[h.q.hv.2,h.bi,h.so,ay,ie,high.eq,high.w5,q5,q4,q2,q1,j3,d10x0]
       ·linarith only[h.q.hv.2,h.bi,h.so,yn,cm,ie,lm,la,high.eq,q5,q4,q2,j3]
    ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
     ·rcases splitGap53 h.q.hp (by decide) (12) with q0|q0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,yn,cm,hg,la,high.eq,q4,q2,q0]
      ·rcases h.bucket hg with q1|⟨q1,j3⟩|⟨q1,j3⟩|⟨q1,j3⟩
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ay,ie,high.eq,q4,q2,q0,q1]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,yn,ie,la,hw,high.eq,q4,q2,q1,j3]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q2,q1]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q2,q1]
     ·rcases h.bucket hg with q0|⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,yn,high.eq,high.w2,q5,q4,q9,q2,q0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,la,high.eq,q5,q4,q9,q0,j1]
      ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q0,q1]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·rcases step53 r (64) with q6|q6
         ·linarith only[h.q.hv.1,h.bi,h.pay.pole.1,yn,ie,lm,la,high.w2,q4,q0,j1,q1,q6]
         ·rcases splitMultiple53 hb0 (by decide) (7) with q3|q3
          ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,ie,la,high.eq,q4,q0,j1,q3]
          ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ay,high.eq,q5,q4,q0,j1,q7,q6,q3]
        ·rcases step53 k (63) with q6|q6
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ya,high.eq,q4,q0,j1,q7,q6]
         ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,high.eq,q5,q4,q9,j5,q0,j1,q1,q7,q6]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,cm,la,high.eq,q5,q4,q9,j1]
    ·rcases step53 b (0) with q2|q2
     ·rcases step53 r (21) with q0|q0
      ·linarith only[h.q.he.2,h.q.ha,hg,lm,q5,q9,q0]
      ·rcases h.bucket hg with q1|⟨q1,j3⟩|⟨q1,j3⟩|⟨q1,j3⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with q7|q7
        ·linarith only[h.q.he.2,q0,q7]
        ·rcases step53 a (2) with q6|q6
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
          ·linarith only[h.q.hi,ay,high.eq,q5,q9,j5,q1,q7,q3]
          ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
           ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,j5,q6,q8]
           ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,high.eq,q5,q4,q9,q2,q1,q7,q6,q3,q8]
         ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ay,hg,high.eq,q4,j5,q3]
          ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ay,lm,high.eq,q5,q4,q9,q2,q1,q6,q3]
       ·linarith only[h.q.he.2,h.so,h.pay.pole.1,yn,lm,la,high.eq,q5,q4,q9,q2,q1,j3]
       ·rcases step53 a (0) with q7|q7
        ·linarith only[h.q.he.2,h.pay.pole.1,yn,lm,la,high.eq,q5,q4,q9,q2,q1,j3,q7]
        ·linarith only[h.q.he.2,h.so,h.pay.pole.1,yn,lm,high.eq,q5,q4,q9,q2,q1,j3,q7]
       ·linarith only[h.q.he.2,h.so,h.pay.pole.1,yn,cm,lm,la,high.eq,q5,q4,q9,q2,j3]
     ·linarith only[h.q.he.2,h.bi,q5,q9,q2]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
     ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,q9,q2]
     ·rcases h.bucket hg with q0|⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
       ·rcases step53 k (21) with q7|q7
        ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ay,hg,ie,high.eq,q9,q1,q6]
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q0,q7,q6]
        ·rcases step53 r (22) with q6|q6
         ·linarith only[h.q.hv.1,hg,ie,lm,high.eq,q9,q2,q6]
         ·rcases splitGap53 h.q.hp (by decide) (11) with q3|q3
          ·linarith only[ay,high.eq,q9,q0,q1,q6,q3]
          ·linarith only[h.q.he.1,ay,high.eq,q9,q0,q1,q3]
       ·rcases step53 k (21) with q7|q7
        ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,q9,q7,q6]
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q0,q7,q6]
        ·rcases step53 r (23) with q6|q6
         ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
          ·linarith only[h.q.he.1,hg,high.eq,q9,q7,q6,q3]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ya,ie,lm,high.w5,q5,q4,q0,q1,q3]
         ·rcases splitGap53 h.q.hp (by decide) (11) with q3|q3
          ·linarith only[h.q.he.2,q6,q3]
          ·rcases step53 w (46) with q8|q8
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.he.1,hg,high.eq,q9,q7,q8,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ay,ie,high.eq,high.w5,q5,q4,q0,q3,q8,d10x0]
           ·rcases step53 k (22) with d10x0|d10x0
            ·rcases step53 r (25) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q8,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.he.2,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d13x0|d13x0
               ·linarith only[h.q.hv.1,h.b0,h.so,ay,ie,high.eq,q0,q8,d10x0,d12x0,d13x0]
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,q9,d10x0,d14x0]
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,d10x0,d12x0,d14x0]
            ·rcases step53 r (25) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q8,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.he.2,d11x0,d12x0]
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ay,hg,ie,high.eq,q4,q9,d13x0]
               ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ay,ie,high.eq,high.w5,q5,q4,q0,d12x0,d13x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ay,ie,lm,high.eq,q4,q9,q0,j1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,q9,q1]
       ·rcases step53 k (63) with q7|q7
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,high.eq,q9,q0,q1,q7]
        ·rcases step53 w (129) with q6|q6
         ·linarith only[h.bi,h.so,h.pay.pole.1,ya,ie,high.eq,q5,q4,q9,q0,j1,q1,q6]
         ·rcases step53 r (65) with q3|q3
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,q0,q6,q3]
          ·rcases splitGap53 h.q.hp (by decide) (32) with q8|q8
           ·linarith only[h.q.he.2,q3,q8]
           ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pole.1,ay,ie,high.eq,high.w5,q5,q4,q0,j1,q8]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ay,cm,ie,lm,high.eq,q4,q9,j1]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
     ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,q9,q2]
     ·rcases h.bucket hg with q0|⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
       ·rcases step53 k (21) with q7|q7
        ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ay,hg,ie,high.eq,q9,q1,q6]
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q0,q7,q6]
        ·rcases step53 r (22) with q6|q6
         ·linarith only[h.q.hv.1,hg,ie,lm,high.eq,q9,q2,q6]
         ·rcases splitGap53 h.q.hp (by decide) (11) with q3|q3
          ·linarith only[ay,high.eq,q9,q0,q1,q6,q3]
          ·linarith only[h.q.he.1,ay,high.eq,q9,q0,q1,q3]
       ·rcases step53 k (21) with q7|q7
        ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,q9,q7,q6]
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q0,q7,q6]
        ·rcases step53 r (23) with q6|q6
         ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
          ·linarith only[h.q.he.1,hg,high.eq,q9,q7,q6,q3]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ya,ie,lm,high.w5,q5,q4,q0,q1,q3]
         ·rcases splitGap53 h.q.hp (by decide) (11) with q3|q3
          ·linarith only[h.q.he.2,q6,q3]
          ·rcases step53 w (46) with q8|q8
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.he.1,hg,high.eq,q9,q7,q8,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ay,ie,high.eq,high.w5,q5,q4,q0,q3,q8,d10x0]
           ·rcases step53 k (22) with d10x0|d10x0
            ·rcases step53 r (25) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q8,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.he.2,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d13x0|d13x0
               ·linarith only[h.q.hv.1,h.b0,h.so,ay,ie,high.eq,q0,q8,d10x0,d12x0,d13x0]
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,q9,d10x0,d14x0]
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,d10x0,d12x0,d14x0]
            ·rcases step53 r (25) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q8,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.he.2,d11x0,d12x0]
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ay,hg,ie,high.eq,q4,q9,d13x0]
               ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ay,ie,high.eq,high.w5,q5,q4,q0,d12x0,d13x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ay,ie,lm,high.eq,q4,q9,q0,j1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,q9,q1]
       ·rcases step53 k (63) with q7|q7
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,high.eq,q9,q0,q1,q7]
        ·rcases step53 w (129) with q6|q6
         ·linarith only[h.bi,h.so,h.pay.pole.1,ya,ie,high.eq,q5,q4,q9,q0,j1,q1,q6]
         ·rcases step53 r (65) with q3|q3
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,q0,q6,q3]
          ·rcases splitGap53 h.q.hp (by decide) (32) with q8|q8
           ·linarith only[h.q.he.2,q3,q8]
           ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.pole.1,ay,ie,high.eq,high.w5,q5,q4,q0,j1,q8]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ay,cm,ie,lm,high.eq,q4,q9,j1]
   ·rcases h.cash67 with j0|⟨j0,q9⟩
    ·linarith only[j2,j0]
    ·rcases step53 r (22) with q2|q2
     ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,j4,q2]
     ·rcases h.bucket hg with q0|⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
       ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,um,ay,hg,high.eq,j2,j4,q7]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,um,ay,high.eq,q5,j2,q2,q0,q1,q7]
       ·rcases step53 k (21) with q7|q7
        ·rcases splitGap53 h.q.hp (by decide) (11) with q6|q6
         ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,q1,q6,q3]
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q0,q7,q3]
         ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
          ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,um,ya,hg,high.eq,j2,q1,q3]
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q7,q6,q3]
        ·rcases step53 r (23) with q6|q6
         ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
          ·linarith only[hg,high.eq,j4,q7,q6,q3]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,um,ie,lm,high.eq,q5,j2,q0,q1,q6,q3]
         ·rcases splitGap53 h.q.hp (by decide) (11) with q3|q3
          ·linarith only[h.q.he.2,q6,q3]
          ·rcases step53 w (46) with q8|q8
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,um,ay,high.eq,q5,j2,q0,q1,q7,d10x0]
            ·linarith only[h.q.hc,h.bi,um,ay,ie,high.eq,high.w5,q5,j2,q0,q3,q8,d10x0]
           ·rcases step53 k (22) with d10x0|d10x0
            ·rcases step53 r (25) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q8,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.he.2,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d13x0|d13x0
               ·linarith only[h.q.hv.1,h.b0,h.so,ay,ie,high.eq,q0,q8,d10x0,d12x0,d13x0]
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,um,ay,high.eq,j2,q0,q8,d10x0,d14x0]
                ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,d10x0,d12x0,d14x0]
            ·rcases step53 r (25) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q8,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (12) with d12x0|d12x0
              ·linarith only[h.q.he.2,d11x0,d12x0]
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,um,ay,high.eq,q5,j2,q0,q8,d10x0,d13x0]
               ·linarith only[h.q.hc,h.q.hv.2,h.bi,um,ay,ie,high.eq,high.w5,q5,j2,q0,d12x0,d13x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,um,ay,lm,high.eq,q5,j2,j4,q0,j1]
      ·rcases step53 w (129) with q1|q1
       ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,um,ay,high.eq,q5,j2,j4,q0,j1,q1]
       ·rcases step53 p (3) with q7|q7
        ·rcases step53 r (65) with q6|q6
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.w5,j4,q1,q6]
         ·rcases splitGap53 h.q.hp (by decide) (32) with q3|q3
          ·linarith only[h.q.he.2,q6,q3]
          ·linarith only[h.q.hv.2,h.bi,h.so,ay,ie,high.eq,high.w5,q5,q4,q9,q0,j1,q7,q3]
        ·rcases step53 r (65) with q6|q6
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.w5,j4,q1,q6]
         ·rcases splitGap53 h.q.hp (by decide) (32) with q3|q3
          ·linarith only[h.q.he.2,q6,q3]
          ·linarith only[h.q.hv.2,h.bi,h.so,um,ay,ie,high.eq,high.w5,q5,j2,q0,j1,q3]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,um,ay,cm,lm,high.eq,q5,j2,j4,j1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
   ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,cm,hg,high.eq,q5,j7,j8,q4]
   ·rcases h.bucket hg with j0|⟨j0,q9⟩|⟨j0,q9⟩|⟨j0,q9⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,yn,high.eq,high.w2,q5,j7,j8,q4,j0]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,high.eq,high.w2,q5,j7,j8,j0,q9]
    ·rcases splitGap53 h.q.hp (by decide) (32) with q2|q2
     ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,q5,j7,j0,q2]
     ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,yn,ie,high.eq,q5,j7,j8,j0,q9,q2]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,cm,high.eq,high.w2,q5,j7,j8,q9]

import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 7200
theorem joined71x781h32:EvenRules53 32 ⟨33329659264,10980515155,-21632463749,6114180757,4702073118,-6131975375,-6149775033,-298143942,1483303212,6102309341,0,676682936,8000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q0|q0|q0
  ·rcases h.vCases with q1|⟨q1,f3,f7,f8,f9,g0⟩
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.oddLimit,re,un,ut,erz,q0,q1]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
    rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,kz,q1,ve,vr,vw,q2]
    ·linarith only[ya,f3,q2]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.oddLimit,un,ut,uv,erz,q0]
  ·linarith only[h.q.hc,h.q.he.2,h.b0,h.bi,h.so,h.oddLimit,un,ut,ez,kwz,q0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g2:=h.pay.pole.1;have g7:=h.q.he.2;have g9:=h.q.hv.2;have y0:=h.q.hc;have y2:=h.q.hi;have y9:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with q0|⟨q0,j6,f1,j8,f4,f5⟩
  ·linarith only[y0,y2,h.q.hr,y9,h.so,h.oddLimit,un,ut,ue,hg,hw,q0]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
   ·rcases step53 k (2) with q2|q2
    ·rcases splitMultiple53 hb0 (by decide) (0) with q6|q6
     ·rcases step53 w (-1) with q4|q4
      ·rcases step53 k (1) with q3|q3
       ·linarith only[y0,g7,y2,y9,g2,un,hg,q0,f1,j8,q1,q3]
       ·linarith only[y0,g7,y2,y9,g2,un,hg,q0,f1,q1,q4,q3]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
       ·linarith only[g7,j8,q6,q4,q3]
       ·linarith only[y0,y2,y9,h.so,g2,un,hg,ie,q0,q1,q2,q3]
     ·linarith only[g9,hw,q0,q2,q6]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q6|q6
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·linarith only[y0,g7,y2,y9,g2,un,hg,q0,q1,q2,q6,q4]
      ·linarith only[y0,g7,g9,y9,g2,un,hg,hw,q0,q1,q6,q4]
     ·rcases step53 k (3) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
       ·linarith only[y0,g7,y2,y9,g2,un,hg,q0,j8,q1,q2,q3]
       ·linarith only[g9,hw,q0,q4,q3]
      ·rcases splitGap53 h.q.hp (by decide) (1) with q3|q3
       ·rcases splitMultiple53 hb0 (by decide) (0) with q5|q5
        ·linarith only[y0,g7,y2,y9,g2,un,hg,q0,q1,q4,q3,q5]
        ·linarith only[y0,g7,g9,y9,g2,un,hg,hw,q0,q1,q3,q5]
       ·rcases step53 k (4) with q5|q5
        ·linarith only[y0,y2,y9,g2,un,hg,ie,q0,j8,q1,q3,q5]
        ·linarith only[y0,g7,y2,y9,h.so,g2,un,hg,hw,q0,q1,q5]
   ·linarith only[ya,j6,q1]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g2:=h.pay.pole.1;have g6:=h.q.he.1;have g7:=h.q.he.2;have g8:=h.q.hv.1;have g9:=h.q.hv.2;have y0:=h.q.hc;have y2:=h.q.hi;have y9:=h.bi;have o1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q0|⟨q0,j6,f1,j8,f4,f5⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
   ·linarith only[y2,h.q.ha,y9,o1,un,ut,ya,cm,hg,la,high.eq,q0,q1]
   ·rcases h.bucket hg with q2|⟨q2,j9⟩|⟨q2,j9⟩|⟨q2,j9⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q6,j0⟩|q6|⟨q6,j0,j7,f6⟩|⟨q6,j0,j7,f6⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (11) with q3|q3
       ·linarith only[y0,y9,av,ya,ie,lm,high.eq,q0,q1,q2,q6,q4,q3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with q5|q5
        ·linarith only[y0,g6,y2,y9,ay,high.eq,q0,q1,q2,q6,q4,q3,q5]
        ·rcases step53 r (24) with q9|q9
         ·linarith only[g8,ya,hg,ie,high.eq,high.w5,q3,q5,q9]
         ·rcases splitGap53 h.q.hp (by decide) (12) with j1|j1
          ·linarith only[y0,y9,ya,ie,high.eq,high.w5,q0,q1,q2,q6,q4,q9,j1]
          ·linarith only[y0,g6,y9,ya,ie,high.eq,high.w5,q0,q1,q2,q6,q4,j1]
      ·rcases h.cash67 with q3|⟨q3,g1⟩
       ·linarith only[q6,q3]
       ·rcases splitGap53 h.q.hp (by decide) (11) with q5|q5
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
         ·linarith only[y0,g6,y9,un,ay,ie,lm,high.eq,q0,q1,q2,q4,q9]
         ·linarith only[y0,y9,un,ya,ie,lm,high.eq,q0,q1,q2,q4,q5,q9]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with q9|q9
         ·linarith only[y0,g6,y2,y9,un,ay,high.eq,q0,q1,q2,q4,q5,q9]
         ·rcases step53 r (24) with j1|j1
          ·linarith only[g8,ya,hg,ie,high.eq,high.w5,q5,q9,j1]
          ·rcases splitGap53 h.q.hp (by decide) (12) with j3|j3
           ·linarith only[y0,y9,un,ya,ie,high.eq,high.w5,q0,q1,q2,q4,j1,j3]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with q8|q8
            ·rcases step53 k (27) with j2|j2
             ·linarith only[g8,ay,ie,high.eq,high.w5,q1,q2,j3,q8,j2]
             ·linarith only[y0,g6,y2,y9,un,ay,high.eq,high.w5,q0,q2,q4,q8,j2]
            ·rcases splitGap53 h.q.hp (by decide) (13) with j2|j2
             ·linarith only[y0,y9,un,ya,ie,high.eq,high.w5,q0,q1,q2,q4,q8,j2]
             ·rcases step53 k (27) with f2|f2
              ·linarith only[g8,g9,ie,high.w5,q1,q2,j2,f2]
              ·linarith only[y0,g6,y2,y9,un,ya,high.eq,high.w5,q0,q1,q2,q4,f2]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j4,j5⟩|⟨q4,q7,j4,j5⟩|⟨q4,q7,j4,j5,f0⟩|⟨q4,q7,j4,j5,f0⟩
      ·linarith only[y0,g6,y9,un,ya,ie,lm,high.eq,q0,q1,q2,q6,q4]
      ·linarith only[y0,y2,y9,g2,un,ya,lm,high.eq,high.w2,q0,q1,q2,q7]
      ·linarith only[y0,y2,y9,g2,un,ya,lm,high.eq,q0,q1,q2,q6,q7]
      ·linarith only[g8,ie,lm,high.eq,q6,q7]
      ·linarith only[g8,ie,lm,high.eq,q6,q7]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j4,j5⟩|⟨q4,q7,j4,j5⟩|⟨q4,q7,j4,j5,f0⟩|⟨q4,q7,j4,j5,f0⟩
      ·linarith only[q6,q4]
      ·linarith only[y0,y2,y9,g2,un,ya,high.eq,q0,q1,q2,j0,j7,q7]
      ·linarith only[y0,y2,y9,g2,un,ya,high.eq,q0,q1,q2,j0,j7,q7]
      ·rcases step53 k (26) with q3|q3
       ·linarith only[g8,ie,high.eq,q1,q2,j0,j7,q3]
       ·linarith only[y0,g6,y2,y9,g2,un,ya,lm,high.eq,q0,q2,j7,q3]
      ·rcases step53 k (26) with q3|q3
       ·linarith only[g8,ie,high.eq,q1,q2,j0,j7,q3]
       ·linarith only[y0,g6,y2,y9,g2,un,ya,lm,high.eq,q0,q2,j7,q3]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j4,j5⟩|⟨q4,q7,j4,j5⟩|⟨q4,q7,j4,j5,f0⟩|⟨q4,q7,j4,j5,f0⟩
      ·linarith only[q6,q4]
      ·linarith only[y0,y2,y9,g2,un,ya,high.eq,q0,q1,q2,j0,q7,j4]
      ·linarith only[y0,y2,y9,g2,un,ya,lm,high.eq,high.w5,q0,q1,q2,q7]
      ·rcases splitGap53 h.q.hp (by decide) (11) with q3|q3
       ·rcases step53 k (26) with q5|q5
        ·linarith only[y0,y9,g2,un,ya,ie,lm,high.eq,q0,q1,q2,q3,q5]
        ·linarith only[y0,y9,g2,un,ya,lm,high.eq,q0,q2,j0,q7,q3,q5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with q5|q5
        ·linarith only[y0,g6,y2,y9,g2,un,ay,high.eq,q0,q1,q2,q3,q5]
        ·rcases step53 r (24) with q9|q9
         ·linarith only[g8,ya,hg,ie,high.eq,high.w5,q3,q5,q9]
         ·rcases splitGap53 h.q.hp (by decide) (12) with j1|j1
          ·linarith only[y0,g9,y9,g2,un,ya,high.eq,high.w5,q0,q1,q2,q9,j1]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j3|j3
           ·rcases step53 k (27) with q8|q8
            ·linarith only[g8,ay,ie,high.eq,high.w5,q1,q2,j1,j3,q8]
            ·linarith only[y0,g6,y2,y9,g2,un,ay,high.eq,high.w5,q0,q2,j3,q8]
           ·rcases splitGap53 h.q.hp (by decide) (13) with q8|q8
            ·linarith only[y0,y9,g2,un,ya,ie,high.eq,high.w5,q0,q1,q2,j3,q8]
            ·rcases step53 k (27) with j2|j2
             ·linarith only[g8,g9,ie,high.w5,q1,q2,q8,j2]
             ·linarith only[y0,g6,y2,y9,g2,un,ya,high.eq,high.w5,q0,q1,q2,j2]
      ·rcases splitGap53 h.q.hp (by decide) (11) with q3|q3
       ·rcases step53 k (26) with q5|q5
        ·linarith only[y0,y9,g2,un,ya,ie,lm,high.eq,q0,q1,q2,q3,q5]
        ·linarith only[y0,y9,g2,un,ya,lm,high.eq,q0,q2,j0,q7,q3,q5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with q5|q5
        ·linarith only[y0,g6,y2,y9,g2,un,ay,high.eq,q0,q1,q2,q3,q5]
        ·rcases step53 r (24) with q9|q9
         ·linarith only[g8,ya,hg,ie,high.eq,high.w5,q3,q5,q9]
         ·rcases splitGap53 h.q.hp (by decide) (12) with j1|j1
          ·linarith only[y0,g9,y9,g2,un,ya,high.eq,high.w5,q0,q1,q2,q9,j1]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j3|j3
           ·rcases step53 k (27) with q8|q8
            ·linarith only[g8,ay,ie,high.eq,high.w5,q1,q2,j1,j3,q8]
            ·linarith only[y0,g6,y2,y9,g2,un,ay,high.eq,high.w5,q0,q2,j3,q8]
           ·rcases splitGap53 h.q.hp (by decide) (13) with q8|q8
            ·linarith only[y0,y9,g2,un,ya,ie,high.eq,high.w5,q0,q1,q2,j3,q8]
            ·rcases step53 k (27) with j2|j2
             ·linarith only[g8,g9,ie,high.w5,q1,q2,q8,j2]
             ·linarith only[y0,g6,y2,y9,g2,un,ya,high.eq,high.w5,q0,q1,q2,j2]
    ·linarith only[g6,y2,y9,o1,un,ut,ya,lm,high.eq,high.w2,q0,q2,j9]
    ·linarith only[g6,y2,y9,o1,un,ut,ya,lm,high.eq,high.w2,q0,q2,j9]
    ·linarith only[g6,y2,y9,o1,un,ut,ya,cm,lm,high.eq,high.w2,q0,j9]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
   ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
    ·linarith only[g7,y2,y9,o1,g2,un,cm,hg,high.eq,q0,j6,q1,q2]
    ·rcases h.bucket hg with q6|⟨q6,j0⟩|⟨q6,j0⟩|⟨q6,j0⟩
     ·linarith only[y0,g7,y2,y9,g2,un,high.eq,high.w2,q0,j6,q1,q2,q6]
     ·linarith only[g7,y2,y9,o1,g2,un,high.eq,high.w2,q0,j6,q1,q6,j0]
     ·linarith only[g7,y2,y9,o1,g2,un,high.eq,high.w2,q0,j6,q1,q6,j0]
     ·linarith only[g7,y2,y9,o1,g2,un,cm,high.eq,high.w2,q0,j6,q1,j0]
   ·linarith only[ya,j6,q1]

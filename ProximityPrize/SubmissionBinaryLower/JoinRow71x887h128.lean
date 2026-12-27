import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 7200
theorem joined71x887h128:EvenRules53 128 ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.oddLimit,un,ut,ezr,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have f5:=h.pay.pole.1;have g0:=h.q.he.2;have g3:=h.q.hc;have g5:=h.q.hi;have g8:=h.oddLimit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with q0|⟨q0,j5,j9,f0,f1,f2⟩
  ·rcases step53 k (0) with q8|q8
   ·rcases splitMultiple53 hb0 (by decide) (0) with q7|q7
    ·linarith only[g3,h.q.hv.1,h.q.hr,h.bi,h.so,g8,re,un,ut,hg,q8,q7]
    ·linarith only[h.q.hv.1,h.q.hv.2,hw,q8,q7]
   ·rcases splitGap53 h.q.hp (by decide) (0) with q7|q7
    ·linarith only[g3,g0,g5,h.bi,g8,un,ut,hg,hw,q0,q8,q7]
    ·linarith only[g3,g0,g5,h.bi,h.so,g8,un,ut,hg,hw,q0,q7]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
   ·rcases step53 k (2) with q7|q7
    ·linarith only[g3,g0,g5,h.bi,f5,un,hg,q0,j9,f0,q8,q7]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q6|q6
     ·linarith only[g3,g0,g5,h.bi,f5,un,hg,hw,q0,q8,q7,q6]
     ·linarith only[g3,g5,h.bi,h.so,f5,un,hg,ie,hw,q0,q8,q6]
   ·linarith only[ya,j5,q8]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q0|⟨q0,j5,j9,f0,f1,f2⟩
  ·rcases splitGap53 h.q.hp (by decide) (42) with q8|q8
   ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q8,q7]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,ya,cm,hg,lm,high.w2,q8,q7]
   ·rcases h.highCash64 high.toHigh53 with ⟨q7,j1⟩|q7|⟨q7,j1,j3,f3⟩|⟨q7,j1,j3,f3⟩
    ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,un,ya,cm,hg,lm,high.eq,q0,q8,q7]
    ·rcases h.bucket hg with q6|⟨q6,q3⟩|⟨q6,q3⟩|⟨q6,q3⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
      ·rcases step53 k (85) with q1|q1
       ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
        ·rcases step53 r (102) with q5|q5
         ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.so,un,ut,hg,ie,la,high.eq,q2,q4,q5]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,hg,q2,q4,q5]
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q8,q6,q1,q4]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,high.eq,q0,q7,q6,q2,q1,q4]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ut,high.eq,q0,q8,q7,q6,q2,q4]
      ·linarith only[ya,q7,q2]
     ·linarith only[h.q.hi,h.bi,h.so,un,ut,ya,lm,la,high.eq,high.w2,q0,q6,q3]
     ·linarith only[h.q.hi,h.bi,h.so,un,ut,ya,lm,la,high.eq,high.w2,q0,q6,q3]
     ·linarith only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,ya,cm,lm,la,high.eq,q0,q3]
    ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,cm,hg,high.eq,j1,q6]
     ·rcases h.bucket hg with q2|⟨q2,j8⟩|⟨q2,j8⟩|⟨q2,j8⟩
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,ie,lm,high.eq,q0,j3,q6,q2]
      ·linarith only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,ie,high.eq,j1,j3,q2,j8]
      ·linarith only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,ie,high.eq,j1,j3,q2,j8]
      ·linarith only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,cm,ie,high.eq,j1,j3,j8]
    ·rcases h.mains60 high.toHigh53 with ⟨q6,q3⟩|⟨q6,q3,j6,j7⟩|⟨q6,q3,j6,j7⟩|⟨q6,q3,j6,j7,f4⟩|⟨q6,q3,j6,j7,f4⟩
     ·linarith only[q7,q6]
     ·rcases step53 w (171) with q2|q2
      ·rcases step53 k (85) with q1|q1
       ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,q8,j3,q2,q1]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
        ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,hg,high.eq,j3,q2,q1,q4]
        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ya,cm,hg,high.eq,q0,j1,q2,q4]
      ·rcases h.bucket hg with q1|⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,hg,high.eq,j3,q4]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,q0,q3,j6,q2,q1,q4]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,high.eq,q0,j1,q3,j6,q1,j0]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,high.eq,q0,j1,q3,j6,q1,j0]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,high.eq,q0,j1,q3,j6,j0]
     ·rcases step53 a (2) with q2|q2
      ·rcases h.bucket hg with q1|⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
        ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,j3,q2,q4]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,q0,q8,q3,q2,q1,q4]
       ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,lm,high.eq,q0,j1,q1,j0]
       ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,lm,high.eq,q0,j1,q1,j0]
       ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,lm,high.eq,q0,j1,j0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
       ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
        ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,ay,hg,high.eq,j3,q1,q4]
        ·rcases h.bucket hg with q5|⟨q5,j4⟩|⟨q5,j4⟩|⟨q5,j4⟩
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,q0,q3,q1,q4,q5]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,lm,high.eq,q0,q2,q1,q5,j4]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,lm,high.eq,q0,q2,q1,q5,j4]
         ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,lm,high.eq,high.w5,q0,q2,q1,j4]
       ·rcases splitGap53 h.q.hp (by decide) (43) with q4|q4
        ·linarith only[h.q.he.2,ya,hg,lm,q0,q3,q1,q4]
        ·rcases h.bucket hg with q5|⟨q5,j4⟩|⟨q5,j4⟩|⟨q5,j4⟩
         ·rcases step53 w (173) with j2|j2
          ·rcases step53 k (86) with q9|q9
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d11x0|d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,ay,hg,high.eq,j3,d11x0,d12x0]
              ·linarith only[ie,lm,high.w5,q3,q2,q4,j2,q9,d12x0]
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,j3,j2,d12x0]
              ·linarith only[ie,lm,high.w5,q3,q2,q4,j2,q9,d12x0]
            ·linarith only[h.q.he.2,h.bi,q0,q3,d10x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,hg,high.eq,j3,j2,q9,d10x0]
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,hg,high.eq,q0,q3,q4,j2,d10x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with q9|q9
           ·rcases step53 k (86) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,q3,j2,d10x0]
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,ay,j3,j2,q9,d10x0,d11x0]
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,q0,q3,q4,q5,j2,q9,d11x0]
           ·rcases splitGap53 h.q.hp (by decide) (44) with d10x0|d10x0
            ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,q0,q3,q9,d10x0]
            ·rcases step53 k (87) with d11x0|d11x0
             ·rcases step53 b (0) with d12x0|d12x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,j3,d11x0,d13x0]
               ·linarith only[h.q.hv.1,h.q.hv.2,high.w5,q3,q5,d10x0,d11x0,d13x0]
              ·linarith only[h.q.he.2,h.bi,q0,q3,d12x0]
             ·rcases splitGap53 h.q.hp (by decide) (45) with d12x0|d12x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·linarith only[h.q.he.2,j2,d11x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,q0,q3,q5,d10x0,d13x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d13x0|d13x0
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,ay,j3,j2,d11x0,d13x0,d14x0]
                ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q0,q3,q5,d12x0,d13x0,d14x0]
               ·rcases step53 k (88) with d14x0|d14x0
                ·rcases step53 b (0) with d15x0|d15x0
                 ·rcases splitMultiple53 hb0 (by decide) (2) with d16x0|d16x0
                  ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,j3,d14x0,d16x0]
                  ·linarith only[h.q.hv.1,h.q.hv.2,high.w5,q3,q5,d12x0,d14x0,d16x0]
                 ·linarith only[h.q.he.2,h.bi,q0,q3,d15x0]
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ya,hg,high.eq,j3,d15x0]
                 ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,q0,q3,q5,d13x0,d15x0]
         ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,high.eq,high.w5,q0,q3,q1,q5,j4]
         ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,high.eq,high.w5,q0,q3,q1,q5,j4]
         ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,high.eq,high.w5,q0,q3,q1,j4]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
      ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,un,ya,cm,hg,ie,hw,high.eq,q3,q2]
      ·rcases h.bucket hg with q1|⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0⟩
       ·rcases splitGap53 h.q.hp (by decide) (43) with q4|q4
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.eq,high.w5,q0,q2,q1,q4]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with q5|q5
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q0,q2,q1,q4,q5]
         ·rcases step53 p (809) with j2|j2
          ·rcases step53 r (88) with q9|q9
           ·linarith only[h.q.hv.1,ya,hg,ie,high.eq,high.w5,q4,q5,q9]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d10x0|d10x0
            ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,j7,q2,q1,j2,q9,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,q0,j7,q2,q1,j2,d10x0]
          ·rcases step53 w (173) with q9|q9
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,hg,high.eq,q0,q3,q2,q5,q9]
           ·rcases splitGap53 h.q.hp (by decide) (44) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,q0,q2,q1,q9,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,high.w5,q0,q2,q1,d10x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (45) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,q0,q2,q1,d11x0,d12x0]
              ·rcases step53 k (107) with d13x0|d13x0
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q1,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,q0,q2,q1,d13x0]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,lm,high.eq,q0,j1,q3,q1,j0]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,lm,high.eq,q0,j1,q3,q1,j0]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,lm,high.eq,q0,j1,q3,j0]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
      ·linarith only[h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,un,ya,cm,hg,ie,hw,high.eq,q3,q2]
      ·rcases h.bucket hg with q1|⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0⟩
       ·rcases splitGap53 h.q.hp (by decide) (43) with q4|q4
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.eq,high.w5,q0,q2,q1,q4]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with q5|q5
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q0,q2,q1,q4,q5]
         ·rcases step53 p (809) with j2|j2
          ·rcases step53 r (88) with q9|q9
           ·linarith only[h.q.hv.1,ya,hg,ie,high.eq,high.w5,q4,q5,q9]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d10x0|d10x0
            ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,j7,q2,q1,j2,q9,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,q0,j7,q2,q1,j2,d10x0]
          ·rcases step53 w (173) with q9|q9
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,hg,high.eq,q0,q3,q2,q5,q9]
           ·rcases splitGap53 h.q.hp (by decide) (44) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,q0,q2,q1,q9,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,high.w5,q0,q2,q1,d10x0,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (45) with d12x0|d12x0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,q0,q2,q1,d11x0,d12x0]
              ·rcases step53 k (107) with d13x0|d13x0
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q2,q1,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,q0,q2,q1,d13x0]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,lm,high.eq,q0,j1,q3,q1,j0]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,lm,high.eq,q0,j1,q3,q1,j0]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ya,cm,lm,high.eq,q0,j1,q3,j0]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
   ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,hg,high.eq,q0,j5,q8,q7]
    ·rcases h.bucket hg with q6|⟨q6,q3⟩|⟨q6,q3⟩|⟨q6,q3⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,q0,j5,q8,q7,q6]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,q0,j5,q8,q6,q3]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,q0,j5,q8,q6,q3]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,high.eq,high.w2,q0,j5,q8,q3]
   ·linarith only[ya,j5,q8]

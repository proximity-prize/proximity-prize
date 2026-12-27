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
theorem pay71PriceProofE6463x300p0r1:EvenRules53 128 ⟨20000003000,3000,-19999997000,4257456668,10844002953,20000000000,-9489103300,732008685,3876747379,20000000120,586261469,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,av,ay,ezr,q3,q0,q1]
    ·rcases step53 k (-1) with q2|q2
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,un,yn,q3,q1,q2]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,yn,ezr,q3,q1,q2]
   ·rcases step53 k (-1) with q1|q1
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,ut,yn,q3,q1]
    ·rcases h.vCases with q2|⟨q2,j0,j8,j9,f8,g0⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,erz,q3,q1,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,q3,j2,q2,j0,g0,vr]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,q3,j2,j7]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,q3,j2,j7]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,q3,j2,j7]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,q3,j2,j7]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,q3,j2,j7]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,um,ut,ay,rb,erz,az,q3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,yn,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,ur,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (42) with q3|q3
  ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q3,q0]
   ·rcases h.mains60 high.toHigh53 with ⟨q1,j1⟩|⟨q1,j1,f5,f1⟩|⟨q1,j1,f5,f1⟩|⟨q1,j1,f5,f1,g1⟩|⟨q1,j1,f5,f1,g1⟩
    ·rcases h.cash67 with q2|⟨q2,j0⟩
     ·linarith only[q1,q2]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.pay.floor,un,yn,cm,ie,high.eq,high.w2,q3,q0,j0]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.pay.pole.1,ut,yn,cm,ie,high.eq,high.w2,q3,q0,f1]
    ·linarith only[h.q.he.2,h.q.ha,hg,lm,high.eq,high.w2,q3,j1]
    ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,q3,j1]
    ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,q3,j1]
  ·rcases h.bucket hg with q0|⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨q1,j1⟩|q1|⟨q1,j1,f5,f1⟩|⟨q1,j1,f5,f1⟩
    ·rcases h.uCases with q2|⟨q2,j0,j8,j9,f8⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·linarith only[q1,q2,q4]
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·rcases step53 r (102) with q6|q6
        ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,un,yn,hg,ie,la,high.eq,q4,q5,q6]
        ·rcases splitGap53 h.q.hp (by decide) (51) with q7|q7
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,ay,high.eq,q0,q4,q5,q6,q7]
         ·rcases step53 w (154) with q8|q8
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,un,ay,ie,high.eq,q0,q4,q7,q8]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,un,ay,ie,high.eq,q0,q4,q5,q8]
       ·rcases h.cash67 with q6|⟨q6,f6⟩
        ·linarith only[q1,q6]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,high.w5,q0,q5,f6]
     ·rcases splitGap53 h.q.hp (by decide) (43) with q4|q4
      ·rcases step53 k (85) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,j8,q4,q6]
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q0,q5,q6]
       ·rcases h.cash67 with q6|⟨q6,f6⟩
        ·linarith only[q1,q6]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith only[h.q.he.2,hg,high.eq,j8,q4,q5,q7]
         ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,ay,ie,lm,high.eq,q0,q2,j8,q4,f6,q7]
      ·rcases step53 k (86) with q5|q5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·rcases step53 k (85) with q7|q7
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·rcases step53 k (77) with q9|q9
           ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,um,ay,hg,ie,high.eq,q1,j8,q8,q9]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,uv,ay,high.eq,q0,j1,q2,j8,q8,q9]
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q4,q7,q8]
         ·rcases h.cash67 with q8|⟨q8,g8⟩
          ·linarith only[q1,q8]
          ·rcases splitGap53 h.modT (by decide) (0) with q9|q9
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,q0,q2,q6,q7,g8,q9,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q4,q5,d10x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,uv,ay,high.eq,q0,q2,q6,q7,g8,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q4,q5,d10x0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·rcases splitGap53 h.q.hp (by decide) (52) with q8|q8
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,um,ya,hg,ie,high.eq,q1,q6,q7,q8]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,um,ay,ie,high.eq,q0,j1,q7,q8]
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q4,q5,q7]
       ·rcases h.cash67 with q6|⟨q6,f6⟩
        ·linarith only[q1,q6]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.floor,uv,ay,high.eq,q0,q2,q5,f6,q7]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,ay,ie,high.eq,high.w5,q0,q2,q4,f6,q7]
    ·rcases step53 k (85) with q2|q2
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·rcases step53 r (102) with q5|q5
       ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,un,ut,yn,hg,ie,la,high.eq,q4,q5]
       ·rcases splitGap53 h.q.hp (by decide) (51) with q6|q6
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pos,un,ut,yn,high.eq,q0,q1,q4,q5,q6]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,un,ut,yn,ie,high.eq,q0,q1,q6]
      ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q0,q2,q4]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,ut,av,yn,ie,high.eq,q0,q2,q4]
      ·rcases h.mains60 high.toHigh53 with ⟨q5,j5⟩|⟨q5,j5,f7,f4⟩|⟨q5,j5,f7,f4⟩|⟨q5,j5,f7,f4,g2⟩|⟨q5,j5,f7,f4,g2⟩
       ·rcases h.cash67 with q6|⟨q6,f6⟩
        ·linarith only[q5,q6]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,yn,ie,high.eq,q3,q0,q1,q4,f6]
       ·rcases step53 p (399) with q6|q6
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,ut,yn,ie,high.eq,q3,q0,q1,q4,f4,q6]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,yn,ie,high.eq,q3,q0,q4,j5,q6]
       ·linarith only[h.q.hi,high.eq,high.w2,q3,q0,q1,j5,f7]
       ·linarith only[h.q.he.1,high.eq,q3,q0,q1,j5]
       ·linarith only[h.q.he.1,high.eq,q3,q0,q1,j5]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
     ·linarith only[ay,j1,q2]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·rcases step53 w (154) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (1) with q6|q6
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,j1,q6]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,hg,ie,high.eq,j1,q2,q5,q6]
       ·rcases step53 k (77) with q6|q6
        ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,hg,ie,q2,q4,q5,q6]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,ie,high.eq,q0,q4,q5,q6]
      ·rcases h.mains60 high.toHigh53 with ⟨q5,j5⟩|⟨q5,j5,f7,f4⟩|⟨q5,j5,f7,f4⟩|⟨q5,j5,f7,f4,g2⟩|⟨q5,j5,f7,f4,g2⟩
       ·linarith only[q1,q5]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ie,high.eq,q0,j1,f1,q2,q4,j5]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ya,ie,high.eq,q0,f5,f1,q2,q4,j5]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ie,high.eq,q0,j1,f5,q2,q4,f4]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ie,high.eq,q0,j1,f5,q2,q4,f4]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
     ·linarith only[ay,j1,q2]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,ay,hg,ie,high.eq,f5,q4]
      ·rcases h.mains60 high.toHigh53 with ⟨q5,j5⟩|⟨q5,j5,f7,f4⟩|⟨q5,j5,f7,f4⟩|⟨q5,j5,f7,f4,g2⟩|⟨q5,j5,f7,f4,g2⟩
       ·linarith only[q1,q5]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ie,high.eq,q0,j1,f1,q2,q4,j5,f7]
       ·rcases h.vCases with q6|⟨q6,f6,g6,g7,y0,o0⟩
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (17) with q7|q7
         ·rcases step53 r (104) with q8|q8
          ·rcases splitGap53 h.q.hp (by decide) (51) with q9|q9
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 a (31) with d11x0|d11x0
             ·rcases step53 r (102) with d12x0|d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (14) with d13x0|d13x0
               ·rcases splitGap53 h.q.hp (by decide) (50) with d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (13) with d15x0|d15x0
                 ·rcases step53 k (109) with d16x0|d16x0
                  ·rcases splitGap53 h.q.hp (by decide) (48) with d17x0|d17x0
                   ·rcases step53 a (20) with d18x0|d18x0
                    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (9) with d19x0|d19x0
                     ·rcases splitGap53 h.q.hp (by decide) (47) with d20x0|d20x0
                      ·rcases step53 k (108) with d21x0|d21x0
                       ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,f1,q4,j5,q6,d10x0,d21x0]
                       ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,f1,j5,q6,d10x0,d20x0,d21x0]
                      ·linarith only[h.q.hi,ay,high.eq,q0,q4,j5,q6,d16x0,d19x0,d20x0]
                     ·rcases step53 r (96) with d20x0|d20x0
                      ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,j5,q6,d19x0,d20x0]
                      ·linarith only[high.eq,q0,q4,d16x0,d18x0,d20x0]
                    ·rcases step53 k (108) with d19x0|d19x0
                     ·linarith only[h.q.he.2,high.eq,high.w5,q0,q4,j5,q6,d18x0,d19x0]
                     ·linarith only[h.q.hc,h.pay.pole.1,ut,ay,hg,high.eq,high.w5,f1,j5,q6,d10x0,d17x0,d18x0,d19x0]
                   ·rcases step53 p (208) with d18x0|d18x0
                    ·rcases step53 i (0) with d19x0|d19x0
                     ·linarith only[high.eq,high.w5,q0,f1,q4,j5,q6,d16x0,d18x0,d19x0]
                     ·linarith only[h.q.he.2,j5,q6,d19x0]
                    ·rcases step53 i (0) with d19x0|d19x0
                     ·linarith only[high.w5,q0,q4,j5,q6,d16x0,d17x0,d19x0]
                     ·linarith only[h.q.he.2,j5,q6,d19x0]
                  ·rcases step53 e (0) with d17x0|d17x0
                   ·linarith only[h.q.hi,j5,q6,d17x0]
                   ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,f1,q6,d10x0,d15x0,d16x0,d17x0]
                 ·rcases step53 k (109) with d16x0|d16x0
                  ·linarith only[h.q.he.2,ya,high.eq,high.w5,q0,q4,j5,q6,d15x0,d16x0]
                  ·rcases step53 r (100) with d17x0|d17x0
                   ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,j5,q6,d15x0,d17x0]
                   ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,high.eq,high.w5,q0,f1,q6,d10x0,d14x0,d15x0,d16x0,d17x0]
                ·linarith only[h.q.hi,j5,q6,d12x0,d14x0]
               ·rcases step53 p (181) with d14x0|d14x0
                ·rcases splitGap53 h.q.hp (by decide) (50) with d15x0|d15x0
                 ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,j5,q6,d13x0,d15x0]
                 ·linarith only[h.q.hi,j5,q6,d12x0,d15x0]
                ·rcases splitGap53 h.q.hp (by decide) (50) with d15x0|d15x0
                 ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,j5,q6,d13x0,d15x0]
                 ·linarith only[h.q.hi,j5,q6,d12x0,d15x0]
              ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,q0,f1,q4,q6,q9,d10x0,d11x0,d12x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (15) with d12x0|d12x0
              ·linarith only[ay,d11x0,d12x0]
              ·rcases step53 i (0) with d13x0|d13x0
               ·linarith only[h.q.he.2,hg,high.eq,high.w5,q9,d11x0,d13x0]
               ·linarith only[h.q.he.2,j5,q6,d13x0]
            ·linarith only[h.q.he.2,h.bi,j5,q6,d10x0]
           ·linarith only[h.q.hi,j5,q6,q8,q9]
          ·rcases step53 e (0) with q9|q9
           ·linarith only[h.q.hi,j5,q6,q9]
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,q0,f1,q4,j5,q6,q7,q8,q9]
         ·rcases step53 b (0) with q8|q8
          ·rcases step53 k (110) with q9|q9
           ·linarith only[h.q.he.2,ya,high.eq,high.w5,q0,q4,j5,q6,q7,q9]
           ·rcases splitGap53 h.q.hp (by decide) (52) with d10x0|d10x0
            ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,j5,q6,q7,d10x0]
            ·rcases step53 a (38) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (18) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,q0,f1,q4,j5,q6,q8,d10x0,d12x0]
              ·rcases step53 k (111) with d13x0|d13x0
               ·linarith only[h.q.hi,high.eq,q0,q4,j5,q6,d10x0,d11x0,d13x0]
               ·rcases step53 e (0) with d14x0|d14x0
                ·linarith only[h.q.hi,j5,q6,d14x0]
                ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,h.pay.floor,ut,high.eq,q0,q6,q8,d10x0,d11x0,d12x0,d13x0,d14x0]
             ·rcases step53 p (141) with d12x0|d12x0
              ·rcases step53 e (0) with d13x0|d13x0
               ·linarith only[h.q.hi,j5,q6,d13x0]
               ·rcases step53 w (188) with d14x0|d14x0
                ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,ut,ay,hg,q6,q8,q9,d10x0,d11x0,d12x0,d13x0,d14x0]
                ·rcases step53 i (0) with d15x0|d15x0
                 ·linarith only[h.pay.floor,high.eq,high.w5,q0,q4,d12x0,d13x0,d14x0,d15x0]
                 ·linarith only[h.q.he.2,j5,q6,d15x0]
              ·rcases step53 e (0) with d13x0|d13x0
               ·linarith only[h.q.hi,j5,q6,d13x0]
               ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.w5,q0,q4,q6,q8,d10x0,d11x0,d12x0,d13x0]
          ·linarith only[h.q.he.2,h.bi,j5,q6,q8]
        ·linarith only[j1,f6]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,q0,q4,f4]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,q0,q4,f4]
   ·linarith only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ie,lm,high.eq,high.w2,q0,j2]
   ·linarith only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ie,lm,high.eq,high.w2,q0,j2]
   ·linarith only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,ie,lm,high.eq,high.w2,j2]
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
theorem pay72PriceProofE6463x167tr6:EvenRules53 128 ⟨11107612636,10344408945,-9941775957,3650254108,4465253909,-7624556054,-4818956657,54113583,1522405697,8753198393,139567346,72598392,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ay,erz,az,q3,q0]
   ·rcases step53 w (0) with q1|q1
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,yn,ezr,kwz,q3,q1]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,kz,j2,q1,q2]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,j2,q2]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,q3,j2,q1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,q3,j2,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,q3,j2,q1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,q3,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,q3,j2,q1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,q3,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,q3,j2,f0,q1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,q3,j2,q1]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,q3,j2,f0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,h.pay.floor,un,ay,erz,az,q3]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,kz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q3|q3
  ·rcases h.vCases with q0|⟨q0,j2,j7,f0,g4,g9⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,hw,q0]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,q3,q0,j7,f0]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uv,yn,hg,ie,hw,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
  ·rcases step53 r (102) with q0|q0
   ·rcases splitGap53 h.q.hp (by decide) (50) with q1|q1
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q3,q1]
    ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,q3,q0,q1]
   ·rcases splitGap53 h.q.hp (by decide) (51) with q1|q1
    ·linarith only[h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,hg,q3,q0,q1]
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,hg,high.eq,q3,q1]
  ·rcases h.bucket hg with q0|⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2⟩
   ·rcases h.mains60 high.toHigh53 with ⟨q1,j1⟩|⟨q1,j1,f5,f1⟩|⟨q1,j1,f5,f1⟩|⟨q1,j1,f5,f1,g1⟩|⟨q1,j1,f5,f1,g1⟩
    ·rcases h.cash67 with q2|⟨q2,j0⟩
     ·linarith only[q1,q2]
     ·rcases h.vCases with q4|⟨q4,j3,f2,j6,g3,y1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
       ·rcases splitGap53 h.q.hp (by decide) (43) with q6|q6
        ·rcases splitGap53 h.modT (by decide) (42) with q7|q7
         ·rcases step53 p (146) with q8|q8
          ·linarith only[h.q.he.1,h.q.hv.1,un,ie,lm,high.eq,q3,q0,j0,q6,q7,q8]
          ·rcases step53 k (106) with q9|q9
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,lm,high.eq,q3,q0,j0,q5,q7,q9]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,q0,j0,q4,q6,q7,q9]
         ·rcases step53 k (106) with q8|q8
          ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,q3,q0,j0,q4,q5,q8]
          ·rcases step53 T (173) with q9|q9
           ·rcases step53 w (171) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,yn,lm,high.eq,q0,j0,q4,q8,q9,d10x0]
            ·linarith only[h.q.hc,h.bi,un,ay,lm,high.eq,high.w5,q0,j0,q4,q6,q8,q9,d10x0]
           ·rcases splitGap53 h.modT (by decide) (43) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hi,h.bi,av,ay,lm,high.eq,q0,j0,q4,q6,q8,q9,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,lm,high.eq,q0,q4,q6,q8,d10x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,high.eq,q3,q0,j0,q4,q5,q6]
       ·rcases splitGap53 h.q.hp (by decide) (43) with q6|q6
        ·rcases splitGap53 h.modT (by decide) (45) with q7|q7
         ·linarith only[h.q.hc,h.bi,un,ya,ie,high.eq,high.w5,q3,q0,j0,q4,q5,q6,q7]
         ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ya,ie,high.eq,high.w5,q3,q0,q4,q5,q6,q7]
        ·rcases step53 T (168) with q7|q7
         ·rcases step53 k (106) with q8|q8
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q0,q6,q8]
          ·rcases splitGap53 h.q.hp (by decide) (44) with q9|q9
           ·rcases step53 w (173) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.eq,q0,j0,q4,q5,q6,q7,q8,d10x0]
            ·linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,q0,j0,q4,q7,q8,q9,d10x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,q3,q0,j0,q4,q7,q9]
         ·rcases splitGap53 h.modT (by decide) (42) with q8|q8
          ·rcases h.uCases with q9|⟨q9,y2,y3,y4,y5⟩
           ·linarith only[q7,q8,q9]
           ·rcases step53 k (106) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q0,q6,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (44) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,high.eq,high.w5,q0,j0,q4,q8,q9,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,high.eq,high.w5,q3,q0,j0,q4,q8,q9,d11x0]
          ·rcases step53 p (132) with q9|q9
           ·rcases step53 a (5) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,q3,q0,j0,q5,q6,q9,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d11x0|d11x0
             ·linarith only[ay,d10x0,d11x0]
             ·rcases step53 r (88) with d12x0|d12x0
              ·linarith only[h.q.hv.1,hg,ie,high.eq,high.w5,q6,d10x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (44) with d13x0|d13x0
               ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,q3,q0,j0,q4,d12x0,d13x0]
               ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,q3,q0,q4,q8,q9,d13x0]
           ·rcases step53 k (106) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q0,q6,d10x0]
            ·rcases step53 p (134) with d11x0|d11x0
             ·rcases step53 a (5) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,q3,q0,j0,q5,q6,d11x0,d12x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d13x0|d13x0
               ·linarith only[ay,d12x0,d13x0]
               ·rcases step53 w (173) with d14x0|d14x0
                ·linarith only[h.q.hc,h.bi,h.pay.floor,un,hg,ie,high.eq,q3,j0,q4,d11x0,d12x0,d13x0,d14x0]
                ·rcases splitGap53 h.q.hp (by decide) (44) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.bi,un,ie,high.eq,high.w5,q0,j0,q4,q9,d10x0,d13x0,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,q3,q0,q4,q8,d15x0]
             ·rcases step53 w (173) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,hg,q4,q5,q6,q8,d10x0,d11x0,d12x0]
              ·rcases splitGap53 h.q.hp (by decide) (44) with d13x0|d13x0
               ·linarith only[h.q.hc,h.bi,un,ay,ie,high.eq,high.w5,q0,j0,q4,d10x0,d11x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,q3,q0,q4,q8,d11x0,d13x0]
      ·linarith only[q1,g3]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,lm,high.eq,high.w2,q3,q0,j1,f5,f1]
    ·rcases h.vCases with q2|⟨q2,j0,j8,j9,f8,g0⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,j3⟩|q4|⟨q4,j3,f2,j6⟩|⟨q4,j3,f2,j6⟩
      ·linarith only[q1,q4]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,yn,lm,high.eq,q3,q0,j1,f1,q2,q4]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q3,q0,j1,q2,j3,f2,j6]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (17) with q5|q5
       ·rcases step53 r (104) with q6|q6
        ·rcases splitGap53 h.q.hp (by decide) (51) with q7|q7
         ·rcases step53 b (0) with q8|q8
          ·rcases step53 i (0) with q9|q9
           ·rcases step53 a (31) with d10x0|d10x0
            ·rcases step53 r (102) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (14) with d12x0|d12x0
              ·rcases splitGap53 h.q.hp (by decide) (50) with d13x0|d13x0
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (13) with d14x0|d14x0
                ·rcases step53 k (109) with d15x0|d15x0
                 ·rcases splitGap53 h.q.hp (by decide) (48) with d16x0|d16x0
                  ·rcases step53 a (20) with d17x0|d17x0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (9) with d18x0|d18x0
                    ·rcases splitGap53 h.q.hp (by decide) (47) with d19x0|d19x0
                     ·rcases step53 k (108) with d20x0|d20x0
                      ·linarith only[h.q.hc,h.pay.pole.1,un,ay,high.eq,high.w5,q3,q0,j1,q2,j6,q8,q9,d20x0]
                      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ay,high.eq,high.w5,q0,q2,j6,q8,d19x0,d20x0]
                     ·linarith only[h.q.hi,ay,high.eq,q3,q0,j1,q2,d15x0,d18x0,d19x0]
                    ·rcases step53 r (96) with d19x0|d19x0
                     ·linarith only[ya,hg,high.eq,high.w5,j1,q2,q9,d18x0,d19x0]
                     ·linarith only[high.eq,q3,q0,d15x0,d17x0,d19x0]
                   ·rcases step53 p (244) with d18x0|d18x0
                    ·linarith only[h.q.he.2,high.eq,high.w5,q3,q0,q2,j6,q9,d16x0,d18x0]
                    ·linarith only[h.q.hc,h.pay.pole.1,un,ay,high.eq,high.w5,q3,q0,q2,q8,q9,d16x0,d17x0,d18x0]
                  ·linarith only[high.w5,q3,q0,j1,q2,q9,d15x0,d16x0]
                 ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,high.eq,high.w5,q0,j1,q2,j6,q8,d14x0,d15x0]
                ·rcases step53 k (109) with d15x0|d15x0
                 ·linarith only[ya,high.eq,high.w5,q3,q0,j1,q2,q9,d14x0,d15x0]
                 ·rcases step53 p (196) with d16x0|d16x0
                  ·linarith only[h.q.he.2,high.eq,high.w5,q0,q2,j6,q9,d13x0,d15x0,d16x0]
                  ·rcases step53 w (183) with d17x0|d17x0
                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ya,hg,high.eq,q2,j6,q8,d14x0,d15x0,d17x0]
                   ·linarith only[h.q.he.2,high.w5,q0,q9,d13x0,d17x0]
               ·linarith only[h.q.hi,j1,q2,d11x0,d13x0]
              ·rcases step53 p (181) with d13x0|d13x0
               ·rcases splitGap53 h.q.hp (by decide) (50) with d14x0|d14x0
                ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,q9,d12x0,d14x0]
                ·linarith only[h.q.hi,j1,q2,d11x0,d14x0]
               ·rcases splitGap53 h.q.hp (by decide) (50) with d14x0|d14x0
                ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,q9,d12x0,d14x0]
                ·linarith only[h.q.hi,j1,q2,d11x0,d14x0]
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,ay,high.eq,q3,q0,q2,j6,q8,d10x0,d11x0]
            ·linarith only[h.q.he.2,hg,high.eq,high.w5,q7,q9,d10x0]
           ·linarith only[h.q.he.2,j1,q2,q9]
          ·linarith only[h.q.he.2,h.bi,j1,q2,q8]
         ·linarith only[h.q.hi,j1,q2,q6,q7]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q3,q0,q2,j6,q5,q6]
       ·rcases step53 b (0) with q6|q6
        ·rcases step53 p (132) with q7|q7
         ·rcases step53 k (110) with q8|q8
          ·linarith only[h.q.he.2,ya,high.eq,high.w5,q3,q0,j1,q2,q5,q8]
          ·rcases splitGap53 h.q.hp (by decide) (52) with q9|q9
           ·linarith only[h.q.he.2,high.eq,high.w5,q0,j1,q2,j6,q7,q8,q9]
           ·rcases step53 i (0) with d10x0|d10x0
            ·linarith only[h.pay.floor,high.eq,high.w5,q3,q0,j1,q2,q7,q8,d10x0]
            ·linarith only[h.q.he.2,j1,q2,d10x0]
         ·rcases step53 k (110) with q8|q8
          ·linarith only[h.q.he.2,ya,high.eq,high.w5,q3,q0,j1,q2,q5,q8]
          ·rcases splitGap53 h.q.hp (by decide) (52) with q9|q9
           ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,j1,q2,q5,q9]
           ·rcases step53 a (38) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,q3,q0,j1,q2,q6,q9,d10x0]
            ·rcases step53 p (141) with d11x0|d11x0
             ·rcases step53 e (0) with d12x0|d12x0
              ·linarith only[h.q.hi,j1,q2,d12x0]
              ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,un,ay,high.eq,high.w5,q0,q2,q6,q8,q9,d11x0,d12x0]
             ·rcases step53 e (0) with d12x0|d12x0
              ·linarith only[h.q.hi,j1,q2,d12x0]
              ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ay,high.w5,q0,q2,q6,q8,q9,d10x0,d11x0,d12x0]
        ·linarith only[h.q.he.2,h.bi,j1,q2,q6]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,f5,q2,j0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,q3,q0,f1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,q3,q0,f1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,high.eq,high.w2,q0,j2]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,high.eq,high.w2,q0,j2]
   ·linarith only[h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,ie,lm,high.eq,high.w2,j2]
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
theorem pay72PriceProofE6463x289tr2:EvenRules53 64 ⟨29390421146,19190668623,-39999997000,9725053443,21826077528,40000000000,-19665364903,0,7779599235,40000000120,1082742658,1727459808,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.so,h.pay.pos,ezr,q3,q0]
   ·rcases step53 k (-1) with q1|q1
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,ut,erz,q1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.bi,h.pay.pos,h.pay.pole.1,ut,ezr,erz,q3,q1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,kz,q3,j2,j7]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,kz,q3,j2,j7]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,kz,q3,j2,j7]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,q3,j2,j7,f0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,q3,j2,j7,f0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,h.pay.floor,ut,az,hz.hw,q3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.hK,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,ur,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
  ·rcases splitGap53 h.q.hp (by decide) (25) with q0|q0
   ·linarith only[h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,ie,la,high.eq,q3,q0]
   ·rcases h.highCash64 high.toHigh53 with ⟨q1,j1⟩|q1|⟨q1,j1,f5,f1⟩|⟨q1,j1,f5,f1⟩
    ·rcases h.uCases with q2|⟨q2,j0,j8,j9,f8⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·linarith only[q1,q2,q4]
      ·rcases step53 k (38) with q5|q5
       ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,cm,hg,ie,q0,q4,q5]
       ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pos,un,cm,hg,ie,q3,q0,q4,q5]
     ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,um,cm,hg,ie,high.eq,q3,q1,j8]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·rcases step53 k (38) with q4|q4
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,hg,ie,q0,q4]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,hg,ie,q3,q0,q4]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,ie,hw,high.eq,q3,q2,j0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q3,q2]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q3,q2]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
     ·linarith only[ay,j1,q2]
     ·rcases step53 r (52) with q4|q4
      ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,q3,q0,j1,q4]
      ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,q3,q4]
    ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,cm,hg,ie,high.eq,q3,f5]
  ·rcases h.bucket hg with q0|⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2⟩
   ·rcases h.mains60 high.toHigh53 with ⟨q1,j1⟩|⟨q1,j1,f5,f1⟩|⟨q1,j1,f5,f1⟩|⟨q1,j1,f5,f1,g1⟩|⟨q1,j1,f5,f1,g1⟩
    ·rcases h.cash67 with q2|⟨q2,j0⟩
     ·linarith only[q1,q2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·rcases step53 k (53) with q5|q5
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,q3,q0,j0,q4,q5]
       ·rcases splitGap53 h.modT (by decide) (22) with q6|q6
        ·rcases step53 p (58) with q7|q7
         ·linarith only[h.q.he.1,h.q.hi,un,ay,lm,high.eq,q0,j0,q4,q5,q6,q7]
         ·rcases step53 T (87) with q8|q8
          ·rcases step53 p (62) with q9|q9
           ·linarith only[h.q.he.1,h.q.hi,un,ay,lm,high.eq,q0,j0,q4,q5,q8,q9]
           ·rcases splitGap53 h.modT (by decide) (21) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,lm,high.eq,q0,j0,q4,q5,d10x0]
            ·linarith only[un,q8,d10x0]
          ·rcases step53 w (86) with q9|q9
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ie,lm,high.eq,q0,j0,q5,q6,q9]
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,lm,high.eq,q0,j0,q4,q5,q6,q9]
        ·rcases step53 p (53) with q7|q7
         ·rcases step53 r (44) with q8|q8
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,lm,high.eq,q0,q5,q6,q7,q8]
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,q3,q0,j0,q4,q7,q8]
         ·rcases step53 a (2) with q8|q8
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
           ·rcases splitGap53 h.q.hp (by decide) (21) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,un,hg,ie,high.eq,high.w2,j0,q5,q7,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,ie,high.eq,q3,q0,j0,q9,d10x0]
           ·rcases step53 w (86) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ya,hg,ie,high.eq,q5,q6,q9,d10x0]
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,q0,q8,d10x0]
          ·rcases step53 r (44) with q9|q9
           ·linarith only[h.q.hc,h.q.hv.1,h.bi,un,hg,ie,lm,high.eq,j0,q5,q7,q8,q9]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,ie,high.eq,q3,q0,j0,q4,q9]
      ·rcases splitGap53 h.q.hp (by decide) (22) with q5|q5
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ya,ie,lm,high.w5,q3,q0,j0,q4,q5]
       ·rcases step53 p (47) with q6|q6
        ·rcases step53 a (6) with q7|q7
         ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,q3,q0,j0,q5,q6,q7]
         ·rcases step53 T (83) with q8|q8
          ·linarith only[h.q.hv.1,h.pay.floor,un,ie,high.eq,high.w5,q3,q0,j0,q6,q7,q8]
          ·rcases h.uCases with q9|⟨q9,y2,y3,y4,y5⟩
           ·rcases step53 k (53) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q0,q5,d10x0]
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,high.w5,q0,j0,q6,q8,d10x0]
           ·rcases step53 k (53) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q0,q5,d10x0]
            ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,ie,high.eq,high.w5,q3,q0,j0,q6,q9,d10x0]
        ·rcases step53 k (53) with q7|q7
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q0,q5,q7]
         ·rcases splitGap53 h.modT (by decide) (21) with q8|q8
          ·rcases step53 p (48) with q9|q9
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d10x0|d10x0
            ·linarith only[h.q.he.1,h.pay.floor,un,ay,high.eq,high.w5,q0,j0,q7,q8,q9,d10x0]
            ·rcases step53 T (83) with d11x0|d11x0
             ·linarith only[h.q.he.1,h.q.hv.1,un,ie,high.eq,high.w5,q3,q0,j0,q7,q9,d11x0]
             ·rcases h.uCases with d12x0|⟨d12x0,d12x1,d12x2,d12x3,d12x4⟩
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ya,ie,high.eq,high.w5,q0,q6,q7,d10x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,high.eq,high.w5,q0,j0,q6,q7,q8,d12x0]
           ·rcases step53 r (47) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (23) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ie,high.eq,high.w5,q0,j0,q7,q8,d11x0]
             ·linarith only[h.q.he.1,d10x0,d11x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,high.eq,q3,q0,j0,q8,d10x0,d11x0]
             ·rcases step53 T (83) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ie,high.eq,high.w5,q3,q0,j0,q7,d12x0]
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ya,ie,high.w5,q0,j0,q7,q9,d10x0,d11x0,d12x0]
          ·rcases step53 w (88) with q9|q9
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ie,high.eq,q0,q5,q7,q8,q9]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,high.w5,q0,q7,q8,q9]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
     ·rcases step53 r (42) with q4|q4
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,j1,q4]
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,high.eq,q3,q0,j1,f5,f1,q2,q4]
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,j3⟩|q4|⟨q4,j3,f2,j6⟩|⟨q4,j3,f2,j6⟩
      ·linarith only[q1,q4]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ie,high.eq,q3,q0,f1,q2,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·linarith only[ay,j3,q5]
       ·rcases step53 p (189) with q6|q6
        ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,ut,ie,high.eq,q3,q0,j1,q2,j6,q6]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ya,ie,high.eq,q3,q0,j1,q5,q6]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ie,high.eq,q3,q0,j1,f5,q2,j6]
    ·rcases h.vCases with q2|⟨q2,j0,j8,j9,f8,g0⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,j3⟩|q4|⟨q4,j3,f2,j6⟩|⟨q4,j3,f2,j6⟩
      ·linarith only[q1,q4]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,lm,high.eq,q3,q0,j1,f1,q2,q4]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,high.eq,q3,q0,j1,q2,j3,f2,j6]
      ·rcases step53 a (18) with q5|q5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with q6|q6
        ·rcases splitGap53 h.q.hp (by decide) (25) with q7|q7
         ·rcases step53 a (14) with q8|q8
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with q9|q9
           ·rcases splitGap53 h.q.hp (by decide) (24) with d10x0|d10x0
            ·rcases step53 k (54) with d11x0|d11x0
             ·rcases step53 b (0) with d12x0|d12x0
              ·rcases step53 i (0) with d13x0|d13x0
               ·rcases step53 a (7) with d14x0|d14x0
                ·rcases step53 r (46) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,high.eq,high.w5,q3,q0,j1,q2,j6,d12x0,d15x0]
                 ·linarith only[high.eq,q3,q0,d11x0,d14x0,d15x0]
                ·linarith only[high.eq,high.w5,q3,q0,j1,q2,d11x0,d13x0,d14x0]
               ·linarith only[h.q.he.2,j1,q2,d13x0]
              ·linarith only[h.q.he.2,h.bi,j1,q2,d12x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,high.eq,high.w5,q0,j1,q2,j6,d10x0,d11x0]
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q3,q0,j1,q2,j6,q9,d10x0]
           ·rcases step53 r (50) with d10x0|d10x0
            ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,j1,q2,q9,d10x0]
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,high.eq,q3,q0,q2,j6,q7,q8,d10x0]
          ·rcases step53 k (54) with q9|q9
           ·linarith only[h.q.he.2,high.eq,high.w5,q3,q0,j1,q2,q8,q9]
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 i (0) with d11x0|d11x0
             ·rcases step53 p (74) with d12x0|d12x0
              ·linarith only[h.q.he.2,high.eq,high.w5,q0,q2,j6,q7,q9,d11x0,d12x0]
              ·linarith only[h.q.hc,h.pay.pole.1,ut,hg,high.eq,high.w5,q3,q2,q7,q8,d10x0,d11x0,d12x0]
             ·linarith only[h.q.he.2,j1,q2,d11x0]
            ·linarith only[h.q.he.2,h.bi,j1,q2,d10x0]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q3,q0,j1,q2,j6,q6,q7]
        ·rcases step53 w (93) with q7|q7
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ya,hg,high.eq,q3,j1,q2,j6,q6,q7]
         ·linarith only[h.q.he.2,high.eq,high.w5,q0,j1,q2,q5,q7]
       ·rcases step53 p (52) with q6|q6
        ·rcases step53 e (0) with q7|q7
         ·linarith only[h.q.hi,j1,q2,q7]
         ·rcases step53 b (0) with q8|q8
          ·rcases step53 i (0) with q9|q9
           ·linarith only[h.pay.floor,high.eq,high.w5,q3,q0,q5,q6,q7,q9]
           ·linarith only[h.q.he.2,j1,q2,q9]
          ·linarith only[h.q.he.2,h.bi,j1,q2,q8]
        ·rcases step53 e (0) with q7|q7
         ·linarith only[h.q.hi,j1,q2,q7]
         ·rcases step53 b (0) with q8|q8
          ·rcases step53 i (0) with q9|q9
           ·rcases step53 p (54) with d10x0|d10x0
            ·linarith only[h.pay.floor,high.eq,high.w5,q3,q0,q5,q7,q9,d10x0]
            ·rcases step53 k (55) with d11x0|d11x0
             ·linarith only[high.eq,high.w5,q3,q0,q5,q7,q9,d11x0]
             ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,ut,high.eq,high.w5,q0,q2,q5,q7,q8,q9,d11x0]
           ·linarith only[h.q.he.2,j1,q2,q9]
          ·linarith only[h.q.he.2,h.bi,j1,q2,q8]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,f5,q2,j0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ie,lm,high.eq,high.w5,q3,q0,f1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ie,lm,high.eq,high.w5,q3,q0,f1]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,ie,lm,la,high.eq,q0,j2]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,ie,lm,la,high.eq,q0,j2]
   ·linarith only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,ie,lm,high.eq,high.w2,j2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem UnitE512new69:EvenRules53 512 ⟨200002000,195814980,-260045952,68935919,84598156,-33654444,-90825871,0,28127667,2000,2791547,2854896,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,kz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have t0:=h.q.he.2;have t2:=h.q.hv.2;have t3:=h.q.hc;have t5:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q3|q3
  ·rcases h.vCases with q0|⟨q0,j2,j7,f0,g4,g9⟩
   ·rcases step53 k (0) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.so,h.pay.pos,h.pay.pole.1,re,un,ue,hg,hw,q0,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,hw,q0,q1]
   ·rcases splitMultiple53 hb0 (by decide) (0) with q1|q1
    ·rcases step53 w (-1) with q2|q2
     ·rcases step53 k (1) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,hg,q0,j7,f0,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,hg,q0,j7,q2,q4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,q0,q1,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,q3,q0,q1]
  ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
   ·rcases splitMultiple53 hb0 (by decide) (0) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,uv,hg,q3,q0,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,un,uv,av,rb,hg,hw,q0,q1]
   ·rcases step53 k (3) with q1|q1
    ·rcases h.vCases with q2|⟨q2,j0,j8,j9,f8,g0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,hw,q3,q2]
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,hg,q3,q2,j9,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,q1,q2,q4]
    ·rcases splitGap53 h.q.hp (by decide) (1) with q2|q2
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,uv,av,hg,q1,q2,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,un,uv,av,rb,hg,hw,q2,q4]
     ·rcases step53 k (4) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,hw,q2,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,hg,hw,q4]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q3|⟨q3,j4,f9,f3,g5,y6⟩
  ·rcases splitGap53 h.q.hp (by decide) (170) with q0|q0
   ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q0,q1]
    ·rcases h.mains60 high.toHigh53 with ⟨q2,j0⟩|⟨q2,j0,j8,j9⟩|⟨q2,j0,j8,j9⟩|⟨q2,j0,j8,j9,f8⟩|⟨q2,j0,j8,j9,f8⟩
     ·rcases h.cash67 with q4|⟨q4,j3⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q2,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,cm,hg,high.eq,high.w2,q0,q1,j3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,cm,high.eq,high.w2,q0,q1,j0,j9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,hg,lm,q3,q0,j0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,q0,j0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,q0,j0]
   ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q2,j0⟩|q2|⟨q2,j0,j8,j9⟩|⟨q2,j0,j8,j9⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,av,hg,high.eq,q2,q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,um,ie,lm,high.eq,high.w5,q3,q0,q1,j0,q4,q5]
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,un,hg,la,high.eq,q3,q4,q5]
       ·rcases h.cash67 with q6|⟨q6,f6⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q2,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.floor,un,ie,lm,high.eq,high.w5,q3,q0,q1,q5,f6]
     ·rcases step53 k (341) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,la,high.eq,q3,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q1,q4,q5]
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,high.eq,q3,q1,q2,q4,q5]
       ·rcases h.mains60 high.toHigh53 with ⟨q6,f6⟩|⟨q6,f6,g6,g7⟩|⟨q6,f6,g6,g7⟩|⟨q6,f6,g6,g7,y0⟩|⟨q6,f6,g6,g7,y0⟩
        ·rcases h.cash67 with q7|⟨q7,y7⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q6,q7]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,high.eq,q3,q0,q1,q2,q5,y7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q0,q1,q2,q5,f6,g7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,high.eq,q3,q0,q1,q2,f6,g6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,high.eq,q0,q1,q2,f6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,high.eq,q0,q1,q2,f6]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j0,q4]
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,high.eq,q3,j0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.eq,q1,j0,j8,j9,q5]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,j3⟩|⟨q4,j3,f2,j6⟩|⟨q4,j3,f2,j6⟩|⟨q4,j3,f2,j6,g3⟩|⟨q4,j3,f2,j6,g3⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q2,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j0,q5]
       ·rcases step53 w (683) with q6|q6
        ·rcases step53 k (341) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,q0,j8,q6,q7]
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,hg,high.eq,j8,q6,q7,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,high.eq,q3,j0,j9,f2,q6,q8]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,hg,high.eq,j8,q7]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q1,j9,j3,f2,q6,q7]
      ·rcases step53 a (2) with q5|q5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j0,q6]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,j8,q5,q7]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q0,q1,j9,j3,q5,q7]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,hg,high.eq,j8,j3,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,h.pay.floor,un,high.eq,high.w5,q3,q1,j9,j3,q6]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j0,q5]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,j3,j6,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,q3,q1,j6,q6]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j0,q5]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,j3,j6,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,q3,q1,j6,q6]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lm,la,high.eq,q3,q1,j1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lm,la,high.eq,q3,q1,j1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,lm,la,high.eq,high.w2,q3,j1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,high.eq,q3,j4,q0]
   ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q2,j0⟩|⟨q2,j0,j8,j9⟩|⟨q2,j0,j8,j9⟩|⟨q2,j0,j8,j9,f8⟩|⟨q2,j0,j8,j9,f8⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[g5,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,q3,j4,q0,q1,j9]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q3,j4,j8]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q3,j4,j0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q3,j4,j0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,high.eq,high.w2,q3,j4,q1,j1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,high.eq,high.w2,q3,j4,q1,j1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,high.eq,high.w2,q3,j4,j1]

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
theorem pay71PriceProofE6463x253p0r0:EvenRules53 64 ⟨3000,3000,-19999997000,-8965517041,20000000200,20000000000,-8965517241,4991263100,6896551724,20000000120,2686476449,2234468648,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,ut,yn,ezr,q3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.pay.floor,um,ut,ay,rb,az,hz.hw,q3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.pay.pos,h.pay.pole.1,ut,uv,yn,kz,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,ut,yn,hg,ie,q3]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.pay.pole.1,h.pay.floor,ut,av,yn,rb,hg,ie,hw,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨q3,j4⟩|⟨q3,j4,f9,f3⟩|⟨q3,j4,f9,f3⟩|⟨q3,j4,f9,f3,g5⟩|⟨q3,j4,f9,f3,g5⟩
  ·rcases h.uCases with q0|⟨q0,j2,j7,f0,g4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·linarith only[q3,q0,q1]
    ·rcases h.cash67 with q2|⟨q2,j0⟩
     ·linarith only[q3,q2]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
      ·rcases step53 w (85) with q5|q5
       ·rcases step53 k (43) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q4,q7]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.w5,q5,q6,q7]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith only[h.q.he.2,h.q.ha,hg,high.eq,q4,q6,q7]
         ·linarith only[h.q.hi,h.q.ha,un,av,yn,cm,hg,high.eq,q1,j0,q4,q5,q7]
       ·rcases h.bucket hg with q6|⟨q6,f6⟩|⟨q6,f6⟩|⟨q6,f6⟩
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,q4,q5,q7]
         ·linarith only[h.q.hc,h.q.hv.1,un,yn,ie,lm,high.eq,q1,j0,q4,q5,q6,q7]
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q4,q6]
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q4,q6]
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q4,q6]
      ·rcases h.bucket hg with q5|⟨q5,j5⟩|⟨q5,j5⟩|⟨q5,j5⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith only[h.q.hc,h.q.he.1,h.b0,h.so,h.pay.pos,un,av,yn,ya,hg,ie,high.eq,q1,q6]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,un,ay,ie,lm,high.eq,high.w5,q1,j0,q5,q6]
       ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,un,yn,ie,lm,high.eq,high.w2,q1,j0,q5,j5]
       ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,un,yn,ie,lm,high.eq,high.w2,q1,j0,q5,j5]
       ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,un,yn,cm,ie,lm,high.eq,high.w2,q1,j0,j5]
   ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
    ·linarith only[h.q.he.1,h.b0,h.so,h.pay.pos,um,uv,ay,cm,hg,ie,high.eq,q3,j7,q1]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·rcases h.cash67 with q4|⟨q4,j3⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hc,h.q.he.1,uv,ay,ie,lm,high.eq,high.w5,q3,q0,q1,q2,j3]
     ·linarith only[h.q.he.1,h.pay.pos,um,uv,ay,ie,lm,high.eq,q3,j4,j7,q2,j0]
     ·linarith only[h.q.he.1,h.pay.pos,um,uv,ay,ie,lm,high.eq,q3,j4,j7,q2,j0]
     ·linarith only[h.q.he.1,h.pay.pos,um,uv,ay,cm,ie,lm,high.eq,q3,j4,j7,j0]
  ·rcases splitGap53 h.q.hp (by decide) (21) with q0|q0
   ·rcases step53 r (42) with q1|q1
    ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,j4,q1]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·rcases h.vCases with q4|⟨q4,j3,f2,j6,g3,y1⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q0,q5]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,yn,high.eq,j4,f3,q0,q1,q2,q5]
      ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q0,q4,j3]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q0,q2]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q0,q2]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q0,q2]
   ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q2,j0⟩|q2|⟨q2,j0,j8,j9⟩|⟨q2,j0,j8,j9⟩
     ·linarith only[q3,q2]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (25) with q5|q5
       ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,ie,high.eq,q4,q5]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.pos,h.pay.pole.1,ut,yn,ie,high.eq,q1,q2,q4,q5]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pole.1,ut,yn,ie,high.eq,f3,q0,q1,q2,q4]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·linarith only[ay,j0,q4]
      ·rcases step53 k (44) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,hg,ie,high.eq,j0,q4,q6]
        ·linarith only[high.eq,j4,q0,q1,q5,q6]
       ·rcases splitGap53 h.q.hp (by decide) (22) with q6|q6
        ·rcases step53 a (2) with q7|q7
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·linarith only[h.q.he.2,hg,high.eq,j0,q5,q6,q8]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pole.1,ut,ie,high.eq,q0,q1,j9,q4,q7,q8]
         ·rcases h.vCases with q8|⟨q8,g8,o1,o2,o3,o4⟩
          ·rcases step53 r (44) with q9|q9
           ·linarith only[hg,high.eq,j4,q0,q7,q9]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d10x0|d10x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.he.2,hg,high.eq,q5,q6,q7,d11x0]
             ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,ay,high.eq,q1,j9,q6,q9,d10x0,d11x0]
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.he.2,hg,high.eq,q5,q6,q7,d11x0]
             ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,high.eq,j4,q1,j9,q6,q9,d10x0,d11x0]
          ·linarith only[q7,g8]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith only[h.q.hc,h.q.hv.1,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,hg,ie,high.eq,j0,q4,q5,q7]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,ay,ie,high.eq,j4,q1,j9,q6,q7]
     ·rcases h.vCases with q4|⟨q4,j3,f2,j6,g3,y1⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,ay,hg,high.eq,j8,q5]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.pay.pole.1,ut,ay,high.eq,j4,q0,q1,j9,q4,q5]
      ·linarith only[j0,j3]
    ·linarith only[h.q.he.1,h.pay.pos,h.pay.pole.1,ut,av,yn,ie,high.eq,high.w2,j4,f3,q1,j1]
    ·rcases step53 k (129) with q2|q2
     ·rcases splitMultiple53 hb0 (by decide) (8) with q4|q4
      ·linarith only[h.q.he.1,h.pay.pos,h.pay.pole.1,ut,av,yn,ie,high.eq,high.w2,j4,q1,j1,q4]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,high.eq,high.w5,j4,q1,q2,q4]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,yn,ay,ie,high.eq,f3,q1,j1,q2]
    ·linarith only[h.q.he.1,h.pay.pos,h.pay.pole.1,ut,av,yn,cm,ie,high.eq,high.w2,j4,f3,j1]
  ·rcases h.vCases with q0|⟨q0,j2,j7,f0,g4,g9⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
    ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,ay,cm,hg,high.eq,j4,f9,q1]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,j3⟩|q4|⟨q4,j3,f2,j6⟩|⟨q4,j3,f2,j6⟩
      ·linarith only[q3,q4]
      ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,yn,lm,high.eq,j4,f3,q0,q1,q2,q4]
      ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,ay,high.eq,j4,q0,q1,q2,j3,f2,j6]
      ·rcases step53 i (0) with q5|q5
       ·rcases step53 a (18) with q6|q6
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with q7|q7
         ·rcases splitGap53 h.q.hp (by decide) (25) with q8|q8
          ·linarith only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,j4,q0,q1,q2,j6,q5,q8]
          ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,j4,q0,q1,q2,j6,q7,q8]
         ·rcases step53 w (93) with q8|q8
          ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,ya,hg,high.eq,q0,q1,j6,q5,q7,q8]
          ·linarith only[high.eq,high.w5,j4,q0,q2,q5,q6,q8]
        ·rcases step53 p (52) with q7|q7
         ·linarith only[h.pay.floor,high.eq,high.w5,j4,q0,q1,q2,q5,q6,q7]
         ·rcases step53 k (55) with q8|q8
          ·linarith only[high.eq,high.w5,j4,q0,q1,q2,q5,q6,q8]
          ·rcases step53 a (19) with q9|q9
           ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w5,q0,q2,j6,q5,q8,q9]
           ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w5,j4,q0,q2,q5,q8,q9]
       ·linarith only[h.q.he.2,j4,q0,q5]
     ·linarith only[h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,ut,yn,lm,high.eq,j4,f3,q0,q2,j0]
     ·linarith only[h.q.hi,h.q.ha,h.pay.pos,h.pay.pole.1,ut,yn,lm,high.eq,j4,f3,q0,q2,j0]
     ·linarith only[h.q.hi,h.pay.pos,h.pay.pole.1,ut,yn,ya,cm,lm,high.eq,j4,f3,q0,j0]
   ·linarith only[h.q.he.2,h.q.hi,high.w2,f9,q0,j2]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q0|q0
   ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,j4,q0]
   ·rcases step53 k (43) with q1|q1
    ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
     ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,j4,q1,q2]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,lm,high.w5,q0,q1,q2]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith only[h.q.he.1,ay,hg,high.eq,j4,q1,q4,q5]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,ay,ie,lm,high.eq,f3,q2,q4,q5]
      ·rcases splitGap53 h.q.hp (by decide) (22) with q5|q5
       ·rcases step53 r (44) with q6|q6
        ·linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,q4,q6]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith only[hg,high.eq,j4,q1,q5,q7]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,ay,high.eq,high.w5,f3,q2,q5,q6,q7]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,hg,ie,high.eq,j4,f3,q6]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,f3,q2,q5,q6]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,f3,q0,q2,j0]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,f3,q0,q2,j0]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ya,cm,ie,lm,high.eq,f3,q0,j0]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q0|q0
   ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,j4,q0]
   ·rcases step53 k (43) with q1|q1
    ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
     ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,j4,q1,q2]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,lm,high.w5,q0,q1,q2]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith only[h.q.he.1,ay,hg,high.eq,j4,q1,q4,q5]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,ay,ie,lm,high.eq,f3,q2,q4,q5]
      ·rcases splitGap53 h.q.hp (by decide) (22) with q5|q5
       ·rcases step53 r (44) with q6|q6
        ·linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,q4,q6]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith only[hg,high.eq,j4,q1,q5,q7]
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,ut,ay,high.eq,high.w5,f3,q2,q5,q6,q7]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,hg,ie,high.eq,j4,f3,q6]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,f3,q2,q5,q6]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,f3,q0,q2,j0]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,f3,q0,q2,j0]
     ·linarith only[h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ya,cm,ie,lm,high.eq,f3,q0,j0]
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
theorem pay72PriceProofE6463x494tr1:EvenRules53 256 ⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,av,ay,ez,ezr,az,q3,q0,q1]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ez,ezr,erz,q3,q1]
   ·rcases step53 r (0) with q1|q1
    ·rcases step53 k (-1) with q2|q2
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,q3,j2,q2]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,re,un,yn,ezr,q3,q1,q2]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,q3,j2,q1,q2]
     ·rcases step53 e (0) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
       ·linarith only[q1,q4,q5]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,q3,j2,q4,q5]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,q3,q1,q2,q4]
   ·rcases step53 k (0) with q1|q1
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,q3,j2,j7,q1]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,q3,j2,j7,q1]
   ·rcases step53 k (0) with q1|q1
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,q3,j2,j7,q1]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,q3,j2,j7,q1]
   ·rcases step53 k (0) with q1|q1
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,q3,j2,j7,q1]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,q3,j2,j7,q1]
   ·rcases step53 k (0) with q1|q1
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,q3,j2,j7,q1]
    ·linarith only[h.q.hc,h.bi,h.so,h.pay.pole.1,ut,ay,ez,erz,q3,j2,j7,f0,q1]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,q3,j2,j7,f0]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,um,ut,ay,rb,ez,az,hz.hw,q3]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,ez,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
  ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,ut,uk,yn,hg,ie,q3]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,yn,hg,ie,hw,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨q3,j4⟩|⟨q3,j4,f9,f3⟩|⟨q3,j4,f9,f3⟩|⟨q3,j4,f9,f3,g5⟩|⟨q3,j4,f9,f3,g5⟩
  ·rcases h.uCases with q0|⟨q0,j2,j7,f0,g4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·linarith only[q3,q0,q1]
    ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,yn,cm,hg,ie,la,high.eq,q1,q2]
     ·rcases h.bucket hg with q4|⟨q4,j3⟩|⟨q4,j3⟩|⟨q4,j3⟩
      ·rcases h.cash67 with q5|⟨q5,j5⟩
       ·linarith only[q3,q5]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,lm,high.eq,high.w5,q1,q2,q4,j5]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,un,yn,ay,ie,lm,la,high.eq,q1,q4,j3]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,un,yn,ay,ie,lm,la,high.eq,q1,q4,j3]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,yn,cm,ie,lm,la,high.eq,q1,j3]
   ·rcases h.cash67 with q1|⟨q1,j1⟩
    ·linarith only[q3,q1]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q2|q2
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,j7,q2]
     ·rcases h.bucket hg with q4|⟨q4,j3⟩|⟨q4,j3⟩|⟨q4,j3⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,ay,hg,ie,high.eq,q3,q0,j7,j1,q5]
       ·linarith only[h.q.hc,h.q.he.1,h.bi,uv,ay,ie,lm,high.eq,high.w5,q3,q0,j1,q4,q5]
      ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,ay,ie,lm,high.eq,q3,q0,j7,j1,q4,j3]
      ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,ay,ie,lm,high.eq,q3,q0,j7,j1,q4,j3]
      ·linarith only[h.q.hv.1,h.bi,h.so,h.pay.pos,ay,cm,ie,lm,high.eq,q3,q0,j7,j1,j3]
  ·rcases splitGap53 h.q.hp (by decide) (84) with q0|q0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q0]
   ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
    ·rcases h.vCases with q2|⟨q2,j0,j8,j9,f8,g0⟩
     ·rcases step53 k (170) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,hg,ie,la,high.eq,q5]
       ·linarith only[high.eq,j4,q0,q1,q4,q5]
      ·rcases step53 r (170) with q5|q5
       ·linarith only[h.q.ha,hg,high.eq,j4,q0,q5]
       ·rcases splitGap53 h.q.hp (by decide) (85) with q6|q6
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith only[h.q.he.2,h.q.ha,hg,high.eq,q4,q6,q7]
         ·rcases step53 p (798) with q8|q8
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,j4,f3,q1,q6,q7,q8]
          ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,high.eq,j4,f9,q1,q2,q5,q7,q8]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.bi,h.pay.pole.1,h.pay.floor,ut,yn,ie,high.eq,q1,q2,q4,q8]
          ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,f3,q1,q6,q7,q8]
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,h.pay.floor,ut,ya,ie,high.eq,q1,q2,q4,q7,q8]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,j4,f3,q1,q2,q6,q8]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,yn,hg,ie,high.eq,q2,j0,g0,q4]
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,yn,ie,high.eq,high.w2,f3,q1,q2,j0,g0,q4]
    ·linarith only[h.q.hv.2,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,ie,la,high.eq,high.w2,j4,q1,j1]
    ·rcases splitGap53 h.q.hp (by decide) (255) with q2|q2
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q1,q2]
     ·linarith only[h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,ie,high.eq,high.w2,j4,q1,j1,q2]
    ·linarith only[h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,cm,ie,la,high.eq,high.w2,j4,f9,j1]
  ·rcases h.vCases with q0|⟨q0,j2,j7,f0,g4,g9⟩
   ·rcases step53 b (0) with q1|q1
    ·rcases step53 w (341) with q2|q2
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,f9,q2,q4]
      ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.pay.pole.1,ut,yn,cm,hg,high.eq,f3,q0,q1,q2,q4]
     ·rcases h.bucket hg with q4|⟨q4,j3⟩|⟨q4,j3⟩|⟨q4,j3⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨q5,j5⟩|q5|⟨q5,j5,f7,f4⟩|⟨q5,j5,f7,f4⟩
       ·linarith only[q3,q5]
       ·linarith only[h.q.he.2,lm,high.eq,j4,q0,q2,q4,q5]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,ay,hg,high.eq,j4,f9,q6]
        ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,ay,high.eq,j4,q0,q1,q4,j5,f7,f4,q6]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
        ·linarith only[ay,j5,q6]
        ·rcases splitGap53 h.q.hp (by decide) (85) with q7|q7
         ·linarith only[h.q.he.2,hg,lm,j4,q0,j5,q7]
         ·rcases step53 k (171) with q8|q8
          ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,f9,q8,q9]
           ·linarith only[h.q.hv.1,h.q.hv.2,high.w5,j4,q4,q7,q8,q9]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q9|q9
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,ay,f9,q2,q8,q9,d10x0]
            ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,j4,q0,q1,q4,f4,q7,q9,d10x0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,ay,hg,high.eq,j4,f9,d10x0]
            ·rcases splitGap53 h.q.hp (by decide) (104) with d11x0|d11x0
             ·rcases step53 k (220) with d12x0|d12x0
              ·rcases step53 i (0) with d13x0|d13x0
               ·rcases step53 a (61) with d14x0|d14x0
                ·rcases step53 r (204) with d15x0|d15x0
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (29) with d16x0|d16x0
                  ·rcases splitGap53 h.q.hp (by decide) (101) with d17x0|d17x0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (28) with d18x0|d18x0
                    ·linarith only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,j4,q0,q1,q4,f4,d10x0,d13x0,d18x0]
                    ·linarith only[h.q.hc,h.pay.pole.1,ut,ya,high.eq,high.w5,q0,q1,q4,f4,d10x0,d13x0,d17x0,d18x0]
                   ·linarith only[h.q.hi,ay,high.eq,j4,q0,q4,d10x0,d12x0,d16x0,d17x0]
                  ·linarith only[h.q.hc,h.pay.pole.1,ut,high.eq,high.w5,j4,q0,q1,q4,f4,d10x0,d13x0,d15x0,d16x0]
                 ·linarith only[high.eq,q4,d10x0,d12x0,d14x0,d15x0]
                ·linarith only[high.eq,high.w5,j4,q0,q4,d10x0,d12x0,d13x0,d14x0]
               ·linarith only[h.q.he.2,j4,q0,d13x0]
              ·rcases step53 w (372) with d13x0|d13x0
               ·rcases step53 p (324) with d14x0|d14x0
                ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,ay,hg,high.eq,q0,q1,f4,d10x0,d12x0,d13x0,d14x0]
                ·rcases step53 a (68) with d15x0|d15x0
                 ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,ay,high.eq,high.w5,j4,q0,q1,q4,f4,d12x0,d15x0]
                 ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,hg,high.eq,q0,q1,d11x0,d12x0,d13x0,d14x0,d15x0]
               ·linarith only[h.q.he.2,high.w5,j4,q0,q4,d11x0,d13x0]
             ·rcases step53 i (0) with d12x0|d12x0
              ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w5,j4,q0,q1,q4,d10x0,d11x0,d12x0]
              ·linarith only[h.q.he.2,j4,q0,d12x0]
      ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,lm,la,high.eq,j4,q0,q1,q4,j3]
      ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,lm,la,high.eq,j4,q0,q1,q4,j3]
      ·linarith only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,lm,la,high.eq,j4,q0,q1,j3]
    ·linarith only[h.q.he.2,h.bi,j4,q0,q1]
   ·linarith only[h.q.he.2,h.q.hi,high.w2,f9,q0,j2]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q0|q0
   ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,j4,q0]
   ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
    ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ut,ay,cm,hg,ie,high.eq,j4,f3,q1]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,f3,q1,q2]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,q0,q2,j0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,q0,q2,j0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,cm,ie,lm,high.eq,q0,j0]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q0|q0
   ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,j4,q0]
   ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
    ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,ay,cm,hg,ie,high.eq,j4,f3,q1]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,f3,q1,q2]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,q0,q2,j0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,q0,q2,j0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,cm,ie,lm,high.eq,q0,j0]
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
theorem pay71PriceProofE6463x267y2r7:EvenRules53 64 ⟨29360033351,21861400136,-24320391232,9081065351,10732944430,-19814009381,-11847722608,557389189,3881435836,30000000120,335497361,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,yn,ay,ezr,erz,az,q3,q0]
   ·rcases step53 w (0) with q1|q1
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,erz,q3,q1]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,q3,j2,q1,q2]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,erz,q3,j2,q2]
   ·rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
    ·linarith only[h.q.he.2,q3,j2,j7,q1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q2|q2
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,ez,az,q3,q1,q2]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,q3,q1,q2]
   ·rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
    ·linarith only[h.q.he.2,q3,j2,j7,q1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q2|q2
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,erz,az,q3,q1,q2]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,erz,q3,q2]
   ·rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
    ·linarith only[h.q.he.2,q3,j2,j7,q1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q2|q2
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,erz,az,q3,q1,q2]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,erz,q3,q2]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·rcases step53 r (2) with q2|q2
     ·rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
      ·linarith only[h.q.he.2,q3,j2,j7,q4]
      ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,az,q3,j2,f0,q2,q4]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ay,ez,az,q3,f0,q1,q2]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,erz,j2,q1]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,ez,erz,q3,j2,j7,f0]
  ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,ut,ay,ez,erz,az,hz.hw,q3]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,yn,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,ur,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
  ·rcases step53 r (42) with q0|q0
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,q0]
   ·rcases h.vCases with q1|⟨q1,j1,f5,f1,g1,y8⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q3,q2]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,j3⟩|⟨q4,j3,f2,j6⟩|⟨q4,j3,f2,j6⟩|⟨q4,j3,f2,j6,g3⟩|⟨q4,j3,f2,j6,g3⟩
      ·rcases h.cash67 with q5|⟨q5,j5⟩
       ·linarith only[q4,q5]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,yn,cm,lm,high.eq,high.w2,q3,q2,j5]
      ·rcases h.bucket hg with q5|⟨q5,j5⟩|⟨q5,j5⟩|⟨q5,j5⟩
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,yn,high.eq,q3,q0,q1,q2,j3,f2,j6,q5]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q3,q5]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q3,q5]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q3,q5]
      ·rcases h.bucket hg with q5|⟨q5,j5⟩|⟨q5,j5⟩|⟨q5,j5⟩
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,lm,high.eq,q3,q1,q2,j3,j6,q5]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q3,q5]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q3,q5]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q3,q5]
      ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,q3,j3]
      ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,q3,j3]
    ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q3,q1,j1]
  ·rcases h.bucket hg with q0|⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (25) with q2|q2
     ·rcases step53 k (37) with q4|q4
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,un,ut,yn,hg,ie,la,high.eq,q4]
      ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,av,yn,hg,la,high.eq,q1,q2,q4]
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,j3⟩|q4|⟨q4,j3,f2,j6⟩|⟨q4,j3,f2,j6⟩
      ·rcases h.uCases with q5|⟨q5,j5,f7,f4,g2⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
        ·linarith only[q4,q5,q6]
        ·rcases step53 k (38) with q7|q7
         ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,yn,hg,ie,q2,q6,q7]
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,un,ay,ie,high.eq,q0,q1,q2,q6,q7]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,um,ay,hg,high.eq,q1,q4,f7]
      ·rcases step53 k (38) with q5|q5
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,yn,hg,ie,q2,q5]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,ie,high.eq,q0,q1,q2,q4,q5]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·linarith only[ay,j3,q5]
       ·rcases step53 r (52) with q6|q6
        ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,q1,q2,j3,q6]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,hg,q1,q5,q6]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,ay,hg,ie,high.eq,q1,f2]
    ·rcases h.vCases with q2|⟨q2,j0,j8,j9,f8,g0⟩
     ·rcases h.mains60 high.toHigh53 with ⟨q4,j3⟩|⟨q4,j3,f2,j6⟩|⟨q4,j3,f2,j6⟩|⟨q4,j3,f2,j6,g3⟩|⟨q4,j3,f2,j6,g3⟩
      ·rcases h.cash67 with q5|⟨q5,j5⟩
       ·linarith only[q4,q5]
       ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,high.w5,q0,q1,q2,j5]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q3,q0,q1,q2,j3,j6]
      ·rcases h.highCash64 high.toHigh53 with ⟨q5,j5⟩|q5|⟨q5,j5,f7,f4⟩|⟨q5,j5,f7,f4⟩
       ·linarith only[q4,q5]
       ·linarith only[h.q.hi,high.eq,q3,q0,q2,j3,f2,q5]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q3,q0,q1,q2,j3,f7,f4]
       ·rcases step53 a (18) with q6|q6
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with q7|q7
         ·rcases splitGap53 h.q.hp (by decide) (25) with q8|q8
          ·rcases step53 a (14) with q9|q9
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (24) with d11x0|d11x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·rcases step53 b (0) with d13x0|d13x0
               ·rcases step53 a (7) with d14x0|d14x0
                ·rcases step53 r (46) with d15x0|d15x0
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d16x0|d16x0
                  ·rcases splitGap53 h.q.hp (by decide) (22) with d17x0|d17x0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d18x0|d18x0
                    ·linarith only[h.q.hi,ay,high.eq,q3,q0,q1,q2,j3,d12x0,d18x0]
                    ·rcases step53 k (53) with d19x0|d19x0
                     ·linarith only[h.q.he.2,high.w5,q3,q0,q1,q2,j3,d19x0]
                     ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ya,high.eq,high.w5,q0,q2,f4,d13x0,d17x0,d18x0,d19x0]
                   ·linarith only[h.q.hi,ay,high.eq,q0,q1,q2,j3,d12x0,d16x0,d17x0]
                  ·rcases step53 p (141) with d17x0|d17x0
                   ·rcases splitGap53 h.q.hp (by decide) (22) with d18x0|d18x0
                    ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,q2,j3,d16x0,d18x0]
                    ·linarith only[h.q.hi,q2,j3,d15x0,d18x0]
                   ·rcases splitGap53 h.q.hp (by decide) (22) with d18x0|d18x0
                    ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,q2,j3,d16x0,d18x0]
                    ·linarith only[h.q.hi,q2,j3,d15x0,d18x0]
                 ·linarith only[high.eq,q0,q1,d12x0,d14x0,d15x0]
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d15x0|d15x0
                 ·linarith only[ay,d14x0,d15x0]
                 ·rcases step53 e (0) with d16x0|d16x0
                  ·linarith only[h.q.hi,q2,j3,d16x0]
                  ·rcases step53 i (0) with d17x0|d17x0
                   ·linarith only[high.eq,high.w5,q0,q1,d12x0,d14x0,d16x0,d17x0]
                   ·linarith only[h.q.he.2,q2,j3,d17x0]
               ·linarith only[h.q.he.2,h.bi,q2,j3,d13x0]
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q2,j3,f4,d11x0,d12x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q0,q1,q2,j3,f4,d10x0,d11x0]
            ·rcases step53 r (50) with d11x0|d11x0
             ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,q2,j3,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,high.eq,q0,q1,q2,f4,q8,q9,d10x0,d11x0]
           ·rcases step53 k (54) with d10x0|d10x0
            ·linarith only[h.q.he.2,high.eq,high.w5,q0,q1,q2,j3,q9,d10x0]
            ·rcases step53 p (74) with d11x0|d11x0
             ·rcases step53 a (15) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q2,f4,d10x0,d11x0,d12x0]
              ·linarith only[h.q.he.2,hg,high.eq,high.w5,q2,j3,q8,d12x0]
             ·rcases step53 b (0) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,hg,high.eq,high.w5,q2,q8,q9,d10x0,d11x0,d12x0]
              ·linarith only[h.q.he.2,h.bi,q2,j3,d12x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q0,q1,q2,j3,f4,q7,q8]
         ·rcases step53 w (93) with q8|q8
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ya,hg,high.eq,q1,q2,j3,f4,q7,q8]
          ·linarith only[h.q.he.2,high.eq,high.w5,q0,q2,j3,q6,q8]
        ·rcases step53 b (0) with q7|q7
         ·rcases step53 p (52) with q8|q8
          ·rcases step53 e (0) with q9|q9
           ·linarith only[h.q.hi,q2,j3,q9]
           ·rcases step53 i (0) with d10x0|d10x0
            ·linarith only[h.pay.floor,high.eq,high.w5,q0,q1,q6,q8,q9,d10x0]
            ·linarith only[h.q.he.2,q2,j3,d10x0]
          ·rcases step53 e (0) with q9|q9
           ·linarith only[h.q.hi,q2,j3,q9]
           ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w5,q0,q1,q2,q6,q7,q8,q9]
         ·linarith only[h.q.he.2,h.bi,q2,j3,q7]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,q0,q1,q2,j6]
      ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,q0,q1,q2,j6]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,yn,ie,high.eq,q3,q0,q1,q2,j0,g0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ie,lm,high.eq,q0,j2]
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ie,lm,high.eq,q0,j2]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,lm,high.eq,high.w2,j2]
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
theorem pay71PriceProofE6463x177y0r3:EvenRules53 256 ⟨12177338636,10879225720,-10466844132,3784341456,4755444875,-8329278540,-5073451004,106376316,1607116076,12832721950,139567346,8380782967,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩|⟨q0,j2,j7,f0⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,un,yn,ay,erz,az,q3,q0]
   ·rcases step53 w (0) with q1|q1
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,yn,erz,kz,q3,q1]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
     ·linarith only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,kz,j2,q1,q2]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,erz,q3,j2,q2]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·rcases step53 r (2) with q2|q2
     ·rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
      ·linarith only[h.q.he.2,q3,j2,j7,q4]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,az,q3,j2,q2,q4]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,az,q3,q1,q2]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,q3,j2,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·rcases step53 r (2) with q2|q2
     ·rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
      ·linarith only[h.q.he.2,q3,j2,j7,q4]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,az,q3,j2,q2,q4]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,az,q3,q1,q2]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,q3,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·rcases step53 r (2) with q2|q2
     ·rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
      ·linarith only[h.q.he.2,q3,j2,j7,q4]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,az,q3,j2,q2,q4]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,az,q3,q1,q2]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,q3,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q1|q1
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ay,erz,az,q3,j2,f0,q1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,erz,j2,q1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ay,ez,erz,q3,j2,f0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,h.pay.floor,un,ay,erz,az,q3]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,kwz,q3]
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
  rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
  ·rcases splitGap53 h.q.hp (by decide) (102) with q0|q0
   ·rcases step53 r (204) with q1|q1
    ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q3,q1]
    ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,yn,cm,hg,la,high.eq,q3,q0,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,high.eq,q3,q0,q1]
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,q3,q0,q1]
  ·rcases h.bucket hg with q0|⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2⟩
   ·rcases h.mains60 high.toHigh53 with ⟨q1,j1⟩|⟨q1,j1,f5,f1⟩|⟨q1,j1,f5,f1⟩|⟨q1,j1,f5,f1,g1⟩|⟨q1,j1,f5,f1,g1⟩
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,lm,high.eq,high.w5,q3,q0,q1,j1]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ay,ie,high.eq,high.w2,q3,q0,j1,f1]
    ·rcases h.vCases with q2|⟨q2,j0,j8,j9,f8,g0⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,j3⟩|q4|⟨q4,j3,f2,j6⟩|⟨q4,j3,f2,j6⟩
      ·linarith only[q1,q4]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,lm,high.eq,q3,q0,j1,f1,q2,q4]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q3,q0,j1,q2,j3,f2,j6]
      ·rcases splitGap53 h.q.hp (by decide) (104) with q5|q5
       ·rcases step53 a (68) with q6|q6
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (33) with q7|q7
         ·rcases splitGap53 h.q.hp (by decide) (103) with q8|q8
          ·rcases step53 k (220) with q9|q9
           ·rcases step53 a (61) with d10x0|d10x0
            ·rcases step53 r (204) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (29) with d12x0|d12x0
              ·rcases splitGap53 h.q.hp (by decide) (101) with d13x0|d13x0
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (28) with d14x0|d14x0
                ·rcases step53 k (219) with d15x0|d15x0
                 ·rcases splitGap53 h.q.hp (by decide) (99) with d16x0|d16x0
                  ·rcases step53 a (50) with d17x0|d17x0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (24) with d18x0|d18x0
                    ·rcases splitGap53 h.q.hp (by decide) (98) with d19x0|d19x0
                     ·rcases step53 k (218) with d20x0|d20x0
                      ·rcases step53 a (43) with d21x0|d21x0
                       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,q3,q0,j1,q2,j6,d21x0]
                       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,q3,q0,j1,q2,j6,d20x0,d21x0]
                      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,q0,j1,q2,j6,d19x0,d20x0]
                     ·linarith only[h.q.hi,ay,high.eq,q3,q0,j1,q2,d15x0,d18x0,d19x0]
                    ·rcases step53 r (198) with d19x0|d19x0
                     ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,j1,q2,d18x0,d19x0]
                     ·linarith only[high.eq,q3,q0,d15x0,d17x0,d19x0]
                   ·rcases step53 k (218) with d18x0|d18x0
                    ·linarith only[h.q.he.2,high.eq,high.w5,q3,q0,j1,q2,d17x0,d18x0]
                    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,q0,q2,j6,d16x0,d17x0,d18x0]
                  ·rcases step53 p (418) with d17x0|d17x0
                   ·rcases step53 b (0) with d18x0|d18x0
                    ·rcases step53 i (0) with d19x0|d19x0
                     ·linarith only[high.eq,high.w5,q3,q0,j1,q2,j6,d15x0,d17x0,d19x0]
                     ·linarith only[h.q.he.2,j1,q2,d19x0]
                    ·linarith only[h.q.he.2,h.bi,j1,q2,d18x0]
                   ·rcases step53 b (0) with d18x0|d18x0
                    ·linarith only[h.q.hc,h.pay.pole.1,un,ay,high.eq,high.w5,q3,q0,j1,q2,d15x0,d16x0,d17x0,d18x0]
                    ·linarith only[h.q.he.2,h.bi,j1,q2,d18x0]
                 ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,q0,j1,q2,j6,d14x0,d15x0]
                ·rcases step53 k (219) with d15x0|d15x0
                 ·linarith only[h.q.he.2,ya,high.eq,high.w5,q3,q0,j1,q2,d14x0,d15x0]
                 ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,q0,q2,j6,d13x0,d14x0,d15x0]
               ·linarith only[h.q.hi,ay,high.eq,q3,q0,j1,q2,q9,d12x0,d13x0]
              ·rcases step53 p (391) with d13x0|d13x0
               ·rcases splitGap53 h.q.hp (by decide) (101) with d14x0|d14x0
                ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,j1,q2,d12x0,d14x0]
                ·linarith only[h.q.hi,j1,q2,d11x0,d14x0]
               ·rcases splitGap53 h.q.hp (by decide) (101) with d14x0|d14x0
                ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,j1,q2,d12x0,d14x0]
                ·linarith only[h.q.hi,j1,q2,d11x0,d14x0]
             ·linarith only[high.eq,q3,q0,q9,d10x0,d11x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (30) with d11x0|d11x0
             ·linarith only[ay,d10x0,d11x0]
             ·rcases step53 e (0) with d12x0|d12x0
              ·linarith only[h.q.hi,j1,q2,d12x0]
              ·rcases step53 b (0) with d13x0|d13x0
               ·rcases step53 i (0) with d14x0|d14x0
                ·linarith only[high.eq,high.w5,q3,q0,q9,d10x0,d12x0,d14x0]
                ·linarith only[h.q.he.2,j1,q2,d14x0]
               ·linarith only[h.q.he.2,h.bi,j1,q2,d13x0]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,q0,j1,q2,j6,q8,q9]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q3,q0,j1,q2,j6,q7,q8]
         ·rcases step53 r (208) with q8|q8
          ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,j1,q2,q7,q8]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q0,q2,j6,q5,q6,q7,q8]
        ·rcases step53 k (220) with q7|q7
         ·linarith only[h.q.he.2,high.eq,high.w5,q3,q0,j1,q2,q6,q7]
         ·rcases step53 p (324) with q8|q8
          ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,q0,q2,j6,q5,q7,q8]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,hg,high.eq,high.w5,q2,q5,q6,q7,q8]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (35) with q6|q6
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q3,q0,j1,q2,j6,q5,q6]
        ·rcases step53 p (314) with q7|q7
         ·rcases step53 w (373) with q8|q8
          ·linarith only[h.q.he.2,hg,high.eq,q3,j1,q2,j6,q5,q7,q8]
          ·rcases splitGap53 h.q.hp (by decide) (105) with q9|q9
           ·rcases step53 b (0) with d10x0|d10x0
            ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,un,high.eq,high.w5,q3,q0,j1,q2,q6,q8,q9,d10x0]
            ·linarith only[h.q.he.2,h.bi,j1,q2,d10x0]
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,high.w5,q3,q0,j1,q2,q7,q9]
         ·rcases step53 w (373) with q8|q8
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,hg,high.eq,q3,j1,q2,j6,q6,q8]
          ·rcases splitGap53 h.q.hp (by decide) (105) with q9|q9
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,q3,q0,j1,q2,q6,q7,q8,q9]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,q3,q0,j1,q2,q7,q9]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,f5,q2,j0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,q3,q0,f1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,high.w5,q3,q0,f1]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,la,high.eq,high.w2,q0,j2]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lm,la,high.eq,high.w2,q0,j2]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,lm,high.eq,high.w2,j2]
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
theorem betterE64x72:EvenRules53 64 ⟨3513088182,2733838471,-3104216793,1027564562,1502657452,-2465063723,-1535236198,0,540250782,3544084980,57498643,92801385,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,un,erz,q3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,un,ez,erz,az,q3]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
  ·rcases splitGap53 h.q.hp (by decide) (25) with q0|q0
   ·rcases step53 k (37) with q1|q1
    ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,la,high.eq,q1]
    ·linarith only[h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,un,yn,ya,cm,hg,la,high.eq,q3,q0,q1]
   ·rcases h.highCash64 high.toHigh53 with ⟨q1,j1⟩|q1|⟨q1,j1,f5,f1⟩|⟨q1,j1,f5,f1⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
     ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,av,cm,hg,high.eq,q3,q1,q2]
     ·rcases step53 k (38) with q4|q4
      ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,cm,hg,ie,q0,q2,q4]
      ·rcases h.vCases with q5|⟨q5,j5,f7,f4,g2,y9⟩
       ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,un,cm,hg,q3,q2,q4,q5]
       ·linarith only[q1,g2]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·rcases step53 k (38) with q4|q4
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,hg,ie,q0,q4]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ie,high.eq,q3,q0,q1,q2,q4]
     ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ie,la,hw,high.eq,q3,q2,j0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q3,q2]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q3,q2]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
     ·linarith only[ay,j1,q2]
     ·rcases step53 r (52) with q4|q4
      ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,q3,q0,j1,q4]
      ·rcases splitGap53 h.q.hp (by decide) (26) with q5|q5
       ·linarith only[h.q.hv.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,q3,q4,q5]
       ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,q3,q5]
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,cm,hg,high.eq,q3,f5]
  ·rcases h.bucket hg with q0|⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2⟩
   ·rcases h.vCases with q1|⟨q1,j1,f5,f1,g1,y8⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q2,j0⟩|⟨q2,j0,j8,j9⟩|⟨q2,j0,j8,j9⟩|⟨q2,j0,j8,j9,f8⟩|⟨q2,j0,j8,j9,f8⟩
     ·rcases h.cash67 with q4|⟨q4,j3⟩
      ·linarith only[q2,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
       ·rcases step53 k (53) with q6|q6
        ·rcases step53 e (0) with q7|q7
         ·linarith only[h.q.hv.1,ie,lm,high.eq,q3,q0,q6,q7]
         ·rcases splitGap53 h.modT (by decide) (24) with q8|q8
          ·rcases splitGap53 h.q.hp (by decide) (21) with q9|q9
           ·linarith only[h.q.hc,h.q.hv.2,h.bi,un,lm,high.eq,q3,q0,q1,j3,q7,q8,q9]
           ·linarith only[ay,high.eq,q3,q0,q5,q6,q7,q9]
          ·rcases splitGap53 h.q.hp (by decide) (21) with q9|q9
           ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.floor,un,lm,high.eq,q3,q0,q1,q7,q8,q9]
           ·linarith only[ay,high.eq,q3,q0,q5,q6,q7,q9]
        ·rcases splitGap53 h.modT (by decide) (22) with q7|q7
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,q0,q1,j3,q5,q6,q7]
         ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,q0,q1,q5,q6,q7]
       ·rcases splitGap53 h.q.hp (by decide) (22) with q6|q6
        ·rcases splitGap53 h.modT (by decide) (22) with q7|q7
         ·rcases step53 r (44) with q8|q8
          ·linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,q5,q8]
          ·linarith only[h.q.hc,h.bi,un,ie,high.eq,high.w5,q3,q0,q1,j3,q6,q7,q8]
         ·rcases step53 r (44) with q8|q8
          ·linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,q5,q8]
          ·rcases splitGap53 h.modT (by decide) (24) with q9|q9
           ·linarith only[h.q.hc,h.bi,un,ie,high.eq,high.w5,q3,q0,q1,j3,q6,q8,q9]
           ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ie,high.eq,high.w5,q3,q0,q1,q6,q8,q9]
        ·rcases step53 p (47) with q7|q7
         ·rcases step53 a (6) with q8|q8
          ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,q3,q0,j3,q6,q7,q8]
          ·rcases step53 T (83) with q9|q9
           ·linarith only[h.q.hv.1,h.pay.floor,un,ie,high.eq,high.w5,q3,q0,j3,q7,q8,q9]
           ·rcases step53 k (53) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q0,q6,d10x0]
            ·linarith only[h.q.hc,h.bi,h.pay.floor,un,ie,high.eq,high.w5,q0,q1,j3,q7,q9,d10x0]
         ·rcases step53 k (53) with q8|q8
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q0,q6,q8]
          ·rcases splitGap53 h.modT (by decide) (21) with q9|q9
           ·rcases step53 p (48) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d11x0|d11x0
             ·linarith only[h.q.he.1,h.pay.floor,un,ay,high.eq,high.w5,q0,j3,q8,q9,d10x0,d11x0]
             ·rcases step53 T (83) with d12x0|d12x0
              ·linarith only[h.q.he.1,h.q.hv.1,un,ie,high.eq,high.w5,q3,q0,j3,q8,d10x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ya,high.eq,high.w5,q0,q1,q7,q8,d11x0,d12x0]
            ·rcases step53 r (47) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.eq,high.w5,q0,q1,j3,q8,q9,d11x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,q3,q0,q1,j3,q9,d11x0,d12x0]
              ·rcases step53 T (83) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.eq,high.w5,q3,q0,q1,j3,q8,d13x0]
               ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.w5,q0,q1,q8,d10x0,d11x0,d13x0]
           ·rcases step53 w (88) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,high.eq,q0,q1,q6,q8,q9,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ie,high.eq,high.w5,q0,q1,q8,q9,d10x0]
     ·rcases h.high72 high.toHigh53 with ⟨q4,j3⟩|q4|⟨q4,j3,f2⟩|⟨q4,j3,f2⟩
      ·linarith only[q2,q4]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
       ·rcases step53 p (158) with q6|q6
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,q3,q0,j0,j9,q4,q6]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,hg,high.eq,q3,q1,j0,j8,q4,q5,q6]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q0,q1,j9,q4,q5]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
       ·rcases step53 r (42) with q6|q6
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,j0,q6]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.eq,q3,q0,q1,j0,j8,f2,q5,q6]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q0,q1,j0,f2,q5]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
       ·rcases step53 b (0) with q6|q6
        ·rcases step53 i (0) with q7|q7
         ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.pay.pole.1,un,hg,high.eq,q3,j8,f2,q5,q6,q7]
         ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,high.eq,high.w2,q3,q0,q1,j0,f2,q6,q7]
        ·rcases splitGap53 h.q.hp (by decide) (20) with q7|q7
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q7]
         ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,high.eq,q3,q0,q1,j0,f2,q6,q7]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q0,q1,j0,j8,f2,q5]
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,j3⟩|q4|⟨q4,j3,f2,j6⟩|⟨q4,j3,f2,j6⟩
      ·linarith only[q2,q4]
      ·rcases step53 b (0) with q5|q5
       ·rcases step53 k (53) with q6|q6
        ·linarith only[h.q.he.2,lm,high.eq,q3,q0,q1,j0,q6]
        ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,lm,high.eq,q0,q1,j0,j9,q4,q5,q6]
       ·linarith only[h.q.he.2,h.bi,q1,j0,q5]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q0,q1,j0,j3,f2,j6]
      ·rcases h.better72 high.toHigh53 with q5|q5|q5|q5|q5|q5
       ·linarith only[q2,q5]
       ·linarith only[h.q.he.2,q1,j0,q5]
       ·linarith only[j3,q5]
       ·linarith only[h.q.hi,q1,j0,q5]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q0,q1,j3,j6,q5]
       ·rcases step53 r (44) with q6|q6
        ·rcases step53 a (2) with q7|q7
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
          ·linarith only[ay,j3,q8]
          ·rcases splitGap53 h.q.hp (by decide) (21) with q9|q9
           ·linarith only[h.q.he.2,hg,lm,q1,j0,j3,q9]
           ·linarith only[h.q.hi,q1,j0,q6,q9]
         ·linarith only[h.q.he.2,hg,lm,q1,j0,q6,q7]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q3,q0,q1,j6,q6,q7]
         ·rcases step53 e (0) with q8|q8
          ·linarith only[h.q.hi,q1,j0,q8]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.eq,high.w5,q3,q0,q1,j0,q5,q6,q8]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,q3,q0,j9]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,q3,q0,j9]
    ·rcases h.mains60 high.toHigh53 with ⟨q2,j0⟩|⟨q2,j0,j8,j9⟩|⟨q2,j0,j8,j9⟩|⟨q2,j0,j8,j9,f8⟩|⟨q2,j0,j8,j9,f8⟩
     ·linarith only[g1,q2]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,high.w2,q3,q0,q1,j1,j9]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,q1,j1,j8]
     ·linarith only[ie,high.w2,q1,j1,j0]
     ·linarith only[ie,high.w2,q1,j1,j0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,q0,j2]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,q0,j2]
   ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,ie,lm,high.eq,high.w2,j2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x98:EvenRules53 1024 ⟨7114500519,5556563966,-5346388494,2499867070,1875515905,-3127882890,-2499249947,0,623132920,5000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,q3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,erz,q3]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t5:=h.q.hi;have w1:=h.bi;have w4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q3|q3
  ·rcases h.vCases with q0|⟨q0,j2,j7,f0,g4,g9⟩
   ·rcases step53 k (0) with q1|q1
    ·rcases step53 i (0) with q2|q2
     ·rcases splitMultiple53 hb0 (by decide) (-1) with q4|q4
      ·linarith only[t3,t0,t5,h.q.hK,w1,w4,un,ut,hg,q0,q4]
      ·linarith only[t3,t1,h.b0,w4,un,ut,ue,hg,q1,q2,q4]
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·linarith only[t3,t0,t1,h.b0,w4,re,un,ut,hg,q2,q4]
      ·linarith only[t1,t2,hw,q1,q4]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·linarith only[t3,t0,t5,w1,un,ut,hg,q0,q1,q2,q4]
      ·linarith only[t1,t2,hw,q3,q4]
     ·rcases step53 k (1) with q4|q4
      ·rcases step53 w (3) with q5|q5
       ·rcases step53 i (0) with q6|q6
        ·linarith only[t3,t0,t1,h.b0,w4,un,ut,hg,q2,q4,q6]
        ·linarith only[t3,t0,w1,un,ut,hg,q0,q1,q2,q5,q6]
       ·linarith only[t3,t0,t1,h.b0,w4,un,ut,hg,hw,q4,q5]
      ·rcases splitGap53 h.q.hp (by decide) (1) with q5|q5
       ·linarith only[t3,t0,t5,w1,un,ut,hg,hw,q0,q4,q5]
       ·linarith only[t3,t0,t1,h.b0,w4,un,ut,hg,hw,q3,q5]
   ·rcases splitMultiple53 hb0 (by decide) (0) with q1|q1
    ·rcases step53 w (-1) with q2|q2
     ·rcases step53 k (1) with q4|q4
      ·linarith only[t3,t0,t5,w1,o5,un,hg,q0,j7,f0,q4]
      ·linarith only[t3,t0,t5,w1,o5,un,hg,q0,j7,q2,q4]
     ·linarith only[t3,t0,t5,h.b0,w4,o5,un,hg,q0,q1,q2]
    ·linarith only[t2,hw,q3,q0,q1]
  ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
   ·rcases splitMultiple53 hb0 (by decide) (0) with q1|q1
    ·linarith only[t3,t0,t5,w1,un,ut,uv,hg,q3,q0,q1]
    ·linarith only[t3,t0,t5,w1,un,ut,uv,hg,hw,q0,q1]
   ·rcases step53 k (3) with q1|q1
    ·rcases h.vCases with q2|⟨q2,j0,j8,j9,f8,g0⟩
     ·linarith only[t3,t0,t5,w1,w4,un,ut,hg,hw,q3,q2]
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·linarith only[t3,t0,t5,w1,o5,un,hg,q3,q2,j9,q4]
      ·linarith only[t2,hw,q1,q2,q4]
    ·rcases splitGap53 h.q.hp (by decide) (1) with q2|q2
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·linarith only[t3,t0,t5,w1,un,ut,uv,hg,q1,q2,q4]
      ·linarith only[t3,t0,t5,w1,un,ut,uv,hg,hw,q2,q4]
     ·rcases step53 k (4) with q4|q4
      ·rcases h.vCases with q5|⟨q5,j5,f7,f4,g2,y9⟩
       ·linarith only[t3,t0,t5,w1,w4,un,ut,hg,hw,q1,q5]
       ·linarith only[t3,t0,t5,w1,o5,un,hg,q2,q4,q5,f4]
      ·linarith only[t3,t0,t5,w1,w4,un,ut,uv,hg,hw,q4]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q3|⟨q3,j4,f9,f3,g5,y6⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
   ·rcases splitGap53 h.q.hp (by decide) (409) with q1|q1
    ·rcases step53 i (0) with q2|q2
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,q0,q1,q2]
     ·rcases step53 w (1229) with q4|q4
      ·linarith only[h.q.he.2,h.q.ha,h.b0,un,ut,cm,hg,la,high.eq,q3,q2,q4]
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,q0,q1,q4]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,cm,hg,q0,q1]
   ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q2,j0⟩|⟨q2,j0,j8,j9⟩|⟨q2,j0,j8,j9⟩|⟨q2,j0,j8,j9,f8⟩|⟨q2,j0,j8,j9,f8⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (341) with q5|q5
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,av,hg,lm,q2,q4,q5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·linarith only[h.q.hc,h.q.hi,h.bi,ay,lm,high.eq,q3,q0,q1,q2,q4,q5,q6]
        ·rcases step53 k (853) with q7|q7
         ·linarith only[h.q.hc,h.q.he.2,h.bi,high.w5,q3,q0,q1,q2,q4,q5,q7]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,high.w5,q3,q0,q1,q2,q4,q7]
      ·rcases h.cash67 with q5|⟨q5,j5⟩
       ·linarith only[q2,q5]
       ·rcases splitGap53 h.q.hp (by decide) (341) with q6|q6
        ·rcases step53 p (6802) with q7|q7
         ·rcases step53 k (853) with q8|q8
          ·rcases step53 b (0) with q9|q9
           ·linarith only[h.q.hc,h.q.he.2,un,lm,high.eq,q3,q0,q1,q4,q6,q8,q9]
           ·linarith only[h.q.hc,h.q.he.2,h.bi,un,lm,high.eq,q3,q0,q1,q4,q6,q9]
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,lm,high.eq,q3,q1,j5,q6,q7,q8]
         ·rcases step53 k (853) with q8|q8
          ·rcases step53 b (0) with q9|q9
           ·linarith only[h.q.hc,h.q.he.2,un,lm,high.eq,q3,q0,q1,q4,q6,q8,q9]
           ·linarith only[h.q.hc,h.q.he.2,h.bi,un,lm,high.eq,q3,q0,q1,q4,q6,q9]
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,lm,high.eq,q3,q1,q4,q6,q8]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
         ·linarith only[h.q.hc,h.q.hi,h.bi,un,ay,lm,high.eq,q3,q0,q1,q4,q6,q7]
         ·rcases step53 k (853) with q8|q8
          ·rcases step53 p (6784) with q9|q9
           ·rcases step53 b (0) with d10x0|d10x0
            ·linarith only[h.q.hc,un,ya,high.eq,high.w5,q3,q0,q1,q4,q6,q7,q8,d10x0]
            ·rcases step53 k (852) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q1,q6,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (342) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.2,h.bi,un,high.eq,high.w5,q3,q1,j5,q9,d10x0,d11x0,d12x0]
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q1,q8,d12x0]
           ·rcases step53 b (0) with d10x0|d10x0
            ·linarith only[h.q.hc,un,ya,high.eq,high.w5,q3,q0,q1,q4,q6,q7,q8,d10x0]
            ·rcases step53 k (852) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q1,q6,d11x0]
             ·rcases splitGap53 h.q.hp (by decide) (342) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.2,h.bi,un,high.w5,q3,q1,q4,d10x0,d11x0,d12x0]
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q1,q8,d12x0]
          ·rcases splitGap53 h.q.hp (by decide) (342) with q9|q9
           ·rcases step53 w (1367) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ya,hg,high.eq,q3,q4,q7,q8,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.bi,un,high.w5,q3,q1,q4,q8,q9,d10x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hi,h.bi,un,ay,high.eq,high.w5,q3,q1,q4,q8,q9,d10x0]
            ·rcases step53 k (854) with d11x0|d11x0
             ·rcases step53 p (6790) with d12x0|d12x0
              ·rcases step53 b (0) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,un,ya,high.eq,high.w5,q3,q0,q1,j5,d10x0,d11x0,d12x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.2,h.bi,un,high.w5,q3,q0,q1,q4,q8,d13x0]
              ·rcases step53 b (0) with d13x0|d13x0
               ·linarith only[h.q.hc,h.q.he.2,un,ya,high.eq,high.w5,q3,q0,q1,q4,d10x0,d11x0,d13x0]
               ·linarith only[h.q.hc,h.q.he.2,h.bi,un,high.w5,q3,q0,q1,q4,q8,d13x0]
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,high.w5,q3,q0,q1,q4,d11x0]
     ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,un,lm,high.eq,q3,q0,q1,j8]
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,j3⟩|q4|⟨q4,j3,f2,j6⟩|⟨q4,j3,f2,j6⟩
      ·linarith only[q2,q4]
      ·rcases step53 k (853) with q5|q5
       ·linarith only[h.q.he.2,lm,high.eq,q3,q0,q1,j0,q5]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,q3,q1,q4,q5]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q0,q1,j0,j3,f2]
      ·rcases splitGap53 h.q.hp (by decide) (341) with q5|q5
       ·linarith only[h.q.he.2,hg,lm,q3,j0,j3,q5]
       ·rcases step53 p (3352) with q6|q6
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
         ·linarith only[ay,high.eq,high.w5,q3,q0,q1,j0,j6,q5,q6,q7]
         ·rcases step53 a (4) with q8|q8
          ·linarith only[high.eq,high.w5,q3,q0,q1,j0,j6,q5,q6,q8]
          ·rcases step53 r (685) with q9|q9
           ·linarith only[h.q.he.2,hg,high.eq,high.w5,q3,j0,q8,q9]
           ·rcases splitGap53 h.q.hp (by decide) (342) with d10x0|d10x0
            ·linarith only[h.q.he.2,q9,d10x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q3,q0,q1,j0,d10x0,d11x0]
             ·rcases step53 k (854) with d12x0|d12x0
              ·rcases step53 b (0) with d13x0|d13x0
               ·linarith only[h.q.hc,h.pay.pole.1,un,ya,high.eq,high.w5,q3,q0,q1,d10x0,d11x0,d12x0,d13x0]
               ·linarith only[h.q.he.2,h.bi,q3,j0,d13x0]
              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,q3,q0,q1,d12x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q3,q0,q1,j0,q5,q7]
         ·rcases step53 k (853) with q8|q8
          ·linarith only[h.q.he.2,high.w5,q3,q0,q1,j0,q5,q8]
          ·rcases splitGap53 h.q.hp (by decide) (342) with q9|q9
           ·rcases step53 p (3356) with d10x0|d10x0
            ·rcases step53 a (4) with d11x0|d11x0
             ·linarith only[h.q.he.2,high.eq,q3,q1,j0,j6,q5,q8,d10x0,d11x0]
             ·linarith only[h.q.he.2,hg,high.eq,high.w5,q3,j0,q9,d11x0]
            ·rcases step53 w (1367) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,q3,q5,q8,d11x0]
             ·linarith only[h.q.he.2,high.w5,q3,q1,j0,q9,d11x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q3,q0,q1,j0,q9,d10x0]
            ·rcases step53 k (854) with d11x0|d11x0
             ·rcases step53 b (0) with d12x0|d12x0
              ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,ya,high.eq,high.w5,q3,q0,q1,d10x0,d11x0,d12x0]
              ·linarith only[h.q.he.2,h.bi,q3,j0,d12x0]
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,q3,q0,q1,d11x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (341) with q5|q5
       ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,j0,q5]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,q3,q0,q1,q4,q5]
      ·rcases splitGap53 h.q.hp (by decide) (341) with q5|q5
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,q4,q5]
       ·rcases step53 r (684) with q6|q6
        ·linarith only[h.q.hv.1,ya,hg,ie,lm,q4,q5,q6]
        ·rcases step53 k (852) with q7|q7
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q1,q5,q7]
         ·rcases step53 p (6777) with q8|q8
          ·rcases step53 b (0) with q9|q9
           ·linarith only[h.q.hc,h.pay.pole.1,un,ie,high.eq,high.w5,q3,q0,q1,j9,q6,q8,q9]
           ·rcases splitGap53 h.q.hp (by decide) (342) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,q3,q1,j8,q6,q7,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,high.w5,q3,q0,q1,q9,d10x0]
          ·rcases step53 b (0) with q9|q9
           ·rcases step53 k (853) with d10x0|d10x0
            ·linarith only[h.q.hc,h.pay.pole.1,un,high.w5,q3,q0,q1,j8,q6,q9,d10x0]
            ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,high.w5,q3,q0,q1,j8,q9,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (342) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,q3,q1,j8,q6,q7,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,high.w5,q3,q0,q1,q9,d10x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (341) with q5|q5
       ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,j0,q5]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,q3,q0,q1,q4,q5]
      ·rcases splitGap53 h.q.hp (by decide) (341) with q5|q5
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,q4,q5]
       ·rcases step53 r (684) with q6|q6
        ·linarith only[h.q.hv.1,ya,hg,ie,lm,q4,q5,q6]
        ·rcases step53 k (852) with q7|q7
         ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q1,q5,q7]
         ·rcases step53 p (6777) with q8|q8
          ·rcases step53 b (0) with q9|q9
           ·linarith only[h.q.hc,h.pay.pole.1,un,ie,high.eq,high.w5,q3,q0,q1,j9,q6,q8,q9]
           ·rcases splitGap53 h.q.hp (by decide) (342) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,q3,q1,j8,q6,q7,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,high.w5,q3,q0,q1,q9,d10x0]
          ·rcases step53 b (0) with q9|q9
           ·rcases step53 k (853) with d10x0|d10x0
            ·linarith only[h.q.hc,h.pay.pole.1,un,high.w5,q3,q0,q1,j8,q6,q9,d10x0]
            ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,high.w5,q3,q0,q1,j8,q9,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (342) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,q3,q1,j8,q6,q7,d10x0]
            ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,high.w5,q3,q0,q1,q9,d10x0]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,lm,la,high.eq,q3,q1,j1]
    ·rcases step53 w (4096) with q2|q2
     ·rcases splitGap53 h.q.hp (by decide) (1023) with q4|q4
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q1,q4]
      ·rcases splitMultiple53 hb0 (by decide) (7) with q5|q5
       ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,la,high.eq,q1,j1,q5]
       ·linarith only[h.q.hi,h.bi,h.so,un,ut,q3,q1,j1,q2,q4,q5]
     ·rcases step53 k (2048) with q4|q4
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·linarith only[h.q.hv.1,h.q.hv.2,ay,ie,lm,high.eq,q1,q2,q5]
       ·rcases step53 i (0) with q6|q6
        ·linarith only[h.q.hv.1,h.b0,h.so,q2,q4,q6]
        ·rcases step53 w (4097) with q7|q7
         ·linarith only[h.q.he.2,h.bi,h.so,un,ut,ya,high.eq,q3,q1,j1,q5,q6,q7]
         ·rcases step53 r (2049) with q8|q8
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,q1,q7,q8]
          ·linarith only[h.q.he.2,h.q.hv.1,h.so,un,ut,high.w5,q1,j1,q4,q6,q8]
      ·rcases step53 r (2050) with q5|q5
       ·rcases splitGap53 h.q.hp (by decide) (1024) with q6|q6
        ·linarith only[h.q.he.2,h.bi,un,ut,lm,high.eq,q3,q1,j1,q2,q4,q6]
        ·linarith only[h.q.hi,h.bi,un,ut,high.w5,q3,q1,j1,q4,q5,q6]
       ·rcases step53 w (4098) with q6|q6
        ·linarith only[h.q.he.2,h.q.hi,h.bi,un,ut,q3,q1,j1,q4,q5,q6]
        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,high.w5,q3,q1,j1,q6]
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,cm,lm,la,high.eq,q3,j1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,cm,hg,high.eq,q3,j4,q0]
   ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,q3,j4,q0,q1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,q3,j4,q1,j1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,q3,j4,q1,j1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,high.eq,high.w2,q3,j4,j1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

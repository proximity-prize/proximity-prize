import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
section ProofsEvenSpan70
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem payE128span:EvenRules53 128 ⟨404315577830,315755069231,-303812053970,142075992713,106556994035,-35518996678,-142075986713,0,35518996678,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hs,h.b0,h.bi,h.so,un,ut,ezr,hz.hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q3|q3
  ·rcases h.vCases with q0|⟨q0,j5,f7,g3,o0,o1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.so,re,un,ut,hg,hw,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,q3,q0,f7,g3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hw,q3]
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
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q3,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,cm,hg,lm,high.w2,q3,q0]
  ·rcases h.bucket hg with q0|⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨q4,j0⟩|q4|⟨q4,j0,j8,f4⟩|⟨q4,j0,j8,f4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
     ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,av,hg,high.eq,q4,q1,q2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
       ·rcases splitGap53 h.q.hp (by decide) (43) with q7|q7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,uv,av,lm,high.eq,high.w5,q0,q4,q1,q2,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,q0,q4,q1,q2,q5,q7]
       ·rcases splitGap53 h.q.hp (by decide) (43) with q7|q7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,uv,ya,ie,lm,high.w5,q0,q4,q1,q2,q5,q7]
        ·rcases step53 k (106) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q2,q7,q8]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,high.w5,q0,q4,q1,q2,q8]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,un,hg,la,high.eq,q1,q2]
      ·rcases h.vCases with q5|⟨q5,f9,g7,f0,y5,o2⟩
       ·rcases h.cash67 with q7|⟨q7,g5⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q7]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
         ·rcases splitGap53 h.q.hp (by decide) (43) with q6|q6
          ·rcases step53 p (802) with q9|q9
           ·rcases step53 k (106) with j2|j2
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q3,q0,q2,q8,j2]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,lm,high.eq,high.w5,q0,q5,g5,q6,q9,j2]
           ·rcases step53 k (106) with j2|j2
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q3,q0,q2,q8,j2]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,lm,high.eq,high.w5,q0,q1,q5,q6,j2]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,q0,q1,q2,q5,q8,q6]
         ·rcases splitGap53 h.q.hp (by decide) (43) with q6|q6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,un,ya,lm,high.w5,q0,q1,q2,q5,q8,q6]
          ·rcases step53 k (106) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q2,q6,q9]
           ·rcases splitGap53 h.q.hp (by decide) (44) with j2|j2
            ·rcases step53 w (173) with j1|j1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,hg,q1,q2,q5,q6,j1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,un,high.w5,q0,q1,q5,q9,j2,j1]
            ·rcases step53 k (107) with j1|j1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ie,high.w5,q0,q1,q2,q5,j2,j1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.w5,q0,q1,q2,q5,j1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,y5]
    ·rcases step53 k (85) with q1|q1
     ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,hg,la,high.eq,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q0,q1,q2]
     ·rcases h.vCases with q2|⟨q2,j4,f2,j9,g6,y6⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,high.eq,q0,q4,q1,q2,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ut,high.eq,q3,q0,q4,q2,q5]
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q0,q4,q1,q2,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,q3,q0,q4,q2,q5]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j0,q1]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,hg,high.eq,j0,q2]
      ·rcases h.mains60 high.toHigh53 with ⟨q5,f9⟩|⟨q5,f9,g7,f0⟩|⟨q5,f9,g7,f0⟩|⟨q5,f9,g7,f0,y5⟩|⟨q5,f9,g7,f0,y5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,q0,j8,q1,q2,f9]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,q0,j8,q1,q2,f9]
       ·rcases step53 k (106) with q7|q7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,q0,j0,j8,q2,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,q0,j8,q1,f9,q7]
       ·rcases step53 k (106) with q7|q7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,q0,j0,j8,q2,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,q0,j8,q1,f9,q7]
    ·rcases h.vCases with q1|⟨q1,j3,f5,f3,g0,g4⟩
     ·rcases h.mains60 high.toHigh53 with ⟨q2,j4⟩|⟨q2,j4,f2,j9⟩|⟨q2,j4,f2,j9⟩|⟨q2,j4,f2,j9,g6⟩|⟨q2,j4,f2,j9,g6⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j0,q5]
       ·rcases step53 w (171) with q7|q7
        ·rcases step53 k (85) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,q3,j8,q7,q8]
         ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,hg,high.eq,j8,q7,q8,q6]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,high.eq,j0,q1,q7,q6]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,hg,high.eq,j8,q8]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q0,q1,j4,f2,q7,q8]
      ·rcases step53 a (2) with q5|q5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j0,q7]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,j8,q5,q8]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q0,q1,j4,q5,q8]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,hg,high.eq,j8,q7]
        ·rcases step53 a (3) with q8|q8
         ·rcases step53 p (378) with q6|q6
          ·rcases step53 e (0) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q1,j4,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q0,q1,q7,q8,q9]
          ·rcases step53 e (0) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q1,j4,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q0,q1,q7,q8,q9]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,q8,q6]
          ·rcases splitGap53 h.q.hp (by decide) (43) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,q1,j4,q8,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,q0,q1,j4,q7,q9]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j0,q5]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,j4,q7]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
         ·rcases splitGap53 h.q.hp (by decide) (43) with q6|q6
          ·rcases step53 k (106) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q3,q0,q7,q8,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,lm,high.eq,q0,j0,q1,j4,q6,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,ie,high.eq,q0,j8,q8,q6]
         ·rcases splitGap53 h.q.hp (by decide) (43) with q6|q6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,q0,q1,q7,q8,q6]
          ·rcases step53 k (106) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q7,q6,q9]
           ·rcases splitGap53 h.q.hp (by decide) (44) with j2|j2
            ·rcases step53 w (173) with j1|j1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,ie,q1,q7,q6,j1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,q0,q1,f2,q9,j2,j1]
            ·rcases step53 k (107) with j1|j1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.w5,q0,q1,q7,j2,j1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,q0,q1,q7,j1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j0,q5]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,j4,q7]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
         ·rcases splitGap53 h.q.hp (by decide) (43) with q6|q6
          ·rcases step53 k (106) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q3,q0,q7,q8,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,lm,high.eq,q0,j0,q1,j4,q6,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,ie,high.eq,q0,j8,q8,q6]
         ·rcases splitGap53 h.q.hp (by decide) (43) with q6|q6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,q0,q1,q7,q8,q6]
          ·rcases step53 k (106) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q7,q6,q9]
           ·rcases splitGap53 h.q.hp (by decide) (44) with j2|j2
            ·rcases step53 w (173) with j1|j1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,ie,q1,q7,q6,j1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,q0,q1,f2,q9,j2,j1]
            ·rcases step53 k (107) with j1|j1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ie,high.w5,q0,q1,q7,j2,j1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,q0,q1,q7,j1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j0,j3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,q0,j5]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,q0,j5]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,cm,lm,la,high.eq,high.w2,j5]
theorem payE256span:EvenRules53 256 ⟨404912557786,316053522266,-304099218419,142854740992,106013254705,-35337750235,-142102867966,0,35337750235,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hs,h.b0,h.bi,h.so,un,ut,ezr,hz.hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q3|q3
  ·rcases h.vCases with q0|⟨q0,j5,f7,g3,o0,o1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.so,re,un,ut,hg,hw,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,q3,q0,f7,g3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hw,q3]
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
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,un,ut,cm,hg,la,high.eq,q3]
  ·rcases h.bucket hg with q0|⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5⟩
   ·rcases h.mains60 high.toHigh53 with ⟨q4,j0⟩|⟨q4,j0,j8,f4⟩|⟨q4,j0,j8,f4⟩|⟨q4,j0,j8,f4,y2⟩|⟨q4,j0,j8,f4,y2⟩
    ·rcases h.vCases with q1|⟨q1,j3,f5,f3,g0,g4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,lm,high.eq,high.w5,q3,q0,q4,q1,q2]
      ·rcases h.cash67 with q5|⟨q5,f9⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,q3,q0,q1,q2,q7]
        ·rcases splitGap53 h.q.hp (by decide) (86) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ya,ie,lm,high.w5,q3,q0,q1,q2,q7,q8]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.w5,q3,q0,q1,q2,q8]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,g0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,high.w2,q3,q0,j0,j8]
    ·rcases h.vCases with q1|⟨q1,j3,f5,f3,g0,g4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,high.w5,q3,q0,j0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j8,q1,j3]
    ·rcases h.vCases with q1|⟨q1,j3,f5,f3,g0,g4⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,q3,q0,q1,q2]
      ·rcases splitGap53 h.q.hp (by decide) (86) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.w5,q3,q0,q1,q2,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,q3,q0,q1,q5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,j0,q1,j3]
    ·rcases h.vCases with q1|⟨q1,j3,f5,f3,g0,g4⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,q3,q0,q1,q2]
      ·rcases splitGap53 h.q.hp (by decide) (86) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.w5,q3,q0,q1,q2,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,q3,q0,q1,q5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,j0,q1,j3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,q0,j5]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,q0,j5]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,cm,lm,la,high.eq,high.w2,j5]
theorem payE512span:EvenRules53 512 ⟨404487143022,315840841210,-377297391341,142348376383,106352149241,-109509867761,-142035131730,0,35369747836,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,q3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,erz,q3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q3|q3
  ·rcases h.vCases with q0|⟨q0,j5,f7,g3,o0,o1⟩
   ·rcases step53 k (0) with q4|q4
    ·rcases step53 i (0) with q1|q1
     ·rcases splitMultiple53 hb0 (by decide) (-1) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,un,ut,hg,q0,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,un,ut,ue,hg,q4,q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.so,re,un,ut,hg,hw,q0,q1]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·rcases splitMultiple53 hb0 (by decide) (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,hg,q0,q4,q1,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hw,q3,q2]
     ·rcases step53 k (1) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,un,ut,hg,hw,q1,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,q0,q2]
   ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
    ·rcases step53 w (-1) with q1|q1
     ·rcases step53 k (1) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,q0,f7,g3,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,q0,f7,q1,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,hg,q0,q4,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,q3,q0,q4]
  ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
   ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,q3,q0,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,hw,q0,q4]
   ·rcases step53 k (3) with q4|q4
    ·rcases h.vCases with q1|⟨q1,j3,f5,f3,g0,g4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,q3,q1]
     ·rcases splitMultiple53 hb0 (by decide) (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,q3,q1,f3,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,q4,q1,q2]
    ·rcases splitGap53 h.q.hp (by decide) (1) with q1|q1
     ·rcases splitMultiple53 hb0 (by decide) (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,q4,q1,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,hw,q1,q2]
     ·rcases step53 k (4) with q2|q2
      ·rcases h.vCases with q5|⟨q5,f9,g7,f0,y5,o2⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,q1,q2,q5,f0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hw,q2]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q3|⟨q3,y3,o4,o5,o6,o7⟩
  ·rcases splitGap53 h.q.hp (by decide) (170) with q0|q0
   ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q0,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,cm,hg,lm,high.w2,q0,q4]
   ·rcases h.bucket hg with q4|⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (204) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,un,ut,hg,la,high.eq,q1,q2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,un,ut,ay,high.eq,q3,q4,q1,q2,q5]
       ·rcases step53 a (2) with q7|q7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,un,ut,high.eq,q3,q4,q1,q2,q7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,hg,high.eq,q1,q7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,ut,lm,high.eq,high.w5,q3,q0,q4,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,lm,la,high.eq,q3,q4,j0]
    ·rcases step53 r (1024) with q1|q1
     ·rcases h.mains60 high.toHigh53 with ⟨q2,j4⟩|⟨q2,j4,f2,j9⟩|⟨q2,j4,f2,j9⟩|⟨q2,j4,f2,j9,g6⟩|⟨q2,j4,f2,j9,g6⟩
      ·rcases splitGap53 h.q.hp (by decide) (511) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,un,ie,lm,la,high.w2,q4,j0,q1,q2,q5]
      ·rcases step53 i (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.pay.pole.1,un,lm,la,high.w2,q4,j0,q1,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,h.so,h.pay.pole.1,un,la,high.eq,q3,q4,j0,j4,q5]
      ·rcases splitGap53 h.q.hp (by decide) (511) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,q4,j4,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q3,q1,j4,q5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,q4,q1,j4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,q4,q1,j4]
     ·rcases h.highCash64 high.toHigh53 with ⟨q2,j4⟩|q2|⟨q2,j4,f2,j9⟩|⟨q2,j4,f2,j9⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,av,high.eq,high.w5,q3,q4,j0,q2,q5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·rcases splitMultiple53 hb0 (by decide) (7) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,la,high.eq,q4,j0,q5,q8]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,un,ay,high.eq,q3,q4,j0,q1,q5,q7,q8]
        ·rcases step53 k (1024) with q8|q8
         ·rcases step53 i (0) with q6|q6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,un,ya,high.eq,q4,j0,q5,q7,q8,q6]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,h.so,un,lm,high.eq,q3,q4,j0,q1,q5,q6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,un,high.w5,q3,q4,j0,q5,q8]
      ·rcases splitMultiple53 hb0 (by decide) (7) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,la,high.eq,q4,j0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,un,ut,high.eq,q3,q4,j0,q1,q2,q5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,q3,q4,j0,j4,f2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j4,q5]
       ·rcases step53 k (1024) with q7|q7
        ·rcases step53 i (0) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,high.eq,q4,j4,f2,q7,q8]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,h.so,h.pay.pole.1,un,lm,high.eq,q3,q4,j0,q1,q8]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.w5,q3,q4,j0,q7]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,un,ut,cm,lm,la,high.eq,q3,j0]
  ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,un,cm,hg,high.eq,q3,y3,q0]
   ·rcases h.bucket hg with q4|⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,q3,y3,q0,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,q3,y3,q4,j0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,q3,y3,q4,j0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,high.eq,high.w2,q3,y3,j0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsEvenSpan70
section ProofsPriceNativeE256x69
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem SpanE256new69:EvenRules53 256 ⟨14254922,11127084,-10703293,5034487,3735666,-1243889,-5002021,0,1243889,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hs,h.b0,h.bi,h.so,un,ut,ezr,hz.hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.so,re,un,ut,uv,hg,ie,hw]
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
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,un,ut,cm,hg,la,high.eq,q3]
  ·rcases h.bucket hg with q0|⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5⟩
   ·rcases h.mains60 high.toHigh53 with ⟨q4,j0⟩|⟨q4,j0,j8,f4⟩|⟨q4,j0,j8,f4⟩|⟨q4,j0,j8,f4,y2⟩|⟨q4,j0,j8,f4,y2⟩
    ·rcases h.vCases with q1|⟨q1,j3,f5,f3,g0,g4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,lm,high.eq,high.w5,q3,q0,q4,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,g0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,high.w2,q3,q0,j0,j8]
    ·rcases h.vCases with q1|⟨q1,j3,f5,f3,g0,g4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,high.w5,q3,q0,j0,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j8,q1,j3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,q3,q0,j8]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,q3,q0,j8]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,q0,j5]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,q0,j5]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,cm,lm,la,high.eq,high.w2,j5]
theorem fixed69x2500:EvenRules53 256 ⟨1600002000,2000,-1599999000,491971068,800220847,1600000000,-779460432,17373419,266738949,1600002000,29564160,7651637,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·rcases h.zeros60 with ⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5,f7,g3⟩|⟨q0,j5,f7,g3⟩|⟨q0,j5,f7,g3⟩|⟨q0,j5,f7,g3⟩|⟨q0,j5,f7,g3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,av,ay,ezr,q3,q0,q4]
    ·rcases step53 k (-1) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,un,yn,q3,q4,q1]
     ·rcases h.vCases with q2|⟨q2,j4,f2,j9,g6,y6⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hs,h.bi,h.pay.pos,un,yn,ezr,q3,q4,q1,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
       linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,g6]
   ·rcases step53 k (-1) with q4|q4
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,ut,yn,q3,q4]
    ·rcases h.vCases with q1|⟨q1,j3,f5,f3,g0,g4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hr,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,erz,q3,q4,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,yn,q3,j5,q1,j3,g4,vr]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,q3,j5,f7]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,q3,j5,f7]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,q3,j5,f7]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,q3,j5,f7]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ay,q3,j5,f7]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,h.pay.floor,ut,ay,erz,az,q3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,yn,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,yn,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (85) with q3|q3
  ·rcases step53 r (170) with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,q0]
   ·rcases h.bucket hg with q4|⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q1,j3⟩|q1|⟨q1,j3,f5,f3⟩|⟨q1,j3,f5,f3⟩
     ·rcases h.uCases with q2|⟨q2,j4,f2,j9,g6⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q2,q5]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q3,q7]
        ·rcases h.cash67 with q8|⟨q8,y7⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q8]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,ay,lm,high.eq,q3,q0,q4,q7,y7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q3,f2]
     ·rcases h.vCases with q2|⟨q2,j4,f2,j9,g6,y6⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q3,q5]
       ·rcases h.mains60 high.toHigh53 with ⟨q7,g5⟩|⟨q7,g5,y8,y4⟩|⟨q7,g5,y8,y4⟩|⟨q7,g5,y8,y4,o3⟩|⟨q7,g5,y8,y4,o3⟩
        ·rcases h.cash67 with q8|⟨q8,y7⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q8]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.pay.floor,un,yn,high.eq,q3,q0,q4,q1,q2,q5,y7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,high.eq,q3,q0,q4,q1,q2,q5,y4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,lm,high.eq,q3,q4,q2,q5,g5,y4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,q3,q0,q4,q1,g5]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,q3,q0,q4,q1,g5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q3,q2,j4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,high.eq,q3,j3,f5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q3,j3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q3,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q3,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q3,q4]
  ·rcases h.bucket hg with q0|⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,hg,ie,high.eq,q4]
    ·rcases h.mains60 high.toHigh53 with ⟨q1,j3⟩|⟨q1,j3,f5,f3⟩|⟨q1,j3,f5,f3⟩|⟨q1,j3,f5,f3,g0⟩|⟨q1,j3,f5,f3,g0⟩
     ·rcases h.cash67 with q2|⟨q2,j4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
       ·rcases step53 k (213) with q7|q7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q3,q0,q4,q5,q7]
        ·rcases splitGap53 h.modT (by decide) (86) with q8|q8
         ·rcases step53 p (314) with q6|q6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,un,ay,lm,high.eq,q0,j4,q5,q7,q8,q6]
          ·rcases step53 T (343) with q9|q9
           ·rcases step53 p (318) with j2|j2
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,un,ay,lm,high.eq,q0,j4,q5,q7,q9,j2]
            ·rcases splitGap53 h.modT (by decide) (85) with j1|j1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,lm,high.eq,q0,j4,q5,q7,j1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[un,q9,j1]
           ·rcases step53 w (342) with j2|j2
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,high.eq,q3,q0,j4,q7,q8,j2]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q3,q0,q5,j2]
         ·rcases step53 p (309) with q6|q6
          ·rcases step53 r (172) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.pay.floor,ie,lm,high.eq,q3,q0,q7,q6,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,q0,q4,j4,q5,q6,q9]
          ·rcases step53 w (342) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,ie,high.eq,q3,q0,q7,q8,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q3,q0,q5,q9]
       ·rcases splitGap53 h.q.hp (by decide) (86) with q7|q7
        ·rcases splitGap53 h.modT (by decide) (86) with q8|q8
         ·rcases step53 r (172) with q6|q6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ya,hg,ie,lm,q3,q5,q6]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,un,high.eq,high.w2,high.w5,q0,q4,j4,q5,q7,q8,q6]
         ·rcases step53 r (172) with q6|q6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ya,hg,ie,lm,q3,q5,q6]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,ay,high.eq,high.w5,q0,q4,j4,q7,q6]
        ·rcases step53 p (303) with q8|q8
         ·rcases step53 a (6) with q6|q6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,q0,q4,j4,q7,q8,q6]
          ·rcases step53 T (339) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.pay.floor,un,ie,high.eq,high.w5,q0,q4,j4,q8,q6,q9]
           ·rcases h.uCases with j2|⟨j2,o8,o9,t0,t1⟩
            ·rcases step53 k (213) with j1|j1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q4,q7,j1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,high.eq,high.w5,q0,j4,q8,q9,j1]
            ·rcases step53 k (213) with j1|j1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q4,q7,j1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,ay,ie,high.eq,high.w5,q0,q4,j4,q8,j2,j1]
         ·rcases step53 k (213) with q6|q6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q4,q7,q6]
          ·rcases splitGap53 h.modT (by decide) (85) with q9|q9
           ·rcases step53 w (344) with j2|j2
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,high.eq,q0,j4,q7,q6,q9,j2]
            ·rcases splitGap53 h.q.hp (by decide) (87) with j1|j1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,high.eq,high.w5,q0,j4,q6,q9,j2,j1]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j6|j6
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,high.eq,q0,q4,j4,q9,j1,j6]
              ·rcases step53 T (339) with j7|j7
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ie,high.eq,high.w5,q0,q4,j4,q6,j6,j7]
               ·rcases h.uCases with f1|⟨f1,t2,t3,t4,t5⟩
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,ie,high.eq,high.w5,q0,q6,j1,j6,j7,f1]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,uv,ie,high.eq,high.w5,q0,j4,q8,q6,j1,j6,f1]
           ·rcases step53 w (344) with j2|j2
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,ie,high.eq,q0,q7,q6,q9,j2]
            ·rcases splitGap53 h.q.hp (by decide) (87) with j1|j1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,un,ay,ie,high.eq,high.w5,q0,j4,q8,q6,j2,j1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,high.eq,high.w5,q0,q8,q6,q9,j1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,q3,q0,q4,j3,f3]
     ·rcases h.vCases with q2|⟨q2,j4,f2,j9,g6,y6⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨q5,f9⟩|q5|⟨q5,f9,g7,f0⟩|⟨q5,f9,g7,f0⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,high.eq,q3,q0,j3,f5,q2,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q3,q0,q4,j3,q2,g7,f0]
       ·rcases splitGap53 h.q.hp (by decide) (104) with q7|q7
        ·rcases step53 k (220) with q8|q8
         ·rcases step53 b (0) with q6|q6
          ·rcases step53 a (61) with q9|q9
           ·rcases step53 r (204) with j2|j2
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (29) with j1|j1
             ·rcases splitGap53 h.q.hp (by decide) (101) with j6|j6
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (28) with j7|j7
               ·rcases step53 k (219) with f1|f1
                ·rcases splitGap53 h.q.hp (by decide) (99) with f6|f6
                 ·rcases step53 a (50) with f8|f8
                  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (24) with y0|y0
                   ·rcases splitGap53 h.q.hp (by decide) (98) with g2|g2
                    ·rcases step53 k (218) with g1|g1
                     ·rcases step53 a (43) with g8|g8
                      ·rcases step53 r (194) with y1|y1
                       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (20) with g9|g9
                        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q4,j3,q2,f0,q6,g9]
                        ·rcases step53 p (521) with y9|y9
                         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,ut,high.eq,high.w5,q0,q4,j3,q2,f0,q6,y1,g9,y9]
                         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,ut,high.eq,high.w5,q0,q4,j3,q2,f0,q6,g9,y9]
                       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,q0,q4,g1,g8,y1]
                      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q4,j3,q2,f0,q6,g1,g8]
                     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,j3,q2,f0,q6,g2,g1]
                    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,high.eq,q0,q4,j3,q2,f1,y0,g2]
                   ·rcases step53 r (198) with g2|g2
                    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,j3,q2,y0,g2]
                    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,q0,q4,f1,f8,g2]
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q4,j3,q2,f0,q6,f6,f8]
                 ·rcases step53 p (418) with f8|f8
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q4,j3,q2,f0,q6,f1,f8]
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q4,j3,q2,q6,f1,f6,f8]
                ·rcases step53 e (0) with f6|f6
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,j3,q2,f6]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,q2,f0,q6,j7,f1,f6]
               ·rcases step53 k (219) with f1|f1
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,high.eq,high.w5,q0,q4,j3,q2,j7,f1]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,ut,ya,hg,high.eq,high.w5,j3,q2,f0,q6,j6,j7,f1]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,high.eq,q0,q4,j3,q2,q8,j1,j6]
             ·rcases step53 p (391) with j6|j6
              ·rcases splitGap53 h.q.hp (by decide) (101) with j7|j7
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,j3,q2,j1,j7]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,j3,q2,j2,j7]
              ·rcases splitGap53 h.q.hp (by decide) (101) with j7|j7
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,j3,q2,j1,j7]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,j3,q2,j2,j7]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,q0,q4,q8,q9,j2]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (30) with j2|j2
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,q9,j2]
            ·rcases step53 e (0) with j1|j1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,j3,q2,j1]
             ·rcases step53 i (0) with j6|j6
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,high.w5,q0,q4,q8,q9,j1,j6]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,j3,q2,j6]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,j3,q2,q6]
         ·rcases step53 a (68) with q6|q6
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (33) with q9|q9
           ·rcases splitGap53 h.q.hp (by decide) (103) with j2|j2
            ·rcases step53 r (206) with j1|j1
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (31) with j6|j6
              ·rcases splitGap53 h.q.hp (by decide) (102) with j7|j7
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,q0,j3,q2,f0,q8,j7]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,j3,q2,j1,j7]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ya,hg,high.eq,high.w5,j3,q2,f0,q8,j1,j6]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (32) with j6|j6
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,q0,j3,q2,f0,q8,j2,j1,j6]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,j3,q2,j2,j6]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q0,q4,j3,q2,f0,q9,j2]
           ·rcases step53 r (208) with j2|j2
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,j3,q2,q9,j2]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,high.eq,q0,q4,j3,q2,f0,q7,q6,q9,j2]
          ·rcases step53 b (0) with q9|q9
           ·rcases step53 i (0) with j2|j2
            ·rcases step53 p (324) with j1|j1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.eq,high.w5,q0,q2,f0,q7,q8,j2,j1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,ut,ay,hg,high.eq,high.w5,q2,q7,q8,q6,q9,j2,j1]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,j3,q2,j2]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,j3,q2,q9]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (35) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,q0,q4,j3,q2,f0,q7,q8]
         ·rcases step53 p (314) with q6|q6
          ·rcases step53 w (373) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,q4,j3,q2,f0,q7,q6,q9]
           ·rcases step53 b (0) with j2|j2
            ·rcases splitGap53 h.q.hp (by decide) (105) with j1|j1
             ·rcases step53 i (0) with j6|j6
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,q0,q9,j1,j6]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,j3,q2,j6]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (37) with j6|j6
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.pay.floor,ay,high.eq,q0,q4,j3,q2,q6,j1,j6]
              ·rcases step53 k (221) with j7|j7
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,q0,q4,j3,q2,j1,j7]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,h.pay.floor,ut,ya,high.eq,high.w5,q0,j3,q2,q6,j2,j6,j7]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,j3,q2,j2]
          ·rcases step53 w (373) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ya,hg,high.eq,q4,j3,q2,f0,q8,q9]
           ·rcases splitGap53 h.q.hp (by decide) (105) with j2|j2
            ·rcases step53 b (0) with j1|j1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,ut,high.w5,q0,q4,j3,q2,q8,q6,q9,j2,j1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,j3,q2,j1]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (37) with j1|j1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,q0,q4,j3,q2,j2,j1]
             ·rcases step53 k (221) with j6|j6
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,q0,q4,j3,q2,j2,j6]
              ·rcases step53 e (0) with j7|j7
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,j3,q2,j7]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,ut,high.w5,q0,j3,q2,q6,j2,j1,j6,j7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,high.eq,high.w2,q3,q0,f5,q2,j4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,q0,q4,f3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,high.w5,q0,q4,f3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ie,lm,high.eq,high.w2,q0,j5]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ie,lm,high.eq,high.w2,q0,j5]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,yn,cm,ie,lm,high.eq,high.w2,j5]
theorem fixed69x2531:EvenRules53 256 ⟨577657605,514299389,-505709319,171931306,245595724,-409319541,-249690469,0,81863908,1600002000,7719686,11858999,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q3|q3|q3
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,erz,q3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,un,ez,erz,az,q3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,kwz,q3]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,hw]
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
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,ya,cm,hg,high.eq,q3]
  ·rcases h.bucket hg with q0|⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5⟩
   ·rcases h.mains60 high.toHigh53 with ⟨q4,j0⟩|⟨q4,j0,j8,f4⟩|⟨q4,j0,j8,f4⟩|⟨q4,j0,j8,f4,y2⟩|⟨q4,j0,j8,f4,y2⟩
    ·rcases h.cash67 with q1|⟨q1,j3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q2|q2
      ·rcases step53 k (213) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,q3,q0,j3,q2,q5]
       ·rcases splitGap53 h.modT (by decide) (86) with q7|q7
        ·rcases step53 p (314) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,un,ay,lm,high.eq,q0,j3,q2,q5,q7,q8]
         ·rcases step53 T (343) with q6|q6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,lm,high.eq,q0,j3,q2,q5,q6]
          ·rcases step53 r (172) with q9|q9
           ·rcases step53 w (342) with j2|j2
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ie,lm,high.eq,q0,j3,q5,q7,j2]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,un,ie,lm,high.eq,q0,j3,q5,q7,q9,j2]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,ie,high.eq,q3,q0,j3,q2,q7,q9]
        ·rcases step53 p (309) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,q0,q2,q5,q7,q8]
         ·rcases step53 r (172) with q6|q6
          ·rcases step53 w (342) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ie,lm,high.eq,q0,q5,q7,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,un,ie,lm,high.eq,q0,j3,q5,q8,q6,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,ie,high.eq,q3,q0,j3,q2,q6]
      ·rcases splitGap53 h.q.hp (by decide) (86) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ya,hg,ie,high.eq,high.w5,q3,j3,q2,q5]
       ·rcases step53 p (303) with q7|q7
        ·rcases step53 a (6) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,q3,q0,j3,q5,q7,q8]
         ·rcases step53 T (339) with q6|q6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.pay.floor,un,ie,high.eq,high.w5,q3,q0,j3,q7,q8,q6]
          ·rcases step53 k (213) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q0,q5,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,high.w5,q3,q0,q7,q6,q9]
        ·rcases step53 k (213) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q0,q5,q8]
         ·rcases splitGap53 h.modT (by decide) (85) with q6|q6
          ·rcases step53 p (304) with q9|q9
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j2|j2
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.pay.floor,un,ay,high.eq,high.w5,q0,j3,q8,q6,q9,j2]
            ·rcases step53 T (339) with j1|j1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,un,ie,high.eq,high.w5,q3,q0,j3,q8,q9,j1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ya,ie,high.eq,high.w5,q0,q7,q8,j2,j1]
           ·rcases step53 r (175) with j2|j2
            ·rcases splitGap53 h.q.hp (by decide) (87) with j1|j1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ie,high.eq,high.w5,q0,j3,q8,q6,j1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,j2,j1]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ie,high.eq,high.w5,q0,j3,q8,q9,j2]
          ·rcases step53 w (344) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ie,high.eq,q0,q5,q8,q6,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ie,high.eq,high.w5,q0,q8,q6,q9]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,un,hg,ie,high.eq,high.w2,q3,f4,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,q3,q0,j0,f4,q1]
    ·rcases h.vCases with q1|⟨q1,j3,f5,f3,g0,g4⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨q2,j4⟩|q2|⟨q2,j4,f2,j9⟩|⟨q2,j4,f2,j9⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,q3,q0,j0,f4,q1,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q0,j0,q1,j4,f2,j9]
      ·rcases splitGap53 h.q.hp (by decide) (104) with q5|q5
       ·rcases step53 a (68) with q7|q7
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (33) with q8|q8
         ·rcases splitGap53 h.q.hp (by decide) (103) with q6|q6
          ·rcases step53 k (220) with q9|q9
           ·rcases step53 a (61) with j2|j2
            ·rcases step53 r (204) with j1|j1
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (29) with j6|j6
              ·rcases splitGap53 h.q.hp (by decide) (101) with j7|j7
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (28) with f1|f1
                ·rcases step53 k (219) with f6|f6
                 ·rcases splitGap53 h.q.hp (by decide) (99) with f8|f8
                  ·rcases step53 a (50) with y0|y0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (24) with g2|g2
                    ·rcases splitGap53 h.q.hp (by decide) (98) with g1|g1
                     ·rcases step53 k (218) with g8|g8
                      ·rcases step53 a (43) with y1|y1
                       ·rcases step53 r (194) with g9|g9
                        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w5,q3,q0,j0,q1,j9,g9]
                        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,q3,q0,g8,y1,g9]
                       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.eq,high.w5,q3,q0,j0,q1,j9,g8,y1]
                      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w5,q0,j0,q1,j9,g1,g8]
                     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,high.eq,q3,q0,j0,q1,f6,g2,g1]
                    ·rcases step53 r (198) with g1|g1
                     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,j0,q1,g2,g1]
                     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,q3,q0,f6,y0,g1]
                   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.eq,high.w5,q3,q0,j0,q1,j9,f8,y0]
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.eq,high.w5,q3,q0,j0,q1,j9,f6,f8]
                 ·rcases step53 e (0) with f8|f8
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,j0,q1,f8]
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,q0,q1,j9,f1,f6,f8]
                ·rcases step53 k (219) with f6|f6
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,high.eq,high.w5,q3,q0,j0,q1,f1,f6]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ya,hg,high.eq,high.w5,j0,q1,j9,j7,f1,f6]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,high.eq,q3,q0,j0,q1,q9,j6,j7]
              ·rcases step53 p (391) with j7|j7
               ·rcases splitGap53 h.q.hp (by decide) (101) with f1|f1
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,j0,q1,j6,f1]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,j0,q1,j1,f1]
               ·rcases splitGap53 h.q.hp (by decide) (101) with f1|f1
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,j0,q1,j6,f1]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,j0,q1,j1,f1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,q3,q0,q9,j2,j1]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (30) with j1|j1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j2,j1]
             ·rcases step53 e (0) with j6|j6
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,j0,q1,j6]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.eq,high.w5,q3,q0,j0,q1,j9,q9,j6]
           ·rcases step53 r (206) with j2|j2
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w5,q0,j0,q1,j9,q9,j2]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w5,q0,q1,j9,q6,q9,j2]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q3,q0,j0,q1,j9,q8,q6]
         ·rcases step53 r (208) with q6|q6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,j0,q1,q8,q6]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q0,q1,j9,q5,q7,q6]
        ·rcases step53 k (220) with q8|q8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.eq,high.w5,q3,q0,j0,q1,q7,q8]
         ·rcases step53 b (0) with q6|q6
          ·rcases step53 i (0) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,un,hg,high.eq,high.w5,q1,j9,q5,q7,q8,q6,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,j0,q1,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,j0,q1,q6]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (35) with q7|q7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q3,q0,j0,q1,j9,q5,q7]
        ·rcases step53 p (314) with q8|q8
         ·rcases step53 w (373) with q6|q6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,q3,j0,q1,j9,q5,q8,q6]
          ·rcases splitGap53 h.q.hp (by decide) (105) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,high.eq,high.w5,q3,q0,j0,q1,q6,q9]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (37) with j2|j2
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.pay.floor,ay,high.eq,q3,q0,j0,q1,q8,q9,j2]
            ·rcases step53 k (221) with j1|j1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,q3,q0,j0,q1,q9,j1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,un,high.eq,high.w5,q3,q0,j0,q1,q8,j1]
         ·rcases step53 w (373) with q6|q6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,hg,high.eq,q3,j0,q1,j9,q7,q6]
          ·rcases splitGap53 h.q.hp (by decide) (105) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,high.w5,q3,q0,j0,q1,q8,q6,q9]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (37) with j2|j2
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ay,high.eq,q3,q0,j0,q1,q9,j2]
            ·rcases step53 k (221) with j1|j1
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,q3,q0,j0,q1,q9,j1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,ya,high.eq,high.w5,q0,j0,q1,j2,j1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j8,q1,j3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,q3,q0,f4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,q3,q0,f4]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,q0,j5]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,q0,j5]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,lm,high.eq,high.w2,j5]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPriceNativeE256x69

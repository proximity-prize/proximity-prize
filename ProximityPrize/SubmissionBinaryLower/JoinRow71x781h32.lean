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
  ·rcases h.vCases with q1|⟨q1,f0,f4,f5,f6,f7⟩
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.oddLimit,re,un,ut,erz,q0,q1]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
    rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,kz,q1,ve,vr,vw,q2]
    ·linarith only[ya,f0,q2]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.oddLimit,un,ut,uv,erz,q0]
  ·linarith only[h.q.hc,h.q.he.2,h.b0,h.bi,h.so,h.oddLimit,un,ut,ez,kwz,q0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have f9:=h.pay.pole.1;have g4:=h.q.he.2;have g6:=h.q.hv.2;have g7:=h.q.hc;have g9:=h.q.hi;have y5:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with q0|⟨q0,j4,j9,j6,f1,f2⟩
  ·linarith only[g7,g9,h.q.hr,y5,h.so,h.oddLimit,un,ut,ue,hg,hw,q0]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
   ·rcases step53 k (2) with q2|q2
    ·rcases splitMultiple53 hb0 (by decide) (0) with q6|q6
     ·rcases step53 w (-1) with q4|q4
      ·rcases step53 k (1) with q3|q3
       ·linarith only[g7,g4,g9,y5,f9,un,hg,q0,j9,j6,q1,q3]
       ·linarith only[g7,g4,g9,y5,f9,un,hg,q0,j9,q1,q4,q3]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
       ·linarith only[g4,j6,q6,q4,q3]
       ·linarith only[g7,g9,y5,h.so,f9,un,hg,ie,q0,q1,q2,q3]
     ·linarith only[g6,hw,q0,q2,q6]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q6|q6
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·linarith only[g7,g4,g9,y5,f9,un,hg,q0,q1,q2,q6,q4]
      ·linarith only[g7,g4,g6,y5,f9,un,hg,hw,q0,q1,q6,q4]
     ·rcases step53 k (3) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
       ·linarith only[g7,g4,g9,y5,f9,un,hg,q0,j6,q1,q2,q3]
       ·linarith only[g6,hw,q0,q4,q3]
      ·rcases splitGap53 h.q.hp (by decide) (1) with q3|q3
       ·rcases splitMultiple53 hb0 (by decide) (0) with q5|q5
        ·linarith only[g7,g4,g9,y5,f9,un,hg,q0,q1,q4,q3,q5]
        ·linarith only[g7,g4,g6,y5,f9,un,hg,hw,q0,q1,q3,q5]
       ·rcases step53 k (4) with q5|q5
        ·linarith only[g7,g9,y5,f9,un,hg,ie,q0,j6,q1,q3,q5]
        ·linarith only[g7,g4,g9,y5,h.so,f9,un,hg,hw,q0,q1,q5]
   ·linarith only[ya,j4,q1]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q0|⟨q0,j4,j9,j6,f1,f2⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
   ·linarith only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,ya,cm,hg,la,high.eq,q0,q1]
   ·rcases h.bucket hg with q2|⟨q2,j7⟩|⟨q2,j7⟩|⟨q2,j7⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q6,q9⟩|q6|⟨q6,q9,j5,f3⟩|⟨q6,q9,j5,f3⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (11) with q3|q3
       ·linarith only[h.q.hc,h.bi,av,ya,ie,lm,high.eq,q0,q1,q2,q6,q4,q3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with q5|q5
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,high.eq,q0,q1,q2,q6,q4,q3,q5]
        ·rcases step53 r (24) with q8|q8
         ·linarith only[h.q.hv.1,ya,hg,ie,high.eq,high.w5,q3,q5,q8]
         ·rcases splitGap53 h.q.hp (by decide) (12) with j0|j0
          ·linarith only[h.q.hc,h.bi,ya,ie,high.eq,high.w5,q0,q1,q2,q6,q4,q8,j0]
          ·linarith only[h.q.hc,h.q.he.1,h.bi,ya,ie,high.eq,high.w5,q0,q1,q2,q6,q4,j0]
      ·rcases h.cash67 with q3|⟨q3,f8⟩
       ·linarith only[q6,q3]
       ·rcases splitGap53 h.q.hp (by decide) (11) with q5|q5
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
         ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ay,ie,lm,high.eq,q0,q1,q2,q4,q8]
         ·linarith only[h.q.hc,h.bi,un,ya,ie,lm,high.eq,q0,q1,q2,q4,q5,q8]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with q8|q8
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,q0,q1,q2,q4,q5,q8]
         ·rcases step53 r (24) with j0|j0
          ·linarith only[h.q.hv.1,ya,hg,ie,high.eq,high.w5,q5,q8,j0]
          ·rcases splitGap53 h.q.hp (by decide) (12) with j1|j1
           ·linarith only[h.q.hc,h.bi,un,ya,ie,high.eq,high.w5,q0,q1,q2,q4,j0,j1]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d10x0|d10x0
            ·rcases step53 k (27) with d11x0|d11x0
             ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,q1,q2,j1,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,q0,q2,q4,d10x0,d11x0]
            ·rcases splitGap53 h.q.hp (by decide) (13) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,un,ya,ie,high.eq,high.w5,q0,q1,q2,q4,d10x0,d11x0]
             ·rcases step53 k (27) with d12x0|d12x0
              ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q2,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ya,high.eq,high.w5,q0,q1,q2,q4,d12x0]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j2,j3⟩|⟨q4,q7,j2,j3⟩|⟨q4,q7,j2,j3,j8⟩|⟨q4,q7,j2,j3,j8⟩
      ·linarith only[h.q.hc,h.q.he.1,h.bi,un,ya,ie,lm,high.eq,q0,q1,q2,q6,q4]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,lm,high.eq,high.w2,q0,q1,q2,q7]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,lm,high.eq,q0,q1,q2,q6,q7]
      ·linarith only[h.q.hv.1,ie,lm,high.eq,q6,q7]
      ·linarith only[h.q.hv.1,ie,lm,high.eq,q6,q7]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j2,j3⟩|⟨q4,q7,j2,j3⟩|⟨q4,q7,j2,j3,j8⟩|⟨q4,q7,j2,j3,j8⟩
      ·linarith only[q6,q4]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,q0,q1,q2,q9,j5,q7]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,q0,q1,q2,q9,j5,q7]
      ·rcases step53 k (26) with q3|q3
       ·linarith only[h.q.hv.1,ie,high.eq,q1,q2,q9,j5,q3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,lm,high.eq,q0,q2,j5,q3]
      ·rcases step53 k (26) with q3|q3
       ·linarith only[h.q.hv.1,ie,high.eq,q1,q2,q9,j5,q3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,lm,high.eq,q0,q2,j5,q3]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q7⟩|⟨q4,q7,j2,j3⟩|⟨q4,q7,j2,j3⟩|⟨q4,q7,j2,j3,j8⟩|⟨q4,q7,j2,j3,j8⟩
      ·linarith only[q6,q4]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,q0,q1,q2,q9,q7,j2]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,lm,high.eq,high.w5,q0,q1,q2,q7]
      ·rcases splitGap53 h.q.hp (by decide) (11) with q3|q3
       ·rcases step53 k (26) with q5|q5
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.eq,q0,q1,q2,q3,q5]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,lm,high.eq,q0,q2,q9,q7,q3,q5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with q5|q5
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q0,q1,q2,q3,q5]
        ·rcases step53 r (24) with q8|q8
         ·linarith only[h.q.hv.1,ya,hg,ie,high.eq,high.w5,q3,q5,q8]
         ·rcases splitGap53 h.q.hp (by decide) (12) with j0|j0
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,q0,q1,q2,q8,j0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j1|j1
           ·rcases step53 k (27) with d10x0|d10x0
            ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,q1,q2,j0,j1,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,q0,q2,j1,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (13) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,q0,q1,q2,j1,d10x0]
            ·rcases step53 k (27) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q2,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,q0,q1,q2,d11x0]
      ·rcases splitGap53 h.q.hp (by decide) (11) with q3|q3
       ·rcases step53 k (26) with q5|q5
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,lm,high.eq,q0,q1,q2,q3,q5]
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,lm,high.eq,q0,q2,q9,q7,q3,q5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with q5|q5
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q0,q1,q2,q3,q5]
        ·rcases step53 r (24) with q8|q8
         ·linarith only[h.q.hv.1,ya,hg,ie,high.eq,high.w5,q3,q5,q8]
         ·rcases splitGap53 h.q.hp (by decide) (12) with j0|j0
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,q0,q1,q2,q8,j0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j1|j1
           ·rcases step53 k (27) with d10x0|d10x0
            ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,q1,q2,j0,j1,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,q0,q2,j1,d10x0]
           ·rcases splitGap53 h.q.hp (by decide) (13) with d10x0|d10x0
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,q0,q1,q2,j1,d10x0]
            ·rcases step53 k (27) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q2,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,q0,q1,q2,d11x0]
    ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,un,ut,ya,lm,high.eq,high.w2,q0,q2,j7]
    ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,un,ut,ya,lm,high.eq,high.w2,q0,q2,j7]
    ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,un,ut,ya,cm,lm,high.eq,high.w2,q0,j7]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
   ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,hg,high.eq,q0,j4,q1,q2]
    ·rcases h.bucket hg with q6|⟨q6,q9⟩|⟨q6,q9⟩|⟨q6,q9⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,q0,j4,q1,q2,q6]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,q0,j4,q1,q6,q9]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,q0,j4,q1,q6,q9]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,high.eq,high.w2,q0,j4,q1,q9]
   ·linarith only[ya,j4,q1]

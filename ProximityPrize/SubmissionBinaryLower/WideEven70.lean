import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem payE256unit364:EvenRules53 256 ⟨205998627827,2000,-218483678562,55532860354,111700722469,-167233572823,-102233572823,0,37233572823,260000002000,7489048749,5360416932,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q7|q7|q7
  ·rcases h.zeros60 with ⟨q4,j5⟩|⟨q4,j5⟩|⟨q4,j5,j9,f4⟩|⟨q4,j5,j9,f4⟩|⟨q4,j5,j9,f4⟩|⟨q4,j5,j9,f4⟩|⟨q4,j5,j9,f4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.pay.pos,uv,uk,ez,ezr,q7,q4,q2]
    ·rcases step53 k (-1) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.pay.pos,un,ez,q7,q2,q1]
     ·rcases step53 r (0) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pos,re,un,ezr,q7,q2,q1,q0]
      ·rcases step53 e (0) with q5|q5
       ·rcases h.vCases with q3|⟨q3,f5,g7,g8,g3,g9⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pos,un,q7,q2,q1,q0,q5,q3]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
         linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,g3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,un,ez,erz,q7,q2,q0,q5]
   ·rcases step53 k (-1) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,un,ezr,q7,q2]
    ·rcases step53 r (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,re,un,ezr,q7,q2,q1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,q7,j5,q1,q0]
      ·rcases step53 e (0) with q5|q5
       ·rcases h.vCases with q3|⟨q3,f5,g7,g8,g3,g9⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,q7,q2,q1,q5,q3]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
         linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ya,q0,f5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,q7,q1,q5]
   ·rcases step53 k (0) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,q7,j5,j9,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,q7,j5,j9,q2]
   ·rcases step53 k (0) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,q7,j5,j9,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,q7,j5,j9,q2]
   ·rcases step53 k (0) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,q7,j5,j9,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,q7,j5,j9,q2]
   ·rcases step53 k (0) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,q7,j5,j9,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,q7,j5,f4,q2]
   ·rcases step53 a (2) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,q7,j5,j9,f4,q2]
    ·rcases step53 k (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,q7,j5,q2,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,q7,j5,f4,q1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,ut,ez,erz,az,q7]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.q.hK,h.bi,h.pay.pos,h.pay.pole.1,uk,ez,kz,kwz,q7]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,ut,uk,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨q7,j2⟩|⟨q7,j2,f3,j8⟩|⟨q7,j2,f3,j8⟩|⟨q7,j2,f3,j8,f9⟩|⟨q7,j2,f3,j8,f9⟩
  ·rcases h.uCases with q4|⟨q4,j5,j9,f4,g5⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q4,q2]
    ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.bi,h.so,h.pay.pos,un,cm,hg,ie,la,high.eq,q2,q1]
     ·rcases h.bucket hg with q0|⟨q0,f0⟩|⟨q0,f0⟩|⟨q0,f0⟩
      ·rcases h.cash67 with q5|⟨q5,f6⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
        ·rcases splitGap53 h.modT (by decide) (88) with q6|q6
         ·rcases splitGap53 h.q.hp (by decide) (85) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,lm,high.eq,q1,q0,f6,q6,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,q1,q0,f6,q3,q8]
         ·rcases splitGap53 h.q.hp (by decide) (85) with q8|q8
          ·rcases step53 k (212) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,q1,q0,q9]
           ·rcases splitGap53 h.modT (by decide) (89) with j0|j0
            ·rcases h.vCases with j3|⟨j3,y6,y7,y8,y0,y9⟩
             ·rcases step53 p (276) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.pay.floor,un,lm,high.eq,q0,f6,q8,q9,j0,j1]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.floor,un,ie,lm,high.eq,q0,f6,q6,q9,j3,j1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[un,q6,y0]
            ·rcases step53 w (342) with j3|j3
             ·rcases step53 r (170) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,j1]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,high.eq,q0,q8,q9,j0,j3,j1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,high.eq,q0,q8,j3]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,q1,q0,q3,q6,q8]
        ·rcases splitGap53 h.q.hp (by decide) (85) with q6|q6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,q3,q6]
         ·rcases splitGap53 h.modT (by decide) (88) with q8|q8
          ·rcases step53 p (269) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.pay.floor,un,ie,high.eq,high.w5,q1,q0,f6,q6,q8,q9]
           ·rcases step53 T (351) with j0|j0
            ·rcases splitGap53 h.modT (by decide) (87) with j3|j3
             ·rcases step53 p (279) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.pay.floor,un,ie,high.eq,high.w5,q1,q0,f6,q6,j3,j1]
              ·rcases step53 r (172) with j4|j4
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ya,hg,ie,lm,q3,q6,j4]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.floor,un,ie,high.eq,high.w5,q1,q0,f6,j3,j1,j4]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[un,j0,j3]
            ·rcases h.vCases with j3|⟨j3,y6,y7,y8,y0,y9⟩
             ·rcases step53 k (212) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q0,q6,j1]
              ·rcases step53 p (273) with j4|j4
               ·rcases step53 e (0) with j7|j7
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.pay.floor,ie,high.eq,high.w5,q1,q0,j1,j4,j7]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.floor,un,high.eq,high.w5,q1,q0,f6,q8,j3,j1,j7]
               ·rcases step53 a (4) with j7|j7
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,ie,lm,high.eq,q4,q0,q6,j0,j1,j7]
                ·rcases step53 e (0) with f1|f1
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,ie,high.eq,high.w5,q4,q1,q0,j0,j7,f1]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,high.eq,high.w5,q0,f6,q6,q8,j3,j1,j4,f1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j0,y0]
          ·rcases step53 p (266) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.pay.floor,ie,high.eq,high.w5,q1,q0,q6,q9]
           ·rcases h.vCases with j0|⟨j0,o4,o5,o6,o0,o7⟩
            ·rcases step53 k (212) with j3|j3
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q0,q6,j3]
             ·rcases step53 p (268) with j1|j1
              ·rcases step53 w (344) with j4|j4
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.pay.floor,ie,high.eq,q0,q6,j3,j1,j4]
               ·rcases splitGap53 h.q.hp (by decide) (86) with j7|j7
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.w5,q0,j4,j7]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,ie,high.eq,high.w5,q1,q0,q8,j7]
              ·rcases step53 w (344) with j4|j4
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,q0,q6,q8,j3,j1,j4]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ie,high.w5,q1,q0,q8,j0,j3,j1,j4]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[un,q8,o0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,un,ie,lm,la,high.eq,q2,q0,f0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,un,ie,lm,la,high.eq,q2,q0,f0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,cm,ie,lm,la,high.eq,q2,f0]
   ·rcases h.cash67 with q2|⟨q2,j6⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q2]
    ·rcases step53 T (2) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (85) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,j9,q0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pos,cm,hg,ie,high.eq,q4,j9,j6,q1,q5]
       ·rcases h.bucket hg with q3|⟨q3,f5⟩|⟨q3,f5⟩|⟨q3,f5⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,uv,ie,lm,high.eq,high.w5,q4,j6,q1,q5,q3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pos,ie,lm,high.eq,q4,j9,j6,q1,q3,f5]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pos,ie,lm,high.eq,q4,j9,j6,q1,q3,f5]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pos,cm,ie,lm,high.eq,q4,j9,j6,q1,f5]
     ·rcases splitGap53 h.q.hp (by decide) (85) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,j9,q0]
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,um,cm,hg,ie,high.eq,j9,q1,q5]
       ·rcases h.bucket hg with q3|⟨q3,f5⟩|⟨q3,f5⟩|⟨q3,f5⟩
        ·rcases splitGap53 h.modT (by decide) (88) with q6|q6
         ·rcases step53 p (270) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.pay.floor,ie,high.eq,high.w5,q4,j6,q0,q5,q3,q6,q8]
          ·rcases step53 k (212) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q5,q3,q9]
           ·rcases step53 p (274) with j0|j0
            ·rcases step53 e (0) with j3|j3
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.pay.floor,ie,high.eq,high.w5,q5,q3,q9,j0,j3]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,uv,high.eq,high.w5,q4,j6,q5,q3,q6,q9,j0,j3]
            ·rcases step53 T (353) with j3|j3
             ·rcases step53 a (4) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,ie,high.eq,high.w5,q4,j6,q0,q3,q9,j1]
              ·rcases step53 p (275) with j4|j4
               ·rcases splitGap53 h.modT (by decide) (87) with j7|j7
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.pay.floor,ie,high.eq,high.w5,q4,j6,q5,q3,q9,j4,j7]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,j3,j7]
               ·rcases splitGap53 h.modT (by decide) (87) with j7|j7
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,ie,high.eq,high.w5,q4,j6,q5,q3,j1,j7]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,j3,j7]
             ·rcases step53 a (4) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,um,ie,high.eq,high.w5,q0,q3,q9,j3,j1]
              ·rcases step53 e (0) with j4|j4
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,um,ie,high.eq,high.w5,q5,q3,j3,j1,j4]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,uv,high.eq,high.w5,q4,j6,q0,q3,q6,q9,j0,j4]
         ·rcases step53 p (266) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.pay.floor,ie,high.eq,high.w5,q0,q5,q3,q8]
          ·rcases step53 k (212) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q5,q3,q9]
           ·rcases step53 p (268) with j0|j0
            ·rcases step53 w (344) with j3|j3
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.pay.floor,ie,high.eq,q0,q3,q9,j0,j3]
             ·rcases splitGap53 h.q.hp (by decide) (86) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.w5,q3,j3,j1]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,ie,high.eq,high.w5,q4,q5,q3,q6,j1]
            ·rcases step53 w (344) with j3|j3
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,ie,high.eq,q4,q0,q3,q6,q9,j0,j3]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,uv,ie,high.w5,q4,q5,q3,q6,q9,j0,j3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,um,ie,lm,high.eq,j9,q1,q3,f5]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,um,ie,lm,high.eq,j9,q1,q3,f5]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,um,cm,ie,lm,high.eq,j9,q1,f5]
  ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,la,high.eq,q4]
   ·rcases h.bucket hg with q2|⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,high.eq,high.w2,j2,f3,j8,q4,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ie,la,high.eq,high.w2,j2,q2,j6]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ie,la,high.eq,high.w2,j2,q2,j6]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,ie,la,high.eq,high.w2,j2,j6]
  ·rcases h.vCases with q4|⟨q4,j5,j9,f4,g5,y4⟩
   ·rcases step53 b (0) with q2|q2
    ·rcases step53 w (341) with q1|q1
     ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,f3,q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.ha,h.pay.pole.1,ut,cm,hg,high.eq,j8,q4,q2,q1,q0]
     ·rcases h.bucket hg with q0|⟨q0,f0⟩|⟨q0,f0⟩|⟨q0,f0⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨q5,f6⟩|q5|⟨q5,f6,g0,g1⟩|⟨q5,f6,g0,g1⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,j2,q4,q1,q0,q5]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,hg,high.eq,j2,f3,q3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,ut,high.eq,j2,q4,q2,q1,q0,f6,g0,g1,q3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,f6,q3]
        ·rcases splitGap53 h.q.hp (by decide) (85) with q6|q6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,j2,q4,f6,q6]
         ·rcases step53 k (171) with q8|q8
          ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,f3,q8,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,high.w5,j2,q0,q6,q8,q9]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q9|q9
           ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,ay,f3,q1,q8,q9,j0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,ut,ay,high.eq,j2,q4,q2,q0,g1,q6,q9,j0]
           ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,hg,high.eq,j2,f3,j0]
            ·rcases splitGap53 h.q.hp (by decide) (104) with j3|j3
             ·rcases step53 k (220) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,high.eq,high.w5,j2,q4,q2,q0,g1,j0,j1]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.pay.pole.1,ut,high.eq,high.w5,j2,q4,q2,q0,g1,j3,j1]
             ·rcases step53 i (0) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.pole.1,h.pay.floor,ut,high.eq,high.w5,j2,q4,q2,q0,j0,j3,j1]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,j2,q4,j1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,lm,la,high.eq,j2,q4,q2,q0,f0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,lm,la,high.eq,j2,q4,q2,q0,f0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,lm,la,high.eq,j2,q4,q2,f0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,j2,q4,q2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,f3,q4,j5]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,j2,q4]
   ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ut,cm,hg,ie,high.eq,j2,j8,q2]
    ·rcases h.bucket hg with q1|⟨q1,f2⟩|⟨q1,f2⟩|⟨q1,f2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,ie,lm,high.eq,high.w5,j8,q2,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,q4,q1,f2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,q4,q1,f2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,cm,ie,lm,high.eq,q4,f2]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,j2,q4]
   ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,cm,hg,ie,high.eq,j2,j8,q2]
    ·rcases h.bucket hg with q1|⟨q1,f2⟩|⟨q1,f2⟩|⟨q1,f2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,ie,lm,high.eq,high.w5,j8,q2,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,q4,q1,f2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,ie,lm,high.eq,q4,q1,f2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ya,cm,ie,lm,high.eq,q4,f2]
theorem payE512unit406:EvenRules53 512 ⟨190863703859,2000,-259999999000,62054614701,119945395299,-182000000000,-111081689440,0,40163378880,260000002000,8150626783,5001218331,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q7|q7|q7
  ·rcases h.zeros60 with ⟨q4,j5⟩|⟨q4,j5⟩|⟨q4,j5,j9,f4⟩|⟨q4,j5,j9,f4⟩|⟨q4,j5,j9,f4⟩|⟨q4,j5,j9,f4⟩|⟨q4,j5,j9,f4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.pay.pos,uv,uk,ez,ezr,q7,q4,q2]
    ·rcases step53 k (-1) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,un,ezr,q7,q2,q1]
     ·rcases step53 r (0) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pos,re,un,ezr,q7,q2,q1,q0]
      ·rcases step53 e (0) with q5|q5
       ·rcases h.vCases with q3|⟨q3,f5,g7,g8,g3,g9⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pos,un,q7,q2,q1,q0,q5,q3]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
         linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,g3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,un,ez,erz,q7,q2,q0,q5]
   ·rcases step53 k (-1) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,ut,ez,q7,q2]
    ·rcases step53 r (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,re,un,ezr,q7,q2,q1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,ez,erz,q7,j5,q1,q0]
      ·rcases step53 e (0) with q5|q5
       ·rcases h.vCases with q3|⟨q3,f5,g7,g8,g3,g9⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,q7,q2,q1,q5,q3]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
         linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ya,q0,f5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,q7,q1,q5]
   ·rcases step53 k (0) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,q7,j5,j9,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,q7,j5,j9,q2]
   ·rcases step53 k (0) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,q7,j5,j9,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,q7,j5,j9,q2]
   ·rcases step53 k (0) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,q7,j5,j9,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,q7,j5,j9,q2]
   ·rcases step53 k (0) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,q7,j5,j9,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,ez,erz,q7,j5,f4,q2]
   ·rcases step53 a (2) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,q7,j5,j9,f4,q2]
    ·rcases step53 k (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,q7,j5,q2,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ez,q7,j5,f4,q1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,ut,ez,erz,az,q7]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.q.hK,h.bi,h.so,h.pay.pos,h.pay.pole.1,uk,ez,kwz,q7]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with q7|q7
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hs,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,uk,hg,ie,q7]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,hg,ie,hw,q7]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨q7,j2⟩|⟨q7,j2,f3,j8⟩|⟨q7,j2,f3,j8⟩|⟨q7,j2,f3,j8,f9⟩|⟨q7,j2,f3,j8,f9⟩
  ·rcases h.uCases with q4|⟨q4,j5,j9,f4,g5⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q4,q2]
    ·rcases step53 r (341) with q1|q1
     ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q1,q0]
      ·rcases h.cash67 with q5|⟨q5,f6⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,cm,hg,ie,high.eq,high.w2,q1,q0,f6]
     ·rcases h.bucket hg with q0|⟨q0,f0⟩|⟨q0,f0⟩|⟨q0,f0⟩
      ·rcases splitGap53 h.q.hp (by decide) (170) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q1,q5]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
        ·rcases splitGap53 h.q.hp (by decide) (204) with q6|q6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.so,h.pay.pos,un,hg,la,high.eq,q2,q3,q6]
         ·rcases step53 a (0) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pos,un,av,ie,la,high.eq,q2,q0,q6,q8]
          ·rcases step53 k (307) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,hg,ie,q2,q6,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.pos,un,hg,ie,high.eq,q2,q3,q6,q8,q9]
        ·rcases h.cash67 with q6|⟨q6,g6⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q6]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,q0,q5,q3,g6,q8]
          ·rcases splitGap53 h.modT (by decide) (173) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ya,ie,high.eq,high.w5,q0,q3,g6,q8,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,ya,ie,high.eq,high.w5,q0,q3,q8,q9]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,un,ie,lm,la,high.eq,q2,q0,f0]
      ·rcases splitGap53 h.q.hp (by decide) (511) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pos,un,ie,lm,high.eq,high.w2,q2,q0,f0,q5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,un,cm,ie,lm,la,high.eq,q2,f0]
   ·rcases h.cash67 with q2|⟨q2,j6⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q2]
    ·rcases step53 r (342) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,j9,q1]
     ·rcases h.bucket hg with q0|⟨q0,f0⟩|⟨q0,f0⟩|⟨q0,f0⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q5|q5
       ·rcases splitGap53 h.q.hp (by decide) (171) with q3|q3
        ·rcases step53 T (2) with q6|q6
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,j9,q3,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,uv,ay,high.eq,j2,q4,q1,q0,q5,q3,q6,q8]
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,j9,q3,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.floor,uv,ay,ie,high.eq,q4,j6,q1,q0,q5,q8]
        ·rcases step53 k (341) with q6|q6
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,hg,ie,high.eq,q4,j9,j6,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q3,q6,q8]
         ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
          ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,q4,j6,q0,q5,q6,q8,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,q4,j6,q0,q5,q3,q8,q9]
          ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.pay.floor,uv,ay,ie,high.eq,q4,j6,q0,q5,q6,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,uv,ay,ie,high.eq,q4,j6,q0,q5,q3,q9]
       ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
        ·rcases step53 e (0) with q6|q6
         ·rcases splitGap53 h.q.hp (by decide) (171) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q6,q8]
          ·rcases step53 k (342) with q9|q9
           ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,um,ya,hg,ie,high.eq,q7,q5,q6,j0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q8,q9,j0]
           ·rcases splitGap53 h.q.hp (by decide) (172) with j0|j0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j3|j3
             ·rcases splitMultiple53 hb0 (by decide) (2) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,j9,q6,q9,j0,j1]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,q4,j6,q0,q3,q8,j3,j1]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ya,hg,ie,high.eq,high.w5,q6,j0,j3]
            ·rcases step53 k (343) with j3|j3
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with j1|j1
              ·rcases splitMultiple53 hb0 (by decide) (2) with j4|j4
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,j2,q4,q0,q3,q9,j1,j4]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,j0,j3,j4]
              ·rcases splitMultiple53 hb0 (by decide) (2) with j4|j4
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,um,ie,high.eq,j2,q0,q3,q6,q9,j4]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,j0,j3,j4]
             ·rcases step53 r (347) with j1|j1
              ·rcases splitGap53 h.q.hp (by decide) (173) with j4|j4
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j7|j7
                ·rcases splitMultiple53 hb0 (by decide) (2) with f1|f1
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,j9,j3,j1,f1]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.bi,ie,high.eq,high.w5,j2,j6,q0,q3,j0,f1]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ya,hg,ie,high.eq,high.w5,q6,j4,j7]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,j1,j4]
              ·rcases step53 w (688) with j4|j4
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with j7|j7
                ·rcases splitMultiple53 hb0 (by decide) (2) with f1|f1
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,j2,q4,q0,q3,j3,j7,f1]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,j2,q4,q0,q3,j1,j7,f1]
                ·rcases splitMultiple53 hb0 (by decide) (2) with f1|f1
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,high.eq,j2,q4,q0,q3,j3,j4,f1]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ya,hg,j2,q4,q3,j1,j4,j7,f1]
               ·rcases step53 k (344) with j7|j7
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,ie,q6,j4,j7]
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with f1|f1
                 ·rcases step53 r (349) with f8|f8
                  ·rcases splitGap53 h.q.hp (by decide) (174) with f7|f7
                   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.w5,q0,q6,j4,f7]
                   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,f8,f7]
                  ·rcases splitMultiple53 hb0 (by decide) (2) with f7|f7
                   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,high.eq,q0,j4,j7,f1,f7]
                   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,ay,high.eq,q4,j6,q0,q3,f1,f8,f7]
                 ·rcases splitMultiple53 hb0 (by decide) (2) with f8|f8
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,high.eq,q4,j6,q0,q3,j7,f8]
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.bi,ya,ie,high.eq,high.w5,j2,j6,q0,q3,f1,f8]
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.so,h.pay.pos,ya,hg,ie,high.eq,q4,j6,q5,q3,q6,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,uv,ie,high.eq,high.w5,q4,j6,q1,q0,q3,q6,q8]
        ·rcases step53 k (341) with q6|q6
         ·rcases splitMultiple53 hb0 (by decide) (2) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,ya,hg,ie,high.eq,q4,q5,q3,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q0,q6,q8]
         ·rcases splitGap53 h.q.hp (by decide) (171) with q8|q8
          ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,j9,q6,q8,q9]
           ·rcases splitGap53 h.modT (by decide) (173) with j0|j0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,ya,ie,high.w5,q4,j6,q1,q0,q5,q8,q9,j0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.pay.floor,ya,ie,high.w5,q4,q1,q0,q5,q9,j0]
          ·rcases step53 k (342) with q9|q9
           ·rcases step53 w (685) with j0|j0
            ·rcases step53 r (344) with j3|j3
             ·rcases splitMultiple53 hb0 (by decide) (2) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,j9,q6,j3,j1]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q9,j0,j1]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j1|j1
              ·rcases splitGap53 h.q.hp (by decide) (172) with j4|j4
               ·rcases splitMultiple53 hb0 (by decide) (2) with j7|j7
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,j9,q6,j4,j7]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,j0,j3,j7]
               ·rcases splitMultiple53 hb0 (by decide) (2) with j7|j7
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.pay.floor,uv,ay,ie,high.eq,q4,j6,q0,q6,j1,j7]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,j0,j3,j7]
              ·rcases step53 e (0) with j4|j4
               ·rcases splitMultiple53 hb0 (by decide) (2) with j7|j7
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.so,h.pay.floor,uv,ie,high.eq,q4,j6,q0,q6,j4,j7]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,j0,j3,j7]
               ·rcases step53 b (0) with j7|j7
                ·rcases splitMultiple53 hb0 (by decide) (2) with f1|f1
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.so,h.pay.floor,uv,high.eq,q4,j6,q0,q6,j0,j4,j7,f1]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,j0,j3,f1]
                ·rcases splitMultiple53 hb0 (by decide) (2) with f1|f1
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.floor,uv,ie,high.eq,q4,j6,q0,q6,j0,f1]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q9,j0,j3,f1]
            ·rcases step53 T (7) with j3|j3
             ·rcases splitMultiple53 hb0 (by decide) (2) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.b0,h.so,ie,high.eq,q4,j6,q0,q6,j0,j3,j1]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q8,q9,j1]
             ·rcases splitGap53 h.modT (by decide) (1) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[um,j3,j1]
              ·rcases splitMultiple53 hb0 (by decide) (2) with j4|j4
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.pay.floor,ie,high.eq,q4,j6,q0,q9,j0,j4]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q8,q9,j4]
           ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.floor,uv,ie,high.eq,q4,j6,q0,q9,j0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,ie,high.eq,high.w5,q4,j6,q0,q8,j0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,ie,lm,high.eq,q4,j9,j6,q0,f0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,ie,lm,high.eq,q4,j9,j6,q0,f0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,cm,ie,lm,high.eq,q4,j9,j6,f0]
  ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
   ·rcases splitGap53 h.q.hp (by decide) (204) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,ut,cm,hg,la,high.eq,q4,q2]
    ·rcases step53 a (0) with q1|q1
     ·rcases h.bucket hg with q0|⟨q0,f0⟩|⟨q0,f0⟩|⟨q0,f0⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pos,h.pay.pole.1,un,av,ie,la,high.eq,q2,q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.pay.pos,h.pay.pole.1,ut,ie,la,hw,high.eq,q4,q1,q0,f0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q4,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q4,q0]
     ·rcases step53 k (307) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,q4,q2,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,high.eq,q4,q2,q1,q0]
   ·rcases h.bucket hg with q2|⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,ya,high.eq,high.w2,j2,j8,q4,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,ut,ie,la,high.eq,high.w2,j2,q2,j6]
    ·rcases splitGap53 h.q.hp (by decide) (511) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q2,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.ha,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ie,high.eq,high.w2,j2,q2,j6,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,cm,ie,la,high.eq,high.w2,j2,f3,j6]
  ·rcases h.vCases with q4|⟨q4,j5,j9,f4,g5,y4⟩
   ·rcases step53 b (0) with q2|q2
    ·rcases splitGap53 h.q.hp (by decide) (170) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,hg,lm,j2,q4,q1]
     ·rcases h.bucket hg with q0|⟨q0,f0⟩|⟨q0,f0⟩|⟨q0,f0⟩
      ·rcases step53 a (2) with q5|q5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,ay,high.eq,j2,f3,q4,q1,q0,q3]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,f3,q5,q6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pole.1,ut,high.eq,j2,j8,q4,q2,q1,q0,q5,q6]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,ut,hg,high.eq,j2,f3,q3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.pay.pole.1,h.pay.floor,ut,high.eq,high.w5,j2,j8,q4,q2,q0,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,lm,la,high.eq,j2,q4,q2,q0,f0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,lm,la,high.eq,j2,q4,q2,q0,f0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,lm,la,high.eq,j2,q4,q2,f0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,j2,q4,q2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,f3,q4,j5]
  ·rcases splitGap53 h.q.hp (by decide) (170) with q4|q4
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,j2,q4]
   ·rcases h.bucket hg with q2|⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,j2,q4,q2,q1]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,ut,hg,ie,high.eq,j2,j8,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,ie,high.eq,high.w5,j8,q4,q2,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ie,lm,high.eq,j2,q2,j6]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,j2,q1]
     ·rcases step53 k (1023) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,high.eq,j2,q2,q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ie,lm,high.eq,j2,f3,q2,j6,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,ie,lm,high.eq,j2,j6]
  ·rcases splitGap53 h.q.hp (by decide) (170) with q4|q4
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,j2,q4]
   ·rcases h.bucket hg with q2|⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,j2,q4,q2,q1]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,hg,ie,high.eq,j2,j8,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.pay.pole.1,ut,ie,high.eq,high.w5,j8,q4,q2,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ie,lm,high.eq,j2,q2,j6]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,j2,q1]
     ·rcases step53 k (1023) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,ie,high.eq,j2,q2,q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ie,lm,high.eq,j2,f3,q2,j6,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,cm,ie,lm,high.eq,j2,j6]
theorem payE1024unit433:EvenRules53 1024 ⟨260000002000,260000002000,-91291241363,-36552151587,82197782768,-45645621181,-36552157587,0,27458693992,260000002000,12889681123,5630828976,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q7|q7|q7
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,ezr,q7]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.floor,um,rb,ezr,erz,az,hz.hw,q7]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,ut,uv,ez,kz,kwz,q7]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (4) with q7|q7
  ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,ue,hg,ie,q4]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hw,q7,q4]
  ·rcases h.fix with q4|⟨q4,j5,j9⟩
   ·rcases step53 r (1) with q2|q2
    ·rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·rcases step53 w (0) with q0|q0
      ·rcases step53 p (2) with q5|q5
       ·rcases step53 r (0) with q3|q3
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,re,ut,rb,ie,q7,q4,q0,q5,q3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.pay.pos,h.pay.floor,ut,av,hg,q7,q4,q1,q0,q3]
       ·rcases step53 r (0) with q3|q3
        ·rcases splitMultiple53 hb0 (by decide) (0) with q6|q6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,re,ut,rb,hg,ie,q7,q4,q3,q6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,re,ut,rb,hg,ie,q4,q0,q3,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.pay.floor,ut,av,hg,q7,q4,q1,q0,q5,q3]
      ·rcases step53 r (0) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,re,ie,hw,q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.pay.pos,h.pay.floor,ut,av,hg,hw,q7,q4,q1,q5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,q2,q1]
    ·rcases step53 k (5) with q1|q1
     ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.pay.pos,h.pay.floor,ut,hg,ie,q7,q4,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hw,q1,q0]
     ·rcases step53 r (3) with q0|q0
      ·rcases splitGap53 h.q.hp (by decide) (1) with q5|q5
       ·rcases step53 w (2) with q3|q3
        ·rcases splitMultiple53 hb0 (by decide) (0) with q6|q6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.pay.floor,ut,hg,ie,q4,q1,q5,q6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,ut,rb,hg,ie,q4,q2,q3,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.pay.pos,h.pay.floor,ut,hg,ie,hw,q4,q5,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,q0,q5]
      ·rcases step53 k (6) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.pay.pos,h.pay.floor,ut,hg,ie,q4,q1,q3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hw,q5,q3]
       ·rcases step53 r (5) with q3|q3
        ·rcases splitGap53 h.q.hp (by decide) (2) with q6|q6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.pay.pos,h.pay.floor,ut,hg,ie,hw,q4,q5,q6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,q3,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.pos,h.pay.floor,ut,hg,ie,hw,q4,q3]
   ·rcases h.cash67 with q2|⟨q2,j6⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.pay.pos,h.pay.floor,av,hg,hw,q7,j5,j6]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨q7,j2⟩|⟨q7,j2,f3,j8⟩|⟨q7,j2,f3,j8⟩|⟨q7,j2,f3,j8,f9⟩|⟨q7,j2,f3,j8,f9⟩
  ·rcases h.cash67 with q4|⟨q4,j5⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q4]
   ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
    ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,uv,av,cm,hg,high.eq,q7,q2,q1]
     ·rcases h.bucket hg with q0|⟨q0,f0⟩|⟨q0,f0⟩|⟨q0,f0⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,um,uv,lm,high.eq,high.w5,j2,j5,q2,q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,uv,av,lm,high.eq,q7,j2,q2,q0,f0]
      ·rcases step53 r (2049) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,av,ie,lm,q7,q2,q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,uv,high.eq,high.w5,q7,j2,q2,q0,f0,q5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,uv,av,cm,lm,high.eq,q7,j2,q2,f0]
    ·rcases splitGap53 h.q.hp (by decide) (341) with q1|q1
     ·rcases step53 k (683) with q0|q0
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q1,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.w5,q1,q0,q5]
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,hg,high.eq,q1,q0,q5]
       ·rcases h.bucket hg with q3|⟨q3,f5⟩|⟨q3,f5⟩|⟨q3,f5⟩
        ·rcases splitGap53 h.modT (by decide) (343) with q6|q6
         ·rcases step53 w (1365) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.ha,un,av,hg,high.eq,j5,q1,q5,q6,q8]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,av,ie,lm,high.eq,j5,q1,q5,q3,q6,q8]
         ·rcases h.uCases with q8|⟨q8,o8,o1,o9,t0⟩
          ·rcases step53 p (1307) with q9|q9
           ·rcases step53 w (1365) with j0|j0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.pay.floor,hg,ie,high.eq,q5,q9,j0]
            ·rcases splitGap53 h.modT (by decide) (344) with j3|j3
             ·rcases step53 p (1306) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,un,ie,lm,high.eq,j5,q1,q5,q3,j0,j3,j1]
              ·rcases h.vCases with j4|⟨j4,t1,t2,t3,o2,t4⟩
               ·rcases step53 a (0) with j7|j7
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,q3,j0,j7]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,lm,high.eq,j5,q1,q5,q3,q8,j3,j1,j4,j7]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[un,q6,o2]
             ·rcases step53 p (1294) with j1|j1
              ·rcases step53 a (0) with j4|j4
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,q3,j0,j4]
               ·rcases step53 p (1293) with j7|j7
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.pay.floor,ie,lm,high.eq,q1,q5,q3,j7]
                ·rcases step53 k (852) with f1|f1
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,q5,q3,f1]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.pay.floor,lm,high.eq,q1,q3,j1,f1]
              ·rcases step53 k (852) with j4|j4
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,q5,q3,j4]
               ·rcases step53 a (0) with j7|j7
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,q3,j0,j7]
                ·rcases step53 p (1300) with f1|f1
                 ·rcases step53 T (1380) with f8|f8
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.pay.floor,un,lm,high.eq,j5,q1,q3,j4,f1,f8]
                  ·rcases splitGap53 h.modT (by decide) (345) with f7|f7
                   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q8,f8,f7]
                   ·rcases step53 r (682) with y1|y1
                    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,j7,y1]
                    ·rcases step53 w (1366) with y2|y2
                     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.floor,hg,q1,q8,j4,j7,f7,y1,y2]
                     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,high.eq,q1,q3,y2]
                 ·rcases h.vCases with f8|⟨f8,t5,t6,t7,o3,t8⟩
                  ·rcases step53 i (0) with f7|f7
                   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.pay.floor,high.eq,high.w5,q1,q3,q9,j4,j7,f7]
                   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,ie,lm,high.eq,j5,q3,q8,j4,j7,f1,f7]
                  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[un,j3,o3]
           ·rcases step53 w (1365) with j0|j0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.ha,h.pay.floor,un,av,hg,ie,high.eq,j5,q1,q5,j0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,ie,lm,high.eq,high.w2,j5,q1,q3,q6,q8,q9,j0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,q1,o1]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q1,q3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q1,q3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,q1,q3]
     ·rcases h.bucket hg with q0|⟨q0,f0⟩|⟨q0,f0⟩|⟨q0,f0⟩
      ·rcases h.uCases with q5|⟨q5,f6,g0,g1,t9⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
        ·rcases splitGap53 h.q.hp (by decide) (409) with q6|q6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,hg,ie,la,high.eq,q2,q5,q3,q6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,hg,ie,q2,q5,q3,q6]
        ·rcases step53 p (1328) with q6|q6
         ·rcases step53 T (1364) with q8|q8
          ·rcases step53 k (853) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,un,ie,lm,high.eq,high.w5,j5,q0,q3,q6,q8,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.pay.floor,ie,high.eq,high.w5,j5,q0,q5,q6,q8,q9]
          ·rcases step53 k (853) with q9|q9
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j0|j0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q1,q0,q3,q9,j0]
            ·rcases splitGap53 h.modT (by decide) (342) with j3|j3
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,ya,ie,high.eq,high.w5,j5,q0,q5,q3,q9,j0,j3]
             ·rcases step53 r (684) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ya,hg,ie,lm,q1,j0,j1]
              ·rcases step53 e (0) with j4|j4
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.w5,q0,q3,q9,j1,j4]
               ·rcases splitGap53 h.modT (by decide) (344) with j7|j7
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.2,h.pay.floor,high.eq,high.w5,j5,q0,q5,q3,j1,j4,j7]
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.floor,high.eq,high.w5,q0,q5,q3,j1,j4,j7]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j0|j0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.pay.floor,ay,ie,high.eq,j5,q1,q0,q5,q6,q9,j0]
            ·rcases step53 r (684) with j3|j3
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ya,hg,ie,lm,q1,j0,j3]
             ·rcases splitGap53 h.modT (by decide) (342) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.pay.floor,ie,high.eq,high.w5,j5,q0,q5,q6,q9,j1]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.pay.floor,ie,high.eq,high.w5,q0,q5,q6,q9,j3,j1]
         ·rcases step53 k (853) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,ie,high.eq,high.w5,j5,q1,q0,q5,q3,q6,q8]
          ·rcases step53 T (1369) with q9|q9
           ·rcases step53 p (1333) with j0|j0
            ·rcases step53 r (684) with j3|j3
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.pay.floor,un,lm,high.eq,j5,q0,q8,q9,j0,j3]
             ·rcases splitGap53 h.q.hp (by decide) (342) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.pay.floor,un,high.eq,high.w5,j5,q0,q8,q9,j0,j3,j1]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.floor,ie,high.eq,high.w5,j5,q0,q5,q8,j1]
            ·rcases splitGap53 h.modT (by decide) (342) with j3|j3
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,ay,ie,lm,high.eq,j5,q0,q5,q8,j3,j1]
              ·rcases splitGap53 h.q.hp (by decide) (342) with j4|j4
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,ya,high.eq,high.w2,high.w5,j5,q0,q5,q8,j3,j1,j4]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,ie,high.eq,high.w5,j5,q0,q5,q8,j0,j4]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[un,q9,j3]
           ·rcases splitGap53 h.modT (by decide) (342) with j0|j0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q9,j0]
            ·rcases step53 w (1366) with j3|j3
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.floor,ie,high.eq,q1,q0,q5,q8,j0,j3]
             ·rcases step53 r (684) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q1,q0,j3,j1]
              ·rcases splitGap53 h.q.hp (by decide) (342) with j4|j4
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.floor,high.eq,high.w2,high.w5,j5,q0,q5,q6,q8,j1,j4]
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.floor,ie,high.eq,high.w5,q0,q5,q8,j0,j4]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,uv,hg,high.eq,q2,q5,g0,q3]
        ·rcases step53 k (853) with q6|q6
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q1,q0,q3,q6,q8]
          ·rcases step53 r (684) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ya,hg,ie,lm,q1,q8,q9]
           ·rcases step53 e (0) with j0|j0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.w5,q0,q3,q6,q9,j0]
            ·rcases splitGap53 h.modT (by decide) (344) with j3|j3
             ·rcases step53 p (1298) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,uv,high.eq,high.w5,j5,q0,q5,q3,q9,j0,j3,j1]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.floor,uv,high.eq,high.w5,j5,q0,q5,q3,q9,j0,j1]
             ·rcases step53 p (1290) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.pay.floor,ie,high.eq,high.w5,q1,q0,q3,j1]
              ·rcases step53 a (5) with j4|j4
               ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.pay.floor,um,ie,high.eq,q0,q3,q9,j0,j3,j4]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j7|j7
                ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j4,j7]
                ·rcases step53 r (685) with f1|f1
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,high.w5,j4,f1]
                 ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.floor,uv,high.eq,high.w5,q0,q5,q3,j0,j3,j1,f1]
         ·rcases splitGap53 h.modT (by decide) (342) with q8|q8
          ·rcases splitGap53 h.q.hp (by decide) (342) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,uv,lm,high.eq,j5,q0,q5,g0,q6,q8,q9]
           ·rcases step53 w (1368) with j0|j0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,uv,high.eq,j5,q0,q5,q6,q8,q9,j0]
            ·rcases splitGap53 h.modT (by decide) (341) with j3|j3
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.pay.floor,uv,high.eq,high.w5,j5,q0,q5,q6,j3]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.floor,um,ie,high.eq,high.w5,q0,q6,j0,j3]
          ·rcases step53 p (1333) with q9|q9
           ·rcases step53 r (684) with j0|j0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,hg,ie,lm,q1,g0,j0]
            ·rcases splitGap53 h.q.hp (by decide) (342) with j3|j3
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.pay.floor,um,ie,high.eq,high.w5,j5,q0,q6,j0,j3]
             ·rcases step53 w (1368) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.floor,um,ie,high.eq,q0,q6,q8,j3,j1]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.floor,um,ie,high.eq,high.w5,q0,q6,q8,j1]
           ·rcases step53 r (684) with j0|j0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,hg,ie,lm,q1,g0,j0]
            ·rcases splitGap53 h.q.hp (by decide) (342) with j3|j3
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.floor,uv,high.eq,high.w5,q0,q5,q6,q8,q9,j0,j3]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.pay.floor,uv,high.eq,high.w5,q0,q5,q8,q9,j3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,av,ie,lm,high.eq,high.w2,j5,q2,q0,f0]
      ·rcases step53 k (2049) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (8) with q3|q3
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.ha,h.pay.pos,av,ie,high.eq,high.w2,q2,q0,f0,q3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.w5,q0,q5,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,av,ie,lm,high.eq,high.w2,j5,q0,f0,q5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,av,cm,ie,lm,high.eq,high.w2,j5,q2,f0]
  ·rcases splitGap53 h.q.hp (by decide) (341) with q4|q4
   ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q4,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,ut,cm,high.eq,high.w2,q7,j8,q4,q2]
   ·rcases h.bucket hg with q2|⟨q2,j6⟩|⟨q2,j6⟩|⟨q2,j6⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q1,f2⟩|q1|⟨q1,f2,y5,g4⟩|⟨q1,f2,y5,g4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q1]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
      ·rcases splitGap53 h.q.hp (by decide) (409) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,ut,hg,ie,la,high.eq,q7,q0,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.pay.pos,ut,ie,high.eq,q7,q2,q1,q0,q5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,ut,ie,high.eq,q7,j8,q4,q2,q1,q0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,f2,q0]
      ·rcases step53 k (684) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,hg,ie,high.eq,q7,f2,q3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,j2,q4,q2,q5,q3]
       ·rcases splitGap53 h.q.hp (by decide) (342) with q3|q3
        ·rcases h.vCases with q6|⟨q6,g6,w0,w1,w3,w4⟩
         ·rcases step53 p (9) with q8|q8
          ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,f2,q5,q3,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,j2,q2,g4,q3,q8,q9]
          ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,f2,q5,q3,q9]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,ut,ie,high.eq,q7,j2,q2,f2,g4,q3,q6,q9]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[f2,g6]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.floor,ut,ie,high.eq,q7,q2,f2,q5,q6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,ut,ie,high.eq,q7,j2,q2,g4,q3,q6]
     ·rcases h.vCases with q0|⟨q0,f0,y3,g2,w6,w7⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.floor,ut,hg,high.eq,q7,y5,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,ut,high.eq,q7,j2,f3,q4,q2,g4,q0,q5]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[f2,f0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.pay.pos,ut,high.eq,high.w2,q7,j2,j8,q2,j6]
    ·rcases step53 k (2049) with q1|q1
     ·rcases splitMultiple53 hb0 (by decide) (8) with q0|q0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.ha,h.pay.pos,ut,ie,high.eq,high.w2,q7,q2,j6,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,high.eq,high.w5,j2,q2,q1,q0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,ut,ie,high.eq,q7,j2,j8,q2,j6,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.pay.pos,ut,cm,high.eq,high.w2,q7,j2,j8,j6]
  ·rcases h.vCases with q4|⟨q4,j5,j9,f4,g5,y4⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.floor,ut,cm,hg,high.eq,q7,j2,f3,q2]
    ·rcases h.bucket hg with q1|⟨q1,f2⟩|⟨q1,f2⟩|⟨q1,f2⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨q0,f0⟩|q0|⟨q0,f0,y3,g2⟩|⟨q0,f0,y3,g2⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q7,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,ut,lm,high.eq,q7,j2,j8,q4,q2,q1,q0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,ut,high.eq,q7,j2,q4,q2,q1,f0,y3,g2]
      ·rcases step53 i (0) with q5|q5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (139) with q3|q3
        ·rcases splitGap53 h.q.hp (by decide) (418) with q6|q6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,ut,high.eq,high.w5,q7,j2,q4,q2,q1,g2,q5,q6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,ut,ay,high.eq,q7,j2,q4,q2,q1,g2,q3,q6]
        ·rcases step53 p (1361) with q6|q6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.pay.floor,high.eq,high.w5,j2,q4,q2,q1,g2,q5,q6]
         ·rcases step53 e (0) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,j2,q4,q8]
          ·rcases splitGap53 h.q.hp (by decide) (418) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ya,hg,high.eq,high.w5,q5,q3,q9]
           ·rcases step53 p (1363) with j0|j0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.pay.floor,high.eq,high.w5,q2,q1,q5,q8,q9,j0]
            ·rcases step53 w (1490) with j3|j3
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.pay.floor,ut,high.eq,q7,q4,q2,q1,q5,q8,q9,j3]
             ·rcases splitGap53 h.q.hp (by decide) (419) with j1|j1
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,q1,q5,j3,j1]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.pay.floor,ut,high.eq,high.w5,q7,q4,q1,q8,j0,j1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,j2,q4,q5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.pay.pos,ut,lm,high.eq,q7,j2,j8,q4,q1,f2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.pay.pos,ut,lm,high.eq,q7,j2,j8,q4,q1,f2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.pay.pos,ut,cm,lm,high.eq,q7,j2,j8,q4,f2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,f3,q4,j5]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,j2,q4]
   ·rcases step53 k (683) with q2|q2
    ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,j2,q2,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,ie,lm,high.w5,q2,q1]
    ·rcases h.bucket hg with q1|⟨q1,f2⟩|⟨q1,f2⟩|⟨q1,f2⟩
     ·rcases step53 p (2) with q0|q0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,high.eq,high.w5,j8,q2,q1,q0,q5]
       ·rcases step53 p (1) with q3|q3
        ·rcases step53 w (1368) with q6|q6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ya,ie,j8,q2,q5,q3,q6]
         ·rcases step53 a (7) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,high.w5,j8,q2,q1,q3,q6,q8]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,q8,q9]
           ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,j2,j8,q3,j0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.eq,high.w5,j8,f9,q1,q3,j0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,j2,j8,q0,q6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.eq,high.w5,j8,f9,q1,q0,q6]
      ·rcases step53 r (685) with q5|q5
       ·rcases splitGap53 h.q.hp (by decide) (342) with q3|q3
        ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,j2,q2,q3,q6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,ut,ie,lm,high.eq,q7,j8,q1,q3,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,q5,q3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with q3|q3
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,j2,q1,q5,q3]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,ut,hg,ie,high.eq,q7,j2,j8,q6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,ut,ie,high.eq,high.w5,q7,j8,q1,q5,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,ut,ya,ie,lm,high.eq,q7,j8,q4,q1,f2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,ut,ya,ie,lm,high.eq,q7,j8,q4,q1,f2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,ut,ya,cm,ie,lm,high.eq,q7,j8,q4,f2]
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,j2,q4]
   ·rcases step53 k (683) with q2|q2
    ·rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,j2,q2,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,ie,lm,high.w5,q2,q1]
    ·rcases h.bucket hg with q1|⟨q1,f2⟩|⟨q1,f2⟩|⟨q1,f2⟩
     ·rcases step53 p (2) with q0|q0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,high.eq,high.w5,j8,q2,q1,q0,q5]
       ·rcases step53 p (1) with q3|q3
        ·rcases step53 w (1368) with q6|q6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ya,ie,j8,q2,q5,q3,q6]
         ·rcases step53 a (7) with q8|q8
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,high.w5,j8,q2,q1,q3,q6,q8]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with q9|q9
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,q8,q9]
           ·rcases splitMultiple53 hb0 (by decide) (2) with j0|j0
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,j2,j8,q3,j0]
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.eq,high.w5,j8,f9,q1,q3,j0]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,ie,high.eq,j2,j8,q0,q6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.eq,high.w5,j8,f9,q1,q0,q6]
      ·rcases step53 r (685) with q5|q5
       ·rcases splitGap53 h.q.hp (by decide) (342) with q3|q3
        ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,j2,q2,q3,q6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,ut,ie,lm,high.eq,q7,j8,q1,q3,q6]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,q5,q3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with q3|q3
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,j2,q1,q5,q3]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,ut,hg,ie,high.eq,q7,j2,j8,q6]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,ut,ie,high.eq,high.w5,q7,j8,q1,q5,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,ut,ya,ie,lm,high.eq,q7,j8,q4,q1,f2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,ut,ya,ie,lm,high.eq,q7,j8,q4,q1,f2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.pay.pos,ut,ya,cm,ie,lm,high.eq,q7,j8,q4,f2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

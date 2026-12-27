import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
section ProofsPriceNativeE1024x69
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem SpanE1024new69:EvenRules53 1024 ⟨14215442,11107347,-10684302,5000429,3754182,-6279375,-4982801,0,1225929,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q1|q1|q1
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,q1]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,erz,q1]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,kwz,q1]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,re,un,ut,uv,hg,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o3:=h.q.he.2;have o8:=h.q.hi;have t7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q1|⟨q1,j2,g5,f1,f6,g6⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
   ·linarith only[o3,o8,h.q.hv.1,h.b0,t7,un,ut,cm,hg,la,high.eq,q3]
   ·rcases h.bucket hg with q0|⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0⟩
    ·linarith only[h.q.hc,o3,o8,h.bi,un,ut,lm,high.eq,high.w5,q1,q3,q0]
    ·linarith only[o3,o8,h.b0,t7,un,ut,lm,la,high.eq,q1,q0,j0]
    ·linarith only[o3,o8,h.b0,t7,un,ut,lm,la,high.eq,q1,q0,j0]
    ·linarith only[o3,o8,h.b0,t7,un,ut,cm,lm,la,high.eq,q1,j0]
  ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
   ·linarith only[o3,o8,h.b0,t7,y8,un,cm,hg,high.eq,q1,j2,q3]
   ·rcases h.bucket hg with q0|⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0⟩
    ·linarith only[h.q.hc,o3,o8,h.bi,y8,un,high.eq,high.w2,q1,j2,q3,q0]
    ·linarith only[o3,o8,h.bi,t7,y8,un,high.eq,high.w2,q1,j2,q0,j0]
    ·linarith only[o3,o8,h.bi,t7,y8,un,high.eq,high.w2,q1,j2,q0,j0]
    ·linarith only[o3,o8,h.bi,t7,y8,un,cm,high.eq,high.w2,q1,j2,j0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPriceNativeE1024x69
section ProofsPriceNativeE2048x69
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem SpanE2048new69 {P:ℤ} (hp0:2048≤P):EvenRules53 P ⟨14215442,11107347,-10684302,5000429,3754182,-6279375,-4982801,0,1225929,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q1|q1|q1
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,q1]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,hmin,erz,q1]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,hmin,kwz,q1]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,re,un,ut,uv,hmin,hg,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.pole.1;have o3:=h.q.he.2;have o8:=h.q.hi;have t7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with q1|⟨q1,j2,g5,f1,f6,g6⟩
  ·rcases splitMultiple53 hb0 (by omega) (2) with q3|q3
   ·linarith only[h.q.hc,o3,o8,h.q.hv.1,h.b0,t7,un,ut,hmin,hg,la,high.eq,q3]
   ·rcases h.bucket hg with q0|⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0⟩
    ·linarith only[h.q.hc,o3,o8,h.bi,un,ut,hmin,lm,high.eq,high.w5,q1,q3,q0]
    ·linarith only[o3,o8,h.b0,t7,un,ut,hmin,lm,la,high.eq,q1,q0,j0]
    ·linarith only[o3,o8,h.b0,t7,un,ut,cm,hmin,lm,la,high.eq,q1,q0]
    ·linarith only[o3,o8,h.b0,t7,un,ut,cm,hmin,lm,la,high.eq,q1,j0]
  ·rcases splitMultiple53 hb0 (by omega) (2) with q3|q3
   ·linarith only[h.q.hc,o3,o8,h.b0,t7,y8,un,hmin,hg,high.eq,q1,j2,q3]
   ·rcases h.bucket hg with q0|⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0⟩
    ·linarith only[h.q.hc,o3,o8,h.bi,y8,un,hmin,high.eq,high.w2,q1,j2,q3,q0]
    ·linarith only[o3,o8,h.bi,t7,y8,un,hmin,high.eq,high.w2,q1,j2,q0,j0]
    ·linarith only[o3,o8,h.bi,t7,y8,un,cm,hmin,high.eq,high.w2,q1,j2,q0]
    ·linarith only[o3,o8,h.bi,t7,y8,un,cm,hmin,high.eq,high.w2,q1,j2,j0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPriceNativeE2048x69
section ProofsPriceNativeE128x69
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem SpanE128new69:EvenRules53 128 ⟨14254922,11127084,-10703293,5034487,3735666,-1243889,-5002021,0,1243889,2000,0,6000,6000,0,0,0,0⟩:=by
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
  rcases splitGap53 h.q.hp (by decide) (42) with q1|q1
  ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q1,q3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,cm,hg,lm,high.w2,q1,q3]
  ·rcases h.bucket hg with q3|⟨q3,f3⟩|⟨q3,f3⟩|⟨q3,f3⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨q0,j0⟩|q0|⟨q0,j0,f4,y0⟩|⟨q0,j0,f4,y0⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
     ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,av,hg,high.eq,q0,q5,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,uv,lm,high.eq,high.w5,q3,q0,q5,q2]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,un,hg,la,high.eq,q5,q2]
      ·rcases h.vCases with q6|⟨q6,f8,y1,g7,g8,y2⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,lm,high.eq,high.w5,q3,q5,q2,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,g8]
    ·rcases step53 k (85) with q5|q5
     ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,hg,la,high.eq,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q1,q3,q5,q2]
     ·rcases h.vCases with q2|⟨q2,j4,j7,j6,f9,y6⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,high.eq,q3,q0,q5,q2,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ut,high.eq,q1,q3,q0,q2,q6]
      ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q0,q5,q2,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,q1,q3,q0,q2,q6]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j0,q5]
     ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,hg,high.eq,j0,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,q3,f4,q5,q2]
    ·rcases h.vCases with q5|⟨q5,q8,j1,j3,j8,g9⟩
     ·rcases h.mains60 high.toHigh53 with ⟨q2,j4⟩|⟨q2,j4,j7,j6⟩|⟨q2,j4,j7,j6⟩|⟨q2,j4,j7,j6,f9⟩|⟨q2,j4,j7,j6,f9⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q0,q2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j0,q6]
       ·rcases step53 w (171) with q4|q4
        ·rcases step53 k (85) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,q1,f4,q4,q7]
         ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,hg,high.eq,f4,q4,q7,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,high.eq,j0,q5,q4,q9]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,hg,high.eq,f4,q7]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q3,q5,j4,j7,q4,q7]
      ·rcases step53 a (2) with q6|q6
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j0,q4]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,f4,q6,q7]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q1,q3,q5,j4,q6,q7]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,hg,high.eq,f4,q4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,high.w5,q3,q5,j4,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j0,q6]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,j4,q4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,high.w5,q3,q5,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j0,q6]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,j4,q4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,high.w5,q3,q5,q4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[j0,q8]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,q3,f3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.ha,h.bi,h.so,un,ut,lm,la,high.eq,high.w2,q3,f3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,cm,lm,la,high.eq,high.w2,f3]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPriceNativeE128x69
section ProofsPriceUnitE512x69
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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q1|q1
  ·rcases h.vCases with q3|⟨q3,f3,f7,g0,y3,y4⟩
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.b0,h.so,h.pay.pos,h.pay.pole.1,re,un,ue,hg,hw,q3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,hw,q3,q0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·rcases step53 w (-1) with q5|q5
     ·rcases step53 k (1) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,hg,q3,f7,g0,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,hg,q3,f7,q5,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,q3,q0,q5]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,q1,q3,q0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,uv,hg,q1,q3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,un,uv,av,rb,hg,hw,q3,q0]
   ·rcases step53 k (3) with q0|q0
    ·rcases h.vCases with q5|⟨q5,q8,j1,j3,j8,g9⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,hw,q1,q5]
     ·rcases splitMultiple53 hb0 (by decide) (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,hg,q1,q5,j3,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,q0,q5,q2]
    ·rcases splitGap53 h.q.hp (by decide) (1) with q5|q5
     ·rcases splitMultiple53 hb0 (by decide) (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,uv,av,hg,q0,q5,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,un,uv,av,rb,hg,hw,q5,q2]
     ·rcases step53 k (4) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,hw,q5,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,hg,hw,q2]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q1|⟨q1,j2,g5,f1,f6,g6⟩
  ·rcases splitGap53 h.q.hp (by decide) (170) with q3|q3
   ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,q3,q0]
    ·rcases h.mains60 high.toHigh53 with ⟨q5,q8⟩|⟨q5,q8,j1,j3⟩|⟨q5,q8,j1,j3⟩|⟨q5,q8,j1,j3,j8⟩|⟨q5,q8,j1,j3,j8⟩
     ·rcases h.cash67 with q2|⟨q2,j4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,cm,hg,high.eq,high.w2,q3,q0,j4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,cm,high.eq,high.w2,q3,q0,q8,j3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,hg,lm,q1,q3,q8]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,q3,q8]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,q3,q8]
   ·rcases h.bucket hg with q0|⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q5,q8⟩|q5|⟨q5,q8,j1,j3⟩|⟨q5,q8,j1,j3⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
      ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,av,hg,high.eq,q5,q2,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,um,ie,lm,high.eq,high.w5,q1,q3,q0,q8,q2,q6]
      ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,un,hg,la,high.eq,q1,q2,q6]
       ·rcases h.cash67 with q4|⟨q4,j9⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.floor,un,ie,lm,high.eq,high.w5,q1,q3,q0,q6,j9]
     ·rcases step53 k (341) with q2|q2
      ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,la,high.eq,q1,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q0,q2,q6]
      ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,high.eq,q1,q0,q5,q2,q6]
       ·rcases h.mains60 high.toHigh53 with ⟨q4,j9⟩|⟨q4,j9,g1,g2⟩|⟨q4,j9,g1,g2⟩|⟨q4,j9,g1,g2,y5⟩|⟨q4,j9,g1,g2,y5⟩
        ·rcases h.cash67 with q7|⟨q7,g3⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q7]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,high.eq,q1,q3,q0,q5,q6,g3]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q1,q3,q0,q5,q6,j9,g2]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,high.eq,q1,q3,q0,q5,j9,g1]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,high.eq,q3,q0,q5,j9]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,high.eq,q3,q0,q5,j9]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,q8,q2]
      ·rcases splitMultiple53 hb0 (by decide) (2) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,hg,high.eq,q1,q8,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.eq,q0,q8,j1,j3,q6]
     ·rcases h.mains60 high.toHigh53 with ⟨q2,j4⟩|⟨q2,j4,j7,j6⟩|⟨q2,j4,j7,j6⟩|⟨q2,j4,j7,j6,f9⟩|⟨q2,j4,j7,j6,f9⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,q8,q6]
       ·rcases step53 w (683) with q4|q4
        ·rcases step53 k (341) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,q3,j1,q4,q7]
         ·rcases splitMultiple53 hb0 (by decide) (2) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,hg,high.eq,j1,q4,q7,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,hg,high.eq,q1,q8,j3,j7,q4,q9]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,hg,high.eq,j1,q7]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q1,q0,j3,j4,j7,q4,q7]
      ·rcases step53 a (2) with q6|q6
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,q8,q4]
        ·rcases splitMultiple53 hb0 (by decide) (2) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,hg,high.eq,j1,q6,q7]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,q1,q3,q0,j3,j4,q6,q7]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,hg,high.eq,j1,j4,q4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,h.pay.floor,un,high.eq,high.w5,q1,q0,j3,j4,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,q8,q6]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,j4,j6,q4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,q1,q0,j6,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,q8,q6]
       ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,hg,ie,high.eq,j4,j6,q4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,q1,q0,j6,q4]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lm,la,high.eq,q1,q0,j0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lm,la,high.eq,q1,q0,j0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,lm,la,high.eq,high.w2,q1,j0]
  ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,high.eq,q1,j2,q3]
   ·rcases h.bucket hg with q0|⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q5,q8⟩|⟨q5,q8,j1,j3⟩|⟨q5,q8,j1,j3⟩|⟨q5,q8,j1,j3,j8⟩|⟨q5,q8,j1,j3,j8⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[f6,q5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,q1,j2,q3,q0,j3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q1,j2,j1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q1,j2,q8]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q1,j2,q8]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,high.eq,high.w2,q1,j2,q0,j0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,high.eq,high.w2,q1,j2,q0,j0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,high.eq,high.w2,q1,j2,j0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPriceUnitE512x69
section ProofsPriceNativeE64x69
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem SpanE64new69:EvenRules53 64 ⟨163218460,121595179,-191304931,54511082,41244251,-14156382,-55211897,4626426,14678461,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,un,ut,yn,ezr,erz,hz.hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q1|q1
  ·rcases h.vCases with q3|⟨q3,f3,f7,g0,y3,y4⟩
   ·rcases step53 k (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.so,un,ut,ue,yn,hg,hw,q3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,q3,q0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·rcases step53 w (-1) with q5|q5
     ·rcases step53 k (1) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,hg,q3,f7,g0,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,hg,q3,f7,q5,q2]
     ·rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,g0,q0,q5,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,un,yn,hg,ie,q1,q3,q2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,q1,q3,q0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,q1,q3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,q3,q0]
   ·rcases step53 k (3) with q0|q0
    ·rcases h.vCases with q5|⟨q5,q8,j1,j3,j8,g9⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,q1,q5]
     ·rcases splitMultiple53 hb0 (by decide) (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,hg,q1,q5,j3,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,q0,q5,q2]
    ·rcases splitGap53 h.q.hp (by decide) (1) with q5|q5
     ·rcases splitMultiple53 hb0 (by decide) (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,q0,q5,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,q5,q2]
     ·rcases step53 k (4) with q2|q2
      ·rcases h.vCases with q6|⟨q6,f8,y1,g7,g8,y2⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,hg,hw,q0,q6]
       ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,hg,q0,q6,g7,q4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,hw,q2,q6,q4]
      ·rcases splitGap53 h.q.hp (by decide) (2) with q6|q6
       ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,q2,q6,q4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,yn,hg,hw,q6,q4]
       ·rcases step53 k (5) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.b0,h.so,un,ut,yn,hg,ie,hw,q6,q4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,yn,hg,hw,q4]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q1|⟨q1,j2,g5,f1,f6,g6⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
   ·rcases splitGap53 h.q.hp (by decide) (25) with q0|q0
    ·rcases step53 i (0) with q5|q5
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,q3,q0,q5]
     ·rcases step53 w (77) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.ha,h.b0,un,ut,yn,cm,hg,ie,la,high.eq,q1,q5,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,q3,q0,q2]
    ·rcases h.highCash64 high.toHigh53 with ⟨q5,q8⟩|q5|⟨q5,q8,j1,j3⟩|⟨q5,q8,j1,j3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.bi,h.so,un,ay,cm,hg,high.eq,q1,q3,q0,q5]
     ·rcases h.bucket hg with q2|⟨q2,j4⟩|⟨q2,j4⟩|⟨q2,j4⟩
      ·rcases step53 k (38) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,un,ut,yn,hg,ie,q0,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,un,ut,yn,high.eq,q1,q3,q0,q5,q2,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,un,ut,yn,la,hw,high.eq,q3,q2,j4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q3,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q3,q2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,q8,q2]
      ·rcases step53 r (52) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,q3,q0,q8,q6]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,hg,q1,q3,q2,q6]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ay,cm,hg,high.eq,q3,j1]
   ·rcases h.bucket hg with q0|⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q5,q8⟩|⟨q5,q8,j1,j3⟩|⟨q5,q8,j1,j3⟩|⟨q5,q8,j1,j3,j8⟩|⟨q5,q8,j1,j3,j8⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
       ·rcases step53 p (385) with q4|q4
        ·rcases h.cash67 with q7|⟨q7,g3⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q7]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,lm,high.eq,q3,q0,q5,q2,q6,q4,g3]
        ·rcases step53 k (53) with q7|q7
         ·rcases h.cash67 with q9|⟨q9,y7⟩
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q9]
          ·rcases step53 e (0) with j5|j5
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q3,q0,q7,j5]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,ay,lm,high.eq,q1,q3,q0,q5,q2,q6,q7,j5]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,lm,high.eq,q1,q0,q5,q2,q6,q7]
       ·rcases splitGap53 h.q.hp (by decide) (22) with q4|q4
        ·rcases h.cash67 with q7|⟨q7,g3⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q7]
         ·rcases step53 r (44) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,q6,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,high.w5,q1,q3,q0,q5,q2,q6,q4,q9]
        ·rcases step53 k (53) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q0,q4,q7]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ay,high.eq,high.w5,q1,q0,q5,q2,q4,q7]
      ·rcases h.cash67 with q6|⟨q6,f8⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q6]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q4|q4
        ·rcases step53 p (367) with q7|q7
         ·rcases step53 k (53) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ay,ie,lm,high.eq,q1,q3,q0,f8,q4,q7,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,q1,q0,f8,q4,q7,q9]
         ·rcases step53 k (53) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ay,ie,lm,high.eq,q1,q3,q0,q2,q4,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,q1,q0,q2,q4,q9]
        ·rcases splitGap53 h.q.hp (by decide) (22) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,un,ya,ie,lm,high.w5,q1,q3,q0,q2,q4,q7]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,high.w5,q1,q3,q0,q2,q7]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
      ·rcases step53 k (53) with q6|q6
       ·rcases step53 w (85) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.ha,hg,high.eq,q3,q6,q4]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,yn,high.eq,q1,q3,q0,q8,j1,q2,q4]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.ha,h.bi,h.pay.pole.1,un,yn,hg,lm,high.eq,q1,j1,q2,q6]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q1,q3,q0,q8,j1,q2]
     ·rcases h.highCash64 high.toHigh53 with ⟨q2,j4⟩|q2|⟨q2,j4,j7,j6⟩|⟨q2,j4,j7,j6⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q5,q2]
      ·rcases step53 k (53) with q6|q6
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q1,q3,q0,q8,q6]
       ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
        ·rcases step53 p (189) with q7|q7
         ·rcases step53 a (0) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q1,q0,q8,j3,q6,q7,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,q1,q8,q4,q9]
         ·rcases step53 w (85) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,un,yn,hg,high.eq,q1,q6,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q1,q0,q8,q4,q9]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,high.eq,q1,q0,q8,j1,q2,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q1,q3,q0,q8,j4,j7]
      ·rcases step53 r (44) with q6|q6
       ·rcases step53 a (2) with q4|q4
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j4,q7]
         ·rcases splitGap53 h.q.hp (by decide) (21) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,q1,q8,j4,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q1,q8,q6,q9]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,lm,q1,q8,q6,q4]
       ·rcases step53 p (154) with q4|q4
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,ay,high.eq,q1,q3,q0,q8,j6,q6,q4,q7]
         ·rcases step53 a (4) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.eq,q1,q3,q0,q8,j6,q6,q4,q9]
          ·rcases splitGap53 h.q.hp (by decide) (22) with j5|j5
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,high.w5,q1,q8,q9,j5]
           ·rcases step53 r (46) with f2|f2
            ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q1,q8,j5,f2]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with f0|f0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,ay,high.eq,q1,q3,q0,j6,q4,f2,f0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,high.eq,high.w5,q1,q3,q0,q8,f0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q1,q3,q0,q6,q7]
         ·rcases step53 e (0) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,q1,q8,q9]
          ·rcases step53 k (53) with j5|j5
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,q1,q3,q0,q8,q6,j5]
           ·rcases step53 r (45) with f2|f2
            ·rcases step53 p (156) with f0|f0
             ·rcases step53 a (4) with f5|f5
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.eq,q1,q0,q8,j6,q6,j5,f0,f5]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,hg,high.eq,high.w5,q1,q8,f2,f5]
             ·rcases step53 w (87) with f5|f5
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,q1,q6,q7,j5,f5]
              ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,high.w5,q1,q0,q8,f2,f5]
            ·rcases splitGap53 h.q.hp (by decide) (22) with f0|f0
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,f2,f0]
             ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,q1,q3,q0,q9,f0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q2|q2
      ·rcases step53 p (386) with q6|q6
       ·rcases step53 k (53) with q4|q4
        ·rcases step53 e (0) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q3,q0,q4,q7]
         ·rcases splitGap53 h.q.hp (by decide) (21) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,q8,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,high.eq,q0,q8,q2,q7,q9]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,high.eq,high.w5,q0,j3,q2,q6,q4]
       ·rcases step53 k (53) with q4|q4
        ·rcases step53 e (0) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q3,q0,q4,q7]
         ·rcases splitGap53 h.q.hp (by decide) (21) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,q8,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,high.eq,q0,q8,q2,q7,q9]
        ·rcases step53 p (413) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,lm,high.eq,q0,j3,q2,q4,q7]
         ·rcases step53 r (44) with q9|q9
          ·rcases step53 w (86) with j5|j5
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,hg,ie,lm,q8,j5]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,q1,q0,q4,q9,j5]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,q0,q8,q2,q9]
      ·rcases splitGap53 h.q.hp (by decide) (22) with q6|q6
       ·rcases step53 r (44) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,q2,q4]
        ·rcases step53 k (52) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q0,q4,q7]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,q1,q0,j1,q6,q4,q7]
       ·rcases step53 k (53) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q0,q6,q4]
        ·rcases step53 w (88) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q1,q0,q6,q4,q7]
         ·rcases splitGap53 h.q.hp (by decide) (23) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,q1,q0,j1,q4,q7,q9]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j5|j5
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q1,q3,q0,q9,j5]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,q1,q3,q0,q4,j5]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q2|q2
      ·rcases step53 p (386) with q6|q6
       ·rcases step53 k (53) with q4|q4
        ·rcases step53 e (0) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q3,q0,q4,q7]
         ·rcases splitGap53 h.q.hp (by decide) (21) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,q8,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,high.eq,q0,q8,q2,q7,q9]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,high.eq,high.w5,q0,j3,q2,q6,q4]
       ·rcases step53 k (53) with q4|q4
        ·rcases step53 e (0) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,lm,high.eq,q3,q0,q4,q7]
         ·rcases splitGap53 h.q.hp (by decide) (21) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,q8,q9]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,high.eq,q0,q8,q2,q7,q9]
        ·rcases step53 p (413) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ay,ie,lm,high.eq,q0,j3,q2,q4,q7]
         ·rcases step53 r (44) with q9|q9
          ·rcases step53 w (86) with j5|j5
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,hg,ie,lm,q8,j5]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,lm,high.eq,q1,q0,q4,q9,j5]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,q0,q8,q2,q9]
      ·rcases splitGap53 h.q.hp (by decide) (22) with q6|q6
       ·rcases step53 r (44) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,q2,q4]
        ·rcases step53 k (52) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q0,q4,q7]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,q1,q0,j1,q6,q4,q7]
       ·rcases step53 k (53) with q4|q4
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q3,q0,q6,q4]
        ·rcases step53 w (88) with q7|q7
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q1,q0,q6,q4,q7]
         ·rcases splitGap53 h.q.hp (by decide) (23) with q9|q9
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.bi,h.pay.pole.1,un,ay,high.eq,high.w5,q1,q0,j1,q4,q7,q9]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with j5|j5
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,q1,q3,q0,q9,j5]
           ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.w5,q1,q3,q0,q4,j5]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,un,ut,yn,lm,la,high.eq,high.w2,q1,q0,j0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,un,ut,yn,lm,la,high.eq,high.w2,q1,q0,j0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,un,ut,yn,cm,lm,la,high.eq,high.w2,q1,j0]
  ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
   ·rcases step53 w (76) with q0|q0
    ·rcases splitMultiple53 hb0 (by decide) (1) with q5|q5
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,hw,high.eq,j2,f1,q5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,yn,cm,hg,high.eq,q1,j2,q0,q5]
    ·rcases h.bucket hg with q5|⟨q5,q8⟩|⟨q5,q8⟩|⟨q5,q8⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[high.eq,j2,f1,q3,q0,q5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hw,high.eq,j2,f1,q3,q5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hw,high.eq,j2,f1,q3,q5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hw,high.eq,j2,f1,q3,q5]
   ·rcases h.bucket hg with q0|⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q5,q8⟩|⟨q5,q8,j1,j3⟩|⟨q5,q8,j1,j3⟩|⟨q5,q8,j1,j3,j8⟩|⟨q5,q8,j1,j3,j8⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[f6,q5]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,q1,j2,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ie,high.eq,q1,j2,q3,q0,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,q1,j2,j1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q1,j2,q8]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q1,j2,q8]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,high.eq,high.w2,q1,j2,q0,j0]
    ·rcases splitGap53 h.q.hp (by decide) (64) with q5|q5
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.2,high.eq,high.w2,q1,j2,q0,q5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,ie,high.eq,q1,j2,q0,j0,q5]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,yn,cm,high.eq,high.w2,q1,j2,j0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPriceNativeE64x69

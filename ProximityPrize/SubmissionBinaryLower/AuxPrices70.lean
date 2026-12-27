import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.LiftJetPrice73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 6200000
set_option maxRecDepth 6500
theorem soloPrices73High:SoloRules70 16 ⟨7115904,3557952,-3368640,1495120,1288880,-2784000,-463920,0,145859,0,0,412480,-1092444,571187,111186,103096,28201⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o6:=h.q.he.2;have o7:=h.q.hv.1;have o8:=h.q.hv.2;have o9:=h.q.hc;have t0:=h.q.hL;have t1:=h.q.hi;have t4:=h.q.hX;have t7:=h.cz;have t8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨q4,q5,q7,j5⟩|⟨q4,q5,q7,j5,f4⟩|⟨q4,q5⟩|⟨q4,q5,q7⟩|⟨q4,q5⟩|⟨q4,q5,q7⟩|⟨q4,q5,q7⟩|⟨q4,q5⟩
  ·linarith only[o9,t1,o7,t8,t7,re,ut,erz,q4,q5,q7,j5]
  ·linarith only[o9,o6,t1,o8,h.q.hK,t8,h.so,o1,re,um,q5,q7,j5,f4]
  ·linarith only[o9,t0,t4,t1,o7,t8,t7,re,ut,erz,q4,q5]
  ·linarith only[o9,t0,t4,o6,t1,o8,t8,h.so,o1,re,um,q4,q5,q7]
  ·linarith only[o9,t0,t4,t1,o7,t8,t7,o1,re,um,erz,q4,q5]
  ·rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
   ·linarith only[o7,ez,kwz,q4,q0]
   ·rcases h.vCases with q3|⟨q3,q8,j7,j8,f5,f6⟩
    ·rcases h.zeros60 with ⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9,j9,f0⟩|⟨q2,q9,j9,f0⟩|⟨q2,q9,j9,f0⟩|⟨q2,q9,j9,f0⟩|⟨q2,q9,j9,f0⟩
     ·linarith only[o9,t0,o6,t1,t8,h.so,t7,uk,q4,q5,q7,q0,q3,q2]
     ·rcases step53 w (0) with q6|q6
      ·linarith only[o9,t0,t1,t8,t7,ut,q4,q5,q7,q0,q3,q6]
      ·linarith only[o9,t0,o6,t1,o7,t8,h.so,t7,ut,q4,q5,q7,q6]
     ·linarith only[o9,t0,o6,o8,t8,t7,ut,az,q4,q5,q7,q0,q3,q9]
     ·linarith only[o9,t0,o6,o8,t8,t7,ut,az,q4,q5,q7,q0,q3,q9]
     ·linarith only[o9,t0,o6,o8,t8,t7,ut,az,q4,q5,q7,q0,q3,q9]
     ·linarith only[o9,t0,o6,o8,t8,t7,ut,az,q4,q5,q7,q0,q3,q9]
     ·linarith only[o9,t0,o6,o8,t8,t7,ut,az,q4,q5,q7,q0,q3,q9]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
     linarith only[o9,t0,t1,t8,t7,o1,kz,q4,q5,q7,q0,q3,f6,ve]
  ·linarith only[o9,t0,t4,o6,t1,o8,h.q.hK,t8,o1,um,kwz,q4,q5,q7]
  ·linarith only[o9,t0,t4,o6,t1,t8,h.so,t7,ut,ez,kwz,q4,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o6:=h.q.he.2;have o8:=h.q.hv.2;have o9:=h.q.hc;have t0:=h.q.hL;have t1:=h.q.hi;have t4:=h.q.hX;have t7:=h.cz;have t8:=h.bi;have w0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases costs53 cost hp with ⟨q4,q5⟩|⟨q4,q5,q7⟩|⟨q4,q5,q7⟩|⟨q4,q5⟩
  ·rcases hf with q0|q0
   ·linarith only[o9,t0,t4,o6,t1,o8,h.q.hK,t8,w0,t7,o1,um,hg,q5,q0]
   ·linarith only[o9,t0,t4,o6,t1,h.q.hv.1,t8,w0,t7,o1,un,av,hg,q4,q5,q0]
  ·rcases hf with q0|q0
   ·linarith only[o9,t0,t4,o6,t1,o8,t8,w0,t7,o1,um,hg,q4,q7,q0]
   ·rcases step53 r (17) with q3|q3
    ·linarith only[o9,t0,t4,o6,h.q.hv.1,o8,h.q.ha,w0,t7,ut,hg,q5,q7,q0,q3]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·rcases h.vCases with q6|⟨q6,f7,g1,g2,g3,f8⟩
      ·linarith only[o9,t0,t4,o6,t1,h.q.ha,t8,w0,t7,ut,q7,q0,q3,q2,q6]
      ·linarith only[o9,t0,t4,o6,t1,t8,w0,t7,o1,hg,q5,q7,q0,q6,f7,f8]
     ·linarith only[t0,t4,o6,t1,o8,t8,w0,t7,o1,um,gr,q4,q7,q2,q9]
     ·linarith only[t0,t4,o6,t1,o8,t8,w0,t7,o1,um,cm,gr,q4,q7,q2]
     ·linarith only[t0,t4,o6,t1,o8,t8,w0,t7,o1,um,gr,q4,q7,q2,q9]
  ·rcases hf with q0|q0
   ·linarith only[o9,t4,o6,t1,o8,t8,w0,t7,ut,her,q4,q5,q7,q0]
   ·linarith only[o9,t4,o6,t1,o8,h.q.ha,t8,w0,t7,ut,her,q4,q5,q7,q0]
  ·linarith only[t0,t4,o6,t1,o8,t8,w0,t7,ut,cm,gr,hw,q4,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o6:=h.q.he.2;have o7:=h.q.hv.1;have o8:=h.q.hv.2;have o9:=h.q.hc;have t1:=h.q.hi;have t7:=h.cz;have t8:=h.bi;have w0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q1|q1
  ·specialize eqn q1
   simp only[solo70,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o9,o6,t1,o7,h.q.ha,t8,w0,t7,o1,um,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[o9,o6,t1,o8,h.q.hK,t8,w0,t7,o1,um,hg,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o9,o6,t1,o7,h.q.ha,t8,w0,t7,o1,um,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o9,o6,t1,o8,h.q.hK,t8,w0,t7,o1,um,hg,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o9,o6,t1,o7,h.q.ha,t8,w0,t7,o1,um,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·rcases step53 e (0) with q3|q3
     ·linarith only[o9,t1,o8,t8,w0,t7,ut,hg,hk,wax0,wax1,wax2,wax3,q0,q3]
     ·rcases step53 k (1) with q2|q2
      ·linarith only[o7,o8,h.b0,w0,hg,hk,wax0,q0,q2]
      ·rcases splitGap53 h.q.hp (by decide) (3) with q6|q6
       ·linarith only[o9,o6,o8,t8,t7,ut,hg,hk,wax0,wax1,wax2,wax3,q0,q2,q6]
       ·rcases h.vCases with j2|⟨j2,g4,g5,g6,g7,f1⟩
        ·linarith only[o9,o6,t1,t8,w0,t7,ut,hk,q1,wax1,wax2,wax3,q6,j2]
        ·have vr:=hv j2
         rcases step53 k (4) with j1|j1
         ·linarith only[o8,h.b0,w0,hk,q3,q6,j2,j1]
         ·linarith only[o9,o6,t1,t8,t7,o1,hk,q1,wax1,wax2,wax3,q6,j2,f1,j1]
   ·rcases nu with q0|q0
    ·linarith only[o9,o6,t1,o8,t8,w0,t7,o1,re,av,hk,xmu,q1,wax0,wax1,wax2,q0]
    ·rcases nearDiv53 nuq with q3|⟨q3,q8⟩
     ·linarith only[o9,o6,t1,o8,t8,w0,t7,h.limit,o1,av,hk,q1,wax0,wax1,wax2,q0,q3]
     ·rcases step53 r (0) with q2|q2
      ·linarith only[o9,t1,h.q.hK,t8,w0,t7,re,ut,ie,q1,wax0,wax1,wax2,q2]
      ·rcases step53 e (0) with q6|q6
       ·linarith only[o9,t1,o8,t8,w0,t7,ut,hk,q1,wax0,wax1,wax2,q2,q6]
       ·rcases step53 k (0) with j2|j2
        ·rcases step53 i (0) with j1|j1
         ·linarith only[h.q.hs,hk,q2,j2,j1]
         ·linarith only[o9,o6,o8,t8,w0,t7,o1,um,hk,q1,wax0,wax1,wax2,q2,j1]
        ·rcases h.vCases with j1|⟨j1,y5,y6,y8,y9,g8⟩
         ·linarith only[o9,o6,t1,t8,t7,ut,hk,q1,wax0,wax1,wax2,q2,j2,j1]
         ·have vr:=hv j1
          rcases splitGap53 h.q.hp (by decide) (0) with j0|j0
          ·linarith only[o6,vr,j0]
          ·linarith only[o9,o6,t1,t8,w0,t7,o1,hk,q1,wax0,wax1,wax2,j1,g8,j0]
  ·have y:=rest (by omega)
   simp only[solo70,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o6,t1,o7,t8,w0,t7,o1,un,av,cm,hk,hL,lmu,xmu,q1,y,q0]
   ·rcases h.bucket hg with q3|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩
    ·linarith only[q1,q3]
    ·rcases nearDiv53 nuq with q2|⟨q2,q9⟩
     ·linarith only[o6,t1,o8,h.q.hK,t8,w0,t7,ut,lmu,xmu,q1,y,q0,q8,q2]
     ·rcases step53 r (0) with q6|q6
      ·linarith only[t1,h.q.hK,t8,w0,t7,re,ut,ie,xmu,q1,y,q0,q8,q2,q6]
      ·rcases step53 e (0) with j2|j2
       ·linarith only[t1,o8,t8,w0,t7,ut,hk,xmu,q1,y,q0,q8,q2,q6,j2]
       ·rcases step53 k (0) with j1|j1
        ·rcases step53 i (0) with j0|j0
         ·linarith only[h.q.hs,hk,q6,j1,j0]
         ·linarith only[o6,o8,t8,w0,t7,ut,hk,xmu,q1,y,q0,q8,q2,q6,j0]
        ·rcases h.vCases with j0|⟨j0,g9,y0,y1,y2,f9⟩
         ·linarith only[o6,t1,t8,t7,ut,hk,xmu,q1,y,q8,q2,q9,q6,j1,j0]
         ·have vr:=hv j0
          rcases splitGap53 h.q.hp (by decide) (0) with j6|j6
          ·linarith only[o6,vr,j6]
          ·linarith only[o6,t1,t8,w0,t7,o1,hk,xmu,q1,y,q0,q8,q2,j0,f9,j6]
    ·rcases nearDiv53 nuq with q2|⟨q2,q9⟩
     ·linarith only[o6,t1,o8,t8,w0,t7,ut,cm,hk,lmu,xmu,y,q0,q3,q2]
     ·rcases step53 r (0) with q6|q6
      ·linarith only[t1,h.q.hK,t8,w0,t7,re,ut,cm,ie,xmu,y,q0,q3,q2,q6]
      ·rcases step53 e (0) with j2|j2
       ·linarith only[t1,o8,t8,w0,t7,ut,cm,hk,xmu,y,q0,q3,q2,q6,j2]
       ·rcases step53 k (0) with j1|j1
        ·rcases step53 i (0) with j0|j0
         ·linarith only[h.q.hs,hk,q6,j1,j0]
         ·linarith only[o6,o8,t8,w0,t7,ut,cm,hk,xmu,y,q0,q3,q2,q6,j0]
        ·rcases h.vCases with j0|⟨j0,g9,y0,y1,y2,f9⟩
         ·linarith only[o6,t1,t8,t7,ut,cm,hk,xmu,y,q3,q2,q9,q6,j1,j0]
         ·have vr:=hv j0
          rcases splitGap53 h.q.hp (by decide) (0) with j6|j6
          ·linarith only[o6,vr,j6]
          ·linarith only[o6,t1,t8,w0,t7,o1,cm,hk,xmu,y,q3,q2,q9,j0,f9,j6]
    ·linarith only[o6,t1,t8,w0,t7,re,ut,cm,hk,rv,lmu,xmu,y,q0,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o6:=h.q.he.2;have o7:=h.q.hv.1;have o8:=h.q.hv.2;have o9:=h.q.hc;have t0:=h.q.hL;have t1:=h.q.hi;have t3:=h.q.ha;have t4:=h.q.hX;have t7:=h.cz;have t8:=h.bi;have w0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q1|⟨q1,j3⟩|⟨q1,j3⟩|⟨q1,j3⟩
  ·specialize one q1
   simp only[Main,solo70,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[o7,o8,t3,h.b0,w0,hg,hw,high.eq,wax0]
   ·linarith only[o7,o8,t3,h.b0,w0,hg,hw,high.eq,wax0]
   ·linarith only[o9,t4,o6,o7,o8,t3,w0,t7,o1,um,hg,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[o9,t0,t4,o6,t1,o7,t8,w0,t7,ut,hg,la,high.eq,wax0,wax1]
   ·linarith only[o9,o6,t1,o7,t3,t8,w0,t7,o1,um,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·linarith only[o9,t0,o6,o7,t3,t7,ut,hg,la,high.eq,wax0,wax1,wax2,q0]
    ·rcases h.vCases with q3|⟨q3,q8,j7,j8,f5,f6⟩
     ·linarith only[o9,t0,o6,t1,t8,w0,t7,ut,q1,wax0,wax1,wax2,q0,q3]
     ·linarith only[o9,t0,t1,t8,t7,o1,ie,high.eq,q1,wax0,wax1,wax2,q0,q3,q8,f6]
   ·rcases h.vCases with q0|⟨q0,j4,f2,f3,g0,y3⟩
    ·rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j7,j8⟩|⟨q3,q8,j7,j8⟩|⟨q3,q8,j7,j8,f5⟩|⟨q3,q8,j7,j8,f5⟩
     ·linarith only[o9,t4,o6,t1,t3,t8,t7,av,lm,high.eq,q1,wax0,wax1,wax2,q0,q3]
     ·rcases step53 k (13) with q2|q2
      ·linarith only[o9,t4,o6,t3,t8,t7,ut,lm,high.eq,q1,wax0,wax1,wax2,q0,q2]
      ·linarith only[o9,t4,o6,t1,t3,t8,t7,ut,high.eq,q1,wax0,wax1,wax2,q0,q2]
     ·rcases step53 k (13) with q2|q2
      ·linarith only[o9,t4,o6,t3,t8,t7,ut,lm,high.eq,q1,wax0,wax1,wax2,q0,q2]
      ·linarith only[o9,t4,o6,t1,t3,t8,t7,ut,high.eq,q1,wax0,wax1,wax2,q0,q2]
     ·linarith only[o9,t4,o6,o8,t8,t7,ut,lm,high.eq,q1,wax0,wax1,wax2,q0,q8]
     ·linarith only[o9,t4,o6,o8,t8,t7,ut,lm,high.eq,q1,wax0,wax1,wax2,q0,q8]
    ·linarith only[o9,t4,o6,t1,t8,t7,o1,high.eq,high.w2,q1,wax0,wax1,wax2,q0,j4,y3]
   ·rcases se q1 wax0 with ⟨eq7,y7⟩|ge8
    ·skip
     linarith only[o9,t0,t4,o6,t1,o8,t3,t8,t7,ut,lm,high.eq,q1,wax0,wax1]
    ·linarith only[o9,t0,t4,o6,t1,o8,t3,t8,t7,o1,um,lm,high.eq,q1,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[solo70,gSpec45,pSpec45] at y
   linarith only[t0,t4,o6,t1,o8,t3,t8,w0,t7,ut,lm,high.eq,q1,j3,y]
  ·have y:=rest (by omega)
   simp only[solo70,gSpec45,pSpec45] at y
   linarith only[t0,t4,o6,t1,o8,t3,t8,w0,t7,o1,um,cm,lm,high.eq,q1,y]
  ·have y:=rest (by omega)
   simp only[solo70,gSpec45,pSpec45] at y
   linarith only[t0,t4,o6,t1,o8,t3,t8,w0,t7,o1,um,lm,high.eq,q1,j3,y]
theorem soloPrices73J:SoloRules70 16 ⟨1308672,654336,-619520,228152,283848,-512000,-21704,0,116395,369664,0,131072,-287328,67387,20448,1556,16739⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o7:=h.q.hv.1;have o9:=h.q.hc;have t0:=h.q.hL;have t1:=h.q.hi;have t4:=h.q.hX;have t8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨q4,q5,q7,j5⟩|⟨q4,q5,q7,j5,f4⟩|⟨q4,q5⟩|⟨q4,q5,q7⟩|⟨q4,q5⟩|⟨q4,q5,q7⟩|⟨q4,q5,q7⟩|⟨q4,q5⟩
  ·linarith only[o9,t1,t8,h.cz,o1,re,ut,ezr,erz,q4,q5,q7,j5]
  ·linarith only[o9,t1,t8,o1,re,ut,ezr,erz,q4,q5,q7,j5,f4]
  ·linarith only[o9,t0,t4,t1,o7,t8,h.cz,o1,re,ezr,erz,q4,q5]
  ·linarith only[o9,t0,t4,t1,o7,t8,o1,re,ezr,erz,q4,q5,q7]
  ·linarith only[o9,t0,t4,t1,o7,t8,h.cz,o1,re,ezr,erz,q4,q5]
  ·rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
   ·linarith only[o7,ez,kwz,q4,q0]
   ·linarith only[o9,t0,t1,h.q.hK,t8,h.so,h.cz,ut,ez,kz,q5,q7,q0]
  ·linarith only[o9,t0,t4,h.q.he.2,t1,t8,h.so,ut,ez,kwz,q4,q5,q7]
  ·linarith only[o9,t0,t4,h.q.he.2,t1,h.q.hv.2,t8,h.so,h.cz,ut,kwz,q4,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o6:=h.q.he.2;have o8:=h.q.hv.2;have t0:=h.q.hL;have t1:=h.q.hi;have t4:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases costs53 cost hp with ⟨q4,q5⟩|⟨q4,q5,q7⟩|⟨q4,q5,q7⟩|⟨q4,q5⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,t0,t4,o6,t1,o8,h.q.hK,h.bi,h.so,h.cz,o1,um,hg,q5,q0]
   ·linarith only[h.q.hc,t0,t4,o6,t1,o8,h.q.ha,h.bi,h.so,h.cz,o1,um,hg,q4,q5,q0]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,t0,t4,o6,t1,o8,h.bi,h.so,h.cz,o1,um,hg,q4,q7,q0]
   ·linarith only[h.q.hc,t0,t4,o6,t1,h.q.hv.1,h.bi,h.so,h.cz,o1,un,av,hg,q5,q7,q0]
  ·linarith only[t4,h.q.he.1,t1,o8,h.bi,h.so,h.cz,ut,cm,gr,her,q4,q5,q7]
  ·linarith only[t0,t4,o6,t1,o8,h.bi,h.cz,ut,cm,gr,her,hw,q4,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o6:=h.q.he.2;have o8:=h.q.hv.2;have o9:=h.q.hc;have t1:=h.q.hi;have t7:=h.cz;have t8:=h.bi;have w0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q1|q1
  ·specialize eqn q1
   simp only[solo70,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o9,o6,t1,o8,h.q.ha,t8,w0,t7,o1,um,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[o9,o6,t1,o8,h.q.hK,t8,w0,t7,o1,um,hg,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o9,o6,t1,o8,h.q.ha,t8,w0,t7,o1,um,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o9,o6,t1,o8,t8,w0,t7,o1,um,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o9,o6,t1,o8,h.q.ha,t8,w0,t7,o1,um,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·rcases step53 k (2) with q3|q3
     ·rcases step53 r (7) with q2|q2
      ·rcases step53 k (1) with q6|q6
       ·linarith only[o9,o6,h.q.hv.1,o8,w0,t7,ut,hg,hk,wax0,wax1,wax2,wax3,q0,q6]
       ·linarith only[o9,o6,o8,t8,t7,ut,hg,hk,wax0,wax1,wax2,wax3,q0,q2,q6]
      ·linarith only[o9,o6,h.q.hv.1,o8,w0,t7,o1,um,hk,q1,wax1,wax2,wax3,q3,q2]
     ·rcases step53 e (0) with q2|q2
      ·linarith only[o9,t1,t8,t7,ut,hg,ie,hk,wax0,wax1,wax2,wax3,q0,q3,q2]
      ·rcases splitGap53 h.q.hp (by decide) (3) with q6|q6
       ·linarith only[o9,o6,o8,t8,t7,ut,hg,hk,wax0,wax1,wax2,wax3,q0,q3,q6]
       ·rcases h.vCases with j2|⟨j2,g4,g5,g6,g7,f1⟩
        ·linarith only[o9,t1,t8,w0,t7,ut,q1,wax1,wax2,wax3,q3,q2,q6,j2]
        ·have vr:=hv j2
         rcases step53 z (2) with j1|j1
         ·rcases step53 k (4) with j0|j0
          ·linarith only[o8,h.b0,w0,hk,q2,q6,j2,j0]
          ·linarith only[o9,t1,t8,t7,o1,hk,q1,wax1,wax2,wax3,q2,q6,j2,f1,j0]
         ·linarith only[o9,t1,t8,w0,o1,hk,q1,wax1,wax2,wax3,q2,q6,j2,f1,j1]
   ·linarith only[o9,t1,t8,w0,t7,re,ut,ie,hk,rv,q1,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[solo70,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o6,t1,h.q.hv.1,t8,w0,t7,o1,un,av,cm,hk,hL,lmu,xmu,q1,y,q0]
   ·rcases h.bucket hg with q3|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩
    ·linarith only[q1,q3]
    ·linarith only[t1,o8,h.q.hr,h.q.hK,t8,w0,t7,re,ut,lmu,xmu,q1,y,q0,q8]
    ·rcases nearDiv53 nuq with q2|⟨q2,q9⟩
     ·linarith only[o6,t1,o8,h.q.hK,t8,w0,t7,o1,um,cm,lmu,xmu,y,q0,q3,q2]
     ·linarith only[t1,t8,w0,t7,re,ut,cm,hk,rv,xmu,y,q0,q3,q2,q9]
    ·linarith only[t1,o8,h.q.hr,h.q.hK,t8,w0,t7,o1,re,um,cm,lmu,xmu,y,q0,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o6:=h.q.he.2;have o7:=h.q.hv.1;have o8:=h.q.hv.2;have o9:=h.q.hc;have t0:=h.q.hL;have t1:=h.q.hi;have t3:=h.q.ha;have t4:=h.q.hX;have t7:=h.cz;have t8:=h.bi;have w0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q1|⟨q1,j3⟩|⟨q1,j3⟩|⟨q1,j3⟩
  ·specialize one q1
   simp only[Main,solo70,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[o7,o8,t3,h.b0,w0,hg,hw,high.eq,wax0]
   ·linarith only[o7,o8,t3,h.b0,w0,hg,hw,high.eq,wax0]
   ·linarith only[o9,t4,o6,o7,o8,t3,w0,t7,o1,um,hg,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[o9,t0,t4,o6,t1,o8,t3,t8,w0,t7,o1,um,hg,high.eq,wax0,wax1]
   ·linarith only[o9,o6,t1,o8,t3,t8,w0,t7,o1,um,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·linarith only[o9,t0,o6,o7,t3,t7,ut,hg,la,high.eq,wax0,wax1,wax2,q0]
    ·rcases step53 k (10) with q3|q3
     ·linarith only[o9,t0,o7,h.b0,w0,t7,o1,um,ie,q1,wax0,wax1,wax2,q0,q3]
     ·rcases h.vCases with q2|⟨q2,q9,j9,f0,o0,y4⟩
      ·linarith only[o9,t0,h.q.he.1,t1,t8,t7,ut,q1,wax0,wax1,wax2,q0,q3,q2]
      ·linarith only[o9,t0,t1,t8,t7,o1,ie,high.eq,q1,wax0,wax1,wax2,q0,q9,y4]
   ·rcases h.mains60 high with ⟨q0,j4⟩|⟨q0,j4,f2,f3⟩|⟨q0,j4,f2,f3⟩|⟨q0,j4,f2,f3,g0⟩|⟨q0,j4,f2,f3,g0⟩
    ·linarith only[o9,t4,o6,t1,t8,t7,uv,av,lm,high.eq,high.w2,q1,wax0,wax1,wax2,q0]
    ·rcases splitGap53 h.q.hp (by decide) (5) with q3|q3
     ·rcases step53 p (34) with q2|q2
      ·rcases step53 k (13) with q6|q6
       ·linarith only[o9,t4,o6,o7,t8,t7,ut,lm,high.eq,high.w2,q1,wax0,wax1,wax2,q6]
       ·linarith only[o9,t4,o6,t1,t8,t7,o1,un,av,hg,high.eq,wax0,wax1,wax2,q3,q6]
      ·rcases step53 k (13) with q6|q6
       ·linarith only[o9,t4,o6,o7,t8,t7,ut,lm,high.eq,high.w2,q1,wax0,wax1,wax2,q6]
       ·linarith only[o9,t4,o6,t1,t8,t7,o1,un,av,hg,high.eq,wax0,wax1,wax2,q3,q6]
     ·linarith only[o9,t4,o6,t1,t8,t7,ut,lm,high.eq,high.w2,q1,wax0,wax1,wax2,q3]
    ·rcases step53 b (0) with q3|q3
     ·rcases step53 k (13) with q2|q2
      ·linarith only[o9,t4,o6,t3,t7,o1,um,ie,lm,high.eq,q1,wax0,wax1,wax2,q3,q2]
      ·rcases h.vCases with q6|⟨q6,f7,g1,g2,g3,f8⟩
       ·linarith only[o9,t4,o6,t1,t3,t7,ut,high.eq,q1,wax0,wax1,wax2,q3,q2,q6]
       ·linarith only[o9,t4,o6,t1,t7,o1,high.eq,high.w2,q1,wax0,wax1,wax2,q3,q6,f7,f8]
     ·linarith only[o9,t4,o6,o8,t3,t8,t7,ut,lm,high.eq,q1,wax0,wax1,wax2,q3]
    ·linarith only[o9,t4,t1,t8,t7,ut,ie,lm,high.eq,high.w2,q1,wax0,wax1,wax2,j4]
    ·linarith only[o9,t4,t1,t8,t7,ut,ie,lm,high.eq,high.w2,q1,wax0,wax1,wax2,j4]
   ·rcases se q1 wax0 with ⟨eq7,y7⟩|ge8
    ·skip
     linarith only[o9,t0,t4,o6,t1,o8,t8,t7,o1,av,lm,high.eq,high.w2,q1,wax0,wax1]
    ·linarith only[o9,t0,t4,o6,t1,o8,t3,t8,t7,o1,um,lm,high.eq,q1,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[solo70,gSpec45,pSpec45] at y
   linarith only[t0,t4,o6,t1,o8,t3,t8,w0,t7,o1,um,lm,high.eq,q1,j3,y]
  ·have y:=rest (by omega)
   simp only[solo70,gSpec45,pSpec45] at y
   linarith only[t0,t4,o6,t1,o8,t3,t8,w0,t7,o1,um,cm,lm,high.eq,q1,y]
  ·have y:=rest (by omega)
   simp only[solo70,gSpec45,pSpec45] at y
   linarith only[t0,t4,o6,t1,o8,t3,t8,w0,t7,o1,um,lm,high.eq,q1,j3,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

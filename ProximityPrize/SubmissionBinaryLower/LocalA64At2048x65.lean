import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalA64At2048x65
section UnitLocalA64At1024x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalA64At1024x65
section UnitLocalA64At128x65
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalA64At128x65_0:Rules53 .a 128 ⟨1856333212,1750982119,-1644500558,507145820,851673963,-1358812763,0,0,479419312,10,24721644,351891787,-798233262,233610604,42686987,14497267,38933434⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w6:=h.q.hX;have w8:=h.limit;have w9:=h.cz;have m0:=h.bi;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q3,q8,f6⟩|⟨q2,q3,q8,f6,g5⟩|⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩
  ·linarith only[t9,w1,m0,m2,w9,t4,t1,un,ue,ezr,erz,q2,q3,q8,f6]
  ·linarith only[t9,w1,m0,m2,t4,t1,un,ue,ezr,erz,q2,q3,q8,f6,g5]
  ·rcases h.zeros60 with ⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0⟩
   ·linarith only[t9,w0,w6,t5,t7,h.q.hv.2,h.q.hr,h.q.ha,m0,w9,t3,ezr,erz,q2,q3,q9]
   ·linarith only[t9,w0,w6,t6,w1,m0,w9,w8,t1,ut,rb,ez,ezr,q2,q3,q9]
   ·linarith only[t9,w0,w6,w1,t7,h.q.hr,m0,w9,w8,re,ut,erz,q2,q3,q0,j0]
   ·linarith only[t9,w0,w6,t6,w1,t7,m0,w9,w8,t1,un,ezr,erz,q2,q3,j0]
   ·linarith only[t9,w0,w6,w1,t7,h.q.ha,m0,w9,re,ut,erz,q2,q3,q0,j5,j0]
   ·rcases h.noGPay with q1|⟨q1,j4⟩|q1
    ·exfalso;linarith only[t5,t7,h.q.hv.2,m1,m2,az,hz.hw,q2,q1]
    ·exfalso;linarith only[q0,q1]
    ·rcases step53 k (35) with q4|q4
     ·rcases step53 p (479) with q6|q6
      ·rcases step53 a (2) with q7|q7
       ·linarith only[t9,w0,w6,t7,m0,w9,w8,t1,un,ezr,q2,q3,j0,q4,q6,q7]
       ·rcases h.vCases with j1|⟨j1,y1,y8,y9,y4,o0⟩
        ·rcases step53 e (0) with j2|j2
         ·linarith only[t9,w0,w6,m0,w9,w8,ut,q2,q3,q0,j0,q1,q4,q7,j1,j2]
         ·linarith only[t9,w0,w6,t7,m0,w9,w8,ut,ez,q2,q3,q0,j0,q4,q6,j2]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j1
         exfalso;linarith only[q7,y1]
      ·rcases step53 k (34) with q7|q7
       ·linarith only[t9,w0,w6,t6,w1,m0,w9,w8,t1,un,ez,ezr,q2,q3,j0,q7]
       ·linarith only[t9,w0,w6,t6,w1,t7,m0,w9,t1,un,ezr,q3,q6,q7]
     ·linarith only[t9,w0,w6,t6,w1,m0,w9,t1,un,ez,ezr,q2,q3,j0,q1,q4]
   ·linarith only[t9,w0,w6,t6,w1,m0,w9,w8,t1,un,ez,ezr,erz,q2,q3,j0]
  ·linarith only[t9,w0,w6,t5,t7,h.q.hr,m0,ut,rb,ez,ezr,erz,q2,q3,q8]
  ·linarith only[t9,w0,w6,t5,t7,h.q.hr,m0,w9,ut,rb,ez,ezr,erz,q2,q3]
  ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
   ·exfalso;linarith only[t7,ez,kwz,q2,q0]
   ·rcases h.vCases with q1|⟨q1,j4,f7,f5,g7,g6⟩
    ·rcases h.uCases with q4|⟨q4,j3,f4,f0,g1⟩
     ·rcases h.zeros60 with ⟨q6,j6⟩|⟨q6,j6⟩|⟨q6,j6,j7,j9⟩|⟨q6,j6,j7,j9⟩|⟨q6,j6,j7,j9⟩|⟨q6,j6,j7,j9⟩|⟨q6,j6,j7,j9⟩
      ·linarith only[t9,w0,t6,w1,m1,m2,w9,t4,q2,q3,q8,q0,q1,q4,q6]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
       ·rcases step53 w (0) with j1|j1
        ·linarith only[t9,w0,w1,m0,w9,t4,t1,kwz,q2,q3,q8,q0,q1,q4,j1]
        ·linarith only[t9,w0,h.q.hK,m2,w9,t4,t1,ay,ez,q3,q8,q0,q1,q4,j6,q7,j1]
       ·rcases step53 w (0) with j1|j1
        ·linarith only[t9,w0,w1,m0,w9,t4,t1,kwz,q2,q3,q8,q0,q1,q4,j1]
        ·linarith only[t9,w0,t6,t7,m1,m2,w9,t4,t1,ez,q2,q3,q8,q4,j1]
      ·linarith only[t9,w0,t6,w1,m1,m2,w9,t1,t3,q2,q3,q8,q1,q4,j6,j7]
      ·linarith only[t9,w0,t6,w1,m1,m2,w9,t1,q2,q3,q8,q1,q4,j6,j7,j9]
      ·linarith only[t9,w0,t6,w1,m1,m2,w9,t1,t3,q2,q3,q8,q1,q4,j6,j7]
      ·linarith only[t9,w0,t6,w1,m1,m2,w9,t1,q2,q3,q8,q1,q4,j6,j7,j9]
      ·linarith only[t9,w0,t6,w1,m1,m2,w9,t1,q2,q3,q8,q1,q4,j6,j7,j9]
     ·rcases h.fix with q6|⟨q6,j6,j7⟩
      ·exfalso;linarith only[j3,q6]
      ·linarith only[t9,w0,t6,w1,m0,w9,t4,uk,q2,q3,q8,q0,q1,q4,f4,j7]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     rcases h.neg hz with q4|⟨q4,j3⟩
     ·linarith only[t9,w0,w1,m0,w9,t4,t1,q2,q3,q8,q1,f5,g6,ve,q4]
     ·linarith only[t9,w0,w1,m0,w9,t4,t1,kz,q2,q3,q8,q1,g6,ve,j3]
  ·linarith only[t9,w0,w6,t6,w1,m1,m2,t4,ut,uk,ez,kwz,q2,q3,q8]
  ·linarith only[t9,w0,w6,t6,w1,m1,m2,w9,t4,ut,uk,ez,kwz,q2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t6:=h.q.he.2;have w0:=h.q.hL;have w1:=h.q.hi;have w6:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩
  ·rcases hf with q0|q0
   ·linarith only[w0,w6,t6,w1,h.q.hK,h.bi,h.cz,t4,t1,un,uv,cm,hg,q3,q0]
   ·linarith only[w0,w6,t6,w1,h.q.ha,h.b0,h.so,h.cz,t4,t1,ut,av,cm,hg,q2,q3,q0]
  ·rcases hf with q0|q0
   ·linarith only[w0,w6,t6,w1,h.b0,h.so,h.cz,t4,t1,un,uv,cm,hg,q2,q8,q0]
   ·linarith only[w0,w6,t6,w1,h.q.ha,h.b0,h.so,h.cz,t4,t1,ut,av,cm,hg,q3,q8,q0]
  ·linarith only[w6,t6,w1,h.q.hv.2,h.b0,h.so,h.cz,t4,ut,uv,cm,gr,her,q2,q3,q8]
  ·linarith only[w0,w6,t6,w1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,q2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t6:=h.q.he.2;have t9:=h.q.hc;have w1:=h.q.hi;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t9,t6,w1,h.q.ha,m1,m2,w9,t4,t1,ut,av,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[t9,t6,w1,m1,m2,w9,t4,t1,un,uv,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t9,t6,w1,h.q.ha,m1,m2,w9,t4,t1,ut,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t9,t6,w1,m1,m2,w9,t4,t1,un,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t9,t6,w1,h.q.ha,m1,m2,w9,t4,t1,ut,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t9,t6,w1,m1,m2,w9,t4,t1,un,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q9,j5,j0,g2,y2⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith only[t9,w1,h.bi,w9,t4,re,ut,ur,ue,hk,q5,wax0,wax1,wax2,q0,q1]
     ·linarith only[t9,t6,h.q.hv.1,m1,m2,w9,t4,re,ut,uk,hs,q5,wax0,wax1,wax2,q1]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exfalso;linarith only[t6,vr,q1]
     ·linarith only[t9,t6,w1,m1,m2,w9,t4,t1,hk,q5,wax0,wax1,wax2,q0,y2,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t6,w1,h.q.ha,m1,m2,w9,t4,t1,un,av,ue,cm,hs,lmu,xmu,q5,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,j4⟩
    ·linarith only[t6,w1,m1,m2,w9,t4,t1,un,uv,cm,hk,lmu,xmu,q5,y,q0,q1]
    ·rcases h.bucket hg with q4|⟨q4,j3⟩|⟨q4,j3⟩|⟨q4,j3⟩
     ·exfalso;linarith only[q5,q4]
     ·linarith only[t6,w1,m1,m2,w9,t4,t1,ut,ue,hk,rv,xmu,q5,y,q1,j4,j3]
     ·rcases h.vCases with q6|⟨q6,j6,j7,j9,g9,y3⟩
      ·rcases step53 w (0) with q7|q7
       ·linarith only[w1,h.bi,w9,t4,re,ut,ur,ue,hk,xmu,y,q1,j4,q4,j3,q6,q7]
       ·linarith only[t6,h.q.hv.1,m1,m2,w9,t4,re,ut,uk,hs,xmu,y,q1,j4,q4,j3,q7]
      ·have vr:=hv q6
       rcases splitGap53 h.q.hp (by decide) (0) with q7|q7
       ·exfalso;linarith only[t6,vr,q7]
       ·linarith only[t6,w1,m1,m2,w9,t4,t1,hk,xmu,y,q1,j4,q4,j3,q6,y3,q7]
     ·linarith only[t6,w1,m1,m2,w9,t4,t1,ut,ue,cm,hk,rv,xmu,y,q1,j4,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w4:=h.q.ha;have w6:=h.q.hX;have w9:=h.cz;have m0:=h.bi;have m1:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,f1⟩|⟨q5,f1⟩|⟨q5,f1⟩
  ·specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t7,t8,w4,m1,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t7,t8,w4,m1,h.so,hg,hw,high.eq,wax0]
   ·linarith only[t9,w6,t6,t7,m1,w9,t4,t1,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t9,w0,w6,t6,w1,t7,m1,w9,t4,t1,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[t9,t6,w1,t7,m1,w9,t4,t1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (44) with q0|q0
    ·linarith only[t9,w0,t6,t7,m1,h.so,w9,t4,t1,un,av,hg,high.eq,wax0,wax1,wax2,q0]
    ·linarith only[t9,w0,t6,w1,m1,h.so,w9,t4,t1,un,av,hg,high.eq,wax0,wax1,wax2,q0]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0,g2⟩|⟨q0,q9,j5,j0,g2⟩
    ·linarith only[t9,w6,t6,t8,m0,w9,t3,uv,av,lm,high.eq,high.w2,q5,wax0,wax1,wax2,q9]
    ·rcases step53 p (373) with q1|q1
     ·linarith only[t9,w6,t7,t8,m0,w9,ut,high.eq,q5,wax0,wax1,wax2,q0,q9,j5,j0,q1]
     ·rcases h.vCases with q4|⟨q4,j3,f4,f0,g1,f8⟩
      ·rcases step53 b (0) with q6|q6
       ·linarith only[t9,w6,w4,w9,ut,lm,high.eq,q5,wax0,wax1,wax2,q0,j5,j0,q1,q4,q6]
       ·linarith only[t9,w6,t6,t7,w4,m0,w9,ut,high.eq,high.w2,q5,wax0,wax1,wax2,q0,q1,q6]
      ·linarith only[t9,w6,t6,w1,m0,w9,t1,high.eq,high.w2,q5,wax0,wax1,wax2,j0,q4,j3,f8]
    ·rcases h.vCases with q1|⟨q1,j4,f7,f5,g7,g6⟩
     ·rcases step53 r (85) with q4|q4
      ·exfalso;linarith only[t6,w4,hg,lm,q9,q1,q4]
      ·rcases splitGap53 h.q.hp (by decide) (42) with q6|q6
       ·exfalso;linarith only[t6,q4,q6]
       ·linarith only[t9,w6,t6,w1,m0,w9,ut,lm,high.w5,q5,wax0,wax1,wax2,q0,j0,q1,q6]
     ·exfalso;linarith only[t6,w1,high.w2,j5,q1,j4]
    ·linarith only[t9,w6,t7,t8,m0,w9,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q0,q9,j0]
    ·linarith only[t9,w6,t6,t7,m0,w9,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q0,q9,j0]
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t9,w0,w6,t6,t7,m0,w9,t1,t3,ut,av,lm,high.eq,high.w2,q5,wax0,wax1]
    ·linarith only[t9,w0,w6,t6,t7,m0,w9,t1,t3,ut,av,lm,high.eq,high.w2,q5,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t6,w1,m1,w9,t4,t1,ut,av,lm,la,high.eq,high.w2,q5,f1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t6,w1,m1,w9,t4,t1,ut,av,lm,la,high.eq,high.w2,q5,f1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t6,w1,m1,w9,t4,t1,ut,av,lm,la,high.eq,high.w2,q5,f1,y]
theorem cLocalA64At128x65_1:Rules53 .a 128 ⟨1861387531,1714236277,-1642905854,498890462,858617053,-1357500495,0,0,499773498,1642935864,24697785,359825042,-807726815,242416276,42570387,10479192,40401046⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w6:=h.q.hX;have w8:=h.limit;have w9:=h.cz;have m0:=h.bi;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q3,q8,f6⟩|⟨q2,q3,q8,f6,g5⟩|⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩
  ·linarith only[t9,w1,m0,m2,w9,t4,t1,un,ue,ezr,erz,q2,q3,q8,f6]
  ·linarith only[t9,w1,m0,m2,t4,t1,un,ue,ezr,erz,q2,q3,q8,f6,g5]
  ·rcases h.zeros60 with ⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0⟩
   ·linarith only[t9,w0,w6,t7,h.q.hr,m0,w9,t3,av,ez,ezr,erz,hz.hw,q2,q3,q9]
   ·linarith only[t9,w0,w6,t6,w1,m0,w9,w8,t1,ut,rb,ez,ezr,q2,q3,q9]
   ·linarith only[t9,w0,w6,w1,t7,h.q.hr,m0,w9,w8,re,ut,erz,q2,q3,q0,j0]
   ·linarith only[t9,w0,w6,t6,w1,t7,m0,w9,w8,t1,un,ezr,erz,q2,q3,j0]
   ·linarith only[t9,w0,w6,w1,t7,h.q.ha,m0,w9,re,ut,erz,q2,q3,q0,j5,j0]
   ·rcases h.noGPay with q1|⟨q1,j4⟩|q1
    ·exfalso;linarith only[t5,t7,h.q.hv.2,m1,m2,az,hz.hw,q2,q1]
    ·exfalso;linarith only[q0,q1]
    ·rcases step53 k (35) with q4|q4
     ·rcases step53 p (479) with q6|q6
      ·rcases step53 a (2) with q7|q7
       ·linarith only[t9,w0,w6,t7,m0,w9,w8,t1,un,ezr,q2,q3,j0,q4,q6,q7]
       ·rcases h.vCases with j1|⟨j1,y1,y8,y9,y4,o0⟩
        ·rcases step53 e (0) with j2|j2
         ·linarith only[t9,w0,w6,m0,w9,w8,ut,q2,q3,q0,j0,q1,q4,q7,j1,j2]
         ·linarith only[t9,w0,w6,t7,m0,w9,w8,ut,ez,q2,q3,q0,j0,q4,q6,j2]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j1
         exfalso;linarith only[q7,y1]
      ·rcases step53 k (34) with q7|q7
       ·linarith only[t9,w0,w6,t6,w1,m0,w9,w8,t1,un,ez,ezr,q2,q3,j0,q7]
       ·linarith only[t9,w0,w6,t6,w1,t7,m0,w9,t1,un,ezr,q3,q6,q7]
     ·linarith only[t9,w0,w6,t6,w1,m0,w9,t1,un,ez,ezr,q2,q3,j0,q1,q4]
   ·linarith only[t9,w0,w6,t6,w1,m0,w9,w8,t1,un,ez,ezr,erz,q2,q3,j0]
  ·linarith only[t9,w0,w6,t5,t7,h.q.hr,m0,ut,rb,ez,ezr,erz,q2,q3,q8]
  ·linarith only[t9,w0,w6,t5,t7,h.q.hr,m0,w9,ut,rb,ez,ezr,erz,q2,q3]
  ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
   ·exfalso;linarith only[t7,ez,kwz,q2,q0]
   ·rcases h.neg hz with q1|⟨q1,j4⟩
    ·rcases h.vCases with q4|⟨q4,j3,f4,f0,g1,f8⟩
     ·rcases h.uCases with q6|⟨q6,j6,j7,j9,g9⟩
      ·rcases h.zeros60 with ⟨q7,f2⟩|⟨q7,f2⟩|⟨q7,f2,f3,f9⟩|⟨q7,f2,f3,f9⟩|⟨q7,f2,f3,f9⟩|⟨q7,f2,f3,f9⟩|⟨q7,f2,f3,f9⟩
       ·linarith only[t9,w0,t6,w1,m1,m2,w9,t4,q2,q3,q8,q0,q4,q6,q7]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j1|j1
        ·rcases step53 w (0) with j2|j2
         ·linarith only[t9,w0,t5,w1,m0,w9,t4,t1,q2,q3,q8,q0,q4,q6,j2]
         ·linarith only[t9,w0,h.q.hK,m2,w9,t4,t1,ay,ez,q3,q8,q0,q4,q6,f2,j1,j2]
        ·rcases step53 w (0) with j2|j2
         ·linarith only[t9,w0,t5,w1,m0,w9,t4,t1,q2,q3,q8,q0,q4,q6,j2]
         ·linarith only[t9,w0,t6,t7,m1,m2,w9,t4,t1,ez,q2,q3,q8,q6,j2]
       ·linarith only[t9,w0,t6,w1,m1,m2,w9,t1,t3,q2,q3,q8,q4,q6,f2,f3]
       ·linarith only[t9,w0,t6,w1,m1,m2,w9,t1,q2,q3,q8,q4,q6,f2,f3,f9]
       ·linarith only[t9,w0,t6,w1,m1,m2,w9,t1,t3,q2,q3,q8,q4,q6,f2,f3]
       ·linarith only[t9,w0,t6,w1,m1,m2,w9,t1,q2,q3,q8,q4,q6,f2,f3,f9]
       ·linarith only[t9,w0,t6,w1,m1,m2,w9,t1,q2,q3,q8,q4,q6,f2,f3,f9]
      ·rcases h.fix with q7|⟨q7,f2,f3⟩
       ·exfalso;linarith only[j6,q7]
       ·linarith only[t9,w0,t6,m0,w9,t4,uk,ez,q2,q3,q8,q1,q4,q6,j7,f3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[t9,w0,w1,m0,w9,t4,t1,q2,q3,q8,q1,q4,f0,f8,ve]
    ·rcases h.vCases with q4|⟨q4,j3,f4,f0,g1,f8⟩
     ·linarith only[t9,w0,w1,m0,w9,t4,um,ut,kwz,q2,q3,q8,q0,q1,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[t9,w0,w1,m0,w9,t4,t1,kz,q2,q3,q8,j4,q4,f8,ve]
  ·linarith only[t9,w0,w6,t6,w1,m0,m2,t4,ut,uk,ez,kwz,q2,q3,q8]
  ·linarith only[t9,w0,w6,t6,w1,m0,m2,w9,t4,ut,uk,ez,kwz,q2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have w0:=h.q.hL;have w1:=h.q.hi;have w6:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩
  ·rcases hf with q0|q0
   ·linarith only[w0,w6,w1,h.q.hv.2,h.bi,h.cz,t4,t1,ut,uk,cm,hg,ie,q3,q0]
   ·linarith only[w0,w6,h.q.he.1,w1,h.q.ha,h.b0,h.so,h.cz,t4,t1,ut,av,cm,hg,q2,q3,q0]
  ·rcases hf with q0|q0
   ·linarith only[w0,w6,w1,h.q.hv.2,h.b0,h.so,h.cz,t4,ut,uv,cm,hg,ie,q2,q8,q0]
   ·linarith only[w0,w6,h.q.he.1,w1,h.q.ha,h.b0,h.so,h.cz,t4,t1,ut,av,cm,hg,q3,q8,q0]
  ·linarith only[w6,w1,h.bi,h.cz,t4,ut,uv,cm,hg,ie,ef,gr,her,q2,q3,q8]
  ·linarith only[w0,w6,w1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t5:=h.q.he.1;have t9:=h.q.hc;have w1:=h.q.hi;have w3:=h.q.hr;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=w3;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t9,t5,w1,h.q.ha,m1,m2,w9,t4,ut,av,hg,ie,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[t9,w1,m1,m2,w9,t4,t1,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t9,t5,w1,h.q.ha,m1,m2,w9,t4,ut,av,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t9,w1,m1,m2,w9,t4,t1,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t9,t5,w1,h.q.ha,m1,m2,w9,t4,ut,av,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t9,w1,m1,m2,w9,t4,t1,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith only[t9,t5,w1,w3,m1,m2,w9,t4,ut,ur,hk,rv,q5,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t5,w1,w3,h.q.ha,m1,m2,w9,t4,t1,av,uk,cm,hs,lmu,xmu,q5,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,j4⟩
    ·linarith only[w1,h.q.hv.2,m1,m2,w9,t4,ut,uv,cm,ie,hk,lmu,xmu,q5,y,q0,q1]
    ·rcases h.bucket hg with q4|⟨q4,j3⟩|⟨q4,j3⟩|⟨q4,j3⟩
     ·exfalso;linarith only[q5,q4]
     ·linarith only[t5,w1,w3,m1,m2,w9,t4,ut,ur,hk,rv,xmu,q5,y,q1,j4,j3]
     ·linarith only[t5,w1,w3,m1,m2,w9,t4,ut,ur,hk,rv,xmu,y,q1,j4,q4,j3]
     ·linarith only[t5,w1,w3,m1,m2,w9,t4,ut,ur,cm,hk,rv,xmu,y,q0,q1,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t7:=h.q.hv.1;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w6:=h.q.hX;have w9:=h.cz;have m0:=h.bi;have m1:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,f1⟩|⟨q5,f1⟩|⟨q5,f1⟩
  ·specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t7,h.q.hv.2,h.q.ha,m1,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t7,h.q.hv.2,h.q.ha,m1,h.so,hg,hw,high.eq,wax0]
   ·linarith only[t9,w6,t7,m1,w9,t4,t1,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t9,w0,w6,t5,w1,t7,m1,w9,t4,t1,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[t9,t5,w1,t7,m1,w9,t4,t1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with q0|q0
    ·linarith only[t9,w0,t7,m1,w9,t4,t1,un,av,hg,ie,la,high.eq,wax0,wax1,wax2,q0]
    ·rcases h.vCases with q1|⟨q1,j4,f7,f5,g7,g6⟩
     ·rcases h.uCases with q4|⟨q4,j3,f4,f0,g1⟩
      ·rcases step53 a (0) with q6|q6
       ·linarith only[t9,w0,t5,w1,m0,w9,t4,t1,high.eq,q5,wax0,wax1,wax2,q0,q1,q4,q6]
       ·rcases step53 k (83) with q7|q7
        ·linarith only[t9,w0,t7,m1,h.so,w9,t4,t1,ie,q5,wax0,wax1,wax2,q0,q4,q7]
        ·linarith only[t9,w0,t5,w1,m0,w9,t4,t1,hg,high.eq,wax0,wax1,wax2,q1,q4,q6,q7]
      ·linarith only[t9,w0,t5,w1,m1,h.so,w9,t4,um,hg,high.eq,wax0,wax1,wax2,q1,j3,f4]
     ·linarith only[t9,w0,w1,m1,h.so,w9,t4,t1,hg,ie,high.eq,wax0,wax1,wax2,q1,j4,g6]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0,g2⟩|⟨q0,q9,j5,j0,g2⟩
    ·linarith only[t9,w6,t5,w1,m0,w9,t3,av,ie,lm,high.eq,high.w2,q5,wax0,wax1,wax2,q9]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q1|q1
     ·rcases step53 p (373) with q4|q4
      ·exfalso;linarith only[h.q.he.2,t7,h.q.hv.2,high.eq,q5,wax0,q9,j0,q1,q4]
      ·linarith only[t9,w6,h.q.ha,m0,w9,ut,hg,lm,high.eq,high.w2,wax0,wax1,wax2,q0,j5,q1,q4]
     ·rcases h.vCases with q4|⟨q4,j3,f4,f0,g1,f8⟩
      ·rcases step53 p (399) with q6|q6
       ·linarith only[t9,w6,m0,w9,ut,ie,high.eq,q5,wax0,wax1,wax2,q0,q9,j0,q1,q4,q6]
       ·linarith only[t9,w6,t5,w1,m0,w9,ut,high.eq,q5,wax0,wax1,wax2,q0,q9,q1,q4,q6]
      ·linarith only[t9,w6,w1,m0,w9,t1,ie,high.eq,q5,wax0,wax1,wax2,j0,q1,q4,j3,f8]
    ·rcases h.vCases with q1|⟨q1,j4,f7,f5,g7,g6⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with q4|q4
      ·exfalso;linarith only[h.q.he.2,h.q.ha,hg,lm,q9,q1,q4]
      ·linarith only[t9,w6,w1,m0,w9,ut,lm,high.eq,q5,wax0,wax1,wax2,q0,q9,j0,q1,q4]
     ·exfalso;linarith only[h.q.he.2,w1,high.w2,j5,q1,j4]
    ·linarith only[t9,w6,t5,t7,m0,w9,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q0,q9,j0]
    ·linarith only[t9,w6,t5,t7,m0,w9,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q0,q9,j0]
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t9,w0,w6,t5,w1,t7,m0,w9,t3,ut,av,lm,high.eq,high.w2,q5,wax0,wax1]
    ·linarith only[t9,w0,w6,t5,w1,t7,m0,w9,t3,ut,av,lm,high.eq,high.w2,q5,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t5,w1,t7,m1,w9,t4,t1,ut,av,la,high.eq,high.w2,q5,f1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t5,w1,t7,m1,w9,t4,t1,ut,av,la,high.eq,high.w2,q5,f1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t5,w1,t7,m1,w9,t4,t1,ut,av,la,high.eq,high.w2,q5,f1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalA64At128x65
section UnitLocalA64At2048x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalA64At2048x65_0 {P:ℤ} (hp0:2048≤P):Rules53 .a P ⟨1864460724,1748271510,-1641936221,493870932,862838681,-1356702593,0,0,447693488,10,24683277,364648723,-804163387,2883519037,46960473,21971481,36694337⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w6:=h.q.hX;have w8:=h.limit;have w9:=h.cz;have m0:=h.bi;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q3,q8,f6⟩|⟨q2,q3,q8,f6,g5⟩|⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩
  ·linarith only[t9,w1,m0,w9,t4,t1,un,ue,ezr,erz,kz,q2,q3,q8,f6]
  ·linarith only[t9,w1,m0,t4,t1,un,ue,hmin,ezr,erz,kz,q2,q3,q8,f6,g5]
  ·rcases h.zeros60 with ⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0⟩
   ·linarith only[t9,w0,w6,t5,t7,h.q.hr,m0,w9,t3,av,hmin,ez,ezr,erz,q2,q3,q9]
   ·linarith only[t9,w0,w6,t6,w1,m0,w9,w8,t1,ut,rb,hmin,ez,ezr,q2,q3,q9]
   ·linarith only[t9,w0,w6,w1,t7,m0,w9,w8,t1,ut,hmin,ezr,erz,hz.hw,q2,q3,j0]
   ·linarith only[t9,w0,w6,t6,w1,t7,m0,w9,w8,t1,un,hmin,ezr,erz,q2,q3,j0]
   ·linarith only[t9,w0,w6,t7,h.q.ha,m0,w9,t1,ut,ue,hmin,ezr,erz,q2,q3,j5,j0]
   ·rcases h.noGPay with q1|⟨q1,j4⟩|q1
    ·linarith only[t5,t7,h.q.hv.2,m1,m2,hmin,az,hz.hw,q2,q1]
    ·linarith only[q0,q1]
    ·rcases step53 k (579) with q4|q4
     ·linarith only[t9,w0,w6,t6,w1,m0,w9,w8,t1,un,hmin,ez,ezr,q2,q3,j0,q4]
     ·rcases splitMultiple53 h.hd (by decide) (128) with q6|q6
      ·linarith only[t9,w0,w6,t6,w1,m0,w9,t1,un,ez,ezr,q2,q3,j0,q1,q4,q6]
      ·rcases step53 k (584) with q7|q7
       ·rcases step53 p (8209) with j1|j1
        ·rcases step53 e (0) with j2|j2
         ·linarith only[t9,w0,w6,w1,m0,w9,w8,t1,un,uv,ezr,q2,q3,j0,q6,q7,j2]
         ·linarith only[t9,w0,w6,t7,m0,w9,w8,ut,ez,q2,q3,q0,j0,q6,q7,j1,j2]
        ·rcases splitMultiple53 h.hd (by decide) (129) with j2|j2
         ·rcases step53 k (583) with j8|j8
          ·linarith only[t9,w0,w6,t6,w1,m0,w9,w8,t1,un,ez,ezr,q2,q3,j0,q6,j8]
          ·linarith only[t9,w0,w6,t6,w1,t7,m0,w9,t1,un,ezr,q3,j1,j2,j8]
         ·linarith only[t9,w0,w6,t6,w1,m0,w9,w8,t1,un,ez,ezr,q2,q3,j0,q7,j2]
       ·rcases splitMultiple53 hwke (by decide) (258) with j1|j1
        ·linarith only[t9,w0,w6,t6,w1,t7,m0,w9,t1,un,ezr,q2,q3,j0,q1,q7,j1]
        ·rcases splitMultiple53 h4 (by decide) (129) with j2|j2
         ·linarith only[t9,w0,w6,w1,m0,w9,t1,un,uv,ez,q2,q3,j0,q1,q7,j1,j2]
         ·rcases step53 k (588) with j8|j8
          ·linarith only[t9,w0,w6,t6,w1,m0,w9,w8,t1,un,ez,ezr,q2,q3,j0,j2,j8]
          ·rcases splitMultiple53 h.hd (by decide) (130) with g0|g0
           ·linarith only[t9,w0,w6,t6,w1,m0,w9,t1,un,ez,ezr,q2,q3,j0,q1,j8,g0]
           ·rcases step53 k (593) with g3|g3
            ·linarith only[t9,w0,w6,t6,w1,m0,w9,w8,t1,un,ez,ezr,q2,q3,j0,g0,g3]
            ·rcases splitMultiple53 hwke (by decide) (262) with g8|g8
             ·linarith only[t9,w0,w6,t6,w1,t7,m0,w9,t1,un,ezr,q2,q3,j0,q1,g3,g8]
             ·rcases splitMultiple53 h4 (by decide) (131) with y0|y0
              ·linarith only[t9,w0,w6,w1,m0,w9,t1,un,uv,ez,q2,q3,j0,q1,g3,g8,y0]
              ·linarith only[t9,w0,w6,t6,w1,m0,w9,w8,t1,un,ez,ezr,q2,q3,j0,q1,y0]
   ·linarith only[t9,w0,w6,t6,w1,m0,w9,w8,t1,un,hmin,ez,ezr,erz,q2,q3,j0]
  ·linarith only[t9,w0,w6,t5,t7,m0,t1,ut,rb,hmin,ez,ezr,erz,q2,q3,q8]
  ·linarith only[t9,w0,w6,t5,t7,h.q.hv.2,m0,w9,t1,ut,rb,hmin,ezr,erz,q2,q3]
  ·rcases splitMultiple53 hwke (by decide) (-1) with q0|q0
   ·linarith only[t7,ez,kwz,q0]
   ·rcases h.neg hz with q1|⟨q1,j4⟩
    ·rcases h.vCases with q4|⟨q4,j3,f4,f0,g1,f8⟩
     ·rcases h.uCases with q6|⟨q6,j6,j7,j9,g9⟩
      ·rcases h.zeros60 with ⟨q7,f2⟩|⟨q7,f2⟩|⟨q7,f2,f3,f9⟩|⟨q7,f2,f3,f9⟩|⟨q7,f2,f3,f9⟩|⟨q7,f2,f3,f9⟩|⟨q7,f2,f3,f9⟩
       ·linarith only[t9,w0,t6,w1,m1,m2,w9,t4,hmin,q2,q3,q8,q0,q4,q6,q7]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j1|j1
        ·rcases step53 e (0) with j2|j2
         ·linarith only[t9,w0,t7,m1,m2,w9,t4,t1,hmin,q2,q3,q8,q0,q1,q6,j2]
         ·linarith only[t9,w0,w1,m0,w9,t4,t1,ay,hmin,q2,q3,q8,q0,q4,q6,f2,j1,j2]
        ·rcases step53 w (0) with j2|j2
         ·linarith only[t9,w0,t5,w1,m0,w9,t4,t1,hmin,q2,q3,q8,q0,q4,q6,j2]
         ·linarith only[t9,w0,t6,t7,m1,m2,w9,t4,t1,hmin,ez,q2,q3,q8,q6,j2]
       ·linarith only[t9,w0,t6,w1,m1,m2,w9,t1,t3,hmin,q2,q3,q8,q4,q6,f2,f3]
       ·linarith only[t9,w0,t6,w1,m1,m2,w9,t1,hmin,q2,q3,q8,q4,q6,f2,f3,f9]
       ·linarith only[t9,w0,t6,w1,m1,m2,w9,t1,t3,hmin,q2,q3,q8,q4,q6,f2,f3]
       ·linarith only[t9,w0,t6,w1,m1,m2,w9,t1,hmin,q2,q3,q8,q4,q6,f2,f3,f9]
       ·linarith only[t9,w0,t6,w1,m1,m2,w9,t1,hmin,q2,q3,q8,q4,q6,f2,f3,f9]
      ·rcases h.fix with q7|⟨q7,f2,f3⟩
       ·linarith only[j6,q7]
       ·linarith only[t9,w0,t6,m0,w9,t4,uk,hmin,ez,q2,q3,q8,q1,q4,q6,j7,f3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[t9,w0,w1,m0,w9,t4,t1,hmin,q2,q3,q8,q1,q4,f0,f8,ve]
    ·rcases h.vCases with q4|⟨q4,j3,f4,f0,g1,f8⟩
     ·linarith only[t9,w0,w1,m0,w9,t4,um,ut,hmin,kwz,q2,q3,q8,q0,q1,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[t9,w0,w1,m0,w9,t4,t1,hmin,q2,q3,q8,q1,j4,q4,f8,ve]
  ·linarith only[t9,w0,w6,w1,m0,m2,t4,t1,ut,uk,hmin,ez,kwz,q2,q3,q8]
  ·linarith only[t9,w0,w6,t6,w1,m0,w9,t4,ut,uk,hmin,ez,kz,kwz,q2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t6:=h.q.he.2;have w0:=h.q.hL;have w1:=h.q.hi;have w6:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,w0,w6,t6,w1,h.bi,h.cz,t4,t1,ut,uk,hmin,hg,ie,q3,q0]
   ·linarith only[h.q.hc,w0,w6,t6,w1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t4,t1,av,hmin,hg,q2,q3,q0]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,w0,w6,t6,w1,h.b0,h.so,h.cz,t4,ut,uv,hmin,hg,ie,q2,q8,q0]
   ·linarith only[h.q.hc,w0,w6,t6,w1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t4,t1,av,hmin,hg,q3,q8,q0]
  ·linarith only[w6,t6,w1,h.b0,h.so,h.cz,t4,ut,uv,cm,hmin,ie,gr,her,q2,q3,q8]
  ·linarith only[w0,w6,t6,w1,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hmin,ie,gr,her,hw,q2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t9:=h.q.hc;have w1:=h.q.hi;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t9,t6,w1,t7,h.q.ha,m1,m2,w9,t4,t1,av,hmin,hg,hk,lmu,xmu,wax0,wax1,q0]
    ·linarith only[t9,t6,w1,h.q.hv.2,m1,m2,w9,t4,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t9,t6,w1,t7,h.q.ha,m1,m2,w9,t4,t1,av,hmin,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t9,t6,w1,h.bi,w9,t4,t1,un,uv,hmin,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t9,t6,w1,t7,h.q.ha,m1,m2,w9,t4,t1,av,hmin,hg,hk,lmu,xmu,wax0,wax3,q0]
    ·linarith only[t9,t6,w1,h.bi,w9,t4,t1,un,uv,hmin,hg,hk,hs,lmu,xmu,wax0,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q9,j5,j0,g2,y2⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith only[t9,w1,h.q.hr,h.bi,w9,t4,t1,un,ue,hmin,hk,q5,wax0,wax1,wax2,q0,q1]
     ·linarith only[t9,t6,t7,m1,m2,w9,t4,re,ut,ue,hmin,hs,q5,wax0,wax1,wax2,q1]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith only[t6,vr,q1]
     ·linarith only[t9,t6,w1,m1,m2,w9,t4,t1,hmin,hk,q5,wax0,wax1,wax2,q0,y2,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t6,w1,t7,m1,m2,w9,t4,t1,un,av,ue,cm,hmin,hs,lmu,xmu,q5,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,j4⟩
    ·linarith only[t6,w1,h.q.hv.2,h.bi,w9,t4,ut,uv,cm,hmin,hk,hs,lmu,xmu,q5,y,q0,q1]
    ·rcases h.bucket hg with q4|⟨q4,j3⟩|⟨q4,j3⟩|⟨q4,j3⟩
     ·linarith only[hmin,q5,q4]
     ·linarith only[t6,w1,h.bi,w9,t4,t1,ut,ue,hmin,hk,hs,rv,xmu,q5,y,q1,j4,j3]
     ·rcases h.vCases with q6|⟨q6,j6,j7,j9,g9,y3⟩
      ·rcases step53 w (0) with q7|q7
       ·linarith only[w1,h.bi,w9,t4,re,ut,ur,ue,cm,hmin,hk,xmu,y,q1,j4,q4,q6,q7]
       ·linarith only[t6,t7,m1,m2,w9,t4,re,ut,ue,cm,hmin,hs,xmu,y,q1,j4,q4,q7]
      ·have vr:=hv q6
       rcases splitGap53 h.q.hp (by decide) (0) with q7|q7
       ·linarith only[t6,vr,q7]
       ·linarith only[t6,w1,m1,m2,w9,t4,t1,cm,hmin,hk,xmu,y,q1,j4,q4,q6,y3,q7]
     ·linarith only[t6,w1,m1,m2,w9,t4,t1,ut,ue,cm,hmin,hk,rv,xmu,y,q1,j4,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w4:=h.q.ha;have w6:=h.q.hX;have w9:=h.cz;have m0:=h.bi;have m1:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,f1⟩|⟨q5,f1⟩|⟨q5,f1⟩
  ·specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[t7,t8,w4,m1,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[t7,t8,w4,m1,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[t9,w6,t6,t7,m1,w9,t4,t1,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t9,w0,w6,t6,w1,t7,m1,w9,t4,t1,ut,av,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith only[t9,t6,w1,t7,m1,w9,t4,t1,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[t9,w0,t6,w1,t7,m1,w9,t4,t1,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0,g2⟩|⟨q0,q9,j5,j0,g2⟩
    ·linarith only[t9,w6,t6,t8,m0,w9,t3,uv,av,hmin,lm,high.eq,high.w2,q5,wax0,wax1,wax2,q9]
    ·linarith only[t9,w6,t6,t7,w4,m0,w9,ut,hmin,high.eq,high.w2,q5,wax0,wax1,wax2,q0,j5,j0]
    ·rcases h.vCases with q1|⟨q1,j4,f7,f5,g7,g6⟩
     ·rcases step53 r (1365) with q4|q4
      ·linarith only[t6,w4,hmin,hg,lm,q9,q1,q4]
      ·rcases splitMultiple53 hkpe (by decide) (427) with q6|q6
       ·linarith only[w1,w4,lm,high.eq,high.w2,q5,wax0,q9,q4,q6]
       ·rcases splitMultiple53 hgap (by decide) (342) with q7|q7
        ·linarith only[t9,w6,t6,w1,m0,w9,ut,lm,high.eq,q5,wax0,wax1,wax2,q0,j0,q1,q6,q7]
        ·rcases splitMultiple53 hwke (by decide) (2226) with j1|j1
         ·rcases splitMultiple53 htri (by decide) (-1) with j2|j2
          ·linarith only[t6,w4,lm,q9,q1,j2]
          ·linarith only[t6,high.eq,q5,wax0,q7,j1,j2]
         ·rcases splitMultiple53 hgre (by decide) (1) with j2|j2
          ·rcases splitMultiple53 h.hd (by decide) (128) with j8|j8
           ·linarith only[high.eq,q5,wax0,q7,j1,j8]
           ·rcases splitMultiple53 hgap (by decide) (344) with g0|g0
            ·linarith only[t9,w6,t6,w1,m0,w9,ut,lm,high.eq,q5,wax0,wax1,wax2,q0,j0,q1,j8,g0]
            ·rcases splitMultiple53 hkpe (by decide) (431) with g3|g3
             ·linarith only[w4,lm,high.eq,q5,wax0,q9,q1,j2,g0,g3]
             ·rcases splitMultiple53 hgap (by decide) (345) with g8|g8
              ·linarith only[t9,w6,t6,w1,m0,w9,ut,lm,high.eq,q5,wax0,wax1,wax2,q0,j0,q1,g3,g8]
              ·rcases splitMultiple53 hwke (by decide) (2246) with y0|y0
               ·linarith only[high.eq,q5,wax0,j2,g8,y0]
               ·rcases splitMultiple53 h.hd (by decide) (129) with o1|o1
                ·linarith only[high.eq,q5,wax0,g8,y0,o1]
                ·rcases step53 k (1733) with y5|y5
                 ·linarith only[t6,lm,high.eq,q5,wax0,q9,q1,o1,y5]
                 ·rcases splitMultiple53 hwke (by decide) (2253) with o2|o2
                  ·linarith only[t9,w6,t6,w1,w4,m0,w9,ut,hg,high.eq,wax0,wax1,wax2,q0,j0,q1,y5,o2]
                  ·rcases splitMultiple53 h4 (by decide) (780) with y6|y6
                   ·linarith only[t9,w6,t6,w1,m0,w9,ut,high.eq,q5,wax0,wax1,wax2,q0,j0,q1,y5,o2,y6]
                   ·rcases splitMultiple53 hkpe (by decide) (434) with o3|o3
                    ·linarith only[w1,w4,lm,high.eq,high.w2,q5,wax0,q9,y6,o3]
                    ·rcases splitGap53 h.q.hp (by decide) (694) with o4|o4
                     ·linarith only[t6,hg,high.eq,wax0,y6,o3,o4]
                     ·rcases splitMultiple53 hwke (by decide) (2259) with o5|o5
                      ·linarith only[t9,w6,t6,w1,m0,w9,ut,lm,high.eq,q5,wax0,wax1,wax2,q0,j0,q1,o4,o5]
                      ·rcases splitMultiple53 hkpe (by decide) (435) with o6|o6
                       ·linarith only[w1,w4,lm,high.eq,q5,wax0,q9,q1,o5,o6]
                       ·rcases splitMultiple53 hgap (by decide) (348) with o7|o7
                        ·linarith only[t9,w6,t6,w1,m0,w9,ut,lm,high.eq,q5,wax0,wax1,wax2,q0,j0,q1,o6,o7]
                        ·rcases splitMultiple53 hkpe (by decide) (436) with o8|o8
                         ·linarith only[w4,lm,high.eq,q5,wax0,q9,q1,j2,o7,o8]
                         ·rcases splitMultiple53 hgap (by decide) (349) with o9|o9
                          ·linarith only[t9,w6,t6,w1,m0,w9,ut,lm,high.eq,q5,wax0,wax1,wax2,q0,j0,q1,o8,o9]
                          ·linarith only[t9,w6,t6,w1,m0,w9,ut,lm,high.eq,q5,wax0,wax1,wax2,q0,j0,q1,j2,o9]
          ·linarith only[t6,w4,lm,high.eq,high.w2,q9,j2]
     ·linarith only[t6,w1,high.w2,j5,q1,j4]
    ·linarith only[t9,w6,t7,t8,m0,w9,ut,hmin,ie,lm,high.eq,q5,wax0,wax1,wax2,q0,q9,j0]
    ·linarith only[t9,w6,t6,t7,m0,w9,ut,hmin,ie,lm,high.eq,q5,wax0,wax1,wax2,q0,q9,j0]
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[t9,w0,w6,t6,t7,m0,w9,t1,t3,ut,av,hmin,lm,high.eq,high.w2,q5,wax0,wax1]
    ·linarith only[t9,w0,w6,t6,t7,m0,w9,t1,t3,ut,av,hmin,lm,high.eq,high.w2,q5,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t6,w1,m1,w9,t4,t1,ut,av,hmin,lm,la,high.eq,high.w2,q5,f1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t6,w1,m1,w9,t4,t1,ut,av,cm,hmin,lm,la,high.eq,high.w2,q5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t6,w1,m1,w9,t4,t1,ut,av,hmin,lm,la,high.eq,high.w2,q5,f1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalA64At2048x65
end ProofsLocalA64At2048x65
section ProofsLocalA64At64x65
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalA64At64x65_0:Rules53 .a 64 ⟨18650133,17480972,-16417866,4930079,8636101,8635801,0,0,5406240,50,246812,3655024,-8176213,2601200,398850,25955,433533⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t5:=h.q.he.1;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w3:=h.q.hr;have w6:=h.q.hX;have w8:=h.limit;have w9:=h.cz;have m0:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q3,q8,f6⟩|⟨q2,q3,q8,f6,g5⟩|⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩
  ·linarith only[t9,t5,w1,w3,h.b0,h.so,w9,t4,t1,un,ezr,q2,q3,q8,f6]
  ·linarith only[t9,t5,w1,w3,h.b0,h.so,t4,t1,un,ezr,q2,q3,q8,f6,g5]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·linarith only[t9,w0,w6,t5,t7,t8,m0,w9,t4,um,ut,erz,az,q2,q3,q0]
   ·linarith only[t9,w0,w6,t5,t8,w3,m0,w9,h.pay.floor,ezr,erz,az,hz.hw,q2,q3,q9]
   ·rcases h.zeros60 with ⟨q1,j4⟩|⟨q1,j4⟩|⟨q1,j4,f7,f5⟩|⟨q1,j4,f7,f5⟩|⟨q1,j4,f7,f5⟩|⟨q1,j4,f7,f5⟩|⟨q1,j4,f7,f5⟩
    ·linarith only[t9,w0,w6,t5,t8,w3,m0,w9,av,ezr,erz,hz.hw,q2,q3,q0,j4]
    ·linarith only[t9,w0,w6,t5,w1,m0,w9,w8,t1,un,uv,ezr,q2,q3,q0,j4]
    ·linarith only[t9,w0,w6,t5,w1,t7,w3,m0,w9,w8,ut,erz,q2,q3,q1,f5]
    ·linarith only[t9,w0,w6,t5,w1,w3,m0,w9,w8,t1,un,ezr,erz,q2,q3,f5]
    ·linarith only[t9,w0,w6,t5,t7,h.q.ha,m0,w9,ut,erz,az,q2,q3,q1,f7,f5]
    ·rcases h.vCases with q4|⟨q4,j3,f4,f0,g1,f8⟩
     ·rcases step53 k (17) with q6|q6
      ·linarith only[t9,w0,w6,t5,w1,w3,m0,w9,w8,ut,q2,q3,q1,f5,q4,q6]
      ·linarith only[t9,w0,w6,t5,w1,w3,m0,w9,ut,q2,q3,q0,q1,f5,q4,q6]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[t9,w0,w6,t5,w1,m0,w9,t1,q2,q3,q0,f5,q4,j3,f8,vr]
    ·linarith only[t9,w0,w6,t5,w1,m0,w9,w8,t1,un,uv,ezr,q2,q3,q0,f5]
  ·linarith only[t9,w0,w6,t5,t7,t8,m0,t1,ut,rb,ezr,erz,q2,q3,q8]
  ·linarith only[t9,w0,w6,t5,t7,t8,m0,w9,t1,ut,rb,ezr,erz,q2,q3]
  ·rcases h.neg hz with q0|⟨q0,q9⟩
   ·linarith only[t9,w0,t5,t7,h.b0,h.so,w9,t4,t1,ut,uk,q2,q3,q8,q0]
   ·linarith only[t9,w0,t5,w1,m0,w9,t4,un,ut,uv,q2,q3,q8,q0,q9]
  ·linarith only[t9,w0,w6,t5,w1,m0,t4,un,ut,uv,kz,kwz,q2,q3,q8]
  ·linarith only[t9,w0,w6,t5,w1,m0,w9,t4,un,ut,uv,kz,kwz,q2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pos;have t5:=h.q.he.1;have w0:=h.q.hL;have w1:=h.q.hi;have w6:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩
  ·rcases hf with q0|q0
   ·linarith only[w0,w6,w1,h.q.hv.2,h.bi,h.cz,t4,h.pay.pole.1,ut,uk,cm,hg,ie,q3,q0]
   ·linarith only[w0,w6,t5,w1,h.q.ha,h.b0,h.so,h.cz,t4,ut,av,cm,hg,ie,q2,q3,q0]
  ·rcases hf with q0|q0
   ·linarith only[w0,w6,t5,w1,h.b0,h.so,h.cz,t4,ut,uv,cm,hg,ie,q2,q8,q0]
   ·linarith only[w0,w6,t5,w1,h.q.ha,h.b0,h.so,h.cz,t4,ut,av,cm,hg,ie,q3,q8,q0]
  ·linarith only[w6,t5,w1,h.b0,h.so,h.cz,t4,ut,uv,cm,hg,ie,gr,q2,q3,q8]
  ·linarith only[w0,w6,w1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,q2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t5:=h.q.he.1;have t9:=h.q.hc;have w1:=h.q.hi;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t9,t5,w1,h.q.ha,m1,m2,w9,t4,ut,av,hg,ie,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[t9,t5,w1,m1,m2,w9,t4,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t9,t5,w1,h.q.ha,m1,m2,w9,t4,ut,av,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t9,t5,w1,m1,m2,w9,t4,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t9,t5,w1,h.q.ha,m1,m2,w9,t4,ut,av,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t9,t5,w1,m1,m2,w9,t4,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith only[t9,t5,w1,m1,m2,w9,t4,t1,un,ur,hk,rv,q5,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t5,w1,h.q.hr,h.q.ha,m1,m2,w9,t4,t1,un,av,cm,hs,lmu,xmu,q5,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,j4⟩
    ·linarith only[w1,m1,m2,w9,t4,um,ut,uv,cm,ie,hk,lmu,xmu,q5,y,q0,q1]
    ·rcases h.bucket hg with q4|⟨q4,j3⟩|⟨q4,j3⟩|⟨q4,j3⟩
     ·exfalso;linarith only[q5,q4]
     ·linarith only[t5,w1,m1,m2,w9,t4,t1,un,ur,hk,rv,xmu,q5,y,q1,j4,j3]
     ·linarith only[t5,w1,m1,m2,w9,t4,t1,un,ur,hk,rv,xmu,y,q1,j4,q4,j3]
     ·linarith only[w1,h.q.hr,m1,m2,w9,t4,t1,ur,ue,cm,ie,hk,xmu,y,q0,q1,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w4:=h.q.ha;have w6:=h.q.hX;have w9:=h.cz;have m0:=h.bi;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,f1⟩|⟨q5,f1⟩|⟨q5,f1⟩
  ·specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·linarith only[t9,w6,t7,w4,m1,m2,w9,t4,t1,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t9,w0,w6,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,hg,high.eq,wax0,wax1]
   ·linarith only[t9,t5,w1,w4,m1,m2,w9,t4,ut,av,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q1|q1
     ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,high.eq,wax0,q1]
     ·linarith only[t9,w0,w1,w4,m1,w9,t4,ut,av,hg,la,high.eq,wax0,wax1,wax2,q0,q1]
    ·rcases h.uCases with q1|⟨q1,j4,f7,f5,g7⟩
     ·linarith only[t9,w0,t5,w1,m1,m2,w9,t4,t1,ie,q5,wax0,wax1,wax2,q0,q1]
     ·linarith only[t9,w0,t5,w1,m1,m2,w9,t4,um,uv,hg,high.eq,wax0,wax1,wax2,j4,f7]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0,g2⟩|⟨q0,q9,j5,j0,g2⟩
    ·linarith only[t9,w6,t5,w1,m0,w9,t3,av,ie,lm,high.eq,high.w2,q5,wax0,wax1,wax2,q9]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q1|q1
     ·rcases step53 r (42) with q4|q4
      ·exfalso;linarith only[t7,t8,w4,hg,lm,high.eq,q9,q4]
      ·rcases h.vCases with q6|⟨q6,j6,j7,j9,g9,y3⟩
       ·linarith only[t9,w6,w4,m0,w9,ut,av,high.eq,q5,wax0,wax1,wax2,j5,j0,q1,q4,q6]
       ·exfalso;linarith only[h.q.he.2,t8,hg,high.eq,high.w2,q1,q6,j6]
     ·rcases h.vCases with q4|⟨q4,j3,f4,f0,g1,f8⟩
      ·rcases h.highCash64 high with ⟨q6,j6⟩|q6|⟨q6,j6,j7,j9⟩|⟨q6,j6,j7,j9⟩
       ·exfalso;linarith only[q0,q6]
       ·linarith only[t9,w6,t5,w1,m0,w9,ut,high.eq,q5,wax0,wax1,wax2,q0,j0,q1,q4,q6]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·exfalso;linarith only[ay,j6,q7]
        ·rcases step53 p (189) with j1|j1
         ·linarith only[t9,w6,m0,w9,ut,ie,high.eq,q5,wax0,wax1,wax2,q0,q9,q1,q4,j9,j1]
         ·linarith only[t9,w6,t5,w1,m0,w9,ut,high.eq,q5,wax0,wax1,wax2,q0,q9,q4,j6,j1]
       ·linarith only[t9,w6,w1,m0,w9,ut,high.eq,q5,wax0,wax1,wax2,q0,q9,q1,q4,j7,j9]
      ·linarith only[t9,w6,w1,m0,w9,t1,ie,high.eq,q5,wax0,wax1,wax2,j0,q1,q4,j3,f8]
    ·rcases h.vCases with q1|⟨q1,j4,f7,f5,g7,g6⟩
     ·rcases step53 k (53) with q4|q4
      ·exfalso;linarith only[h.q.he.2,lm,high.eq,q5,wax0,q9,q1,q4]
      ·linarith only[t9,w6,w1,w4,m0,w9,ut,high.eq,q5,wax0,wax1,wax2,q0,j5,j0,q1,q4]
     ·exfalso;linarith only[h.q.he.2,w1,high.w2,j5,q1,j4]
    ·linarith only[t9,w6,t5,t7,m0,w9,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q0,q9,j0]
    ·linarith only[t9,w6,t5,t7,m0,w9,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q0,q9,j0]
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t9,w0,w6,w1,w4,m0,w9,t1,t3,av,ie,lm,high.eq,high.w2,q5,wax0,wax1]
    ·linarith only[t9,w0,w6,w1,w4,m0,w9,t1,t3,av,ie,lm,high.eq,high.w2,q5,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t5,w1,m1,m2,w9,t4,t1,un,av,ie,lm,high.eq,q5,f1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t5,w1,m1,m2,w9,t4,t1,un,av,ie,lm,high.eq,q5,f1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t5,w1,w4,m1,m2,w9,t4,ut,av,lm,high.eq,high.w2,q5,f1,y]
theorem cLocalA64At64x65_1:Rules53 .a 64 ⟨1452297203,1754129611,-1647478201,510369286,850900773,-1361263040,-12191001,0,554642103,2199970842,24766195,139784649,-806519407,266238200,35239227,0,44371367⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w3:=h.q.hr;have w8:=h.limit;have w9:=h.cz;have m1:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q3,q8,f6⟩|⟨q2,q3,q8,f6,g5⟩|⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩
  ·linarith only[t9,w1,m1,w9,t4,t1,un,ue,ezr,erz,kz,q2,q3,f6]
  ·linarith only[t9,w1,m1,t4,t1,un,ue,ezr,erz,kz,q2,q3,f6,g5]
  ·rcases h.fix with q0|⟨q0,q9,j5⟩
   ·rcases h.noGPay with q1|⟨q1,j4⟩|q1
    ·linarith only[t9,w0,t5,t7,t8,m1,w9,t4,ut,erz,az,q2,q3,q0,q1]
    ·exfalso;linarith only[q0,q1]
    ·rcases h.zeros60 with ⟨q4,j3⟩|⟨q4,j3⟩|⟨q4,j3,f4,f0⟩|⟨q4,j3,f4,f0⟩|⟨q4,j3,f4,f0⟩|⟨q4,j3,f4,f0⟩|⟨q4,j3,f4,f0⟩
     ·exfalso;linarith only[q0,q4]
     ·linarith only[t9,w0,t6,w1,m1,w9,w8,t1,un,ez,ezr,q2,q3,q1,j3]
     ·linarith only[t9,w0,w1,t7,w3,m1,w9,w8,ut,ezr,erz,q2,q3,q0,f0]
     ·linarith only[t9,w0,t6,w1,t7,m1,w9,w8,t1,un,ezr,erz,q2,q3,f0]
     ·linarith only[t9,w0,t7,h.q.ha,m1,w9,t1,ut,ue,ezr,erz,q2,q3,f4,f0]
     ·rcases h.neg hz with q6|⟨q6,j6⟩
      ·rcases step53 p (219) with q7|q7
       ·rcases h.vCases with j1|⟨j1,y1,y8,y9,y4,o0⟩
        ·rcases step53 a (3) with j2|j2
         ·rcases step53 e (0) with j8|j8
          ·linarith only[t9,w0,t8,w3,m1,w9,w8,ut,q2,q3,q0,f0,q6,j1,j8]
          ·exfalso;linarith only[t7,w8,ez,q2,f0,q6,q7,j2,j8]
         ·linarith only[t9,w0,t6,m1,w9,w8,ut,ez,q2,q3,q0,q1,f0,j1,j2]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j1
         exfalso;linarith only[t5,t8,q2,f0,q6,q7,j1,y1,vr]
       ·linarith only[t9,w0,w1,t7,m1,w9,w8,ut,erz,q2,q3,q0,f0,q6,q7]
      ·linarith only[t9,w0,w1,t7,m1,w9,w8,t1,un,ezr,q2,q3,q1,f0,q6]
     ·linarith only[t9,w0,t6,w1,m1,w9,w8,t1,un,ez,ezr,erz,q2,q3,f0]
   ·linarith only[t9,w0,t5,t7,t8,w3,h.q.ha,m1,w9,t3,ezr,erz,q2,q3,j5]
  ·linarith only[t9,w0,t5,t7,t8,w3,m1,t3,rb,ezr,erz,az,q2,q3,q8]
  ·linarith only[t9,w0,t5,t7,t8,w3,m1,w9,t3,rb,ezr,erz,az,q2,q3]
  ·rcases h.vCases with q0|⟨q0,q9,j5,j0,g2,y2⟩
   ·rcases h.fix with q1|⟨q1,j4,f7⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with q4|q4
     ·exfalso;linarith only[t7,ez,kwz,q2,q4]
     ·rcases h.zeros60 with ⟨q6,j6⟩|⟨q6,j6⟩|⟨q6,j6,j7,j9⟩|⟨q6,j6,j7,j9⟩|⟨q6,j6,j7,j9⟩|⟨q6,j6,j7,j9⟩|⟨q6,j6,j7,j9⟩
      ·exfalso;linarith only[q1,q6]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
       ·rcases step53 r (16) with j1|j1
        ·linarith only[t9,w0,w1,h.q.hK,m1,w9,t4,ut,q2,q8,q0,q1,q4,j1]
        ·linarith only[t9,w0,t6,w1,m1,w9,t4,ut,ay,q2,q8,q0,q1,j6,q7,j1]
       ·rcases step53 w (0) with j1|j1
        ·linarith only[t9,w0,w1,h.q.hK,m1,w9,t4,ut,q2,q8,q0,q1,q4,j1]
        ·linarith only[t9,w0,t6,t7,m1,h.so,w9,t4,ut,ez,q2,q8,q1,j1]
      ·linarith only[t9,w0,t6,w1,m1,h.so,w9,t4,ut,q2,q8,q0,q1,j6,j7]
      ·linarith only[t9,w0,t6,w1,m1,h.so,w9,ut,q2,q8,q0,q1,j6,j7,j9]
      ·linarith only[t9,w0,t6,w1,m1,h.so,w9,t4,ut,q2,q8,q0,q1,j6,j7]
      ·linarith only[t9,w0,t6,w1,m1,h.so,w9,ut,q2,q8,q0,q1,j6,j7,j9]
      ·linarith only[t9,w0,t6,w1,m1,h.so,w9,ut,q2,q8,q0,q1,j6,j7,j9]
    ·rcases h.uCases with q4|⟨q4,j3,f4,f0,g1⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with q6|q6
      ·exfalso;linarith only[t7,ez,kwz,q2,q6]
      ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
       ·exfalso;linarith only[q1,q4,q7]
       ·linarith only[t9,w0,t6,w1,m1,h.so,w9,t4,q2,q8,q0,q4,q6,q7]
     ·rcases splitGap53 h.q.hp (by decide) (7) with q6|q6
      ·exfalso;linarith only[t7,ez,kwz,q2,q6]
      ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
       ·linarith only[t9,w0,t6,m1,w9,uk,ez,q2,q8,q0,f7,q4,f4,q6,q7]
       ·linarith only[t9,w0,t6,w1,m1,w9,t4,um,uk,q2,q8,q0,q6,q7]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    rcases h.neg hz with q1|⟨q1,j4⟩
    ·linarith only[t9,w0,w1,m1,w9,t4,t1,q2,q8,q0,j0,y2,ve,q1]
    ·linarith only[t9,w0,w1,m1,w9,t4,t1,kz,q2,q8,q0,y2,ve,j4]
  ·linarith only[t9,w0,w1,m1,t4,ut,uv,uk,ez,kz,kwz,q2,q3,q8]
  ·linarith only[t9,w0,w1,m1,w9,t4,ut,uv,uk,ez,kz,kwz,q2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pos;have t5:=h.q.he.1;have w0:=h.q.hL;have w1:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q3⟩|⟨q2,q3,q8⟩|⟨q2,q3,q8⟩|⟨q2,q3⟩
  ·rcases hf with q0|q0
   ·linarith only[w0,w1,h.q.hv.2,h.q.hK,h.b0,h.so,h.cz,t4,ut,uv,cm,hg,ie,q3,q0]
   ·linarith only[w0,t5,w1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t4,h.pay.pole.1,av,cm,hg,q2,q3,q0]
  ·rcases hf with q0|q0
   ·linarith only[w0,t5,w1,h.b0,h.so,h.cz,t4,ut,uv,cm,hg,ie,q2,q8,q0]
   ·linarith only[w0,t5,w1,h.q.hv.1,h.b0,h.so,h.cz,t4,h.pay.pole.1,un,av,cm,hg,q3,q8,q0]
  ·linarith only[t5,w1,h.b0,h.cz,t4,ut,uv,cm,hg,ie,ef,gr,q2,q3,q8]
  ·linarith only[w0,w1,h.b0,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,gr,her,hw,q2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t5:=h.q.he.1;have t9:=h.q.hc;have w1:=h.q.hi;have w3:=h.q.hr;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=w3;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t9,t5,w1,h.q.hv.1,h.q.ha,m1,m2,w9,t4,t1,av,hg,hs,hL,wax0,wax1,q0]
    ·linarith only[t9,w1,m1,m2,w9,t4,um,ut,uv,hg,ie,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t9,t5,w1,h.q.hv.1,h.q.ha,m1,m2,w9,t4,t1,av,hg,hs,wax0,wax1,wax3,q0]
    ·linarith only[t9,w1,m1,m2,w9,t4,um,ut,uv,hg,ie,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t9,t5,w1,h.q.hv.1,h.q.ha,m1,m2,w9,t4,ut,av,hg,hs,wax0,wax1,wax3,q0]
    ·linarith only[t9,w1,m1,m2,w9,t4,um,ut,uv,hg,ie,hk,wax0,wax1,wax3,q0]
   ·linarith only[t9,w1,w3,m1,m2,w9,t4,t1,un,uk,ue,ie,q5,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t5,w1,w3,h.q.hs,m1,m2,w9,t4,t1,un,av,cm,hs,lmu,q5,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,j4⟩
    ·linarith only[w1,m1,m2,w9,t4,um,ut,uv,cm,ie,hk,lmu,q5,y,q0,q1]
    ·rcases h.bucket hg with q4|⟨q4,j3⟩|⟨q4,j3⟩|⟨q4,j3⟩
     ·exfalso;linarith only[q5,q4]
     ·linarith only[w1,w3,m1,m2,w9,t4,t1,un,uk,ue,ie,q5,y,q1,j4,j3]
     ·linarith only[w1,w3,m1,m2,w9,t4,t1,un,uk,ue,ie,y,q1,j4,q4,j3]
     ·linarith only[w1,h.q.hK,m1,m2,w9,t4,t1,ut,ue,cm,ie,hk,y,q0,q1,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w4:=h.q.ha;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,f1⟩|⟨q5,f1⟩|⟨q5,f1⟩
  ·specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·linarith only[t9,t7,w4,m1,m2,w9,t4,t1,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t9,w0,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,hg,high.eq,wax0,wax1]
   ·linarith only[t9,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,hg,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q1|q1
     ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,high.eq,wax0,q1]
     ·linarith only[t9,w0,w1,m1,w9,t4,un,ut,av,hg,la,high.eq,wax0,wax2,q0,q1]
    ·rcases h.uCases with q1|⟨q1,j4,f7,f5,g7⟩
     ·linarith only[t9,w0,t5,w1,m1,m2,w9,t4,t1,ie,q5,wax0,wax2,q0,q1]
     ·linarith only[t9,w0,t5,w1,m1,m2,w9,t4,um,uv,hg,high.eq,wax0,wax2,j4,f7]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0⟩|⟨q0,q9,j5,j0,g2⟩|⟨q0,q9,j5,j0,g2⟩
    ·rcases splitGap53 h.q.hp (by decide) (21) with q1|q1
     ·rcases step53 r (42) with q4|q4
      ·exfalso;linarith only[t7,t8,w4,hg,ie,lm,q4]
      ·rcases h.vCases with q6|⟨q6,j6,j7,j9,g9,y3⟩
       ·rcases h.uCases with q7|⟨q7,f2,f3,f9,t0⟩
        ·rcases step53 k (52) with j1|j1
         ·exfalso;linarith only[t7,t8,ie,lm,high.eq,q5,wax0,j1]
         ·rcases splitGap53 h.modT (by decide) (5) with j2|j2
          ·rcases step53 i (0) with j8|j8
           ·linarith only[t9,m1,w9,lm,high.eq,q5,wax0,wax1,wax2,q9,q1,q4,q6,q7,j2,j8]
           ·linarith only[t9,m1,w9,ie,high.eq,q5,wax0,wax1,wax2,q9,q4,q6,q7,j1,j2,j8]
          ·rcases step53 p (27) with j8|j8
           ·rcases step53 i (0) with g0|g0
            ·exfalso;linarith only[t3,high.eq,high.w5,q5,wax0,q1,j1,j8,g0]
            ·linarith only[t9,m1,w9,t3,ie,high.eq,q5,wax0,wax1,wax2,q4,q6,q7,j1,j2,g0]
           ·rcases step53 i (0) with g0|g0
            ·rcases step53 k (53) with g3|g3
             ·exfalso;linarith only[lm,high.eq,q5,wax0,q1,q4,g0,g3]
             ·linarith only[t9,w1,w4,m1,w9,t3,q5,wax0,wax1,wax2,q1,q4,q6,q7,j2,g3]
            ·linarith only[t9,m1,w9,ie,q5,wax0,wax1,wax2,q4,q6,q7,j1,j2,j8,g0]
        ·exfalso;linarith only[t6,t7,t8,hg,lm,q1,f3]
       ·exfalso;linarith only[q0,g9]
     ·rcases h.uCases with q4|⟨q4,j3,f4,f0,g1⟩
      ·rcases step53 p (48) with q6|q6
       ·rcases step53 k (53) with q7|q7
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j1|j1
         ·exfalso;linarith only[t7,ay,ie,lm,high.eq,q5,wax0,q1,q7,j1]
         ·rcases step53 r (44) with j2|j2
          ·exfalso;linarith only[t7,ya,hg,ie,lm,q1,j1,j2]
          ·linarith only[t9,t7,m1,w9,t3,ie,high.eq,high.w5,q5,wax0,wax1,wax2,q9,q4,q7,j2]
        ·linarith only[t9,t8,m1,w9,t3,ie,high.eq,q5,wax0,wax1,wax2,q9,q1,q4,q6,q7]
       ·rcases step53 k (53) with q7|q7
        ·linarith only[t9,t7,m1,w9,ie,high.eq,high.w5,q5,wax0,wax1,wax2,q9,q1,q4,q6,q7]
        ·rcases h.vCases with j1|⟨j1,y1,y8,y9,y4,o0⟩
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j2|j2
          ·linarith only[t9,t5,w1,m1,w9,t3,ay,high.eq,q5,wax0,wax1,wax2,q9,q1,q4,j1,j2]
          ·rcases splitGap53 h.modT (by decide) (5) with j8|j8
           ·linarith only[t9,t5,w1,m1,w9,ya,q5,wax0,wax1,wax2,q9,q1,q4,q7,j1,j2,j8]
           ·linarith only[t9,t5,w1,m1,w9,t3,ya,q5,wax0,wax1,wax2,q1,q4,q7,j1,j2,j8]
         ·exfalso;linarith only[q0,y4]
      ·rcases splitGap53 h.modT (by decide) (4) with q6|q6
       ·rcases step53 p (97) with q7|q7
        ·rcases step53 k (53) with j1|j1
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j2|j2
          ·exfalso;linarith only[t7,ay,ie,lm,high.eq,q5,wax0,q1,j1,j2]
          ·rcases step53 r (44) with j8|j8
           ·exfalso;linarith only[t7,ya,hg,ie,lm,q1,j2,j8]
           ·linarith only[t9,t7,m1,w9,um,ie,high.eq,high.w5,q5,wax0,wax1,wax2,q9,q6,j1,j8]
         ·linarith only[t9,t5,w1,m1,w9,um,uv,high.eq,q5,wax0,wax1,wax2,q9,q6,q7,j1]
        ·rcases step53 k (53) with j1|j1
         ·linarith only[t9,t7,m1,w9,um,ie,high.eq,high.w5,q5,wax0,wax1,wax2,q9,q1,q7,j1]
         ·linarith only[t9,t5,w1,m1,w9,uv,high.eq,q5,wax0,wax1,wax2,q9,q4,f4,q6,j1]
       ·rcases step53 k (53) with q7|q7
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j1|j1
         ·exfalso;linarith only[t7,ay,ie,lm,high.eq,q5,wax0,q1,q7,j1]
         ·rcases step53 r (44) with j2|j2
          ·exfalso;linarith only[t7,ya,hg,ie,lm,q1,j1,j2]
          ·rcases step53 e (0) with j8|j8
           ·exfalso;linarith only[t7,ie,high.w5,q5,wax0,q7,j2,j8]
           ·linarith only[t9,m1,w9,t3,uv,ie,high.eq,high.w5,q5,wax0,wax1,wax2,q4,q6,j2,j8]
        ·rcases step53 r (44) with j1|j1
         ·exfalso;linarith only[hg,high.eq,wax0,f4,q7,j1]
         ·rcases splitGap53 h.q.hp (by decide) (22) with j2|j2
          ·linarith only[t9,w1,m1,w9,t3,uv,high.eq,q5,wax0,wax1,wax2,q9,q4,q7,j1,j2]
          ·linarith only[t9,t5,w1,m1,w9,t3,uv,high.eq,q5,wax0,wax1,wax2,q4,q6,q7,j2]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q1|q1
     ·rcases step53 r (42) with q4|q4
      ·exfalso;linarith only[t7,t8,w4,hg,lm,high.eq,q9,q4]
      ·rcases h.vCases with q6|⟨q6,j6,j7,j9,g9,y3⟩
       ·linarith only[t9,m1,w9,ut,av,high.eq,q5,wax0,wax1,wax2,q0,j5,j0,q1,q4,q6]
       ·exfalso;linarith only[t6,t8,hg,high.eq,high.w2,q1,q6,j6]
     ·rcases h.vCases with q4|⟨q4,j3,f4,f0,g1,f8⟩
      ·rcases h.highCash64 high with ⟨q6,j6⟩|q6|⟨q6,j6,j7,j9⟩|⟨q6,j6,j7,j9⟩
       ·exfalso;linarith only[q0,q6]
       ·linarith only[t9,t5,w1,m1,w9,ut,high.eq,q5,wax0,wax1,wax2,q0,j0,q1,q4,q6]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·exfalso;linarith only[ay,j6,q7]
        ·rcases step53 p (189) with j1|j1
         ·linarith only[t9,m1,w9,ut,ie,high.eq,q5,wax0,wax1,wax2,q0,q9,q1,q4,j9,j1]
         ·linarith only[t9,t5,w1,m1,w9,ut,ya,high.eq,q5,wax0,wax1,wax2,q0,q9,q4,q7,j1]
       ·linarith only[t9,w1,m1,w9,ut,high.eq,q5,wax0,wax1,wax2,q0,q9,q1,q4,j7,j9]
      ·linarith only[t9,w1,m1,w9,t1,ie,high.eq,q5,wax0,wax1,wax2,j0,q1,q4,j3,f8]
    ·rcases h.vCases with q1|⟨q1,j4,f7,f5,g7,g6⟩
     ·rcases step53 k (53) with q4|q4
      ·exfalso;linarith only[t6,lm,high.eq,q5,wax0,q9,q1,q4]
      ·linarith only[t9,w1,w4,m1,w9,ut,high.eq,q5,wax0,wax1,wax2,q0,j5,j0,q1,q4]
     ·exfalso;linarith only[t6,w1,high.w2,j5,q1,j4]
    ·linarith only[t9,t5,t7,m1,w9,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q0,q9,j0]
    ·linarith only[t9,t5,t7,m1,w9,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q0,q9,j0]
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t9,w0,t5,t7,m1,w9,t3,ut,av,ie,lm,high.eq,high.w2,q5,wax0,wax1]
    ·linarith only[t9,w0,t5,t7,m1,w9,t3,ut,av,ie,lm,high.eq,high.w2,q5,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,t5,w1,m1,m2,w9,t4,t1,un,av,ie,lm,high.eq,q5,f1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,t5,w1,m1,m2,w9,t4,t1,un,av,ie,lm,high.eq,q5,f1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,t5,w1,m1,m2,w9,t4,t1,un,av,ie,lm,high.eq,q5,f1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalA64At64x65

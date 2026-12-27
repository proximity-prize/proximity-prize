import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsJoinPayP64x72
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem jpayP64x534:Rules53 .p 64 ⟨11569623253,784813127,-10210967464,2498004044,2607481588,-5105485232,-1797455892,0,316535647,7402002839,0,50000000200,-1103804826,101663167,18848923,73186942,134808085⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t8:=h.q.hX;have w1:=h.cz;have w3:=h.bi;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q9,q8,j7,f5⟩|⟨q9,q8,j7,f5,y4⟩|⟨q9,q8⟩|⟨q9,q8,j7⟩|⟨q9,q8⟩|⟨q9,q8,j7⟩|⟨q9,q8,j7⟩|⟨q9,q8⟩
  ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2⟩
   ·linarith only[t3,w3,w6,w1,re,un,ez,ezr,erz,q9,q8,j7,f5,q0]
   ·rcases step53 r (0) with q2|q2
    ·rcases step53 k (-1) with q1|q1
     ·linarith only[t3,h.q.he.1,t1,h.q.hr,w6,w1,o4,ut,ez,q9,q8,j7,f5,q1]
     ·linarith only[t3,t5,w3,w1,o4,re,un,ezr,q9,q8,j7,f5,q2,q1]
    ·rcases h.vCases with q1|⟨q1,j2,f9,g1,g4,g0⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·linarith only[t3,w3,w1,o4,ut,ay,ez,erz,q9,q8,j7,f5,q7,q2,q1,q4]
      ·rcases step53 e (0) with q3|q3
       ·linarith only[t3,t2,w3,w6,w1,o4,ut,q9,q8,j7,f5,q2,q1,q3]
       ·linarith only[t3,t1,w3,w1,o4,ut,ez,erz,q9,q8,j7,f5,q2,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[t3,t5,w3,w1,o4,q9,q8,j7,f5,q7,q1,j2,g0,ve,vr]
   ·linarith only[t3,w3,w6,w1,o4,ut,ez,ezr,erz,q9,q8,j7,f5,q7,j3]
   ·linarith only[t3,w3,w6,w1,o4,ut,ez,ezr,erz,q9,q8,j7,f5,q7,j3]
   ·linarith only[t3,w3,w6,w1,o4,ut,ez,ezr,erz,q9,q8,j7,f5,q7,j3]
   ·linarith only[t3,w3,w6,w1,o4,ut,ez,ezr,erz,q9,q8,j7,f5,q7,j3]
   ·linarith only[t3,w3,w6,w1,o4,ut,ez,ezr,erz,q9,q8,j7,f5,q7,j3]
  ·linarith only[t3,t1,w3,w6,un,ut,ez,ezr,erz,q9,q8,j7,f5,y4]
  ·linarith only[t3,t4,t8,t1,t2,h.q.hr,w3,w1,un,ut,ez,erz,q9,q8]
  ·linarith only[t3,t4,t8,t1,t2,h.q.hr,w3,un,ut,ez,erz,q9,q8,j7]
  ·linarith only[t3,t4,t8,t1,t2,h.q.hr,w3,w1,un,ut,ez,erz,q9,q8]
  ·linarith only[t3,t4,h.q.he.2,t5,w3,w6,w1,un,ut,ez,kwz,q9,q8,j7]
  ·linarith only[t3,t4,t8,h.q.he.2,t5,w3,w6,un,ut,ez,kwz,q9,q8,j7]
  ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
   ·linarith only[t1,ez,kwz,q9,q0]
   ·linarith only[t3,t4,t8,t5,w3,w6,w1,un,ut,ez,kz,q9,q8,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q9,q8⟩|⟨q9,q8,j7⟩|⟨q9,q8,j7⟩|⟨q9,q8⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,q8,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,ie,q9,q8,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,q8,j7]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,q9,q8,j7,q0]
   ·linarith only[h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,ef,q9,q8,j7,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,uv,cm,ie,gr,her,hw,q9,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have w1:=h.cz;have w3:=h.bi;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t3,t1,t2,h.q.ha,w3,w6,w1,un,ut,hg,ie,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[t3,t2,w3,w6,w1,un,ut,hg,ie,hk,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t3,t1,t2,h.q.ha,w3,w6,w1,un,ut,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t3,t2,w3,w6,w1,un,ut,hg,ie,hk,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t3,t1,t2,h.q.ha,w3,w6,w1,un,ut,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t3,t2,w3,w6,w1,un,ut,hg,ie,hk,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith only[t3,h.q.he.1,t1,w3,w6,w1,un,ut,ie,hs,rv,q6,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t1,t2,h.q.ha,w3,w6,w1,un,ut,cm,ie,hk,hL,hX,xmu,q6,y,q0]
   ·linarith only[h.q.hr,w3,w6,w1,re,un,ut,cm,ie,hs,rv,lmu,xmu,q6,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o8:=h.q.he.1;have o9:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t7:=h.q.ha;have t8:=h.q.hX;have w1:=h.cz;have w3:=h.bi;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f4⟩|⟨q6,f4⟩|⟨q6,f4⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[t1,t2,t7,h.b0,w6,hg,hw,high.eq,wax0]
   ·linarith only[t1,t2,t7,h.b0,w6,hg,hw,high.eq,wax0]
   ·linarith only[t3,t8,o9,t1,w6,w1,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t3,t4,t8,o8,t1,w3,w6,w1,un,ut,hg,ie,la,high.eq,wax0,wax1]
   ·rcases splitGap53 h.q.hp (by decide) (25) with q0|q0
    ·linarith only[t3,o9,t1,w3,w1,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t3,o8,t5,w3,w6,w1,un,ut,ie,q6,wax0,wax1,wax2,wax3,q0]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·linarith only[t3,t4,t1,w3,w6,w1,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,q0]
    ·linarith only[t3,t4,o8,t5,w3,w6,w1,un,ut,ie,q6,wax0,wax1,wax2,q0]
   ·linarith only[t3,t8,t2,w3,w1,un,ut,uv,ie,high.w2,high.w5,q6,wax0,wax1,wax2]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2,g9⟩|⟨q0,q7,j3,f2,g9⟩
     ·linarith only[t3,t4,t8,t2,h.b0,w3,w1,uv,ie,high.w2,high.w5,q6,wax0,wax1,q0]
     ·rcases h.vCases with q2|⟨q2,j5,f6,f8,g6,g5⟩
      ·rcases splitGap53 h.q.hp (by decide) (20) with q1|q1
       ·linarith only[o9,t1,t2,t7,hg,lm,q1]
       ·rcases step53 r (42) with q4|q4
        ·linarith only[t7,hg,high.eq,q7,q1,q4]
        ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
         ·linarith only[t3,t4,t8,w3,w1,o4,ut,high.eq,q6,wax0,wax1,q7,j3,q2,q4,q3]
         ·linarith only[t3,t4,t8,o8,t5,w3,w1,o4,ut,high.eq,q6,wax0,wax1,q7,q2,q3]
      ·linarith only[t3,t4,t8,t2,w3,w1,o4,ie,high.eq,high.w2,q6,wax0,wax1,q2,j5,g5]
     ·rcases h.vCases with q2|⟨q2,j5,f6,f8,g6,g5⟩
      ·rcases step53 b (0) with q1|q1
       ·linarith only[t3,t4,t8,t5,t7,w1,o4,ut,lm,high.eq,q6,wax0,wax1,q7,q2,q1]
       ·linarith only[o9,w3,q7,q2,q1]
      ·linarith only[o9,t5,high.w2,j3,q2,j5]
     ·rcases h.vCases with q2|⟨q2,j5,f6,f8,g6,g5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
       ·linarith only[t1,ay,ie,lm,high.eq,q7,q1]
       ·rcases step53 k (68) with q4|q4
        ·linarith only[t1,t2,ie,lm,high.eq,q6,wax0,q4]
        ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
         ·linarith only[hg,high.eq,eq7,q7,q4,q3]
         ·rcases step53 k (69) with q5|q5
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j1|j1
           ·linarith only[t1,ay,ie,lm,high.eq,q6,wax0,q3,q5,j1]
           ·rcases step53 r (44) with f1|f1
            ·linarith only[t1,ya,hg,ie,lm,q3,j1,f1]
            ·linarith only[t3,t4,t8,w3,w1,o4,ut,ie,high.w5,q6,wax0,wax1,q2,q5,f1]
          ·linarith only[t3,t4,t8,o8,t5,w3,w1,o4,ut,hg,high.eq,wax1,eq7,q7,q2,q5]
      ·linarith only[ie,high.w2,q7,q2,j5]
     ·rcases h.vCases with q2|⟨q2,j5,f6,f8,g6,g5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
       ·linarith only[t1,ay,ie,lm,high.eq,q7,q1]
       ·rcases step53 k (68) with q4|q4
        ·linarith only[t1,t2,ie,lm,high.eq,q6,wax0,q4]
        ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
         ·linarith only[hg,high.eq,eq7,q7,q4,q3]
         ·rcases step53 k (69) with q5|q5
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j1|j1
           ·linarith only[t1,ay,ie,lm,high.eq,q6,wax0,q3,q5,j1]
           ·rcases step53 r (44) with f1|f1
            ·linarith only[t1,ya,hg,ie,lm,q3,j1,f1]
            ·linarith only[t3,t4,t8,w3,w1,o4,ut,ie,high.w5,q6,wax0,wax1,q2,q5,f1]
          ·linarith only[t3,t4,t8,o8,t5,w3,w1,o4,ut,hg,high.eq,wax1,eq7,q7,q2,q5]
      ·linarith only[ie,high.w2,q7,q2,j5]
    ·linarith only[t3,t4,t8,t2,w3,w1,un,ut,uv,ie,high.w2,high.w5,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t4,t8,o8,t1,w3,w6,w1,un,ut,ie,la,high.eq,high.w2,q6,f4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q6 with q0|⟨q0,q7,j3⟩|q0
   ·linarith only[t4,t8,o8,t1,w3,w6,w1,un,ut,ie,la,high.eq,q6,f4,y,q0]
   ·linarith only[o8,t1,w3,w6,w1,un,ut,ie,la,high.eq,q6,f4,y,q0,q7,j3]
   ·linarith only[t4,t8,t2,w3,w1,un,ut,uv,ie,high.w2,high.w5,q6,f4,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t4,t8,o8,t1,w3,w6,w1,un,ut,cm,ie,la,high.eq,high.w2,f4,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
end ProofsJoinPayP64x72
section ProofsJoin70E32
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem certJoin70E32u553cv:EvenRules53 32 ⟨150000450,11728999,29228822,18326214,10995958,-17592923,-16859933,0,4398293,35185996,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q0|q0|q0
  ·rcases h.zeros60 with ⟨q2,j5⟩|⟨q2,j5⟩|⟨q2,j5,f6,f8⟩|⟨q2,j5,f6,f8⟩|⟨q2,j5,f6,f8⟩|⟨q2,j5,f6,f8⟩|⟨q2,j5,f6,f8⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,re,un,ez,q0,q2]
   ·rcases step53 k (-1) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pole.1,un,ez,q0,q1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
     ·rcases step53 r (0) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,re,un,q0,q1,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ez,erz,q0,j5,q4,q3]
     ·rcases step53 e (0) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.oddLimit,un,q0,q1,q4,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,erz,q0,q3]
   ·rcases step53 k (0) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,q0,j5,f6,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,q0,q1]
   ·rcases step53 k (0) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,q0,j5,f6,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,q0,q1]
   ·rcases step53 k (0) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,q0,j5,f6,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,q0,q1]
   ·rcases step53 k (0) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,q0,j5,f6,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,q0,q1]
   ·rcases step53 k (0) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,q0,j5,f6,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,q0,q1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,erz,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.so,un,ut,ez,q0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hs,h.bi,h.so,re,un,ut,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
  ·rcases step53 w (38) with q2|q2
   ·rcases splitMultiple53 hb0 (by decide) (1) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.so,un,ut,cm,hg,ie,la,hw,high.eq,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,un,ut,cm,hg,high.eq,q2,q1]
   ·rcases splitGap53 h.q.hp (by decide) (12) with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.so,un,ut,cm,hg,ie,q0,q2,q1]
    ·rcases h.highCash64 high.toHigh53 with ⟨q4,j0⟩|q4|⟨q4,j0,j8,f3⟩|⟨q4,j0,j8,f3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,un,cm,hg,ie,q0,q2,q1,q4]
     ·rcases h.bucket hg with q3|⟨q3,f7⟩|⟨q3,f7⟩|⟨q3,f7⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,ie,high.eq,q0,q2,q1,q4,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.so,un,ut,ie,la,hw,high.eq,q0,q3,f7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q0,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,q0,q3]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j0,q3]
      ·rcases splitGap53 h.q.hp (by decide) (13) with q5|q5
       ·rcases step53 w (39) with j1|j1
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,cm,hg,ie,high.eq,j0,q5,j1]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,cm,hg,ie,q0,q1,j1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,cm,hg,ie,q0,q5]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,cm,hg,high.eq,q0,j8]
  ·rcases h.bucket hg with q2|⟨q2,j5⟩|⟨q2,j5⟩|⟨q2,j5⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨q1,j2⟩|q1|⟨q1,j2,f9,g1⟩|⟨q1,j2,f9,g1⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,un,ie,lm,high.eq,high.w5,q0,q2,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,un,ut,ie,lm,high.eq,q0,q2,q1]
    ·rcases h.mains60 high.toHigh53 with ⟨q4,j0⟩|⟨q4,j0,j8,f3⟩|⟨q4,j0,j8,f3⟩|⟨q4,j0,j8,f3,g8⟩|⟨q4,j0,j8,f3,g8⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,high.eq,q0,q2,j2,f9,j0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,high.eq,q0,q2,j2,f9,j0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j2,q3]
      ·rcases step53 k (26) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,q0,q2,j2,f9,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,q2,f9,q3,q5]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j2,q3]
      ·rcases step53 k (26) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,q0,q2,j2,f9,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,q2,f9,q3,q5]
    ·rcases h.mains60 high.toHigh53 with ⟨q4,j0⟩|⟨q4,j0,j8,f3⟩|⟨q4,j0,j8,f3⟩|⟨q4,j0,j8,f3,g8⟩|⟨q4,j0,j8,f3,g8⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q4]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,high.eq,q0,q2,j2,j0,j8]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.pay.pole.1,un,lm,high.eq,high.w5,q0,q2,j0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
      ·rcases splitGap53 h.q.hp (by decide) (11) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,q0,q2,j2,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,q2,j0,q3,q5]
      ·rcases splitGap53 h.q.hp (by decide) (11) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,q0,q2,q3,q5]
       ·rcases step53 k (26) with j1|j1
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q2,q5,j1]
        ·rcases splitGap53 h.q.hp (by decide) (12) with f1|f1
         ·rcases step53 w (45) with j6|j6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,hg,q5,j1,j6]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.w5,q2,j1,f1,j6]
         ·rcases step53 k (27) with j6|j6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.w5,q0,q2,f1,j6]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.w5,q0,q2,j6]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
      ·rcases splitGap53 h.q.hp (by decide) (11) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,q0,q2,j2,q5]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,q2,j0,q3,q5]
      ·rcases splitGap53 h.q.hp (by decide) (11) with q5|q5
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,q0,q2,q3,q5]
       ·rcases step53 k (26) with j1|j1
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,q0,q2,q5,j1]
        ·rcases splitGap53 h.q.hp (by decide) (12) with f1|f1
         ·rcases step53 w (45) with j6|j6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,hg,q5,j1,j6]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.w5,q2,j1,f1,j6]
         ·rcases step53 k (27) with j6|j6
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.w5,q0,q2,f1,j6]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.w5,q0,q2,j6]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,un,ut,ie,lm,high.eq,high.w2,q2,j5]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,un,ut,ie,lm,high.eq,high.w2,q2,j5]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,un,ut,cm,ie,lm,high.eq,high.w2,j5]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsJoin70E32
section ProofsJoin70P64
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem certJoin70P64u298low:Rules53 .p 64 ⟨34805262,2399847,-30426064,7450674,7762958,17529310,-4931132,2357837,852111,50,0,5000000000,-3821275,1085719,248994,89960,425911⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q9,q8,j7,f5⟩|⟨q9,q8,j7,f5,y4⟩|⟨q9,q8⟩|⟨q9,q8,j7⟩|⟨q9,q8⟩|⟨q9,q8,j7⟩|⟨q9,q8,j7⟩|⟨q9,q8⟩
  ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.so,h.cz,un,yn,ezr,q9,q8,j7,f5,q0]
   ·rcases step53 k (-1) with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.cz,h.pay.pole.1,ut,yn,q9,q8,j7,f5,q2]
    ·rcases h.vCases with q1|⟨q1,j2,f9,g1,g4,g0⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pole.1,ut,yn,q9,q8,j7,f5,q2,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,q9,q8,j7,f5,q7,q1,j2,g0,vr]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,yn,kz,q9,q8,j7,f5,q7,j3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,yn,kz,q9,q8,j7,f5,q7,j3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,yn,kz,q9,q8,j7,f5,q7,j3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,yn,kz,q9,q8,j7,f5,q7,j3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,yn,kz,q9,q8,j7,f5,q7,j3]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.so,un,ut,yn,ezr,q9,q8,j7,f5,y4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,yn,erz,hz.hw,q9,q8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,un,ut,yn,erz,hz.hw,q9,q8,j7]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,yn,ezr,erz,q9,q8]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,yn,kz,kwz,q9,q8,j7]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,un,ut,yn,kz,kwz,q9,q8,j7]
  ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,q9,q0]
   ·rcases h.vCases with q2|⟨q2,j5,f6,f8,g6,g5⟩
    ·rcases splitMultiple53 hb0 (by decide) (-3) with q1|q1
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,yn,kwz,q8,q2,q1]
     ·rcases h.zeros60 with ⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0,j8,f3⟩|⟨q4,j0,j8,f3⟩|⟨q4,j0,j8,f3⟩|⟨q4,j0,j8,f3⟩|⟨q4,j0,j8,f3⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,av,uk,yn,ay,q8,q0,q2,q4]
      ·rcases step53 k (-1) with q3|q3
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,ut,ay,q8,q0,q1,j0,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,yn,q9,q8,q0,q2,q3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,q9,q8,q2,j0,j8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,q9,q8,q2,j0,j8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,q9,q8,q2,j0,j8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,q9,q8,q2,j0,j8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,q9,q8,q2,j0,j8]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
     rcases h.neg hz with q1|⟨q1,j2⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,q9,q8,q2,f8,g5,q1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,yn,kz,q9,q8,q2,g5,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q9,q8⟩|⟨q9,q8,j7⟩|⟨q9,q8,j7⟩|⟨q9,q8⟩
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,q8,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,q9,q8,q0]
  ·rcases hf with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,q8,j7,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,q8,j7,q0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,gr,q9,q8,j7]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,uv,yn,cm,ie,ef,gr,hw,q9,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hs,hL,hX,wax0,wax1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,un,ut,yn,ie,hs,q6,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,cm,ie,hk,hL,hX,lmu,q6,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,un,ut,yn,cm,ie,hs,rv,lmu,xmu,q6,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f4⟩|⟨q6,f4⟩|⟨q6,f4⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.so,h.cz,un,ut,yn,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,ie,high.eq,wax0,wax1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 k (41) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ay,hg,ie,la,high.eq,wax0,wax1,wax2,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,un,ut,av,yn,hg,la,high.eq,wax0,wax1,wax2,q0,q2]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ay,ie,high.eq,q6,wax0,wax1,wax2,q0,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ya,hg,ie,high.eq,wax0,wax1,wax2,q2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,yn,ie,lm,high.eq,high.w2,q6,wax0,wax1,wax2]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2,g9⟩|⟨q0,q7,j3,f2,g9⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.bi,h.cz,av,yn,ay,ie,lm,high.eq,high.w2,q6,wax0,wax1,q0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
      ·rcases step53 r (42) with q1|q1
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q7,q1]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,yn,high.eq,high.w2,q6,wax0,wax1,j3,q2,q1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ay,ie,high.eq,q6,wax0,wax1,q7,j3,q2]
     ·rcases h.vCases with q2|⟨q2,j5,f6,f8,g6,g5⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,yn,lm,high.eq,q6,wax0,wax1,q7,q2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,j3,q2,j5]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q7,q2]
      ·rcases h.vCases with q1|⟨q1,j2,f9,g1,g4,g0⟩
       ·rcases step53 p (1031) with q4|q4
        ·rcases step53 w (86) with q3|q3
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,f2,q2,q4,q3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,q6,wax0,wax1,q1,q3]
        ·rcases step53 w (86) with q3|q3
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ya,hg,high.eq,q7,q2,q3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,q6,wax0,wax1,q1,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q7,q1,j2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,q7,q2]
      ·rcases h.vCases with q1|⟨q1,j2,f9,g1,g4,g0⟩
       ·rcases step53 p (1031) with q4|q4
        ·rcases step53 w (86) with q3|q3
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,f2,q2,q4,q3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,q6,wax0,wax1,q1,q3]
        ·rcases step53 w (86) with q3|q3
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ya,hg,high.eq,q7,q2,q3]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,q6,wax0,wax1,q1,q3]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,q7,q1,j2]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,yn,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q6 with q0|⟨q0,q7⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,ie,high.eq,q6,f4,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,ie,high.eq,q6,f4,y,q0,q7]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,yn,ie,lm,high.eq,high.w2,q6,f4,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q6 with q0|⟨q0,q7,j3⟩|q0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,ie,high.eq,q6,f4,y,q0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.ha,h.bi,h.so,h.cz,un,ut,av,yn,ie,lm,high.w2,q6,f4,y,q7,j3]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,yn,ie,lm,high.eq,high.w2,q6,f4,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,un,ut,yn,cm,ie,la,high.eq,high.w2,f4,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsJoin70P64
section ProofsJoinPayE64x72
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem jpayE64x1215:EvenRules53 64 ⟨43166142909,15793429186,-21165737236,7905994172,5950377656,-9982261912,-7887432214,0,1918493000,1498204654,0,50000000200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q0|q0|q0
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,q0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,erz,q0]
  ·linarith only[h.q.hc,h.q.he.2,h.b0,h.bi,h.so,un,ut,ez,kwz,q0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o9:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t5:=h.q.hi;have w3:=h.bi;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q0|q0
  ·rcases h.vCases with q2|⟨q2,j5,f6,f8,g6,g5⟩
   ·rcases step53 k (0) with q1|q1
    ·rcases splitMultiple53 hb0 (by decide) (-1) with q4|q4
     ·linarith only[t3,o9,t5,h.q.hK,w3,w6,un,ut,hg,q2,q4]
     ·rcases step53 b (0) with q3|q3
      ·linarith only[t3,t1,h.q.hs,w6,un,ut,ue,hg,q1,q4,q3]
      ·rcases splitMultiple53 hb0 (by decide) (0) with q5|q5
       ·linarith only[t3,o9,w3,w6,re,un,ut,hg,q2,q3,q5]
       ·linarith only[t1,t2,hw,q1,q5]
    ·rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
     ·rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
      ·linarith only[t3,o9,t5,w3,un,ut,hg,q2,q1,q4,q3]
      ·linarith only[t1,t2,hw,q0,q3]
     ·rcases step53 k (1) with q3|q3
      ·linarith only[t3,o9,t5,t1,w3,w6,un,ut,hg,q4,q3]
      ·rcases splitGap53 h.q.hp (by decide) (1) with q5|q5
       ·linarith only[t3,o9,t5,w3,un,ut,hg,hw,q2,q3,q5]
       ·linarith only[t3,o9,t5,t1,w3,w6,un,ut,hg,q0,q5]
   ·rcases splitMultiple53 hb0 (by decide) (0) with q1|q1
    ·rcases step53 w (-1) with q4|q4
     ·rcases step53 k (1) with q3|q3
      ·rcases splitMultiple53 hb0 (by decide) (-1) with q5|q5
       ·linarith only[t3,o9,t5,w3,w6,o4,un,uk,hg,q2,q5]
       ·linarith only[f6,f8,q3,q5]
      ·linarith only[t3,o9,t5,w3,o4,un,hg,q2,f6,q4,q3]
     ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
      ·linarith only[o9,f8,q1,q4,q3]
      ·linarith only[t3,o9,t5,w3,w6,o4,un,hg,q0,q2,q3]
    ·linarith only[t2,hw,q0,q2,q1]
  ·rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
   ·rcases splitMultiple53 hb0 (by decide) (0) with q1|q1
    ·linarith only[t3,o9,t5,w3,un,ut,uv,hg,q0,q2,q1]
    ·linarith only[t3,o9,t5,w3,un,ut,uv,hg,hw,q2,q1]
   ·rcases step53 k (3) with q1|q1
    ·rcases h.vCases with q4|⟨q4,j0,j8,f3,g8,y5⟩
     ·linarith only[t3,o9,t5,w3,w6,un,ut,hg,hw,q0,q4]
     ·rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
      ·linarith only[t3,o9,t5,w3,o4,un,hg,q0,q4,f3,q3]
      ·linarith only[t2,hw,q1,q4,q3]
    ·rcases splitGap53 h.q.hp (by decide) (1) with q4|q4
     ·rcases splitMultiple53 hb0 (by decide) (0) with q3|q3
      ·linarith only[t3,o9,t5,w3,un,ut,uv,hg,q1,q4,q3]
      ·linarith only[t3,o9,t5,w3,un,ut,uv,hg,hw,q4,q3]
     ·rcases step53 k (4) with q3|q3
      ·rcases h.vCases with q5|⟨q5,g3,y6,y8,o2,o3⟩
       ·linarith only[t3,o9,t5,w3,w6,un,ut,hg,hw,q1,q5]
       ·linarith only[t3,o9,t5,w3,o4,un,hg,q4,q3,q5,y8]
      ·rcases splitGap53 h.q.hp (by decide) (2) with q5|q5
       ·linarith only[t3,o9,t5,w3,un,ut,uv,hg,hw,q3,q5]
       ·linarith only[t3,o9,t5,w3,w6,un,ut,uv,hg,hw,q5]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o9:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t5:=h.q.hi;have w3:=h.bi;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q0|⟨q0,q7,j3,f2,g9,o0⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
   ·rcases splitGap53 h.q.hp (by decide) (25) with q1|q1
    ·linarith only[o9,t1,h.q.ha,w3,un,ut,cm,hg,la,high.eq,q2,q1]
    ·linarith only[o9,t5,w3,w6,un,ut,cm,hg,q0,q2,q1]
   ·rcases h.bucket hg with q1|⟨q1,j2⟩|⟨q1,j2⟩|⟨q1,j2⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q4,j0⟩|⟨q4,j0,j8,f3⟩|⟨q4,j0,j8,f3⟩|⟨q4,j0,j8,f3,g8⟩|⟨q4,j0,j8,f3,g8⟩
     ·linarith only[t3,o9,t5,w3,un,lm,high.eq,high.w5,q0,q2,q1,q4]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q3|q3
      ·linarith only[o9,t1,t2,h.q.ha,hg,lm,q3]
      ·linarith only[t3,h.q.ha,w3,o4,un,lm,high.eq,q0,q2,q1,j8,q3]
     ·rcases h.highCash64 high.toHigh53 with ⟨q3,f7⟩|q3|⟨q3,f7,g2,g7⟩|⟨q3,f7,g2,g7⟩
      ·linarith only[q4,q3]
      ·rcases step53 k (53) with q5|q5
       ·linarith only[o9,lm,high.eq,q0,q2,q1,j0,q5]
       ·linarith only[t3,o9,t5,w3,o4,un,lm,high.eq,q0,q1,q3,q5]
      ·linarith only[t3,t5,w3,o4,un,high.eq,q0,q2,q1,j0,f7,g2]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
       ·linarith only[o9,hg,lm,q0,j0,f7,q5]
       ·rcases step53 p (152) with j1|j1
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with f1|f1
         ·linarith only[ay,high.eq,high.w5,q0,q2,q1,j0,g7,q5,j1,f1]
         ·rcases step53 k (53) with j6|j6
          ·linarith only[o9,high.w5,q0,q2,q1,j0,q5,j6]
          ·rcases splitGap53 h.q.hp (by decide) (22) with j9|j9
           ·linarith only[t3,o9,w3,o4,un,high.eq,high.w5,q0,q1,g7,j1,j6,j9]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with f0|f0
            ·linarith only[t3,t5,w3,o4,un,ay,high.eq,q0,q2,q1,j0,j9,f0]
            ·rcases step53 b (0) with j4|j4
             ·rcases step53 k (54) with y1|y1
              ·linarith only[t3,o4,un,ya,high.eq,high.w5,q0,q2,q1,j0,f0,j4,y1]
              ·linarith only[t3,o9,t5,o4,un,high.w5,q0,q2,q1,j4,y1]
             ·linarith only[o9,w3,q0,j0,j4]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with f1|f1
         ·linarith only[t3,t5,w3,o4,un,ay,high.eq,q0,q2,q1,j0,q5,f1]
         ·rcases step53 k (53) with j6|j6
          ·linarith only[o9,high.w5,q0,q2,q1,j0,q5,j6]
          ·rcases splitGap53 h.q.hp (by decide) (22) with j9|j9
           ·rcases step53 p (156) with f0|f0
            ·rcases step53 a (4) with j4|j4
             ·linarith only[o9,high.eq,q0,q1,j0,g7,q5,j6,f0,j4]
             ·linarith only[o9,hg,high.eq,high.w5,q0,j0,j9,j4]
            ·rcases step53 w (87) with j4|j4
             ·linarith only[t3,o9,t5,w3,o4,un,hg,q0,q5,j6,j4]
             ·linarith only[o9,high.w5,q0,q1,j0,j9,j4]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with f0|f0
            ·linarith only[t3,t5,w3,o4,un,ay,high.eq,q0,q2,q1,j0,j9,f0]
            ·rcases step53 b (0) with j4|j4
             ·rcases step53 k (54) with y1|y1
              ·linarith only[t3,o4,un,ya,high.eq,high.w5,q0,q2,q1,j0,f0,j4,y1]
              ·linarith only[t3,o9,t5,o4,un,high.w5,q0,q2,q1,j4,y1]
             ·linarith only[o9,w3,q0,j0,j4]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
      ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
       ·linarith only[t1,t2,hg,ie,lm,high.eq,j0,q5]
       ·rcases step53 k (53) with j1|j1
        ·linarith only[t1,ay,ie,lm,high.eq,q2,q1,q3,q5,j1]
        ·linarith only[t3,t5,w3,o4,un,ay,lm,high.eq,q0,q1,q3,q5,j1]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
       ·linarith only[o9,t1,t2,ya,hg,lm,q3,q5]
       ·rcases step53 k (52) with j1|j1
        ·linarith only[t1,t2,ie,high.w5,q2,q1,q5,j1]
        ·rcases step53 a (4) with f1|f1
         ·rcases step53 r (44) with j6|j6
          ·linarith only[t1,ya,hg,ie,lm,q3,q5,j6]
          ·linarith only[t3,t5,w3,o4,un,high.eq,q0,q2,q1,j0,f1,j6]
         ·rcases step53 p (377) with j6|j6
          ·rcases step53 b (0) with j9|j9
           ·linarith only[t3,t1,o4,un,ie,high.eq,high.w5,q2,q1,f3,f1,j6,j9]
           ·rcases splitGap53 h.q.hp (by decide) (22) with f0|f0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j4|j4
             ·linarith only[t1,w3,ay,ie,high.eq,q1,f3,q5,j1,j6,j9,j4]
             ·linarith only[o9,t1,t2,ya,hg,high.eq,high.w5,f0,j4]
            ·rcases step53 k (53) with j4|j4
             ·linarith only[t1,t2,ie,high.w5,q2,q1,f0,j4]
             ·linarith only[t3,o9,w3,o4,un,high.w5,q0,q2,q1,j9,j4]
          ·rcases step53 b (0) with j9|j9
           ·rcases splitGap53 h.q.hp (by decide) (22) with f0|f0
            ·linarith only[t3,o4,un,hg,high.eq,high.w5,q0,j8,j1,f1,j9,f0]
            ·rcases step53 w (88) with j4|j4
             ·linarith only[t3,h.q.he.1,t5,o4,un,hg,q0,q2,j9,f0,j4]
             ·linarith only[t3,t5,o4,un,high.w5,q0,q2,q1,j8,j9,j4]
           ·rcases splitGap53 h.q.hp (by decide) (22) with f0|f0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j4|j4
             ·linarith only[t3,w3,o4,un,ay,ie,high.eq,q0,q1,q5,j1,j9,j4]
             ·linarith only[o9,t1,t2,ya,hg,high.eq,high.w5,f0,j4]
            ·rcases step53 k (53) with j4|j4
             ·linarith only[t1,t2,ie,high.w5,q2,q1,f0,j4]
             ·linarith only[t3,o9,w3,o4,un,high.w5,q0,q2,q1,j9,j4]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
      ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
       ·linarith only[t1,t2,hg,ie,lm,high.eq,j0,q5]
       ·rcases step53 k (53) with j1|j1
        ·linarith only[t1,ay,ie,lm,high.eq,q2,q1,q3,q5,j1]
        ·linarith only[t3,t5,w3,o4,un,ay,lm,high.eq,q0,q1,q3,q5,j1]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
       ·linarith only[o9,t1,t2,ya,hg,lm,q3,q5]
       ·rcases step53 k (52) with j1|j1
        ·linarith only[t1,t2,ie,high.w5,q2,q1,q5,j1]
        ·rcases step53 a (4) with f1|f1
         ·rcases step53 r (44) with j6|j6
          ·linarith only[t1,ya,hg,ie,lm,q3,q5,j6]
          ·linarith only[t3,t5,w3,o4,un,high.eq,q0,q2,q1,j0,f1,j6]
         ·rcases step53 p (377) with j6|j6
          ·rcases step53 b (0) with j9|j9
           ·linarith only[t3,t1,o4,un,ie,high.eq,high.w5,q2,q1,f3,f1,j6,j9]
           ·rcases splitGap53 h.q.hp (by decide) (22) with f0|f0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j4|j4
             ·linarith only[t1,w3,ay,ie,high.eq,q1,f3,q5,j1,j6,j9,j4]
             ·linarith only[o9,t1,t2,ya,hg,high.eq,high.w5,f0,j4]
            ·rcases step53 k (53) with j4|j4
             ·linarith only[t1,t2,ie,high.w5,q2,q1,f0,j4]
             ·linarith only[t3,o9,w3,o4,un,high.w5,q0,q2,q1,j9,j4]
          ·rcases step53 b (0) with j9|j9
           ·rcases splitGap53 h.q.hp (by decide) (22) with f0|f0
            ·linarith only[t3,o4,un,hg,high.eq,high.w5,q0,j8,j1,f1,j9,f0]
            ·rcases step53 w (88) with j4|j4
             ·linarith only[t3,h.q.he.1,t5,o4,un,hg,q0,q2,j9,f0,j4]
             ·linarith only[t3,t5,o4,un,high.w5,q0,q2,q1,j8,j9,j4]
           ·rcases splitGap53 h.q.hp (by decide) (22) with f0|f0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j4|j4
             ·linarith only[t3,w3,o4,un,ay,ie,high.eq,q0,q1,q5,j1,j9,j4]
             ·linarith only[o9,t1,t2,ya,hg,high.eq,high.w5,f0,j4]
            ·rcases step53 k (53) with j4|j4
             ·linarith only[t1,t2,ie,high.w5,q2,q1,f0,j4]
             ·linarith only[t3,o9,w3,o4,un,high.w5,q0,q2,q1,j9,j4]
    ·linarith only[o9,t5,w3,w6,un,ut,lm,la,high.eq,q0,q1,j2]
    ·rcases step53 w (256) with q4|q4
     ·rcases splitGap53 h.q.hp (by decide) (63) with q3|q3
      ·linarith only[o9,t1,t2,h.q.ha,lm,q1,q3]
      ·rcases splitMultiple53 hb0 (by decide) (7) with q5|q5
       ·linarith only[o9,t5,t1,w3,w6,un,ut,la,high.eq,q1,j2,q5]
       ·linarith only[t5,w3,w6,un,ut,q0,q1,j2,q4,q3,q5]
     ·rcases step53 k (128) with q3|q3
      ·rcases h.highCash64 high.toHigh53 with ⟨q5,g3⟩|q5|⟨q5,g3,y6,y8⟩|⟨q5,g3,y6,y8⟩
       ·linarith only[o9,w3,w6,un,lm,high.eq,q0,q1,j2,q4,q3,q5]
       ·linarith only[t1,t2,ie,lm,high.eq,q1,q4,q5]
       ·linarith only[o9,w3,w6,o4,un,high.eq,q0,q1,j2,q4,g3,y6]
       ·rcases h.mains60 high.toHigh53 with ⟨j1,y2⟩|⟨j1,y2,y3,y9⟩|⟨j1,y2,y3,y9⟩|⟨j1,y2,y3,y9,o1⟩|⟨j1,y2,y3,y9,o1⟩
        ·linarith only[q5,j1]
        ·linarith only[o9,w3,w6,o4,un,high.eq,q0,q1,j2,q4,g3,y3]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f1|f1
         ·linarith only[ay,g3,f1]
         ·rcases step53 b (0) with j6|j6
          ·linarith only[o9,t1,w6,o4,un,lm,q1,j2,q4,q3,g3,j6]
          ·linarith only[o9,w3,q0,y2,j6]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f1|f1
         ·linarith only[ay,g3,f1]
         ·rcases step53 r (128) with j6|j6
          ·linarith only[t1,t2,ie,lm,q1,g3,j6]
          ·rcases step53 w (257) with j9|j9
           ·linarith only[t1,h.b0,w6,ie,high.eq,q1,q3,y2,j6,j9]
           ·rcases step53 r (129) with f0|f0
            ·linarith only[t1,t2,ie,lm,high.eq,q1,j9,f0]
            ·linarith only[o9,t1,t2,w6,o4,un,q1,j2,q3,j9,f0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f1|f1
         ·linarith only[ay,g3,f1]
         ·rcases step53 r (128) with j6|j6
          ·linarith only[t1,t2,ie,lm,q1,g3,j6]
          ·rcases step53 w (257) with j9|j9
           ·linarith only[t1,h.b0,w6,ie,high.eq,q1,q3,y2,j6,j9]
           ·rcases step53 r (129) with f0|f0
            ·linarith only[t1,t2,ie,lm,high.eq,q1,j9,f0]
            ·linarith only[o9,t1,t2,w6,o4,un,q1,j2,q3,j9,f0]
      ·rcases step53 r (130) with q5|q5
       ·rcases splitGap53 h.q.hp (by decide) (64) with j1|j1
        ·linarith only[o9,w3,un,ut,lm,high.eq,q0,q1,j2,q4,q3,j1]
        ·linarith only[t5,w3,un,ut,high.w5,q0,q1,j2,q3,q5,j1]
       ·rcases step53 w (258) with j1|j1
        ·linarith only[o9,t5,w3,un,ut,q0,q1,j2,q3,q5,j1]
        ·linarith only[o9,t5,w3,w6,un,ut,high.w5,q0,q1,j2,j1]
    ·linarith only[o9,t5,w3,w6,un,ut,cm,lm,la,high.eq,q0,j2]
  ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
   ·rcases step53 w (76) with q1|q1
    ·linarith only[o9,t5,w3,w6,o4,un,cm,hg,high.eq,q0,q7,q1]
    ·linarith only[o9,t5,w3,w6,o4,un,cm,high.eq,q0,q7,q2,q1]
   ·rcases h.bucket hg with q1|⟨q1,j2⟩|⟨q1,j2⟩|⟨q1,j2⟩
    ·linarith only[t3,o9,t5,w3,o4,un,high.eq,high.w2,q0,q7,q2,q1]
    ·linarith only[o9,t5,w3,w6,o4,un,high.eq,high.w2,q0,q7,q1,j2]
    ·rcases splitGap53 h.q.hp (by decide) (64) with q4|q4
     ·linarith only[o9,t2,high.eq,high.w2,q0,q7,q1,q4]
     ·linarith only[t5,w3,w6,o4,un,ie,high.eq,q0,q7,q1,j2,q4]
    ·linarith only[o9,t5,w3,w6,o4,un,cm,high.eq,high.w2,q0,q7,j2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
end ProofsJoinPayE64x72
section ProofsJoinPayF64x72
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem jpayF64x612b0:Rules53 .f 64 ⟨11601606892,799835369,-10142051567,2363861577,2707166106,-5071027283,-1031705035,785945816,876791291,10914113949,0,50000000200,-1909364036,10,112011354,0,48710627⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o9:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have w1:=h.cz;have w3:=h.bi;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2⟩
   ·linarith only[t3,t1,w3,w6,w1,un,yn,ez,ezr,erz,t0,l0,y0,q0]
   ·rcases step53 r (0) with q2|q2
    ·rcases step53 k (-1) with q1|q1
     ·linarith only[t3,h.q.he.1,t1,h.q.hr,w6,w1,o4,ut,ay,ez,t0,l0,y0,q7,q1]
     ·linarith only[t3,h.q.hi,w3,w1,o4,re,un,yn,ezr,t0,l0,y0,q2,q1]
    ·rcases h.vCases with q1|⟨q1,j2,f9,g1,g4,g0⟩
     ·linarith only[t3,w3,w1,o4,ut,yn,ay,ez,erz,t0,l0,y0,q7,q2,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[t3,h.q.hi,w3,w1,o4,yn,t0,l0,y0,q7,q1,j2,g0,ve,vr]
   ·linarith only[t3,t2,w3,w1,o4,ut,yn,ez,ezr,erz,t0,l0,y0,q7,j3]
   ·linarith only[t3,t2,w3,w1,o4,ut,yn,ez,ezr,erz,t0,l0,y0,q7,j3]
   ·linarith only[t3,t2,w3,w1,o4,ut,yn,ez,ezr,erz,t0,l0,y0,q7,j3]
   ·linarith only[t3,t2,w3,w1,o4,ut,yn,ez,ezr,erz,t0,l0,y0,q7,j3]
   ·linarith only[t3,t2,w3,w1,o4,ut,yn,ez,ezr,erz,t0,l0,y0,q7,j3]
  ·linarith only[t3,t4,h.q.he.1,t1,t2,w3,w1,un,ut,yn,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
   ·linarith only[t1,ez,kwz,tf,q0]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
    ·linarith only[t3,t4,o9,w3,w1,un,ut,uk,yn,ez,kz,kwz,y0,q2]
    ·rcases h.vCases with q1|⟨q1,j2,f9,g1,g4,g0⟩
     ·rcases h.zeros60 with ⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0,j8,f3⟩|⟨q4,j0,j8,f3⟩|⟨q4,j0,j8,f3⟩|⟨q4,j0,j8,f3⟩|⟨q4,j0,j8,f3⟩
      ·linarith only[t3,t4,w3,w1,av,uk,yn,ay,ez,az,y0,q0,q2,q1,q4]
      ·linarith only[t3,t4,o9,w3,w6,w1,o4,ut,ay,ez,y0,q0,q2,q1,j0]
      ·linarith only[t3,t4,o9,w3,w6,w1,o4,ut,ay,ez,tf,y0,q1,j0,j8]
      ·linarith only[t3,t4,o9,w3,w6,w1,o4,ut,ay,ez,tf,y0,q1,j0,j8]
      ·linarith only[t3,t4,o9,w3,w6,w1,o4,ut,ay,ez,tf,y0,q1,j0,j8]
      ·linarith only[t3,t4,o9,w3,w6,w1,o4,ut,ay,ez,tf,y0,q1,j0,j8]
      ·linarith only[t3,t4,o9,w3,w6,w1,o4,ut,ay,ez,tf,y0,q1,j0,j8]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases h.neg hz with q4|⟨q4,j0⟩
      ·linarith only[t3,t4,h.q.hi,w3,w1,o4,yn,tf,y0,q1,g1,g0,ve,q4]
      ·linarith only[t3,t4,t2,w3,w1,o4,yn,kz,tf,y0,q1,g0,ve,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q9,q8⟩|⟨q9,q8⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q2|q2
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,un,ut,av,yn,cm,hg,ie,q8,q0,q2]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,q9,q8,q2]
   ·rcases more (by omega) with q2|q2
    ·linarith only[h.q.hL,h.q.he.1,h.q.ha,h.bi,h.so,h.cz,un,ut,av,yn,cm,hg,ie,q9,q8,q2]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,q9,q8,q2]
  ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,gr,q9,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.q.he.1;have t3:=h.q.hc;have t5:=h.q.hi;have w1:=h.cz;have w3:=h.bi;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t3,o8,h.q.ha,w3,w6,w1,un,ut,av,yn,hg,ie,hk,hL,wax0,wax1,q0]
    ·linarith only[t3,o8,t5,w3,w6,w1,un,ut,yn,hg,ie,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t3,o8,h.q.ha,w3,w6,w1,un,ut,av,yn,hg,ie,hk,wax0,wax1,wax3,q0]
    ·linarith only[t3,o8,t5,w3,w6,w1,un,ut,yn,hg,ie,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t3,o8,h.q.ha,w3,w6,w1,un,ut,av,yn,hg,ie,hk,wax0,wax1,wax3,q0]
    ·linarith only[t3,o8,t5,w3,w6,w1,un,ut,yn,hg,ie,hk,wax0,wax1,wax3,q0]
   ·linarith only[t3,o8,h.q.hv.1,w3,w6,w1,un,ut,yn,ie,hk,rv,q6,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o8,t5,h.q.ha,w3,w6,w1,un,ut,yn,cm,ie,hs,rv,lmu,q6,y,q0]
   ·rcases nearDiv53 nuq with q2|⟨q2,j5⟩
    ·linarith only[o8,t5,w3,w6,w1,un,ut,yn,cm,ie,hk,lmu,q6,y,q0,q2]
    ·rcases h.bucket hg with q1|⟨q1,j2⟩|⟨q1,j2⟩|⟨q1,j2⟩
     ·linarith only[q6,q1]
     ·linarith only[o8,h.q.hv.1,w3,w6,w1,un,ut,yn,ie,hk,rv,q6,y,q2,j5,j2]
     ·linarith only[o8,h.q.hv.1,w3,w6,w1,un,ut,yn,ie,hk,rv,y,q2,j5,q1,j2]
     ·linarith only[o8,h.q.hs,w3,w6,w1,un,ut,yn,cm,ie,hk,rv,y,q0,q2,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o8:=h.q.he.1;have o9:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t7:=h.q.ha;have w1:=h.cz;have w3:=h.bi;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f4⟩|⟨q6,f4⟩|⟨q6,f4⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[t1,t2,t7,h.b0,w6,hg,hw,high.eq,wax0]
   ·linarith only[t1,t2,t7,h.b0,w6,hg,hw,high.eq,wax0]
   ·linarith only[t3,o9,t1,w6,w1,un,ut,yn,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (57) with q0|q0
    ·linarith only[t3,t4,o9,t1,t7,w6,w1,un,ut,yn,hg,ie,high.eq,wax0,wax1,q0]
    ·rcases step53 k (35) with q2|q2
     ·rcases step53 e (0) with q1|q1
      ·linarith only[t1,h.b0,w6,ie,wax0,q0,q2,q1]
      ·linarith only[t3,t4,t2,w3,w6,w1,un,ut,ay,la,q6,wax0,wax1,q0,q2,q1]
     ·rcases h.vCases with q1|⟨q1,j2,f9,g1,g4,g0⟩
      ·linarith only[t3,t4,o8,t5,w3,w1,un,ut,yn,q6,wax0,wax1,q0,q2,q1]
      ·linarith only[t3,t4,t5,w3,w6,w1,o4,yn,hg,ie,high.eq,wax0,wax1,q1,j2,g0]
   ·linarith only[t3,o8,t7,w3,w6,w1,un,ut,av,yn,hg,ie,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 k (41) with q2|q2
     ·linarith only[t3,t4,t1,w3,w6,w1,un,ut,yn,hg,ie,la,high.eq,wax0,wax2,q2]
     ·linarith only[t3,t4,o9,w3,w1,un,ut,av,yn,hg,la,high.eq,wax0,wax2,q0,q2]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
     ·linarith only[t3,t4,o8,t5,w3,w1,un,ut,ay,ie,high.eq,q6,wax0,wax2,q0,q2]
     ·linarith only[t3,t4,o8,t5,w3,w6,w1,un,ut,ie,q6,wax0,wax2,q0,q2]
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2,g9⟩|⟨q0,q7,j3,f2,g9⟩
    ·linarith only[t3,t5,w3,w1,av,yn,ay,ie,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q0]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
     ·rcases step53 r (42) with q1|q1
      ·linarith only[t1,t2,t7,hg,lm,high.eq,q7,q1]
      ·rcases h.vCases with q4|⟨q4,j0,j8,f3,g8,y5⟩
       ·linarith only[t3,w3,w1,o4,ut,yn,high.eq,q6,wax0,wax1,wax2,q7,j3,q2,q1,q4]
       ·linarith only[o9,t2,hg,high.eq,high.w2,q2,q4,j0]
     ·rcases h.vCases with q1|⟨q1,j2,f9,g1,g4,g0⟩
      ·rcases h.highCash64 high with ⟨q4,j0⟩|q4|⟨q4,j0,j8,f3⟩|⟨q4,j0,j8,f3⟩
       ·linarith only[q0,q4]
       ·linarith only[t3,o8,t5,w3,w1,o4,ut,yn,high.eq,q6,wax0,wax1,wax2,q2,q1,q4]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
        ·linarith only[ay,j0,q3]
        ·linarith only[t3,o8,t5,w3,w1,o4,ut,high.eq,q6,wax0,wax1,wax2,q7,q1,j0,q3]
       ·linarith only[t3,t5,w3,w1,o4,ut,ay,high.eq,q6,wax0,wax1,wax2,q7,q2,q1,j8]
      ·linarith only[t3,t5,w3,w1,o4,yn,ie,high.eq,q6,wax0,wax1,wax2,q2,q1,j2,g0]
    ·rcases h.vCases with q2|⟨q2,j5,f6,f8,g6,g5⟩
     ·rcases step53 k (53) with q1|q1
      ·linarith only[o9,lm,high.eq,q6,wax0,q7,q2,q1]
      ·linarith only[t3,t5,w3,w1,o4,ut,yn,ay,hg,high.eq,wax0,wax1,wax2,j3,q2,q1]
     ·linarith only[o9,t5,high.w2,j3,q2,j5]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
     ·linarith only[t1,ay,ie,lm,high.eq,q7,q2]
     ·rcases h.vCases with q1|⟨q1,j2,f9,g1,g4,g0⟩
      ·rcases step53 p (391) with q4|q4
       ·rcases step53 w (86) with q3|q3
        ·linarith only[o8,t1,ya,hg,ie,high.eq,wax0,f2,q2,q4,q3]
        ·rcases step53 r (44) with q5|q5
         ·rcases step53 e (0) with j1|j1
          ·linarith only[t1,ie,lm,high.eq,q6,q3,q5,j1]
          ·linarith only[t3,t2,w3,w1,o4,ut,lm,high.eq,q6,wax0,wax1,wax2,q2,q1,q3,j1]
         ·linarith only[t3,o8,w3,w1,o4,ut,ay,ie,high.eq,high.w5,q6,wax0,wax1,wax2,q1,q5]
       ·rcases step53 w (86) with q3|q3
        ·linarith only[o8,ya,hg,high.eq,q7,q2,q3]
        ·rcases step53 r (44) with q5|q5
         ·rcases step53 e (0) with j1|j1
          ·linarith only[t1,ie,lm,high.eq,q6,q3,q5,j1]
          ·linarith only[t3,t2,w3,w1,o4,ut,lm,high.eq,q6,wax0,wax1,wax2,q2,q1,q3,j1]
         ·linarith only[t3,o8,w3,w1,o4,ut,ay,ie,high.eq,high.w5,q6,wax0,wax1,wax2,q1,q5]
      ·linarith only[ie,high.w2,q7,q1,j2]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
     ·linarith only[t1,ay,ie,lm,high.eq,q7,q2]
     ·rcases h.vCases with q1|⟨q1,j2,f9,g1,g4,g0⟩
      ·rcases step53 p (391) with q4|q4
       ·rcases step53 w (86) with q3|q3
        ·linarith only[o8,t1,ya,hg,ie,high.eq,wax0,f2,q2,q4,q3]
        ·rcases step53 r (44) with q5|q5
         ·rcases step53 e (0) with j1|j1
          ·linarith only[t1,ie,lm,high.eq,q6,q3,q5,j1]
          ·linarith only[t3,t2,w3,w1,o4,ut,lm,high.eq,q6,wax0,wax1,wax2,q2,q1,q3,j1]
         ·linarith only[t3,o8,w3,w1,o4,ut,ay,ie,high.eq,high.w5,q6,wax0,wax1,wax2,q1,q5]
       ·rcases step53 w (86) with q3|q3
        ·linarith only[o8,ya,hg,high.eq,q7,q2,q3]
        ·rcases step53 r (44) with q5|q5
         ·rcases step53 e (0) with j1|j1
          ·linarith only[t1,ie,lm,high.eq,q6,q3,q5,j1]
          ·linarith only[t3,t2,w3,w1,o4,ut,lm,high.eq,q6,wax0,wax1,wax2,q2,q1,q3,j1]
         ·linarith only[t3,o8,w3,w1,o4,ut,ay,ie,high.eq,high.w5,q6,wax0,wax1,wax2,q1,q5]
      ·linarith only[ie,high.w2,q7,q1,j2]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t3,t4,o8,t5,w3,w1,un,ut,yn,ie,lm,high.eq,high.w2,q6,wax0,y7]
    ·linarith only[t3,t4,o8,t5,w3,w1,un,ut,yn,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t4,o8,t1,t7,w3,w6,w1,un,ut,yn,ie,high.eq,high.w2,q6,f4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t4,o8,t1,t7,w3,w6,w1,un,ut,yn,ie,high.eq,high.w2,q6,f4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t4,o8,t1,w3,w6,w1,un,ut,yn,ie,la,high.eq,high.w2,q6,f4,y]
theorem jpayF64x612b2:Rules53 .f 64 ⟨11569623253,784813127,-10210967464,2379629865,2725855767,-5105485232,-986428309,0,884747110,6667260352,0,50000000200,-1923385771,10,112201864,0,49152617⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o9:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have w1:=h.cz;have w3:=h.bi;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2⟩|⟨q0,q7,j3,f2⟩
   ·linarith only[t3,w3,w6,w1,re,un,ez,ezr,erz,t0,l0,y0,q0]
   ·rcases step53 r (0) with q2|q2
    ·rcases step53 k (-1) with q1|q1
     ·linarith only[t3,h.q.he.1,t1,h.q.hr,w6,w1,o4,ut,ez,t0,l0,y0,q1]
     ·linarith only[t3,t5,w3,w1,o4,re,un,ezr,t0,l0,y0,q2,q1]
    ·rcases h.vCases with q1|⟨q1,j2,f9,g1,g4,g0⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·linarith only[t3,w3,w1,o4,ut,ay,ez,erz,t0,l0,y0,q7,q2,q1,q4]
      ·rcases step53 e (0) with q3|q3
       ·linarith only[t3,t2,w3,w6,w1,o4,ut,t0,l0,y0,q2,q1,q3]
       ·linarith only[t3,w3,w1,o4,ut,ez,erz,t0,l0,y0,q2,q1,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[t3,t5,w3,w1,o4,t0,l0,y0,q7,q1,j2,g0,ve,vr]
   ·linarith only[t3,t2,w3,w1,o4,ut,ez,ezr,erz,t0,l0,y0,q7,j3]
   ·linarith only[t3,t2,w3,w1,o4,ut,ez,ezr,erz,t0,l0,y0,q7,j3]
   ·linarith only[t3,t2,w3,w1,o4,ut,ez,ezr,erz,t0,l0,y0,q7,j3]
   ·linarith only[t3,t2,w3,w1,o4,ut,ez,ezr,erz,t0,l0,y0,q7,j3]
   ·linarith only[t3,t2,w3,w1,o4,ut,ez,ezr,erz,t0,l0,y0,q7,j3]
  ·linarith only[t3,t4,h.q.he.1,t1,t2,w3,w1,un,ut,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
   ·linarith only[t1,ez,kwz,tf,q0]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
    ·linarith only[t3,t4,o9,w3,w1,un,ut,uk,ez,kz,kwz,y0,q2]
    ·rcases h.neg hz with q1|⟨q1,j2⟩
     ·rcases h.vCases with q4|⟨q4,j0,j8,f3,g8,y5⟩
      ·rcases h.zeros60 with ⟨q3,f7⟩|⟨q3,f7⟩|⟨q3,f7,g2,g7⟩|⟨q3,f7,g2,g7⟩|⟨q3,f7,g2,g7⟩|⟨q3,f7,g2,g7⟩|⟨q3,f7,g2,g7⟩
       ·linarith only[t3,t4,o9,w3,w6,w1,uk,ez,y0,q0,q2,q4,q3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
        ·linarith only[t3,t4,w3,w6,w1,o4,ut,ay,ez,y0,q0,q2,q4,f7,q5]
        ·rcases step53 w (0) with j1|j1
         ·linarith only[t3,t4,t5,w3,w6,w1,o4,ut,y0,q0,q2,q4,j1]
         ·linarith only[t3,t4,o9,t1,w3,w6,w1,o4,ut,ez,tf,y0,j1]
       ·linarith only[t3,t4,o9,w3,w6,w1,o4,ut,ez,tf,y0,q4,f7,g2]
       ·linarith only[t3,t4,o9,w3,w6,w1,o4,ut,ez,tf,y0,q4,f7,g2]
       ·linarith only[t3,t4,o9,w3,w6,w1,o4,ut,ez,tf,y0,q4,f7,g2]
       ·linarith only[t3,t4,o9,w3,w6,w1,o4,ut,ez,tf,y0,q4,f7,g2]
       ·linarith only[t3,t4,o9,w3,w6,w1,o4,ut,ez,tf,y0,q4,f7,g2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
       linarith only[t3,t4,t5,w3,w1,o4,tf,y0,q1,q4,f3,y5,ve]
     ·linarith only[t3,t4,t5,w3,w1,un,ut,ez,tf,y0,q0,q1,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q9,q8⟩|⟨q9,q8⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q2|q2
    ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,q8,q0,q2]
    ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,q9,q8,q2]
   ·rcases more (by omega) with q2|q2
    ·linarith only[h.q.hL,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,q9,q8,q2]
    ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,q9,q8,q2]
  ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,q9,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have w1:=h.cz;have w3:=h.bi;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t3,t2,h.q.ha,w3,w6,w1,un,ut,av,hg,ie,hk,hL,wax0,wax1,q0]
    ·linarith only[t3,t2,w3,w6,w1,un,ut,uv,hg,ie,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t3,t2,h.q.ha,w3,w6,w1,un,ut,av,hg,ie,hk,wax0,wax1,wax3,q0]
    ·linarith only[t3,t2,w3,w6,w1,un,ut,uv,hg,ie,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t3,t2,h.q.ha,w3,w6,w1,un,ut,av,hg,ie,hk,wax0,wax1,wax3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (15) with q2|q2
     ·rcases step53 w (21) with q1|q1
      ·linarith only[t3,h.q.he.2,t2,w3,w1,un,ut,hg,hk,wax0,wax1,wax3,q0,q2,q1]
      ·linarith only[h.q.he.2,t1,t2,hs,q2,q1]
     ·linarith only[t3,h.q.hi,w3,w6,w1,un,ut,uv,ie,hk,q6,wax1,wax3,q2]
   ·linarith only[t3,h.q.he.1,t1,w3,w6,w1,un,ut,ie,hk,rv,q6,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[h.q.he.2,h.q.ha,w3,w6,w1,re,un,ut,av,cm,ie,hk,lmu,q6,y,q0]
   ·rcases nearDiv53 nuq with q2|⟨q2,j5⟩
    ·linarith only[t2,w3,w6,w1,un,ut,uv,cm,ie,hk,lmu,q6,y,q0,q2]
    ·rcases h.bucket hg with q1|⟨q1,j2⟩|⟨q1,j2⟩|⟨q1,j2⟩
     ·linarith only[q6,q1]
     ·linarith only[h.q.he.1,t1,w3,w6,w1,un,ut,ie,hk,rv,q6,y,q2,j5,j2]
     ·linarith only[h.q.he.1,t1,w3,w6,w1,un,ut,ie,hk,rv,y,q2,j5,q1,j2]
     ·linarith only[t1,w3,w6,w1,re,un,ut,cm,ie,hk,rv,y,q0,q2,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.pole.1;have o8:=h.q.he.1;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t7:=h.q.ha;have w1:=h.cz;have w3:=h.bi;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f4⟩|⟨q6,f4⟩|⟨q6,f4⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[t1,t2,t7,h.b0,w6,hg,hw,high.eq,wax0]
   ·linarith only[t1,t2,t7,h.b0,w6,hg,hw,high.eq,wax0]
   ·linarith only[t3,t1,t2,w6,w1,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t3,t4,t2,w3,w6,w1,un,ut,av,hg,ie,la,high.eq,wax0,wax1]
   ·linarith only[t3,t2,w3,w6,w1,un,ut,av,hg,ie,la,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 k (41) with q2|q2
     ·linarith only[t3,t4,t1,w3,w6,w1,un,ut,hg,ie,la,high.eq,wax0,wax2,q2]
     ·linarith only[t3,t4,h.q.he.2,w3,w1,un,ut,av,hg,la,high.eq,wax0,wax2,q0,q2]
    ·linarith only[t3,t4,h.q.hi,t2,w3,w6,w1,un,ut,ie,q6,wax0,wax2,q0]
   ·rcases h.vCases with q0|⟨q0,q7,j3,f2,g9,o0⟩
    ·rcases h.mains60 high with ⟨q2,j5⟩|⟨q2,j5,f6,f8⟩|⟨q2,j5,f6,f8⟩|⟨q2,j5,f6,f8,g6⟩|⟨q2,j5,f6,f8,g6⟩
     ·linarith only[t3,t2,w3,w1,av,ie,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q0,q2]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q1|q1
      ·linarith only[h.q.he.2,t1,t2,t7,hg,lm,q1]
      ·rcases step53 r (42) with q4|q4
       ·linarith only[t7,hg,high.eq,j5,q1,q4]
       ·rcases step53 p (185) with q3|q3
        ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
         ·linarith only[t3,w3,w1,o4,ut,high.eq,q6,wax0,wax1,wax2,q0,j5,f6,q4,q5]
         ·linarith only[t3,o8,h.q.hi,w3,w1,o4,ut,high.eq,q6,wax0,wax1,wax2,q0,j5,q5]
        ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
         ·linarith only[t3,w3,w1,o4,ut,high.eq,q6,wax0,wax1,wax2,q0,j5,f6,q4,q5]
         ·linarith only[t3,o8,h.q.hi,w3,w1,o4,ut,high.eq,q6,wax0,wax1,wax2,q0,j5,q5]
     ·rcases step53 b (0) with q1|q1
      ·linarith only[t3,h.q.hi,t7,w1,o4,ut,lm,high.eq,q6,wax0,wax1,wax2,q0,j5,q1]
      ·linarith only[h.q.he.2,w3,q0,j5,q1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
      ·linarith only[t1,ay,ie,lm,high.eq,j5,q1]
      ·rcases step53 k (52) with q4|q4
       ·linarith only[t1,t2,ie,lm,high.eq,q6,wax0,q4]
       ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
        ·linarith only[hg,high.eq,wax0,j5,q4,q3]
        ·linarith only[t3,o8,w3,w1,o4,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q3]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
      ·linarith only[t1,ay,ie,lm,high.eq,j5,q1]
      ·rcases step53 k (52) with q4|q4
       ·linarith only[t1,t2,ie,lm,high.eq,q6,wax0,q4]
       ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
        ·linarith only[hg,high.eq,wax0,j5,q4,q3]
        ·linarith only[t3,o8,w3,w1,o4,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q3]
    ·linarith only[t3,t2,w3,w1,o4,ie,high.eq,high.w2,q6,wax0,wax1,wax2,q0,q7,o0]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t3,t4,t2,w3,w1,un,ut,ie,lm,high.eq,high.w2,high.w5,q6,wax0,y7]
    ·linarith only[t3,t4,t2,w3,w1,un,ut,ie,lm,high.eq,high.w2,high.w5,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t4,t1,t7,w3,w6,w1,un,ut,ie,la,high.eq,high.w2,q6,f4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t4,t1,t7,w3,w6,w1,un,ut,ie,la,high.eq,high.w2,q6,f4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t4,o8,t1,w3,w6,w1,un,ut,ie,la,high.eq,high.w2,q6,f4,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
end ProofsJoinPayF64x72

import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section UnitLocalF128At128x65
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalF128At128x65_1:Rules53 .f 128 ⟨1722512972,1757751156,-1650904316,411851349,952238031,-1364082360,-128445027,0,284969973,1650934326,24817455,320034677,-681220278,10000,43842819,8062717,16055628⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o0:=h.q.hv.2;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o6:=h.q.hX;have o8:=h.limit;have o9:=h.cz;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o1,o3,t2,t3,o9,y5,y2,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q1|⟨q1,q6⟩|q1
   ·exfalso;linarith only[y6,y9,o0,t2,t3,az,hz.hw,t0,q1]
   ·linarith only[o1,o2,o6,y6,y9,o0,h.q.hr,t2,o9,y4,av,ezr,erz,t0,y0,q6]
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j6,j0⟩|⟨q0,q7,j6,j0⟩|⟨q0,q7,j6,j0⟩|⟨q0,q7,j6,j0⟩|⟨q0,q7,j6,j0⟩
    ·linarith only[o1,o2,o6,y6,y9,o0,h.q.hr,t2,o9,av,ezr,erz,t0,y0,q1,q7]
    ·linarith only[o1,o2,o6,y8,o3,t2,o9,o8,y2,un,ez,ezr,t0,y0,q1,q7]
    ·linarith only[o1,o2,o6,y6,o3,y9,t2,o9,o8,y2,ut,ezr,erz,t0,y0,j0]
    ·linarith only[o1,o2,o6,y8,o3,y9,t2,o9,o8,y2,un,ezr,erz,t0,y0,j0]
    ·linarith only[o1,o2,o6,y9,h.q.ha,t2,o9,y2,re,ut,ue,erz,t0,y0,j6,j0]
    ·rcases step53 k (35) with q2|q2
     ·rcases step53 p (479) with q4|q4
      ·rcases step53 a (2) with q5|q5
       ·linarith only[o1,o2,o6,y9,t2,o9,o8,y2,un,ezr,t0,y0,j0,q2,q4,q5]
       ·rcases h.vCases with j1|⟨j1,g1,g3,g4,g5,g6⟩
        ·rcases step53 e (0) with j3|j3
         ·linarith only[o1,o2,o6,t2,o9,o8,ut,t0,y0,q1,q0,j0,q2,q5,j1,j3]
         ·linarith only[o1,o2,o6,y9,t2,o9,o8,ut,ez,t0,y0,q0,j0,q2,q4,j3]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j1
         exfalso;linarith only[q5,g1]
      ·rcases step53 k (34) with q5|q5
       ·linarith only[o1,o2,o6,y8,o3,t2,o9,o8,y2,un,ez,ezr,t0,y0,j0,q5]
       ·rcases step53 w (-2) with j1|j1
        ·rcases step53 a (2) with j3|j3
         ·linarith only[o1,o2,o6,o3,y9,t2,o9,o8,y2,un,ezr,t0,y0,j0,q2,j3]
         ·linarith only[o1,o2,o6,o3,y9,t2,o9,o8,y2,un,ezr,y0,q2,q4,j1,j3]
        ·linarith only[o1,o2,o6,o3,t2,o9,o8,y2,ut,ez,ezr,y0,j0,q4,q5,j1]
     ·rcases step53 p (466) with q4|q4
      ·rcases h.vCases with q5|⟨q5,j4,f0,f2,g9,y1⟩
       ·rcases step53 w (-3) with j1|j1
        ·linarith only[o1,o2,o6,t2,o9,re,ut,ez,y0,q1,q0,j0,q2,q4,q5,j1]
        ·linarith only[o1,o2,o6,y8,o3,t2,o9,o8,ut,y0,q0,j0,q2,q4,q5,j1]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
        exfalso;linarith only[y6,o0,t0,q1,j0,q4,q5,j4,vr]
      ·rcases step53 w (-3) with q5|q5
       ·linarith only[o1,o2,o6,o3,y9,t2,o9,y2,un,ezr,y0,q1,j0,q2,q4,q5]
       ·linarith only[o1,o2,o6,o3,t2,o9,o8,y2,ut,ez,ezr,y0,j0,q2,q4,q5]
    ·linarith only[o1,o2,o6,y8,o3,t2,o9,o8,y2,un,ez,ezr,erz,t0,y0,j0]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases splitGap53 h.q.hp (by decide) (15) with q1|q1
   ·exfalso;linarith only[y9,ez,kwz,tf,q1]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with q0|q0
    ·linarith only[o1,o2,o6,y8,o3,t2,t3,o9,y5,ut,uk,ez,kwz,y0,q0]
    ·rcases h.vCases with q2|⟨q2,q9,j7,f3,f7,f5⟩
     ·rcases h.uCases with q4|⟨q4,f1,f6,f9,g2⟩
      ·rcases h.zeros60 with ⟨q5,j4⟩|⟨q5,j4⟩|⟨q5,j4,f0,f2⟩|⟨q5,j4,f0,f2⟩|⟨q5,j4,f0,f2⟩|⟨q5,j4,f0,f2⟩|⟨q5,j4,f0,f2⟩
       ·linarith only[o1,o2,o6,y8,o3,t2,t3,o9,y5,y0,q1,q0,q2,q4,q5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j1|j1
        ·rcases step53 w (0) with j3|j3
         ·linarith only[o1,o2,o6,o3,t2,o9,y5,y2,kwz,y0,q1,q0,q2,q4,j3]
         ·linarith only[o1,o2,o6,y9,t2,t3,o9,y5,y2,ay,y0,q1,q0,q4,j4,j1,j3]
        ·rcases step53 w (0) with j3|j3
         ·linarith only[o1,o2,o6,o3,t2,o9,y5,y2,kwz,y0,q1,q0,q2,q4,j3]
         ·linarith only[o1,o2,o6,y8,y9,t2,t3,o9,y5,y2,ez,tf,y0,q4,j3]
       ·linarith only[o1,o2,o6,y8,o3,t2,t3,o9,y2,y4,tf,y0,q2,q4,j4,f0]
       ·linarith only[o1,o2,o6,y8,o3,t2,t3,o9,y2,tf,y0,q2,q4,j4,f0,f2]
       ·linarith only[o1,o2,o6,y8,o3,t2,t3,o9,y2,y4,tf,y0,q2,q4,j4,f0]
       ·linarith only[o1,o2,o6,y8,o3,t2,t3,o9,y2,tf,y0,q2,q4,j4,f0,f2]
       ·linarith only[o1,o2,o6,y8,o3,t2,t3,o9,y2,tf,y0,q2,q4,j4,f0,f2]
      ·linarith only[o1,o2,o6,y8,o3,t2,o9,y5,um,uk,y0,q1,q0,q2,f1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      rcases h.neg hz with q4|⟨q4,f1⟩
      ·linarith only[o1,o2,o6,o3,t2,o9,y5,y2,tf,y0,q2,f3,f5,ve,q4]
      ·linarith only[o1,o2,o6,o3,t2,o9,y5,y2,kz,tf,y0,q2,f5,ve,f1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y5:=h.pay.pos;have o2:=h.q.hL;have o3:=h.q.hi;have o6:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j8,j5⟩|⟨j8,j5⟩
  ·rcases hf with q1|q1
   ·rcases more (by omega) with q0|q0
    ·linarith only[o2,o6,h.q.he.1,o3,h.q.ha,h.b0,h.so,h.cz,y5,h.pay.pole.1,av,cm,hg,ie,j5,q1,q0]
    ·linarith only[o2,o6,o3,h.b0,h.so,h.cz,y5,un,ut,uv,cm,hg,ie,j8,j5,q0]
   ·rcases more (by omega) with q0|q0
    ·linarith only[o2,o6,h.q.he.1,o3,h.q.ha,h.b0,h.so,h.cz,y5,un,ut,av,cm,hg,j8,j5,q0]
    ·linarith only[o2,o6,o3,h.b0,h.so,h.cz,y5,un,ut,uv,cm,hg,ie,j8,j5,q0]
  ·linarith only[o2,o6,o3,h.b0,h.so,h.cz,y5,ut,uv,cm,hg,ie,gr,her,j8,j5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y5:=h.pay.pos;have y6:=h.q.he.1;have o0:=h.q.hv.2;have o1:=h.q.hc;have o3:=h.q.hi;have o9:=h.cz;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q3|q3
  ·specialize eqn q3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[o1,y6,o3,h.q.ha,t2,t3,o9,y5,y2,ut,av,hg,hk,hL,hX,wax0,wax1,q1]
    ·linarith only[o1,o3,o0,t2,t3,o9,y5,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[o1,y6,o3,h.q.ha,t2,t3,o9,y5,y2,ut,av,hg,hk,wax0,wax1,wax2,wax3,q1]
    ·linarith only[o1,o3,o0,t2,t3,o9,y5,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[o1,y6,o3,h.q.ha,t2,t3,o9,y5,y2,ut,av,hg,hk,wax0,wax1,wax2,wax3,q1]
    ·linarith only[o1,o3,o0,t2,t3,o9,y5,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q1]
   ·linarith only[o1,y6,o3,h.q.hs,t2,t3,o9,y5,ut,ur,hk,rv,q3,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[y6,o3,h.q.hr,h.q.ha,t2,t3,o9,y5,y2,av,ur,cm,hs,lmu,xmu,q3,y,q1]
   ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
    ·linarith only[o3,o0,t2,t3,o9,y5,ut,uv,cm,ie,hk,lmu,xmu,q3,y,q1,q0]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·exfalso;linarith only[q3,q2]
     ·linarith only[y6,o3,h.q.hs,t2,t3,o9,y5,ut,ur,hk,rv,xmu,q3,y,q0,q7,q9]
     ·linarith only[y6,o3,h.q.hs,t2,t3,o9,y5,ut,ur,hk,rv,xmu,y,q0,q7,q2,q9]
     ·linarith only[y6,o3,t2,t3,o9,y5,y2,ut,ur,cm,hk,rv,xmu,y,q1,q0,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o0:=h.q.hv.2;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o5:=h.q.ha;have o6:=h.q.hX;have o9:=h.cz;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q3|⟨q3,j9⟩|⟨q3,j9⟩|⟨q3,j9⟩
  ·specialize one q3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[y9,o0,o5,t2,t3,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[y9,o0,o5,t2,t3,hg,hw,high.eq,wax0]
   ·linarith only[o1,o6,y9,o5,t2,t3,o9,y5,y2,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (57) with q1|q1
    ·rcases step53 k (69) with q0|q0
     ·exfalso;linarith only[y9,o0,o5,t2,t3,hg,high.eq,wax0,q0]
     ·rcases step53 i (0) with q2|q2
      ·exfalso;linarith only[y8,y9,o5,t2,hg,la,high.eq,wax0,q1,q2]
      ·linarith only[o1,o2,o6,o0,o5,t2,o9,y5,ut,av,hg,ie,high.eq,wax0,wax1,q0,q2]
    ·rcases h.uCases with q0|⟨q0,q7,j6,j0,f8⟩
     ·rcases h.highCash64 high with ⟨q2,q9⟩|q2|⟨q2,q9,j7,f3⟩|⟨q2,q9,j7,f3⟩
      ·linarith only[o1,o2,o6,y6,o3,t2,t3,o9,y5,ie,q3,wax0,wax1,q1,q0,q2]
      ·linarith only[o1,o2,o6,y6,o3,t2,o9,y5,y2,ie,high.eq,q3,wax0,wax1,q1,q0,q2]
      ·linarith only[o1,o2,o6,y6,o3,t2,t3,o9,y5,y2,hg,ie,high.eq,wax0,wax1,q0,q9]
      ·exfalso;linarith only[y8,y9,o0,t2,t3,hg,hw,high.eq,wax0,j7]
     ·linarith only[o1,o2,o6,y6,o3,t2,t3,o9,y5,um,uv,hg,high.eq,wax0,wax1,q7,j6]
   ·linarith only[o1,y6,o3,y9,o5,t2,t3,o9,y5,y2,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with q1|q1
    ·linarith only[o1,o2,y9,t2,o9,y5,y2,un,av,hg,ie,la,high.eq,wax0,wax1,wax2,q1]
    ·rcases h.vCases with q0|⟨q0,q7,j6,j0,f8,f4⟩
     ·rcases h.uCases with q2|⟨q2,q9,j7,f3,f7⟩
      ·rcases step53 a (0) with q4|q4
       ·linarith only[o1,o2,y6,o3,t2,o9,y5,y2,high.eq,q3,wax0,wax1,wax2,q1,q0,q2,q4]
       ·rcases step53 k (83) with q5|q5
        ·linarith only[o1,o2,y9,t2,t3,o9,y5,y2,ie,q3,wax0,wax1,wax2,q1,q2,q5]
        ·linarith only[o1,o2,y6,o3,t2,o9,y5,y2,hg,high.eq,wax0,wax1,wax2,q0,q2,q4,q5]
      ·linarith only[o1,o2,y6,o3,t2,t3,o9,y5,um,hg,high.eq,wax0,wax1,wax2,q0,q9,j7]
     ·linarith only[o1,o2,o3,t2,t3,o9,y5,y2,hg,ie,high.eq,wax0,wax1,wax2,q0,q7,f4]
   ·rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j2,q8⟩|⟨q1,q6,j2,q8⟩|⟨q1,q6,j2,q8,g0⟩|⟨q1,q6,j2,q8,g0⟩
    ·linarith only[o1,o6,y6,o3,t2,o9,y4,av,ie,lm,high.eq,high.w2,q3,wax0,wax1,wax2,q6]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q0|q0
     ·rcases step53 p (373) with q2|q2
      ·exfalso;linarith only[y8,y9,o0,high.eq,q3,wax0,q6,q8,q0,q2]
      ·linarith only[o1,o6,o5,t2,o9,ut,hg,lm,high.eq,high.w2,wax0,wax1,wax2,q1,j2,q0,q2]
     ·rcases h.vCases with q2|⟨q2,q9,j7,f3,f7,f5⟩
      ·rcases step53 p (399) with q4|q4
       ·linarith only[o1,o6,t2,o9,ut,ie,high.eq,q3,wax0,wax1,wax2,q1,q6,q8,q0,q2,q4]
       ·linarith only[o1,o6,y6,o3,t2,o9,ut,high.eq,q3,wax0,wax1,wax2,q1,q6,q0,q2,q4]
      ·linarith only[o1,o6,o3,t2,o9,y2,ie,high.eq,q3,wax0,wax1,wax2,q8,q0,q2,q9,f5]
    ·rcases h.vCases with q0|⟨q0,q7,j6,j0,f8,f4⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
      ·exfalso;linarith only[y8,o5,hg,lm,q6,q0,q2]
      ·linarith only[o1,o6,o3,t2,o9,ut,lm,high.eq,q3,wax0,wax1,wax2,q1,q6,q8,q0,q2]
     ·exfalso;linarith only[y8,o3,high.w2,j2,q0,q7]
    ·linarith only[o1,o6,y6,y9,t2,o9,ut,ie,lm,high.eq,q3,wax0,wax1,wax2,q1,q6,q8]
    ·linarith only[o1,o6,y6,y9,t2,o9,ut,ie,lm,high.eq,q3,wax0,wax1,wax2,q1,q6,q8]
   ·rcases se q3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o1,o2,o6,y6,t2,o9,y2,y4,ut,av,ie,lm,high.eq,high.w2,q3,wax0,y7]
    ·linarith only[o1,o2,o6,y6,t2,o9,y2,y4,ut,av,ie,lm,high.eq,high.w2,q3,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,y6,o3,y9,t2,o9,y5,y2,ut,av,la,high.eq,high.w2,q3,j9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,y6,o3,y9,t2,o9,y5,y2,ut,av,la,high.eq,high.w2,q3,j9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,o6,y6,o3,t2,t3,o9,y5,y2,av,lm,la,high.eq,high.w2,q3,j9,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalF128At128x65
section UnitLocalF128At2048x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalF128At2048x65
section UnitLocalF128At256x65
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalF128At256x65_1:Rules53 .f 256 ⟨1874115078,1745051683,-1638890146,379739633,974463391,-1354196004,-98362578,0,313928098,10,24637703,379802191,-703100030,10000,44973642,0,17440449⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o8:=h.limit;have o9:=h.cz;have t1:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o1,o3,t1,o9,h.pay.pos,y2,un,ue,ezr,erz,kz,t0,l0,y0]
  ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j2,q8⟩|⟨q1,q6,j2,q8⟩|⟨q1,q6,j2,q8⟩|⟨q1,q6,j2,q8⟩|⟨q1,q6,j2,q8⟩
   ·linarith only[o1,o2,y9,h.q.hr,t1,o9,h.pay.floor,av,ez,ezr,erz,hz.hw,t0,y0,q6]
   ·linarith only[o1,o2,y8,o3,t1,o9,o8,y2,ut,rb,ez,ezr,t0,y0,q6]
   ·linarith only[o1,o2,o3,y9,h.q.hr,t1,o9,o8,re,ut,erz,t0,y0,q1,q8]
   ·linarith only[o1,o2,y8,o3,y9,t1,o9,o8,y2,un,ezr,erz,t0,y0,q8]
   ·linarith only[o1,o2,y9,h.q.ha,t1,o9,y2,re,ut,ue,erz,t0,y0,j2,q8]
   ·rcases h.noGPay with q0|⟨q0,q7⟩|q0
    ·exfalso;linarith only[h.q.he.1,y9,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,q0]
    ·exfalso;linarith only[q1,q0]
    ·rcases step53 w (-7) with q2|q2
     ·rcases step53 a (2) with q4|q4
      ·linarith only[o1,o2,o3,y9,t1,o9,o8,y2,un,ezr,t0,y0,q8,q0,q4]
      ·rcases step53 p (975) with q5|q5
       ·rcases h.vCases with j1|⟨j1,g1,g3,g4,g5,g6⟩
        ·linarith only[o1,o2,t1,o9,o8,ut,ez,t0,y0,q1,q0,q2,q4,q5,j1]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j1
         exfalso;linarith only[q4,g1]
       ·rcases step53 k (72) with j1|j1
        ·linarith only[o1,o2,o3,y9,t1,o9,o8,y2,un,ezr,y0,q2,q4,q5,j1]
        ·linarith only[o1,o2,o3,t1,o9,o8,y2,ut,ez,ezr,y0,q8,q0,q4,j1]
     ·linarith only[o1,o2,y8,o3,t1,o9,o8,y2,ut,ez,ezr,t0,y0,q8,q2]
   ·linarith only[o1,o2,y8,o3,t1,o9,o8,y2,un,rb,ez,ezr,t0,y0,q8]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   linarith only[o1,o2,y8,o3,t1,o9,h.pay.pos,ut,uk,ez,kz,kwz,tf,y0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y5:=h.pay.pos;have y8:=h.q.he.2;have o2:=h.q.hL;have o3:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j8,j5⟩|⟨j8,j5⟩
  ·rcases hf with q1|q1
   ·rcases more (by omega) with q0|q0
    ·linarith only[o2,y8,o3,h.q.ha,h.b0,h.so,h.cz,y5,h.pay.pole.1,un,av,cm,hg,j5,q1,q0]
    ·linarith only[o2,y8,o3,h.b0,h.so,h.cz,y5,un,ut,uv,cm,hg,j8,j5,q0]
   ·rcases more (by omega) with q0|q0
    ·linarith only[o2,y8,o3,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,y5,h.pay.pole.1,av,cm,hg,j8,j5,q0]
    ·linarith only[o2,y8,o3,h.b0,h.so,h.cz,y5,un,ut,uv,cm,hg,j8,j5,q0]
  ·linarith only[o2,y8,o3,h.q.hv.2,h.b0,h.so,h.cz,y5,ut,uv,cm,gr,her,j8,j5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y5:=h.pay.pos;have y8:=h.q.he.2;have o1:=h.q.hc;have o3:=h.q.hi;have o9:=h.cz;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q3|q3
  ·specialize eqn q3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[o1,y8,o3,h.q.ha,t2,t3,o9,y5,y2,ut,av,hg,hk,hL,wax0,wax1,q1]
    ·linarith only[o1,y8,o3,t2,t3,o9,y5,y2,un,uv,hg,hk,hL,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[o1,y8,o3,h.q.ha,t2,t3,o9,y5,y2,ut,av,hg,hk,wax0,wax1,wax3,q1]
    ·linarith only[o1,y8,o3,t2,t3,o9,y5,y2,un,uv,hg,hk,wax0,wax1,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[o1,y8,o3,h.q.ha,t2,t3,o9,y5,y2,ut,av,hg,hk,wax0,wax1,wax3,q1]
    ·linarith only[o1,y8,o3,t2,t3,o9,y5,y2,un,uv,hg,hk,wax0,wax1,wax3,q1]
   ·rcases h.vCases with q1|⟨q1,q6,j2,q8,g0,g7⟩
    ·rcases step53 w (0) with q0|q0
     ·linarith only[o1,o3,h.bi,t3,o9,y5,y2,un,ue,hk,q3,wax0,wax2,q1,q0]
     ·linarith only[o1,y8,h.q.hv.1,t2,t3,o9,y5,re,ut,ue,hs,q3,wax0,wax2,q0]
    ·have vr:=hv q1
     rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·exfalso;linarith only[y8,vr,q0]
     ·linarith only[o1,y8,o3,t2,t3,o9,y5,y2,hk,q3,wax0,wax2,q1,g7,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[y8,o3,h.q.ha,t2,t3,o9,y5,y2,un,av,ue,cm,hs,lmu,q3,y,q1]
   ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
    ·linarith only[y8,o3,t2,t3,o9,y5,ut,uv,cm,ie,hk,lmu,q3,y,q1,q0]
    ·rcases h.bucket hg with q2|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
     ·exfalso;linarith only[q3,q2]
     ·linarith only[y8,o3,t2,t3,o9,y5,y2,ut,ue,hk,rv,q3,y,q0,q7,q9]
     ·rcases h.vCases with q4|⟨q4,f1,f6,f9,g2,g8⟩
      ·rcases step53 w (0) with q5|q5
       ·linarith only[o3,h.bi,t3,o9,y5,y2,un,ue,hk,y,q0,q7,q2,q9,q4,q5]
       ·linarith only[y8,h.q.hv.1,t2,t3,o9,y5,re,ut,ue,hs,y,q0,q7,q2,q9,q5]
      ·have vr:=hv q4
       rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
       ·exfalso;linarith only[y8,vr,q5]
       ·linarith only[y8,o3,t2,t3,o9,y5,y2,hk,y,q0,q7,q2,q9,q4,g8,q5]
     ·linarith only[y8,o3,t2,t3,o9,y5,y2,ut,ue,cm,hk,rv,y,q0,q7,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o0:=h.q.hv.2;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o5:=h.q.ha;have o9:=h.cz;have t1:=h.bi;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q3|⟨q3,j9⟩|⟨q3,j9⟩|⟨q3,j9⟩
  ·specialize one q3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[y9,o0,o5,t2,t3,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[y9,o0,o5,t2,t3,hg,hw,high.eq,wax0]
   ·linarith only[o1,y8,y9,t2,o9,y5,y2,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (230) with q1|q1
    ·linarith only[o1,o2,y8,y9,o5,t2,o9,y5,y2,av,hg,la,high.eq,wax0,wax1,q1]
    ·rcases h.vCases with q0|⟨q0,q7,j6,j0,f8,f4⟩
     ·rcases h.uCases with q2|⟨q2,q9,j7,f3,f7⟩
      ·linarith only[o1,o2,y8,o3,t2,t3,o9,y5,y2,q3,wax0,wax1,q1,q0,q2]
      ·linarith only[o1,o2,y8,o3,t2,t3,o9,y5,um,hg,high.eq,wax0,wax1,q0,q9,j7]
     ·rcases splitGap53 h.q.hp (by decide) (115) with q2|q2
      ·exfalso;linarith only[y8,hg,high.eq,wax0,q7,j0,q2]
      ·linarith only[o1,o2,o3,t1,o9,y2,y4,ie,high.eq,q3,wax0,wax1,q0,q7,f4,q2]
   ·linarith only[o1,y8,o3,y9,t2,o9,y5,y2,ut,av,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (179) with q1|q1
    ·rcases step53 i (0) with q0|q0
     ·exfalso;linarith only[y9,o5,t2,t3,hg,high.eq,wax0,q1,q0]
     ·rcases step53 r (178) with q2|q2
      ·exfalso;linarith only[y9,o0,o5,t2,t3,hg,high.eq,wax0,q2]
      ·rcases h.uCases with q4|⟨q4,f1,f6,f9,g2⟩
       ·linarith only[o1,o2,y8,o0,t2,t3,o9,y5,y2,q3,wax0,wax2,q0,q2,q4]
       ·exfalso;linarith only[y9,o0,t2,t3,hg,high.eq,wax0,q1,f6]
    ·rcases h.vCases with q0|⟨q0,q7,j6,j0,f8,f4⟩
     ·rcases h.uCases with q2|⟨q2,q9,j7,f3,f7⟩
      ·rcases h.highCash64 high with ⟨q4,f1⟩|q4|⟨q4,f1,f6,f9⟩|⟨q4,f1,f6,f9⟩
       ·linarith only[o1,o2,y8,o3,t2,t3,o9,y5,q3,wax0,wax2,q1,q0,q2,q4]
       ·rcases splitGap53 h.q.hp (by decide) (89) with q5|q5
        ·exfalso;linarith only[y8,q1,q5]
        ·linarith only[o1,o2,h.q.he.1,o3,t1,o9,y5,y2,high.eq,q3,wax0,wax2,q0,q2,q4,q5]
       ·linarith only[o1,o2,y8,o3,t2,t3,o9,y5,y2,hg,high.eq,wax0,wax2,q0,q2,f1]
       ·linarith only[o1,o2,y8,o3,y9,t2,t3,o9,y2,y4,hg,high.eq,wax0,wax2,q2,f6]
      ·linarith only[o1,o2,y8,o3,t2,t3,o9,y5,um,hg,high.eq,wax0,wax2,q0,q9,j7]
     ·rcases step53 r (180) with q2|q2
      ·exfalso;linarith only[hg,high.eq,wax0,q7,j0,q2]
      ·linarith only[o1,o2,y8,o3,t1,o9,y5,y2,high.eq,q3,wax0,wax2,q0,q7,f4,q2]
   ·rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j2,q8⟩|⟨q1,q6,j2,q8⟩|⟨q1,q6,j2,q8,g0⟩|⟨q1,q6,j2,q8,g0⟩
    ·linarith only[o1,y8,o0,t1,o9,y4,uv,av,lm,high.eq,high.w2,q3,wax0,wax1,wax2,q6]
    ·rcases splitGap53 h.q.hp (by decide) (84) with q0|q0
     ·exfalso;linarith only[y8,y9,o0,o5,hg,lm,q0]
     ·rcases h.vCases with q2|⟨q2,q9,j7,f3,f7,f5⟩
      ·rcases step53 k (213) with q4|q4
       ·linarith only[o1,t1,o9,ut,lm,high.eq,q3,wax0,wax1,wax2,q1,j2,q8,q0,q2,q4]
       ·rcases step53 p (834) with q5|q5
        ·linarith only[o1,y8,o5,t1,o9,ut,high.eq,q3,wax0,wax1,wax2,q1,q8,q2,q4,q5]
        ·linarith only[o1,y8,o3,o5,t1,o9,ut,high.eq,q3,wax1,wax2,q1,j2,q2,q4,q5]
      ·linarith only[o1,y8,o3,t1,o9,y2,high.eq,high.w2,q3,wax0,wax1,wax2,q8,q2,q9,f5]
    ·rcases h.vCases with q0|⟨q0,q7,j6,j0,f8,f4⟩
     ·rcases step53 k (213) with q2|q2
      ·exfalso;linarith only[y8,lm,high.eq,q3,wax0,q6,q0,q2]
      ·rcases step53 p (834) with q4|q4
       ·linarith only[o1,y8,o3,t1,o9,ut,high.eq,q3,wax0,wax1,wax2,q1,q8,q0,q2,q4]
       ·linarith only[o1,y8,o3,o5,t1,o9,ut,hg,high.eq,wax0,wax1,wax2,q1,q0,q2,q4]
     ·exfalso;linarith only[y8,o3,high.w2,j2,q0,q7]
    ·linarith only[o1,y8,y9,t1,o9,ut,ie,lm,high.eq,q3,wax0,wax1,wax2,q1,q6,q8]
    ·linarith only[o1,y8,y9,t1,o9,ut,ie,lm,high.eq,q3,wax0,wax1,wax2,q1,q6,q8]
   ·rcases se q3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o1,o2,y8,y9,t1,o9,y2,y4,ut,av,lm,high.eq,high.w2,q3,wax0,y7]
    ·linarith only[o1,o2,y8,y9,t1,o9,y2,y4,ut,av,lm,high.eq,high.w2,q3,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,y8,o3,t2,o9,y5,y2,ut,av,lm,la,high.eq,high.w2,q3,j9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,y8,o3,t2,o9,y5,y2,ut,av,lm,la,high.eq,high.w2,q3,j9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o2,y8,o3,t2,o9,y5,y2,ut,av,lm,la,high.eq,high.w2,q3,j9,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalF128At256x65
section UnitLocalF128At512x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalF128At512x65

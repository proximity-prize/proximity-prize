import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem SB73G64x902n0tr:Rules53 .g 64 ⟨394091392,394091392,-1108566400,235663364,318619836,-554283200,-158428028,0,16848554,559966848,0,0,-158492760,0,14818353,0,11024372⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j0,j2,f1,f7⟩|⟨j0,j2⟩|⟨j0,j2⟩|⟨j0,j2⟩|⟨j0,j2⟩
  ·linarith only[j0,erz,ezr,h.q.hc,un,j2,f7]
  ·linarith only[un,h.q.hc,erz,ezr,h.q.hL,j2,j0]
  ·linarith only[un,h.q.hc,erz,ezr,h.q.hL,j2,j0]
  ·linarith only[un,h.q.hc,erz,ezr,h.q.hL,j2,j0]
  ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,uk,h.q.hL,j2,uv,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.q.he.2;have o4:=h.q.hv.2;have o6:=h.q.hL;have o7:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j0,j2⟩|⟨j0,j2⟩|⟨j0,j2,f1⟩|⟨j0,j2,f1⟩|⟨j0,j2⟩
  ·rcases hf with q0|q0
   ·linarith only[o7,q0,ie,h.q.hK,h.so,h.q.hc,h.b0,o4,uv,o6,j2,hg]
   ·linarith only[j0,q0,ie,h.so,h.q.hc,h.b0,o4,av,un,o6,j2,hg]
  ·rcases hf with q0|q0
   ·linarith only[h.so,j0,o4,o7,h.q.hc,h.b0,ie,q0,uv,o6,j2,hg]
   ·linarith only[h.so,j0,ie,o4,h.q.hc,h.b0,av,q0,un,o6,j2,hg]
  ·rcases id hp with q0|⟨q0,q9⟩|q0
   ·linarith only[q0,j0]
   ·linarith only[h.so,ie,o2,her,gr,h.b0,cm,o7,uv,q9,f1,j0]
   ·linarith only[hw,ie,o2,her,gr,cm,o7,uv,o6,f1,q0]
  ·linarith only[hw,ie,o2,her,gr,cm,uv,o7,o6,f1,j0]
  ·linarith only[hw,ie,o2,her,gr,uv,cm,o7,o6,j2,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.q.hv.2;have o5:=h.q.hc;have t5:=h.b0;have t6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[hk,o4,t6,q0,o5,t5,ie,av,un,wax0,wax1,lmu,hg]
    ·linarith only[t6,hk,o4,h.q.hi,q0,o5,t5,ie,uv,wax0,wax1,lmu,hg]
   ·rcases nu with q0|q0
    ·linarith only[hk,o4,t6,q0,o5,t5,ie,av,un,wax3,wax0,hg,wax1]
    ·linarith only[t6,hk,o4,h.q.hi,q0,o5,t5,ie,uv,wax3,wax0,hg,wax1]
   ·rcases nu with q0|q0
    ·linarith only[hk,o4,t6,wax0,o5,t5,ie,av,un,hg,q0,lmu,wax3]
    ·linarith only[t6,hk,o4,h.q.hi,wax0,o5,t5,ie,uv,hg,q0,lmu,wax3]
   ·rcases nu with q0|q0
    ·linarith only[hk,o4,t6,rv,q0,q2,t5,ie,av,un,cm,lmu,wax2]
    ·rcases h.vCases with q1|⟨q1,q7,j3,j5,j6,j9⟩
     ·linarith only[hk,h.q.hs,h.q.he.1,q1,q2,uk,cm,wax0,h.q.hr,wax2]
     ·have vr:=hv q1
      linarith only[t6,hk,uv,q2,t5,h.q.hi,ie,q1,cm,wax0,rv,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[hk,o4,t6,q0,av,t5,ie,cm,un,y,hL,lmu,q2]
   ·linarith only[t6,hk,o4,q0,ie,t5,cm,uv,y,rv,lmu,re,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.q.he.1;have o2:=h.q.he.2;have o3:=h.q.hv.1;have o4:=h.q.hv.2;have o5:=h.q.hc;have o6:=h.q.hL;have o7:=h.q.hi;have o9:=h.q.ha;have t5:=h.b0;have t6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,f0⟩|⟨q2,f0⟩|⟨q2,f0⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[hw,high.eq,t5,o4,o3,t6,o9,wax0,hg]
   ·linarith only[o3,o9,o4,wax0,t5,hw,t6,high.eq,hg]
   ·linarith only[av,t6,ie,un,o5,t5,o4,hg,high.eq,wax1,wax2,wax0]
   ·linarith only[ie,high.eq,t6,o4,o5,t5,av,hg,un,o6,wax1,wax0]
   ·linarith only[ie,high.eq,t5,t6,o4,o5,av,hg,un,wax1,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases h.vCases with q1|⟨q1,q7,j3,j5,j6,j9⟩
     ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
      ·linarith only[o4,o3,t6,q3,o9,high.eq,t5,hg,o2,wax0]
      ·rcases step53 r (44) with q5|q5
       ·linarith only[ie,high.eq,t5,o9,t6,o3,hg,q3,q5,wax0]
       ·rcases h.uCases with q4|⟨q4,g9,f8,y0,y1⟩
        ·rcases step53 k (41) with q8|q8
         ·rcases step53 i (0) with q6|q6
          ·linarith only[q5,q6,o3,t5,q8,t6,wax0]
          ·rcases h.highCash64 high with ⟨j1,f3⟩|j1|⟨j1,f3,f6,f9⟩|⟨j1,f3,f6,f9⟩
           ·rcases splitGap53 h.modT (by decide) (0) with j4|j4
            ·linarith only[j4,q4,j1]
            ·rcases step53 k (40) with j7|j7
             ·linarith only[t6,o4,q5,o3,j7,t5,wax0]
             ·linarith only[q6,q5,q2,o4,ie,q4,cm,o6,wax2,j7,wax0]
           ·linarith only[high.eq,q6,cm,q5,q2,o4,ie,q4,o6,wax2,j1,wax0]
           ·linarith only[t5,high.eq,f3,hg,o3,o2,t6,o4,q0,wax0]
           ·linarith only[q0,hg,high.eq,t6,o3,f6,o2,t5,wax0]
         ·linarith only[q5,high.eq,q8,q0,o5,t5,q1,o7,la,av,o6,wax2,wax0]
        ·linarith only[o2,high.eq,t6,f8,o3,t5,hg,q0,o4,wax0]
     ·linarith only[q0,q7,high.eq,o2,hg,j5,wax0]
    ·rcases h.vCases with q1|⟨q1,q7,j3,j5,j6,j9⟩
     ·linarith only[q0,high.eq,o1,cm,q1,q2,t5,av,ie,o6,wax2,t6,wax0]
     ·linarith only[high.eq,ie,av,o7,q2,q0,cm,uv,o6,wax2,q7,wax0]
   ·rcases h.vCases with q0|⟨q0,q9,j8,f2,f4,y2⟩
    ·rcases h.mains60 high with ⟨q1,q7⟩|⟨q1,q7,j3,j5⟩|⟨q1,q7,j3,j5⟩|⟨q1,q7,j3,j5,j6⟩|⟨q1,q7,j3,j5,j6⟩
     ·rcases h.cash67 with q3|⟨q3,g0⟩
      ·linarith only[q1,q3]
      ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
       ·rcases step53 k (53) with q4|q4
        ·rcases step53 e (0) with q8|q8
         ·linarith only[o3,q8,high.eq,q2,ie,q4,lm,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with q6|q6
          ·linarith only[hg,q6,o4,av,o3,lm,q1,q5,o2]
          ·linarith only[cm,high.w5,q6,q2,q8,um,wax1,wax2,q0,wax0]
        ·linarith only[q0,wax0,high.eq,o5,q1,o7,av,q4,q5,wax1,wax2,o1,hg]
       ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
        ·rcases step53 r (42) with q8|q8
         ·linarith only[ie,o9,hg,o3,lm,o4,q8]
         ·rcases h.uCases with q6|⟨q6,g1,f5,g2,g3⟩
          ·rcases step53 k (53) with j1|j1
           ·rcases step53 i (0) with j4|j4
            ·linarith only[high.eq,j4,j1,lm,q2,q4,q8,wax0]
            ·rcases step53 k (52) with j7|j7
             ·linarith only[j7,high.eq,ie,lm,q2,o4,o3,wax0]
             ·linarith only[ie,j4,wax0,cm,q8,q0,q2,j7,q6,wax1,wax2]
           ·linarith only[q8,o7,q4,wax0,q0,o5,o9,high.eq,j1,av,wax1,wax2]
          ·linarith only[hg,o4,q4,lm,o3,f5,o2]
        ·rcases h.uCases with q8|⟨q8,g4,g5,g6,g7⟩
         ·rcases step53 k (53) with q6|q6
          ·linarith only[cm,q8,ie,high.eq,q2,q4,q6,q0,wax1,wax2,lm,wax0]
          ·linarith only[o1,o7,wax0,q2,q0,q6,q8,wax1,wax2,q4,cm]
         ·rcases step53 k (53) with q6|q6
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j1|j1
           ·linarith only[ie,q4,lm,high.eq,q2,ay,j1,q6,o3,wax0]
           ·rcases step53 r (44) with j4|j4
            ·linarith only[ie,hg,lm,ya,j4,q4,j1,o3]
            ·linarith only[ie,cm,um,high.w5,q2,q6,j4,wax1,wax2,q0,wax0]
          ·linarith only[hg,o7,wax0,high.eq,o5,uv,q6,av,q8,wax1,wax2,o1]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
      ·rcases step53 r (42) with q5|q5
       ·linarith only[o3,o4,q7,q5,lm,hg,high.eq,o9]
       ·linarith only[high.eq,j3,q0,q5,cm,q2,q1,ut,wax1,wax2,q3,wax0]
      ·linarith only[q7,o1,q0,q3,q2,cm,high.eq,q1,ut,wax1,wax2,o7,wax0]
     ·rcases step53 k (53) with q3|q3
      ·linarith only[lm,q3,q2,o2,q7,q0,high.eq,wax0]
      ·linarith only[hg,j3,o2,o7,o5,q3,q0,q1,ut,wax1,wax2,high.eq,wax0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·linarith only[lm,o3,high.eq,ay,q7,ie,q3]
      ·rcases step53 k (53) with q5|q5
       ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
        ·linarith only[lm,o3,ya,o4,hg,q3,q4,o2]
        ·linarith only[ie,q0,q4,q5,q2,high.w5,q1,ut,wax1,wax2,cm,wax0]
       ·linarith only[q0,q5,q7,o7,o5,o1,hg,q1,ut,wax1,wax2,wax0,high.eq]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·linarith only[q7,ie,high.eq,o3,lm,ay,q3]
      ·rcases step53 k (53) with q5|q5
       ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
        ·linarith only[hg,q4,o4,o2,lm,q3,ya,o3]
        ·linarith only[cm,high.w5,q5,q2,ie,q4,q1,ut,wax1,wax2,q0,wax0]
       ·linarith only[high.eq,q5,ie,q0,wax0,o5,q7,q1,ut,wax1,wax2,o7,hg]
    ·rcases h.mains60 high with ⟨q1,q7⟩|⟨q1,q7,j3,j5⟩|⟨q1,q7,j3,j5⟩|⟨q1,q7,j3,j5,j6⟩|⟨q1,q7,j3,j5,j6⟩
     ·linarith only[q1,f4]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
      ·linarith only[q0,o4,q3,high.eq,hg,high.w2,q9,o2]
      ·linarith only[high.eq,av,q3,q2,o7,cm,ie,uv,wax1,wax2,q9,wax0]
     ·linarith only[o7,q0,j3,o2,high.w2,q9]
     ·linarith only[q0,high.w2,ie,q7,q9]
     ·linarith only[q7,ie,q0,high.w2,q9]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j8,f2⟩|⟨q0,q9,j8,f2⟩|⟨q0,q9,j8,f2,f4⟩|⟨q0,q9,j8,f2,f4⟩
     ·rcases h.cash67 with q1|⟨q1,q7⟩
      ·linarith only[q0,q1]
      ·rcases h.vCases with q3|⟨q3,g0,y3,y4,g8,y5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
        ·rcases step53 k (69) with q4|q4
         ·rcases step53 e (0) with q8|q8
          ·linarith only[o3,q8,high.eq,q2,ie,q4,lm,wax0]
          ·rcases splitGap53 h.q.hp (by decide) (21) with q6|q6
           ·linarith only[hg,q0,o4,av,lm,o3,q6,q5,o2]
           ·linarith only[cm,um,high.w5,q2,q8,q6,o6,y7,q3,wax0]
         ·linarith only[q0,eq7,high.eq,o5,uv,o7,av,q4,q5,o6,y7,o1,hg]
        ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
         ·rcases step53 r (42) with q8|q8
          ·linarith only[ie,hg,o9,o3,o4,lm,q8]
          ·rcases h.uCases with q6|⟨q6,g1,f5,g2,g3⟩
           ·rcases step53 k (69) with j1|j1
            ·rcases step53 i (0) with j4|j4
             ·linarith only[high.eq,j4,j1,q4,q2,q8,lm,wax0]
             ·rcases step53 k (68) with j7|j7
              ·linarith only[j7,high.eq,ie,o4,q2,lm,o3,wax0]
              ·linarith only[ie,q2,eq7,cm,q8,q3,j4,j7,q6,o6,y7]
            ·linarith only[q8,o7,q4,eq7,q3,o5,o9,high.eq,j1,av,o6,y7]
           ·linarith only[hg,o4,q4,lm,o3,f5,o2]
         ·rcases h.uCases with q8|⟨q8,g4,g5,g6,g7⟩
          ·rcases step53 k (69) with q6|q6
           ·linarith only[cm,high.eq,ie,q2,q4,q6,q3,q8,o6,y7,lm,wax0]
           ·linarith only[o1,o7,eq7,q2,q3,q6,q8,o6,y7,q4,cm]
          ·rcases step53 k (69) with q6|q6
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j1|j1
            ·linarith only[ie,high.eq,q4,ay,lm,q2,j1,q6,o3,wax0]
            ·rcases step53 r (44) with j4|j4
             ·linarith only[ie,lm,hg,j4,j1,q4,o3,ya]
             ·linarith only[ie,cm,high.w5,q6,q2,j4,q3,um,o6,y7,wax0]
           ·linarith only[hg,o7,eq7,high.eq,o5,uv,q6,av,q8,o6,y7,o1]
       ·linarith only[g8,q0]
     ·rcases h.vCases with q1|⟨q1,q7,j3,j5,j6,j9⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
       ·rcases step53 r (42) with q5|q5
        ·linarith only[lm,o4,q9,q5,o3,hg,high.eq,o9]
        ·linarith only[q1,high.eq,q5,j8,q2,cm,q0,ut,o6,y7,q3,wax0]
       ·linarith only[q9,q1,o7,o1,q2,cm,high.eq,q0,ut,o6,y7,q3,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
       ·linarith only[high.eq,o4,q7,q1,hg,high.w2,q3,o2]
       ·linarith only[o7,ie,av,q2,cm,high.eq,q3,uv,o6,y7,q7,wax0]
     ·rcases h.vCases with q1|⟨q1,q7,j3,j5,j6,j9⟩
      ·rcases step53 k (69) with q3|q3
       ·linarith only[lm,q1,q2,o2,q9,q3,high.eq,wax0]
       ·linarith only[high.eq,j8,o2,hg,o5,q3,q1,q0,ut,o6,y7,o7,eq7]
      ·linarith only[o7,j8,high.w2,o2,q1,q7]
     ·rcases h.vCases with q1|⟨q1,q7,j3,j5,j6,j9⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
       ·linarith only[o3,high.eq,lm,q9,ie,ay,q3]
       ·rcases step53 k (69) with q5|q5
        ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
         ·linarith only[o3,hg,ya,lm,o4,q3,q4,o2]
         ·linarith only[q4,cm,ie,high.w5,q2,q1,q5,q0,ut,o6,y7,wax0]
        ·linarith only[o1,hg,q9,q1,o7,o5,high.eq,q5,q0,ut,o6,y7,eq7]
      ·linarith only[q1,high.w2,q9,ie,q7]
     ·rcases h.vCases with q1|⟨q1,q7,j3,j5,j6,j9⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
       ·linarith only[q9,ay,high.eq,o3,lm,ie,q3]
       ·rcases step53 k (69) with q5|q5
        ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
         ·linarith only[q3,hg,o4,lm,q4,o3,ya,o2]
         ·linarith only[q5,high.w5,q1,q4,q2,cm,q0,ut,o6,y7,ie,wax0]
        ·linarith only[q5,high.eq,ie,q9,eq7,o5,q1,q0,ut,o6,y7,o7,hg]
      ·linarith only[q9,q1,high.w2,ie,q7]
    ·linarith only[ge8,o2,o7,ie,q2,cm,high.w2,high.w5,o6,wax1,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q2 with q0|⟨q0,q9⟩|q0
   ·linarith only[av,high.eq,o4,f0,q0,t5,ie,t6,un,o6,y,q2]
   ·linarith only[t6,av,f0,high.eq,o4,t5,q2,ie,un,q9,y,q0]
   ·linarith only[q0,o7,o2,f0,ie,q2,high.w2,high.w5,o6,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q2 with q0|⟨q0,q9,j8⟩|q0
   ·linarith only[av,f0,o4,q0,high.eq,t5,ie,t6,un,o6,y,q2]
   ·rcases h.vCases with q1|⟨q1,q7,j3,j5,j6,j9⟩
    ·linarith only[q2,lm,q1,o9,high.eq,ie,t6,q0,cm,av,q9,y,t5]
    ·linarith only[q2,o7,uv,high.eq,high.w2,ie,cm,q1,q9,y,q7,q0]
   ·linarith only[q0,q2,o7,o2,ie,cm,high.w2,high.w5,o6,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,o4,high.w2,f0,t5,ie,t6,un,o6,y,cm]

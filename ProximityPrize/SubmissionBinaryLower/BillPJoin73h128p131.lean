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
theorem BillPJoin73h128p131:Rules53 .p 128 ⟨8192,8192,-19584,4808,4984,-9792,-3384,0,656,19584,0,0,-2226,0,45,268,207⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.q.hc;have y9:=h.q.hL;have o0:=h.q.hi;have o3:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q5,q6,q9,f2⟩|⟨q5,q6,q9,f2,f7⟩|⟨q5,q6⟩|⟨q5,q6,q9⟩|⟨q5,q6⟩|⟨q5,q6,q9⟩|⟨q5,q6,q9⟩|⟨q5,q6⟩
  ·linarith only[y8,un,ezr,erz,q5,q6,q9,f2]
  ·linarith only[y8,un,ezr,erz,q5,q6,q9,f7]
  ·linarith only[y8,y9,o3,un,ezr,erz,q5,q6]
  ·linarith only[y8,y9,o3,h.q.he.1,o0,h.oddLimit,yn,ez,ezr,erz,q5,q9]
  ·linarith only[y8,y9,o3,h.q.he.1,o0,h.oddLimit,yn,ez,ezr,erz,q5,q6]
  ·linarith only[y8,y9,h.q.he.2,o0,h.b0,h.so,uv,ez,kwz,q5,q6,q9]
  ·linarith only[y8,y9,o3,h.q.he.2,o0,h.b0,h.so,uv,ez,kwz,q5,q9]
  ·linarith only[y8,y9,o3,h.q.he.2,o0,h.b0,h.so,uv,ez,kwz,q5,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.q.he.1;have y8:=h.q.hc;have o0:=h.q.hi;have o3:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q5,q6⟩|⟨q5,q6,q9⟩|⟨q5,q6,q9⟩|⟨q5,q6⟩
  ·linarith only[y8,h.q.hL,o3,y3,o0,h.b0,h.so,uv,uk,hg,ie,gr,q6]
  ·linarith only[y8,h.q.hL,o3,y3,o0,h.q.hv.2,h.b0,h.so,um,hg,gr,q6,q9]
  ·rcases hf with q0|q0
   ·linarith only[y8,o3,y3,o0,h.b0,h.so,uv,hg,ie,q5,q6,q9,q0]
   ·linarith only[y8,o3,y3,o0,h.q.ha,h.b0,h.so,av,ie,her,q5,q6,q9,q0]
  ·linarith only[y8,h.q.hL,o3,y3,o0,h.b0,un,uv,ef,gr,hw,q5,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.q.he.1;have y8:=h.q.hc;have o0:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q1|q1
  ·specialize eqn q1
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[y8,y3,o0,h.q.ha,h.b0,h.so,av,hg,ie,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[y8,y3,o0,h.q.hv.2,h.q.hs,uv,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[y8,y3,o0,h.q.ha,h.b0,h.so,av,hg,ie,hs,xmu,wax0,wax1,wax3,q0]
    ·linarith only[y8,y3,o0,h.b0,h.so,uv,hg,ie,hs,xmu,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[y8,y3,o0,h.q.ha,h.b0,h.so,av,hg,ie,hs,lmu,xmu,wax0,wax3,q0]
    ·linarith only[y8,h.q.he.2,o0,h.q.hK,um,hg,ie,hs,lmu,xmu,wax0,wax3,q0]
   ·linarith only[y3,o0,h.b0,h.so,ur,cm,ie,hs,rv,q1,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[h.q.hX,h.q.he.2,o0,h.q.ha,h.q.hs,av,cm,ie,hs,hL,xmu,q1,y,q0]
   ·linarith only[y3,o0,h.b0,h.so,h.limit,h.oddLimit,av,yn,cm,ie,hs,lmu,xmu,q1,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.q.he.1;have y4:=h.q.he.2;have y5:=h.q.hv.1;have y6:=h.q.hv.2;have y8:=h.q.hc;have y9:=h.q.hL;have o0:=h.q.hi;have o2:=h.q.ha;have o3:=h.q.hX;have o8:=h.b0;have o9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
  ·specialize one q1
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[y4,y5,o2,h.q.hs,hg,ie,hw,high.eq,wax0]
   ·linarith only[y8,y9,y3,o2,o8,o9,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[y8,o3,y5,o2,o8,o9,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (57) with q0|q0
    ·linarith only[y8,y9,o3,y5,y6,o2,o8,o9,av,hg,high.eq,wax0,wax1,q0]
    ·linarith only[y9,o3,y3,o0,o8,o9,av,cm,ie,high.eq,q1,wax0,wax1,q0]
   ·rcases step53 r (102) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (50) with q3|q3
     ·linarith only[y4,y5,o2,o8,o9,hg,ie,high.eq,wax0,q3]
     ·linarith only[y5,o2,o8,o9,hg,ie,high.eq,wax0,q0,q3]
    ·rcases h.uCases with q3|⟨q3,j2,j4,j8,j7⟩
     ·rcases splitGap53 h.q.hp (by decide) (51) with q4|q4
      ·rcases h.vCases with q2|⟨q2,j9,f3,f4,f8,f9⟩
       ·linarith only[o8,o9,cm,q1,wax0,wax1,wax2,wax3,q0,q3,q4,q2]
       ·linarith only[y4,hg,high.eq,wax0,q4,j9,f4]
      ·rcases step53 k (77) with q2|q2
       ·linarith only[y5,o8,o9,cm,ie,q1,wax0,wax1,wax2,wax3,q3,q4,q2]
       ·rcases h.vCases with q7|⟨q7,f5,g0,f6,g1,g4⟩
        ·linarith only[o0,cm,ie,q1,wax0,wax1,wax2,wax3,q3,q4,q2,q7]
        ·linarith only[y4,o0,uv,cm,ie,high.eq,q1,wax1,wax2,wax3,q4,f5,f6]
     ·rcases step53 k (77) with q4|q4
      ·rcases step53 e (0) with q2|q2
       ·linarith only[y5,o8,o9,hg,ie,high.eq,wax0,j4,q4,q2]
       ·linarith only[y8,y6,o8,o9,av,hg,high.eq,wax0,wax1,wax2,wax3,j4,q4,q2]
      ·rcases h.fix with q2|⟨q2,j9,f3⟩
       ·linarith only[j2,q2]
       ·rcases step53 r (104) with q7|q7
        ·linarith only[y8,y3,o0,av,hg,high.eq,wax0,wax1,wax2,wax3,q3,q4,q7]
        ·linarith only[o0,uv,cm,ie,q1,wax0,wax1,wax2,wax3,q3,q4,q7]
   ·rcases step53 r (89) with q0|q0
    ·linarith only[y8,y9,y5,o2,o8,o9,av,hg,ie,high.eq,wax0,wax1,wax2,q0]
    ·rcases h.uCases with q3|⟨q3,j2,j4,j8,j7⟩
     ·rcases step53 k (83) with q4|q4
      ·rcases step53 e (0) with q2|q2
       ·linarith only[y5,o8,o9,ie,wax0,q0,q4,q2]
       ·linarith only[y9,y6,o8,o9,av,cm,la,high.eq,wax0,wax1,wax2,q0,q4,q2]
      ·rcases h.vCases with q2|⟨q2,j9,f3,f4,f8,f9⟩
       ·linarith only[y8,y9,o0,un,av,cm,ie,high.eq,wax0,wax1,wax2,q4,q2]
       ·linarith only[y8,y9,o0,o8,o9,un,av,hg,ie,high.eq,wax0,wax1,wax2,q2]
     ·rcases step53 r (91) with q4|q4
      ·linarith only[y8,y9,y5,o8,o9,av,hg,ie,high.eq,wax0,wax1,wax2,q3,q4]
      ·linarith only[y9,y3,o0,o8,o9,uv,cm,ie,q1,wax0,wax1,wax2,q4]
   ·linarith only[o3,y4,o0,o2,av,cm,ie,lm,high.eq,q1,wax0,wax1,wax2]
   ·rcases se q1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j5,f0⟩|⟨q0,q8,j5,f0⟩|⟨q0,q8,j5,f0,g2⟩|⟨q0,q8,j5,f0,g2⟩
     ·rcases h.vCases with q3|⟨q3,j2,j4,j8,j7,f1⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·rcases splitGap53 h.q.hp (by decide) (43) with q2|q2
        ·linarith only[y8,y9,o3,y4,uv,av,ie,high.eq,high.w5,wax0,wax1,q0,q4,q2]
        ·rcases step53 k (138) with q7|q7
         ·linarith only[y9,o3,y3,um,cm,ie,lm,high.eq,q1,wax0,wax1,q2,q7]
         ·linarith only[y9,o3,y3,o0,uv,cm,q1,wax1,eq7,q3,q2,q7]
       ·rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
        ·linarith only[y8,y9,o3,y3,y5,y6,o2,av,lm,high.w2,wax0,wax1,q2]
        ·rcases h.uCases with q7|⟨q7,f5,g0,f6,g1⟩
         ·rcases step53 T (96) with j3|j3
          ·rcases step53 k (138) with j0|j0
           ·linarith only[y9,o3,y3,cm,ie,lm,high.eq,q1,wax0,wax1,q2,q7,j0]
           ·linarith only[y9,o3,o0,cm,ie,q1,wax1,eq7,q3,q2,q7,j0]
          ·rcases step53 k (138) with j0|j0
           ·linarith only[y9,o3,y3,cm,ie,lm,high.eq,q1,wax0,wax1,q2,q7,j0]
           ·linarith only[y9,o3,o0,cm,ie,q1,wax1,eq7,q3,q2,q7,j0]
         ·rcases splitGap53 h.q.hp (by decide) (43) with j3|j3
          ·linarith only[y8,y9,o3,y4,uv,av,ie,high.eq,high.w5,wax0,wax1,q7,j3]
          ·rcases splitGap53 h.modT (by decide) (23) with j0|j0
           ·rcases step53 k (138) with j6|j6
            ·linarith only[y4,y5,ie,high.w5,q1,wax0,j3,j6]
            ·linarith only[y9,o3,y3,o0,uv,cm,q1,wax1,eq7,q3,j3,j6]
           ·rcases step53 k (138) with j6|j6
            ·linarith only[y9,o3,y3,um,cm,ie,lm,high.eq,q1,wax0,wax1,j3,j6]
            ·linarith only[y9,o3,y3,o0,uv,cm,q1,wax1,eq7,q3,j3,j6]
      ·linarith only[q0,j7]
     ·rcases splitGap53 h.q.hp (by decide) (42) with q3|q3
      ·linarith only[y8,y9,o3,y4,y6,o2,av,hg,lm,high.eq,wax0,wax1,q3]
      ·rcases h.vCases with q4|⟨q4,g3,g5,g6,g7,g8⟩
       ·linarith only[y9,o3,o0,ut,cm,ie,high.eq,q1,wax0,wax1,q0,q8,q3,q4]
       ·linarith only[y9,o3,o0,av,cm,ie,high.eq,high.w2,q1,wax0,wax1,q4,g3]
     ·rcases h.vCases with q3|⟨q3,j2,j4,j8,j7,f1⟩
      ·linarith only[y9,o3,o0,av,cm,lm,high.eq,high.w2,q1,wax0,wax1,q8,q3]
      ·linarith only[y9,o3,o0,av,cm,high.eq,high.w2,q1,wax0,wax1,j5,q3,j2]
     ·rcases h.vCases with q3|⟨q3,j2,j4,j8,j7,f1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
       ·linarith only[y5,ay,ie,lm,high.eq,q8,q4]
       ·rcases step53 k (138) with q2|q2
        ·linarith only[y9,o3,y4,ut,ya,cm,ie,lm,high.eq,q1,wax0,wax1,q0,q4,q2]
        ·linarith only[y8,y9,o3,y3,o0,ut,hg,high.eq,wax1,eq7,q0,q8,q3,q2]
      ·linarith only[y3,ie,j5,q3]
     ·rcases h.vCases with q3|⟨q3,j2,j4,j8,j7,f1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
       ·linarith only[y9,o3,y3,ut,ay,cm,ie,lm,high.eq,q1,wax0,wax1,q0,q8,q4]
       ·rcases step53 k (138) with q2|q2
        ·linarith only[y9,o3,y3,um,ya,cm,ie,lm,high.w5,q1,wax0,wax1,q4,q2]
        ·linarith only[y8,y9,o3,y3,o0,ut,hg,high.eq,wax1,eq7,q0,q8,q3,q2]
      ·linarith only[ie,high.w2,q8,q3,j2]
    ·linarith only[y9,o3,y3,o0,y6,h.limit,av,cm,high.w2,high.w5,q1,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q1 with q0|⟨q0,q8⟩|q0
   ·linarith only[y9,o3,y3,o0,o2,o8,o9,av,ie,high.eq,q1,j1,y,q0]
   ·linarith only[o3,y3,o0,o2,o8,o9,av,ie,high.eq,q1,j1,y,q0,q8]
   ·linarith only[y9,o3,y3,o0,y6,o2,um,high.eq,high.w5,q1,j1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q1 with q0|⟨q0,q8,j5⟩|q0
   ·linarith only[y9,o3,y3,o0,o2,o8,o9,av,ie,high.eq,q1,j1,y,q0]
   ·linarith only[y3,o0,o2,o8,o9,av,cm,ie,high.eq,high.w2,y,q0,q8,j5]
   ·linarith only[y9,o3,y3,o0,y6,o2,um,high.eq,high.w5,q1,j1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y9,o3,y3,o0,o2,o8,o9,av,cm,ie,high.eq,high.w2,j1,y]

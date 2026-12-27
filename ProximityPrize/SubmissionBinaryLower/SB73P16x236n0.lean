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
theorem SB73P16x236n0:Rules53 .p 16 ⟨17138279413758080,17138279413758080,-34966907842649888,8836134430600312,9516582896591376,-18352717327191688,-6563618171424280,0,1917646124325648,19567155240625296,0,0,-4374920401854298,0,222610341632581,488367496711020,336562757531819⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o0:=h.q.hv.1;have o2:=h.q.hc;have o3:=h.q.hL;have o4:=h.q.hi;have o7:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q9,q8,j2,g2⟩|⟨q9,q8,j2,g2,g9⟩|⟨q9,q8⟩|⟨q9,q8,j2⟩|⟨q9,q8⟩|⟨q9,q8,j2⟩|⟨q9,q8,j2⟩|⟨q9,q8⟩
  ·linarith only[o4,q9,re,erz,ezr,o2,un,q8,j2,g2]
  ·linarith only[o4,q9,re,erz,ezr,o2,un,q8,j2,g9]
  ·linarith only[o0,erz,ezr,o2,o4,un,o3,o7,q8,q9]
  ·linarith only[o0,erz,ezr,o2,o4,un,o3,o7,j2,q9]
  ·linarith only[o4,o0,erz,o2,ezr,un,o3,o7,q8,q9]
  ·rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
   ·linarith only[o0,ez,kwz,q0,q9]
   ·linarith only[h.so,kz,q0,ez,o2,h.b0,o4,o3,q8,j2,uv,q9]
  ·linarith only[h.so,kz,kwz,ez,o2,h.b0,o4,uk,o3,o7,j2,q9]
  ·rcases splitGap53 h.q.hp (by decide) (3) with q0|q0
   ·linarith only[q0,o0,kwz,ez,q9]
   ·linarith only[h.so,kz,q0,ez,o2,h.b0,o4,o3,o7,q8,uv,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.q.hv.2;have o3:=h.q.hL;have o4:=h.q.hi;have o7:=h.q.hX;have t2:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q9,q8⟩|⟨q9,q8,j2⟩|⟨q9,q8,j2⟩|⟨q9,q8⟩
  ·linarith only[h.q.he.2,t2,q9,ie,her,gr,o4,h.so,uv,o3,o7,q8,cm]
  ·rcases hf with q0|q0
   ·linarith only[h.so,q8,ie,o4,o1,h.q.hc,t2,q0,uv,o3,o7,j2,hg]
   ·linarith only[h.so,q8,ie,o1,h.q.hc,t2,av,q0,un,o3,o7,j2,hg]
  ·rcases hf with q0|q0
   ·linarith only[h.so,q0,ie,o4,h.q.hc,t2,hg,o1,uv,q8,o7,j2,q9]
   ·rcases step53 r (17) with q1|q1
    ·rcases h.vCases with q2|⟨q2,f2,g3,g4,y0,y2⟩
     ·linarith only[q0,her,h.q.ha,o4,h.so,t2,q9,cm,h.q.he.1,av,q8,o7,j2,q2]
     ·linarith only[g4,q0,f2,q9,hg,q1]
    ·linarith only[cm,ie,o4,q1,h.so,t2,av,h.q.he.2,q0,un,q8,o7,j2,q9]
  ·rcases hf with q0|q0
   ·linarith only[h.so,q0,ie,o4,h.q.hc,t2,hg,o1,uv,o3,o7,q8,ef]
   ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
    ·linarith only[q9,h.q.he.2,ie,cm,o4,hw,her,q1,uv,o3,o7,q8]
    ·linarith only[ef,o1,q7,q0,hw,t2,ie,q1,o4,un,o3,o7,q8,av]
    ·linarith only[q1,q7,o1,hw,ef,t2,ie,q0,o4,un,o3,o7,q8,av]
    ·linarith only[q0,hw,o1,o4,q7,ef,t2,av,ie,un,o3,o7,q8,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.q.hv.2;have o2:=h.q.hc;have o4:=h.q.hi;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q3|q3
  ·specialize eqn q3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[hk,o1,t3,q0,o2,t2,ie,av,un,wax0,hX,wax1,lmu,hg]
    ·linarith only[t3,hk,o1,o4,q0,o2,t2,ie,uv,wax0,hX,wax1,lmu,hg]
   ·rcases nu with q0|q0
    ·linarith only[hk,o1,t3,wax3,o2,t2,ie,av,un,hg,wax0,q0,xmu,wax1]
    ·linarith only[t3,hk,o1,o4,wax3,o2,t2,ie,uv,hg,wax0,q0,xmu,wax1]
   ·rcases nu with q0|q0
    ·linarith only[hk,o1,t3,wax0,o2,t2,ie,av,un,hg,q0,xmu,lmu,wax3]
    ·linarith only[t3,hk,o1,o4,wax0,o2,t2,ie,uv,hg,q0,xmu,lmu,wax3]
   ·linarith only[ur,hk,t2,rv,ie,q3,o4,t3,wax1,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[hk,o1,t3,q0,av,t2,ie,cm,un,y,hX,xmu,lmu,q3]
   ·linarith only[t3,hk,o4,q0,ie,t2,cm,uv,y,rv,xmu,lmu,ur,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.q.he.1;have y9:=h.q.he.2;have o0:=h.q.hv.1;have o1:=h.q.hv.2;have o2:=h.q.hc;have o3:=h.q.hL;have o4:=h.q.hi;have o6:=h.q.ha;have o7:=h.q.hX;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q3|⟨q3,f1⟩|⟨q3,f1⟩|⟨q3,f1⟩
  ·specialize one q3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[hw,high.eq,o1,o6,t2,o0,t3,wax0,hg]
   ·linarith only[o0,high.eq,o1,hw,o6,wax0,t2,t3,hg]
   ·rcases h.vCases with q0|⟨q0,j6,f3,f6,g5,g6⟩
    ·rcases step53 r (15) with q1|q1
     ·linarith only[t3,high.eq,t2,o6,o0,hg,q1,o1,wax0]
     ·linarith only[t2,t3,av,cm,q1,q3,ie,o1,hw,wax1,o7,wax2,high.eq,wax0]
    ·linarith only[f6,high.eq,j6,hg,hw,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
    ·rcases h.vCases with q1|⟨q1,q7,j3,j4,j5,f4⟩
     ·rcases splitGap53 h.q.hp (by decide) (6) with q2|q2
      ·linarith only[q2,high.eq,t3,o0,o6,o1,hg,wax0,t2,y9]
      ·rcases step53 k (8) with q4|q4
       ·rcases h.uCases with q5|⟨q5,f7,j7,f8,f9⟩
        ·linarith only[q4,o0,q2,t3,q3,t2,cm,ie,q5,o3,o7,wax1,wax0]
        ·linarith only[o0,high.eq,hg,j7,q0,y9,wax0,t3,o1,t2]
       ·rcases step53 r (14) with q5|q5
        ·linarith only[high.eq,q4,o6,q5,hg,wax0]
        ·rcases h.uCases with q6|⟨q6,j8,j9,f5,g7⟩
         ·linarith only[o4,q0,q6,q5,q3,t2,q1,t3,cm,o3,o7,wax1,wax0]
         ·linarith only[q0,wax0,q4,j9,hg,high.eq,y9]
     ·linarith only[q0,high.eq,q7,y9,wax0,hg,j4]
    ·linarith only[ie,q3,y9,o4,t3,t2,q0,cm,uv,o3,o7,wax1,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (6) with q0|q0
    ·rcases h.vCases with q1|⟨q1,q7,j3,j4,j5,f4⟩
     ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
      ·linarith only[high.eq,q2,o0,o6,t3,y9,o1,hg,t2,wax0]
      ·rcases step53 r (12) with q4|q4
       ·linarith only[q2,high.eq,o0,o6,hg,q4,t2,t3,ie,wax0]
       ·rcases h.uCases with q5|⟨q5,f7,j7,f8,f9⟩
        ·rcases step53 k (9) with q6|q6
         ·rcases step53 i (0) with j0|j0
          ·linarith only[j0,o0,t3,q6,q4,t2,wax0]
          ·rcases h.highCash64 high with ⟨j1,g0⟩|j1|⟨j1,g0,g8,y1⟩|⟨j1,g0,g8,y1⟩
           ·rcases splitGap53 h.modT (by decide) (0) with f0|f0
            ·linarith only[f0,q5,j1]
            ·rcases step53 k (8) with g1|g1
             ·linarith only[t3,o1,q4,o0,g1,t2,wax0]
             ·linarith only[j0,q4,q3,o1,ie,q5,cm,wax1,wax2,wax3,g1,wax0]
           ·linarith only[o1,j0,q5,cm,q4,q3,ie,high.eq,wax1,wax2,wax3,j1,wax0]
           ·linarith only[t2,y9,o0,g0,hg,wax0,high.eq,o1,q0,t3]
           ·linarith only[q0,y9,wax0,t3,g8,t2,high.eq,hg,o0]
         ·linarith only[q0,la,av,q4,t2,o2,q1,q6,o4,high.eq,wax1,wax2,wax3,wax0]
        ·linarith only[y9,t3,wax0,j7,t2,o0,hg,q0,high.eq,o1]
     ·linarith only[high.eq,q0,q7,y9,j4,hg,wax0]
    ·rcases h.vCases with q1|⟨q1,q7,j3,j4,j5,f4⟩
     ·rcases h.uCases with q2|⟨q2,f2,g3,g4,y0⟩
      ·linarith only[cm,y8,q0,q3,o4,q1,t2,q2,wax1,wax2,wax3,t3,wax0]
      ·linarith only[t3,q0,high.eq,g3,o2,t2,hg,ie,um,wax1,wax2,wax3,q1,wax0]
     ·linarith only[av,ie,high.eq,cm,o4,q3,wax0,q1,wax1,wax2,wax3,q7,q0]
   ·rcases step53 r (12) with q0|q0
    ·rcases h.vCases with q1|⟨q1,q7,j3,j4,j5,f4⟩
     ·rcases step53 r (10) with q2|q2
      ·linarith only[q2,o1,o6,high.eq,t3,t2,hg,o0,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q4|q4
       ·rcases h.uCases with q5|⟨q5,f7,j7,f8,f9⟩
        ·rcases step53 k (9) with q6|q6
         ·linarith only[o1,q2,o0,t2,t3,q6,wax0]
         ·rcases step53 i (0) with j0|j0
          ·linarith only[q4,high.eq,la,y9,t2,o0,o6,j0,hg,wax0]
          ·linarith only[high.eq,ie,q2,av,q3,o1,q6,j0,cm,o3,wax1,wax2,wax0]
        ·linarith only[y9,high.eq,o1,t3,t2,o0,j7,hg,q4,wax0]
       ·rcases h.uCases with q5|⟨q5,f7,j7,f8,f9⟩
        ·rcases h.highCash64 high with ⟨q6,j8⟩|q6|⟨q6,j8,j9,f5⟩|⟨q6,j8,j9,f5⟩
         ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
          ·linarith only[j0,q5,q6]
          ·rcases step53 k (10) with j1|j1
           ·linarith only[t2,q4,ie,o0,j1,t3,q0,wax0]
           ·linarith only[q1,cm,y8,q4,q3,q5,j1,o4,o3,wax1,wax2,wax0]
         ·linarith only[q4,high.eq,q5,y8,o4,q3,q1,cm,o3,wax1,wax2,q6,wax0]
         ·linarith only[o0,high.eq,t3,j8,q4,q0,t2,ie,hg,wax0]
         ·linarith only[t3,high.eq,wax0,q4,t2,j9,o0,hg,q0]
        ·linarith only[q0,high.eq,t3,j7,o0,t2,q4,hg,ie,wax0]
     ·linarith only[q0,q7,high.eq,hg,j4,wax0]
    ·rcases h.vCases with q1|⟨q1,q7,j3,j4,j5,f4⟩
     ·linarith only[ie,q0,o4,q3,t2,av,q1,cm,high.eq,o3,wax1,wax2,t3,wax0]
     ·linarith only[ie,q0,o4,uv,q3,q1,cm,high.eq,o3,wax1,wax2,q7,wax0]
   ·rcases h.vCases with q0|⟨q0,j6,f3,f6,g5,g6⟩
    ·rcases h.mains60 high with ⟨q1,q7⟩|⟨q1,q7,j3,j4⟩|⟨q1,q7,j3,j4⟩|⟨q1,q7,j3,j4,j5⟩|⟨q1,q7,j3,j4,j5⟩
     ·rcases h.cash67 with q2|⟨q2,f2⟩
      ·linarith only[q1,q2]
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·rcases step53 k (13) with q5|q5
        ·rcases step53 e (0) with q6|q6
         ·linarith only[o0,q5,ie,high.eq,q3,q6,lm,wax0]
         ·linarith only[high.eq,q1,cm,lm,av,q3,uv,q4,q6,wax1,o7,wax2,q5,wax0]
        ·linarith only[high.eq,av,y8,o2,wax0,q1,o4,q4,q5,wax1,o7,wax2,cm,q0]
       ·rcases splitGap53 h.q.hp (by decide) (5) with q5|q5
        ·rcases step53 r (10) with q6|q6
         ·linarith only[ie,q6,hg,o0,lm,o6,o1]
         ·linarith only[high.eq,cm,q6,lm,q3,q0,o4,av,q5,wax1,o7,wax2,wax0]
        ·rcases h.uCases with q6|⟨q6,j8,j9,f5,g7⟩
         ·rcases step53 k (13) with j0|j0
          ·linarith only[j0,high.w5,q6,high.eq,q3,ie,q5,cm,wax1,o7,wax2,lm,wax0]
          ·linarith only[cm,q5,o4,q3,q6,q0,y8,wax1,o7,wax2,j0,wax0]
         ·rcases step53 T (18) with j0|j0
          ·rcases step53 k (13) with j1|j1
           ·linarith only[q5,high.eq,ie,j1,lm,q3,uv,q6,wax1,o7,wax2,cm,wax0]
           ·linarith only[high.eq,av,y8,j1,o2,uv,wax0,o4,wax1,o7,wax2,q6,cm]
          ·rcases step53 k (13) with j1|j1
           ·linarith only[q6,uv,q5,lm,q3,ie,cm,high.eq,wax1,o7,wax2,j1,wax0]
           ·linarith only[cm,q0,y8,av,o2,q6,wax0,high.eq,wax1,o7,wax2,j1,o4]
     ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
      ·rcases step53 r (10) with q4|q4
       ·linarith only[o0,q7,o1,q4,o6,high.eq,hg,lm]
       ·linarith only[high.eq,q2,q0,q4,q3,cm,j3,o4,q1,ut,wax1,o7,wax2,wax0]
      ·linarith only[high.eq,q7,q0,q2,q3,cm,y8,o4,q1,ut,wax1,o7,wax2,wax0]
     ·rcases step53 k (13) with q2|q2
      ·linarith only[q2,y9,q0,lm,q3,high.eq,q7,wax0]
      ·linarith only[q2,cm,high.eq,o6,o2,q0,j3,q1,ut,wax1,o7,wax2,o4,wax0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
      ·linarith only[o0,lm,ay,ie,high.eq,q7,q2]
      ·rcases step53 k (13) with q4|q4
       ·linarith only[q2,lm,cm,q0,ie,high.eq,q3,ya,q1,ut,wax1,o7,wax2,q4,wax0]
       ·linarith only[q4,hg,q0,wax0,o4,o2,y8,q7,q1,ut,wax1,o7,wax2,high.eq]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
      ·linarith only[o0,high.eq,ay,lm,ie,q7,q2]
      ·rcases step53 k (13) with q4|q4
       ·linarith only[high.eq,cm,q0,ie,lm,q3,q2,q4,q1,ut,wax1,o7,wax2,ya,wax0]
       ·linarith only[q4,hg,ie,q7,high.eq,o2,q0,q1,ut,wax1,o7,wax2,o4,wax0]
    ·linarith only[q0,o4,high.eq,q3,ie,cm,high.w2,uv,wax1,o7,wax2,j6,wax0]
   ·rcases se q3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q0|⟨q0,j6,f3,f6,g5,g6⟩
     ·rcases h.mains60 high with ⟨q1,q7⟩|⟨q1,q7,j3,j4⟩|⟨q1,q7,j3,j4⟩|⟨q1,q7,j3,j4,j5⟩|⟨q1,q7,j3,j4,j5⟩
      ·rcases h.cash67 with q2|⟨q2,f2⟩
       ·linarith only[q2,q1]
       ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
        ·rcases step53 k (17) with q5|q5
         ·rcases step53 e (0) with q6|q6
          ·linarith only[o0,q5,high.eq,q3,ie,q6,lm,wax0]
          ·linarith only[high.eq,cm,q5,lm,q3,q6,av,q1,q4,o3,o7,wax1,uv,wax0]
         ·linarith only[q0,eq7,high.eq,o2,q1,o4,av,q4,q5,o3,o7,wax1,y8,cm]
        ·rcases splitGap53 h.q.hp (by decide) (5) with q5|q5
         ·rcases step53 r (10) with q6|q6
          ·linarith only[ie,o0,o6,hg,o1,lm,q6]
          ·linarith only[high.eq,q0,q6,q5,lm,q3,o4,av,cm,o3,o7,wax1,wax0]
         ·rcases h.uCases with q6|⟨q6,j8,j9,f5,g7⟩
          ·rcases step53 k (17) with j0|j0
           ·linarith only[q6,j0,ie,high.eq,q3,q5,q0,cm,o3,o7,wax1,lm,wax0]
           ·linarith only[j0,eq7,q5,q3,y8,o4,q6,o3,o7,wax1,q0,cm]
          ·rcases step53 k (17) with j0|j0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j1|j1
            ·linarith only[ie,j0,ay,q5,high.eq,q3,o0,lm,j1,wax0]
            ·rcases step53 r (12) with f0|f0
             ·linarith only[q5,ya,ie,lm,o0,hg,j1,f0]
             ·linarith only[ie,f0,j0,high.w5,cm,q3,q0,um,o3,o7,wax1,wax0]
           ·linarith only[j0,y8,eq7,high.eq,o2,uv,o4,q6,o3,o7,wax1,av,cm]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
       ·rcases step53 r (10) with q4|q4
        ·linarith only[o0,o1,q4,lm,q7,hg,high.eq,o6]
        ·linarith only[q0,j3,high.eq,q4,cm,q3,o4,q1,ut,o3,o7,wax1,q2,wax0]
       ·linarith only[q0,y8,high.eq,q2,q3,cm,o4,q1,ut,o3,o7,wax1,q7,wax0]
      ·rcases step53 k (17) with q2|q2
       ·linarith only[q2,q0,q3,y9,q7,lm,high.eq,wax0]
       ·linarith only[q2,hg,j3,y9,o4,o2,q0,q1,ut,o3,o7,wax1,high.eq,eq7]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
       ·linarith only[o0,q7,high.eq,ay,ie,lm,q2]
       ·rcases step53 k (17) with q4|q4
        ·rcases splitGap53 h.q.hp (by decide) (5) with q5|q5
         ·linarith only[o0,q2,hg,y9,lm,ya,q5,o1]
         ·linarith only[lm,ie,q5,high.eq,q4,q3,high.w5,q1,ut,o3,o7,wax1,cm,wax0]
        ·linarith only[q4,y8,eq7,o4,o2,q0,hg,q1,ut,o3,o7,wax1,high.eq,q7]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
       ·linarith only[o0,ie,q7,ay,high.eq,lm,q2]
       ·rcases step53 k (17) with q4|q4
        ·rcases splitGap53 h.q.hp (by decide) (5) with q5|q5
         ·linarith only[ya,y9,o1,o0,lm,q2,q5,hg]
         ·linarith only[high.eq,high.w5,lm,q4,q3,cm,q5,q1,ut,o3,o7,wax1,ie,wax0]
        ·linarith only[q4,eq7,hg,high.eq,o2,q0,q7,q1,ut,o3,o7,wax1,ie,o4]
     ·linarith only[q0,o4,high.eq,q3,ie,cm,high.w2,uv,o3,o7,wax1,j6,wax0]
    ·linarith only[ge8,o4,y9,ie,q3,cm,high.w2,uv,o3,o7,wax1,high.w5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,y8,f1,high.w2,t2,ie,t3,un,o3,o7,y,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q3 with q0|⟨q0,j6,f3⟩|q0
   ·linarith only[av,f1,o1,q0,high.eq,t2,ie,t3,un,o3,o7,y,q3]
   ·linarith only[ie,av,y8,high.eq,high.w2,t2,cm,t3,un,j6,f3,y,q3]
   ·linarith only[q3,o4,y9,ie,high.w5,q0,cm,high.w2,o3,o7,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,y8,high.w2,f1,t2,ie,t3,un,o3,o7,y,cm]

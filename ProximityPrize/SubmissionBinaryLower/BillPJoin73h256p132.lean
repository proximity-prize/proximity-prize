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
theorem BillPJoin73h256p132:Rules53 .p 256 ⟨891392,891392,-2183168,534412,557172,-1091584,-356980,0,58188,1291776,0,0,-265642,0,10387,22338,26180⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.q.hc;have o6:=h.q.hL;have o7:=h.q.hi;have t0:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q9,j0,j3,f7⟩|⟨q9,j0,j3,f7,g3⟩|⟨q9,j0⟩|⟨q9,j0,j3⟩|⟨q9,j0⟩|⟨q9,j0,j3⟩|⟨q9,j0,j3⟩|⟨q9,j0⟩
  ·linarith only[o5,un,ezr,erz,q9,j0,j3,f7]
  ·linarith only[o5,un,ezr,erz,q9,j0,j3,g3]
  ·linarith only[o5,o6,t0,un,ezr,erz,q9,j0]
  ·linarith only[o5,o6,t0,h.q.he.1,o7,h.oddLimit,yn,ez,ezr,erz,q9,j3]
  ·linarith only[o5,o6,t0,h.q.he.1,o7,h.oddLimit,yn,ez,ezr,erz,q9,j0]
  ·linarith only[o5,o6,h.q.he.2,o7,h.b0,h.so,uv,ez,kwz,q9,j0,j3]
  ·linarith only[o5,o6,t0,h.q.he.2,o7,h.q.hv.2,h.b0,h.so,um,kwz,q9,j3]
  ·linarith only[o5,o6,t0,h.q.he.2,o7,h.b0,h.so,uv,ez,kwz,q9,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.q.he.2;have o5:=h.q.hc;have o7:=h.q.hi;have t0:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q9,j0⟩|⟨q9,j0,j3⟩|⟨q9,j0,j3⟩|⟨q9,j0⟩
  ·rcases hf with q0|q0
   ·linarith only[o5,h.q.hL,t0,o2,o7,h.q.hK,h.b0,h.so,uv,hg,ie,j0,q0]
   ·linarith only[o5,h.q.hL,t0,o2,o7,h.q.ha,h.b0,h.so,av,hg,ie,q9,j0,q0]
  ·linarith only[o5,h.q.hL,t0,h.q.he.1,o7,h.q.hv.2,h.b0,h.so,uv,hg,gr,j0,j3]
  ·rcases hf with q0|q0
   ·linarith only[o5,t0,o2,o7,h.b0,h.so,uv,hg,ie,q9,j0,j3,q0]
   ·rcases step53 r (257) with q5|q5
    ·rcases h.vCases with q2|⟨q2,g4,g9,g5,y0,y1⟩
     ·linarith only[o5,t0,o7,h.q.ha,h.b0,h.so,av,ie,her,q9,j0,j3,q0,q2]
     ·linarith only[hg,q9,q0,q5,g4,g5]
    ·linarith only[t0,o2,o7,h.b0,h.so,un,av,cm,ie,q9,j0,j3,q0,q5]
  ·linarith only[h.q.hL,t0,o2,o7,h.b0,uv,cm,ie,ef,gr,hw,q9,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.q.he.2;have o5:=h.q.hc;have o7:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q1|q1
  ·specialize eqn q1
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o5,o2,o7,h.q.ha,h.b0,h.so,av,hg,ie,hs,lmu,xmu,wax0,wax1,q0]
    ·linarith only[o5,o2,o7,h.b0,h.so,h.limit,av,hg,ie,hk,hX,lmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o5,o2,o7,h.q.ha,h.b0,h.so,av,hg,ie,hs,xmu,wax0,wax1,wax3,q0]
    ·linarith only[o5,o2,o7,h.b0,h.so,uv,hg,ie,hs,xmu,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o5,o2,o7,h.q.ha,h.b0,h.so,av,hg,ie,hs,lmu,xmu,wax0,wax3,q0]
    ·linarith only[o5,o2,o7,h.q.hK,um,hg,ie,hk,lmu,xmu,wax0,wax3,q0]
   ·linarith only[o7,h.b0,h.so,ur,cm,ie,hs,rv,q1,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[h.q.hL,o2,o7,h.q.ha,h.q.hK,h.q.hs,av,cm,ie,hs,hX,q1,y,q0]
   ·linarith only[o2,o7,h.b0,h.so,h.limit,av,cm,ie,hs,rv,lmu,xmu,q1,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.q.he.1;have o2:=h.q.he.2;have o3:=h.q.hv.1;have o4:=h.q.hv.2;have o5:=h.q.hc;have o6:=h.q.hL;have o7:=h.q.hi;have o9:=h.q.ha;have t0:=h.q.hX;have t5:=h.b0;have t6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q1|⟨q1,j7⟩|⟨q1,j7⟩|⟨q1,j7⟩
  ·specialize one q1
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[o5,o2,o9,t5,t6,av,hg,ie,hw,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[o3,o4,o9,t5,t6,hg,hw,high.eq,wax0]
   ·rcases step53 r (255) with q0|q0
    ·linarith only[o2,o3,o9,t5,t6,hg,ie,high.eq,wax0,q0]
    ·linarith only[t0,o2,t5,t6,av,cm,ie,hw,high.eq,q1,wax0,wax1,wax2,q0]
   ·linarith only[o5,o6,t0,o2,t5,t6,av,hg,ie,la,high.eq,wax0,wax1]
   ·rcases splitGap53 h.q.hp (by decide) (101) with q0|q0
    ·linarith only[o2,o3,o4,o9,t5,hg,la,high.eq,wax0,q0]
    ·rcases h.vCases with q5|⟨q5,j4,f0,j8,j9,f1⟩
     ·rcases step53 r (204) with q2|q2
      ·linarith only[o3,o9,t5,t6,hg,ie,high.eq,wax0,q0,q2]
      ·rcases h.uCases with q4|⟨q4,f8,f4,f9,g0⟩
       ·rcases splitGap53 h.q.hp (by decide) (102) with q3|q3
        ·rcases step53 k (153) with q7|q7
         ·rcases step53 i (0) with q6|q6
          ·linarith only[o5,t5,t6,la,high.eq,wax0,wax1,wax2,wax3,q2,q4,q3,q7,q6]
          ·rcases h.highCash64 high with ⟨q8,f5⟩|q8|⟨q8,f5,g1,g6⟩|⟨q8,f5,g1,g6⟩
           ·rcases splitGap53 h.modT (by decide) (0) with j5|j5
            ·linarith only[o2,o3,o4,t5,t6,av,hg,high.eq,wax0,q3,q8,j5]
            ·rcases step53 k (152) with j1|j1
             ·linarith only[o3,o4,t5,t6,wax0,q2,j1]
             ·linarith only[cm,q1,wax0,wax1,wax2,wax3,q5,q2,q4,q3,q6,j1]
           ·linarith only[cm,ie,high.eq,q1,wax0,wax1,wax2,wax3,q5,q2,q4,q6,q8]
           ·linarith only[o2,o3,o4,t5,t6,hg,high.eq,wax0,q3,f5]
           ·linarith only[o5,o4,t5,t6,av,hg,high.eq,wax0,wax1,wax2,wax3,q0,q7,g1]
         ·linarith only[o7,av,cm,high.eq,q1,wax0,wax1,wax2,wax3,q5,q2,q3,q7]
        ·linarith only[o1,t5,t6,cm,q1,wax0,wax1,wax2,wax3,q5,q4,q3]
       ·linarith only[o5,o4,t5,t6,av,hg,ie,high.eq,wax0,wax1,wax2,wax3,q4]
     ·rcases splitGap53 h.q.hp (by decide) (102) with q2|q2
      ·linarith only[o2,hg,high.eq,wax0,j4,j8,q2]
      ·linarith only[o5,o7,av,ie,high.eq,q1,wax0,wax1,wax2,wax3,q5,j4,q2]
   ·rcases step53 r (178) with q0|q0
    ·linarith only[o3,o4,o9,t5,t6,hg,high.eq,wax0,q0]
    ·rcases h.vCases with q5|⟨q5,j4,f0,j8,j9,f1⟩
     ·rcases splitGap53 h.q.hp (by decide) (89) with q2|q2
      ·rcases h.uCases with q4|⟨q4,f8,f4,f9,g0⟩
       ·rcases step53 k (165) with q3|q3
        ·linarith only[o3,o4,t5,t6,wax0,q0,q3]
        ·rcases step53 i (0) with q7|q7
         ·linarith only[o5,o6,o3,o9,t5,av,hg,la,high.eq,wax0,wax1,wax2,q2,q7]
         ·linarith only[o6,av,cm,high.eq,q1,wax0,wax1,wax2,q0,q5,q2,q3,q7]
       ·linarith only[o2,o3,o4,t5,t6,hg,high.eq,wax0,q2,f4]
      ·rcases h.uCases with q4|⟨q4,f8,f4,f9,g0⟩
       ·rcases h.highCash64 high with ⟨q3,f2⟩|q3|⟨q3,f2,f3,g2⟩|⟨q3,f2,f3,g2⟩
        ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
         ·linarith only[q4,q3,q7]
         ·rcases step53 k (166) with q6|q6
          ·linarith only[o6,o3,t5,t6,cm,ie,q1,wax0,wax1,wax2,q2,q4,q6]
          ·linarith only[o6,o1,o7,cm,q1,wax0,wax1,wax2,q5,q2,q4,q6]
        ·linarith only[o6,o7,cm,ie,high.eq,q1,wax0,wax1,wax2,q2,q4,q3]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
         ·linarith only[ay,f2,q7]
         ·rcases step53 k (166) with q6|q6
          ·linarith only[o5,o6,o3,t5,t6,ut,ie,high.eq,wax0,wax1,wax2,q2,q3,f2,q6]
          ·linarith only[o6,o1,o7,ut,cm,high.eq,q1,wax0,wax1,wax2,q5,q3,f2,q6]
        ·linarith only[o5,o6,o2,o4,t5,t6,av,hg,high.eq,wax0,wax1,wax2,q2,f3]
       ·rcases step53 r (180) with q3|q3
        ·linarith only[o3,t5,t6,hg,ie,high.eq,wax0,q2,f4,q3]
        ·linarith only[o6,o1,t5,t6,uv,cm,q1,wax0,wax1,wax2,q4,q3]
     ·rcases step53 r (180) with q2|q2
      ·linarith only[hg,high.eq,wax0,j4,j8,q2]
      ·linarith only[o6,o2,o7,uv,cm,ie,high.eq,q1,wax0,wax1,wax2,j4,q2]
   ·linarith only[t0,o2,o7,uv,cm,ie,high.w2,high.w5,q1,wax0,wax1,wax2]
   ·rcases se q1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j6,f6⟩|⟨q0,j2,j6,f6⟩|⟨q0,j2,j6,f6,g7⟩|⟨q0,j2,j6,f6,g7⟩
     ·rcases h.vCases with q5|⟨q5,j4,f0,j8,j9,f1⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
       ·rcases step53 k (277) with q4|q4
        ·rcases step53 e (0) with q3|q3
         ·linarith only[o3,av,ie,lm,high.w5,q1,wax0,q0,q2,q4,q3]
         ·rcases splitGap53 h.q.hp (by decide) (85) with q7|q7
          ·linarith only[o5,o6,t0,o2,o4,av,hg,lm,high.w5,wax0,wax1,q0,q2,q7]
          ·linarith only[o6,t0,uv,cm,high.w5,q1,wax0,wax1,q0,q2,q3,q7]
        ·rcases step53 r (172) with q3|q3
         ·linarith only[o5,o6,t0,o1,av,hg,high.eq,high.w5,wax1,eq7,q0,q2,q4,q3]
         ·linarith only[o6,t0,o1,o7,uv,cm,q1,wax1,eq7,q0,q2,q4,q3]
       ·rcases splitGap53 h.q.hp (by decide) (85) with q4|q4
        ·rcases step53 r (170) with q3|q3
         ·linarith only[o5,o6,t0,o2,o9,av,hg,ie,lm,high.w5,wax0,wax1,q3]
         ·rcases h.uCases with q7|⟨q7,y2,g8,y3,y4⟩
          ·rcases step53 k (276) with q6|q6
           ·linarith only[o6,t0,o2,av,cm,ie,lm,high.eq,high.w2,q1,wax0,wax1,q6]
           ·rcases step53 i (0) with q8|q8
            ·rcases step53 T (192) with j5|j5
             ·rcases step53 k (277) with j1|j1
              ·linarith only[lm,high.eq,q1,wax0,q4,q3,q8,j1]
              ·linarith only[o6,t0,o7,cm,q1,wax1,eq7,q5,q4,q3,q7,j1]
             ·rcases step53 k (277) with j1|j1
              ·linarith only[lm,high.eq,q1,wax0,q4,q3,q8,j1]
              ·linarith only[o6,t0,o7,cm,q1,wax1,eq7,q5,q4,q3,q7,j1]
            ·linarith only[o6,t0,cm,q1,wax1,eq7,q5,q4,q3,q7,q6,q8]
          ·linarith only[o5,o6,t0,o2,o4,av,hg,lm,high.w5,wax0,wax1,q4,g8]
        ·rcases h.uCases with q3|⟨q3,f2,f3,g2,y5⟩
         ·rcases step53 k (277) with q7|q7
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
           ·linarith only[o6,t0,ay,cm,ie,lm,high.eq,q1,wax0,wax1,q4,q3,q7,q6]
           ·rcases step53 r (172) with q8|q8
            ·linarith only[o5,o6,t0,ya,hg,ie,lm,high.w5,wax0,wax1,q4,q3,q6,q8]
            ·linarith only[o6,t0,cm,ie,high.w5,q1,wax0,wax1,q5,q3,q7,q8]
          ·linarith only[o6,t0,o1,o7,cm,q1,wax1,eq7,q5,q4,q3,q7]
         ·rcases splitGap53 h.modT (by decide) (47) with q7|q7
          ·rcases step53 k (277) with q6|q6
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
            ·linarith only[o3,ay,ie,lm,high.eq,q1,wax0,q4,q6,q8]
            ·rcases step53 r (172) with j5|j5
             ·linarith only[o5,o6,t0,av,ya,hg,ie,lm,high.w5,wax0,wax1,q4,q8,j5]
             ·rcases step53 e (0) with j1|j1
              ·linarith only[o6,t0,av,cm,ie,lm,high.w5,q1,wax0,wax1,q6,j5,j1]
              ·linarith only[o6,t0,uv,cm,high.w5,q1,wax0,wax1,q5,q4,j1]
           ·rcases step53 r (172) with q8|q8
            ·linarith only[hg,high.eq,eq7,f3,q6,q8]
            ·linarith only[o6,t0,o1,o7,um,cm,q1,wax1,eq7,q5,q6,q8]
          ·rcases step53 k (277) with q6|q6
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
            ·linarith only[o3,ay,ie,high.eq,high.w5,q1,wax0,q4,q6,q8]
            ·rcases step53 r (172) with j5|j5
             ·linarith only[o5,o6,t0,av,ya,hg,ie,lm,high.w5,wax0,wax1,q4,q8,j5]
             ·rcases step53 e (0) with j1|j1
              ·linarith only[o6,t0,um,cm,ie,high.w5,q1,wax0,wax1,q6,j5,j1]
              ·linarith only[o6,t0,uv,cm,high.w5,q1,wax0,wax1,q5,q4,j1]
           ·rcases step53 r (172) with q8|q8
            ·linarith only[hg,high.eq,eq7,f3,q6,q8]
            ·linarith only[o6,t0,o1,o7,um,cm,q1,wax1,eq7,q5,q6,q8]
      ·linarith only[q0,j9]
     ·rcases h.vCases with q5|⟨q5,j4,f0,j8,j9,f1⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with q2|q2
       ·rcases step53 r (170) with q4|q4
        ·linarith only[o5,o6,t0,o1,o4,o9,av,hg,lm,wax0,wax1,j2,q4]
        ·linarith only[o6,t0,ut,cm,high.eq,q1,wax0,wax1,q0,j6,q5,q2,q4]
       ·linarith only[o6,t0,o1,o7,ut,cm,high.eq,q1,wax0,wax1,q0,j2,q5,q2]
      ·rcases splitGap53 h.q.hp (by decide) (85) with q2|q2
       ·linarith only[o5,o6,t0,o2,o4,av,high.eq,high.w2,wax0,wax1,q5,j4,q2]
       ·linarith only[o6,t0,o7,ut,cm,ie,high.eq,q1,wax0,wax1,q0,j4,q2]
     ·rcases h.vCases with q5|⟨q5,j4,f0,j8,j9,f1⟩
      ·rcases step53 k (277) with q2|q2
       ·linarith only[o2,lm,high.eq,q1,wax0,j2,q5,q2]
       ·linarith only[o5,o6,t0,o7,ut,av,hg,high.eq,wax1,eq7,q0,j6,q5,q2]
      ·linarith only[o2,o7,high.w2,j6,q5,j4]
     ·rcases h.vCases with q5|⟨q5,j4,f0,j8,j9,f1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
       ·linarith only[o3,ay,ie,lm,high.eq,j2,q2]
       ·rcases step53 k (277) with q4|q4
        ·rcases splitGap53 h.q.hp (by decide) (85) with q3|q3
         ·linarith only[o5,o6,t0,o2,av,ya,hg,ie,lm,high.w5,wax0,wax1,q2,q3]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
          ·linarith only[o6,t0,ut,ay,cm,ie,lm,high.eq,q1,wax0,wax1,q0,q4,q3,q7]
          ·rcases step53 r (172) with q6|q6
           ·linarith only[o5,o6,t0,ut,ya,ie,lm,high.w5,wax0,wax1,q0,q4,q3,q7,q6]
           ·linarith only[o6,t0,ut,cm,ie,high.w5,q1,wax0,wax1,q0,q5,q4,q6]
        ·linarith only[o5,o6,t0,o1,o7,ut,hg,high.eq,wax1,eq7,q0,j2,q5,q4]
      ·linarith only[ie,high.w2,j2,q5,j4]
     ·rcases h.vCases with q5|⟨q5,j4,f0,j8,j9,f1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
       ·linarith only[o3,ay,ie,lm,high.eq,j2,q2]
       ·rcases step53 k (277) with q4|q4
        ·rcases splitGap53 h.q.hp (by decide) (85) with q3|q3
         ·linarith only[o2,o3,o4,ya,hg,lm,q2,q3]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
          ·linarith only[o3,ay,ie,high.eq,high.w5,q1,wax0,q4,q3,q7]
          ·rcases step53 r (172) with q6|q6
           ·linarith only[o1,o3,o4,ya,hg,lm,q7,q6]
           ·linarith only[o6,t0,ut,cm,ie,high.w5,q1,wax0,wax1,q0,q5,q4,q6]
        ·linarith only[o5,o6,t0,o1,o7,ut,hg,high.eq,wax1,eq7,q0,j2,q5,q4]
      ·linarith only[o1,ie,j6,q5]
    ·linarith only[o6,t0,o7,un,uv,cm,ie,high.w2,high.w5,q1,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q1 with q0|⟨q0,j2⟩|q0
   ·linarith only[o6,t0,o2,t5,t6,av,ie,la,high.eq,q1,j7,y,q0]
   ·linarith only[t0,o2,t5,t6,av,ie,la,high.eq,q1,j7,y,q0,j2]
   ·linarith only[o6,t0,o7,t5,t6,uv,ie,high.w2,high.w5,q1,j7,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q1 with q0|⟨q0,j2,j6⟩|q0
   ·linarith only[o6,t0,o2,t5,t6,av,ie,la,high.eq,q1,j7,y,q0]
   ·linarith only[o1,o7,o9,t5,t6,av,cm,ie,high.eq,high.w2,y,q0,j2,j6]
   ·linarith only[o6,t0,o7,t5,t6,uv,ie,high.w2,high.w5,q1,j7,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o6,t0,o1,o7,o9,t5,t6,av,cm,ie,high.eq,high.w2,j7,y]

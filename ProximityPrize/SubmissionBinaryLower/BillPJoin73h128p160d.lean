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
theorem BillPJoin73h128p160d:Rules53 .p 128 ⟨68800,68800,-137600,34052,34748,-68800,-21820,0,2492,0,0,0,-16824,0,582,1366,1733⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o0:=h.q.he.2;have o2:=h.q.hv.2;have o3:=h.q.hc;have o4:=h.q.hL;have o5:=h.q.hi;have o8:=h.q.hX;have t3:=h.b0;have t4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q8,q5,j1,g4⟩|⟨q8,q5,j1,g4,g8⟩|⟨q8,q5⟩|⟨q8,q5,j1⟩|⟨q8,q5⟩|⟨q8,q5,j1⟩|⟨q8,q5,j1⟩|⟨q8,q5⟩
  ·linarith only[o3,o5,un,ezr,erz,q8,q5,j1,g4]
  ·linarith only[o3,o5,un,ezr,erz,q8,q5,j1,g8]
  ·linarith only[o3,o4,o8,o5,un,ezr,erz,q8,q5]
  ·linarith only[o3,o4,o8,o5,o2,re,ezr,erz,q8,j1]
  ·linarith only[o3,o4,o8,h.q.he.1,o5,h.oddLimit,yn,ez,ezr,erz,q8,q5]
  ·linarith only[o3,o4,o0,o5,t3,t4,uv,ez,kwz,q8,q5,j1]
  ·linarith only[o3,o4,o8,o0,o5,o2,t3,t4,h.limit,av,kwz,q8,j1]
  ·rcases splitGap53 h.q.hp (by decide) (31) with q0|q0
   ·linarith only[o3,o4,o8,o0,h.q.hK,uk,ez,kwz,q8,q5,q0]
   ·rcases h.vCases with q1|⟨q1,j6,f3,j9,f0,f4⟩
    ·rcases h.uCases with q4|⟨q4,j8,g0,g1,g5⟩
     ·rcases splitMultiple53 hb0 (by decide) (-3) with q6|q6
      ·linarith only[o3,o4,o8,o0,o5,t3,t4,uv,ez,kwz,q5,q6]
      ·rcases h.zeros60 with ⟨q3,j5⟩|⟨q3,j5⟩|⟨q3,j5,j7,f1⟩|⟨q3,j5,j7,f1⟩|⟨q3,j5,j7,f1⟩|⟨q3,j5,j7,f1⟩|⟨q3,j5,j7,f1⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
        ·linarith only[q4,q3,q7]
        ·rcases step53 k (0) with q9|q9
         ·linarith only[o3,o4,o8,h.q.hv.1,t3,t4,ez,q5,q0,q4,q6,q9]
         ·linarith only[o3,o4,o8,o0,o5,q8,q5,q0,q1,q4,q9]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·linarith only[o3,o4,o8,o5,t3,t4,ut,ay,q5,q0,q1,q6,q3,j5,q7]
        ·rcases step53 k (0) with q9|q9
         ·linarith only[o3,o4,o8,h.q.hv.1,t3,t4,ut,ez,q5,q0,q6,q3,q9]
         ·linarith only[o3,o4,o8,o0,o5,ut,q8,q5,q0,q1,q3,q9]
       ·linarith only[o3,o4,o8,o0,o5,h.q.hK,um,q8,q5,q1,j5,j7]
       ·linarith only[o3,o4,o8,o0,h.q.ha,ez,az,q8,q5,q1,q4,j5]
       ·linarith only[o3,o4,o8,o0,o5,t3,t4,ut,ez,q8,q5,q3,j5,j7]
       ·linarith only[o3,o4,o8,o0,o5,t3,t4,ut,ez,q8,q5,q3,j5,j7]
       ·linarith only[o3,o4,o8,o0,o5,t3,t4,ut,ez,q8,q5,q3,j5,j7]
     ·linarith only[o3,o4,o8,o0,o5,uv,uk,q8,q5,q0,q4]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     rcases h.neg hz with q4|⟨q4,j8⟩
     ·linarith only[o3,o4,o8,o2,t3,t4,av,q8,q5,j6,j9,ve,q4]
     ·linarith only[o3,o4,o8,o5,o2,av,kz,q8,q5,j6,ve,j8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o0:=h.q.he.2;have o2:=h.q.hv.2;have o3:=h.q.hc;have o4:=h.q.hL;have o5:=h.q.hi;have o7:=h.q.ha;have o8:=h.q.hX;have t3:=h.b0;have t4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q8,q5⟩|⟨q8,q5,j1⟩|⟨q8,q5,j1⟩|⟨q8,q5⟩
  ·rcases hf with q0|q0
   ·linarith only[o3,o4,o8,o0,o5,o2,h.q.hK,t3,t4,uv,hg,q5,q0]
   ·linarith only[o3,o4,o8,o0,o5,o2,o7,t3,t4,av,hg,q8,q5,q0]
  ·rcases hf with q0|q0
   ·linarith only[o3,o4,o8,o0,o5,o2,t3,t4,uv,hg,q5,j1,q0]
   ·linarith only[o3,o4,o8,o0,o5,o2,o7,t3,t4,av,hg,q5,j1,q0]
  ·rcases hf with q0|q0
   ·linarith only[o3,o8,o0,o5,o2,t3,t4,uv,hg,q8,q5,j1,q0]
   ·rcases step53 r (129) with q1|q1
    ·rcases h.vCases with q4|⟨q4,j8,g0,g1,g5,y1⟩
     ·rcases h.bucket hg with q6|⟨q6,f6⟩|⟨q6,f6⟩|⟨q6,f6⟩
      ·rcases h.uCases with q3|⟨q3,j5,j7,f1,g9⟩
       ·rcases step53 k (64) with q7|q7
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
         ·rcases step53 i (0) with j0|j0
          ·linarith only[o8,h.q.hv.1,t3,t4,av,cm,her,q8,q5,j1,q0,q6,q7,j0]
          ·linarith only[o8,o0,cm,ie,her,hw,q8,q5,j1,q6,q3,j0]
         ·rcases step53 i (0) with j0|j0
          ·linarith only[o3,o8,h.q.hv.1,t3,ya,hg,ef,q8,q5,j1,q0,q3,q7,q9,j0]
          ·linarith only[o8,o0,o2,ya,cm,hw,q8,q5,j1,q0,q1,q3,q9,j0]
        ·linarith only[o8,o0,o5,cm,her,q8,q5,j1,q4,q6,q3,q7]
       ·linarith only[hg,hw,q0,q1,j7]
      ·linarith only[o7,hw,q0,q1,q6]
      ·linarith only[o7,hw,q0,q1,q6]
      ·linarith only[o7,hw,q0,q1,q6]
     ·linarith only[hg,q8,q0,q1,j8,g1]
    ·rcases h.bucket hg with q4|⟨q4,j8⟩|⟨q4,j8⟩|⟨q4,j8⟩
     ·rcases h.vCases with q6|⟨q6,f6,f8,g2,g6,y2⟩
      ·rcases h.fix with q3|⟨q3,j5,j7⟩
       ·rcases splitGap53 h.q.hp (by decide) (64) with q7|q7
        ·linarith only[o0,q1,q7]
        ·linarith only[o8,o0,o5,t3,t4,ut,cm,q8,q5,j1,q4,q6,q3,q7]
       ·rcases splitGap53 h.q.hp (by decide) (64) with q7|q7
        ·linarith only[o0,q1,q7]
        ·linarith only[o8,o0,o5,t3,t4,uv,cm,ef,q5,j1,q4,q6,q7]
      ·rcases splitGap53 h.q.hp (by decide) (64) with q3|q3
       ·linarith only[o0,q1,q3]
       ·rcases step53 k (66) with q7|q7
        ·linarith only[o8,o5,av,cm,ie,q8,q5,j1,q4,f6,g2,q3,q7]
        ·linarith only[o8,o0,o5,o2,uv,cm,q8,q5,j1,q4,q3,q7]
     ·linarith only[o8,o0,o5,o2,o7,t3,t4,av,q8,q5,j1,q0,q4,j8]
     ·linarith only[o8,o0,o5,o2,o7,t3,t4,av,q8,q5,j1,q0,q4,j8]
     ·linarith only[o8,o0,o5,o2,o7,t3,t4,av,q8,q5,j1,q0,q4,j8]
  ·linarith only[o4,o8,o0,o5,o2,t3,uv,cm,ef,gr,hw,q8,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o0:=h.q.he.2;have o2:=h.q.hv.2;have o3:=h.q.hc;have o5:=h.q.hi;have o7:=h.q.ha;have t3:=h.b0;have t4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o3,o0,o5,o2,o7,t3,t4,av,hg,hs,lmu,xmu,wax0,wax1,q0]
    ·linarith only[o3,o0,o5,o2,t3,t4,uv,hg,hs,hX,lmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o3,o0,o5,o2,o7,t3,t4,av,hg,hs,xmu,wax0,wax1,wax3,q0]
    ·linarith only[o3,o0,o5,o2,t3,t4,uv,hg,hs,xmu,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o3,o0,o5,o2,o7,t3,t4,av,hg,hs,lmu,xmu,wax0,wax3,q0]
    ·linarith only[o3,o0,o5,h.q.hK,h.limit,av,hg,ie,hs,lmu,xmu,wax0,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o3,o0,o5,o7,h.q.hK,re,um,cm,ie,hs,lmu,xmu,wax2,q0]
    ·rcases h.vCases with q1|⟨q1,j6,f3,j9,f0,f4⟩
     ·rcases nearDiv53 nuq with q4|⟨q4,j8⟩
      ·linarith only[o0,o5,h.q.hK,um,cm,ie,hs,q2,wax0,wax1,wax2,q0,q4]
      ·rcases step53 k (0) with q6|q6
       ·rcases h.uCases with q3|⟨q3,j5,j7,f1,g9⟩
        ·rcases step53 i (0) with q7|q7
         ·linarith only[h.q.hv.1,t3,t4,re,cm,hk,q2,wax0,wax1,wax2,q6,q3,q7]
         ·rcases step53 k (-1) with q9|q9
          ·linarith only[o0,h.q.hv.1,h.q.hs,re,ie,hk,q9]
          ·linarith only[o0,re,cm,ie,hk,q2,wax1,wax2,q4,q3,q7,q9]
        ·linarith only[o0,re,uk,cm,hk,q2,wax0,wax1,wax2,q1,q6,q3]
       ·linarith only[o0,o5,ue,cm,hk,q2,wax0,wax1,wax2,q1,q6]
     ·have vr:=hv q1
      rcases nearDiv53 nuq with q4|⟨q4,j8⟩
      ·linarith only[o0,o5,o2,t3,t4,av,cm,hs,q2,wax0,wax1,wax2,q0,j6,q4]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q6|q6
       ·linarith only[o0,vr,q6]
       ·rcases step53 k (2) with q3|q3
        ·linarith only[o3,o5,av,ie,hk,q2,wax1,wax2,j6,j9,q4,q6,q3]
        ·linarith only[o0,o5,o2,uv,cm,hk,q2,wax0,wax1,wax2,q6,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o0,o5,o2,o7,h.q.hs,t3,t4,um,cm,hs,hL,hX,q2,y,q0]
   ·linarith only[o0,o5,o2,h.q.hs,h.limit,av,cm,hs,rv,lmu,xmu,q2,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o0:=h.q.he.2;have o1:=h.q.hv.1;have o2:=h.q.hv.2;have o3:=h.q.hc;have o4:=h.q.hL;have o5:=h.q.hi;have o7:=h.q.ha;have o8:=h.q.hX;have t3:=h.b0;have t4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,j4⟩|⟨q2,j4⟩|⟨q2,j4⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[o3,o0,o2,o7,h.q.hs,av,hg,hw,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[o3,o4,o0,o2,t3,t4,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases h.vCases with q0|⟨q0,j2,j3,f7,g7,y3⟩
    ·rcases step53 r (127) with q1|q1
     ·linarith only[o1,o2,o7,t3,t4,hg,high.eq,wax0,q1]
     ·rcases h.uCases with q4|⟨q4,j8,g0,g1,g5⟩
      ·rcases splitGap53 h.q.hp (by decide) (63) with q6|q6
       ·linarith only[o0,q1,q6]
       ·linarith only[o3,o8,o1,o2,o7,t3,t4,av,hw,high.eq,wax0,wax1,wax2,q6]
      ·linarith only[o1,o2,t3,t4,hg,hw,high.eq,wax0,g0]
    ·linarith only[hg,hw,high.eq,wax0,j2,f7]
   ·rcases step53 r (116) with q0|q0
    ·linarith only[o3,o4,o8,o0,o2,t3,t4,av,hg,la,high.eq,wax0,wax1,q0]
    ·linarith only[o4,o8,o0,o5,o2,t3,t4,av,cm,high.eq,q2,wax0,wax1,q0]
   ·rcases splitGap53 h.q.hp (by decide) (51) with q0|q0
    ·rcases h.vCases with q1|⟨q1,j6,f3,j9,f0,f4⟩
     ·rcases splitGap53 h.q.hp (by decide) (50) with q4|q4
      ·linarith only[o0,o1,o2,o7,t3,hg,la,high.eq,wax0,q4]
      ·rcases h.uCases with q6|⟨q6,f6,f8,g2,g6⟩
       ·linarith only[o0,t3,t4,cm,la,high.eq,q2,wax0,wax1,wax2,wax3,q1,q4,q6]
       ·linarith only[o3,o0,o5,o2,t3,t4,av,hg,high.eq,wax0,wax1,wax2,wax3,q6]
     ·linarith only[o0,hg,high.eq,wax0,q0,j6,j9]
    ·linarith only[o0,o5,o2,t3,t4,uv,cm,q2,wax0,wax1,wax2,wax3,q0]
   ·linarith only[o3,o4,o0,o5,o2,t3,t4,un,av,hg,high.eq,wax0,wax1,wax2]
   ·linarith only[o8,o0,o5,o2,uv,cm,high.w2,high.w5,q2,wax0,wax1,wax2]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j3,f7⟩|⟨q0,j2,j3,f7⟩|⟨q0,j2,j3,f7,g7⟩|⟨q0,j2,j3,f7,g7⟩
     ·rcases h.vCases with q1|⟨q1,j6,f3,j9,f0,f4⟩
      ·linarith only[o4,o8,o0,o5,o7,av,cm,lm,high.eq,q2,wax0,wax1,q1]
      ·linarith only[q0,f0]
     ·rcases h.vCases with q1|⟨q1,j6,f3,j9,f0,f4⟩
      ·linarith only[o4,o8,o2,o7,av,cm,high.eq,high.w2,q2,wax0,wax1,j3,q1]
      ·linarith only[o4,o8,o0,o5,uv,cm,high.eq,high.w2,q2,wax0,wax1,q1,j6]
     ·rcases h.vCases with q1|⟨q1,j6,f3,j9,f0,f4⟩
      ·linarith only[o4,o8,o0,o5,o7,av,cm,lm,high.eq,q2,wax0,wax1,q1]
      ·linarith only[o0,o5,high.w2,j3,q1,j6]
     ·linarith only[o4,o8,o0,ut,cm,ie,lm,high.eq,high.w2,q2,wax0,wax1,q0,j3]
     ·linarith only[o4,o8,o0,ut,cm,ie,lm,high.eq,high.w2,q2,wax0,wax1,q0,j3]
    ·linarith only[o4,o8,o0,o5,o2,av,cm,lm,high.w2,high.w5,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q2 with q0|⟨q0,j2⟩|q0
   ·linarith only[o4,o8,o0,o5,o2,t3,t4,av,la,high.eq,q2,j4,y,q0]
   ·linarith only[o8,o0,o5,o2,t3,t4,av,la,high.eq,q2,j4,y,q0,j2]
   ·rcases h.vCases with q1|⟨q1,j6,f3,j9,f0,f4⟩
    ·linarith only[o4,o8,o0,o5,o7,av,lm,high.w5,q2,j4,y,q0,q1]
    ·linarith only[o4,o8,o0,o5,av,high.eq,high.w2,high.w5,q2,j4,y,q0,j6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q2 with q0|⟨q0,j2,j3⟩|q0
   ·linarith only[o4,o8,o0,o5,o2,t3,t4,av,la,high.eq,q2,j4,y,q0]
   ·rcases h.vCases with q1|⟨q1,j6,f3,j9,f0,f4⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with q4|q4
     ·linarith only[o0,o2,o7,av,lm,high.w5,q2,j4,y,q0,j2,j3,q4]
     ·rcases h.uCases with q6|⟨q6,f6,f8,g2,g6⟩
      ·rcases h.highCash64 high with ⟨q3,j5⟩|q3|⟨q3,j5,j7,f1⟩|⟨q3,j5,j7,f1⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
        ·linarith only[q6,q3,q7]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
         ·rcases step53 r (256) with j0|j0
          ·linarith only[o5,t3,t4,av,lm,high.eq,q2,j4,y,j2,j3,q1,q4,j0]
          ·linarith only[o5,ay,high.eq,q2,j4,y,q0,j2,j3,q1,q4,q6,q9,j0]
         ·rcases step53 i (0) with j0|j0
          ·rcases step53 k (256) with f5|f5
           ·linarith only[o1,t3,t4,ya,lm,q2,j4,y,q0,j2,j3,q6,q9,j0,f5]
           ·linarith only[o0,o5,t3,t4,ya,cm,high.eq,y,q0,j2,j3,q1,q6,q9,f5]
          ·rcases step53 k (255) with f5|f5
           ·linarith only[o0,o1,t3,t4,ya,ie,lm,high.eq,q0,q9,f5]
           ·linarith only[o0,o2,ya,high.eq,q2,j4,y,q0,j2,j3,q6,q9,j0,f5]
       ·rcases h.mains60 high with ⟨q7,f2⟩|⟨q7,f2,f9,g3⟩|⟨q7,f2,f9,g3⟩|⟨q7,f2,f9,g3,y0⟩|⟨q7,f2,f9,g3,y0⟩
        ·rcases splitGap53 h.modT (by decide) (0) with q9|q9
         ·linarith only[o1,av,q3,q7,q9]
         ·rcases step53 r (256) with j0|j0
          ·linarith only[o5,av,lm,high.eq,q2,j4,y,q0,j2,j3,q1,q4,j0]
          ·linarith only[o5,high.eq,q2,j4,y,q0,j2,j3,q1,q4,q6,q3,j0]
        ·rcases step53 r (256) with q9|q9
         ·linarith only[o5,av,high.eq,q2,j4,y,q0,j2,j3,q1,q4,f2,q9]
         ·linarith only[o0,o5,high.eq,q2,j4,y,q0,j2,j3,q1,q6,f9,q9]
        ·rcases step53 k (256) with q9|q9
         ·linarith only[o1,t3,t4,high.eq,q2,q0,q4,q3,f2,q9]
         ·linarith only[o0,o5,high.eq,q2,j4,y,j2,j3,q1,q4,q6,q3,q9]
        ·linarith only[o0,o1,t3,t4,ie,lm,q2,q0,q3,f2]
        ·linarith only[o1,ie,lm,high.eq,q3,f2]
       ·linarith only[o2,t3,t4,ut,high.eq,q2,j4,y,q0,j2,j3,q1,q3,j5,j7]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·linarith only[ay,j5,q7]
        ·rcases step53 i (0) with q9|q9
         ·rcases step53 k (256) with j0|j0
          ·linarith only[h.q.he.1,o1,t3,t4,ya,lm,q2,q0,q7,q9,j0]
          ·linarith only[o0,o5,ut,ya,high.eq,q2,j4,y,q0,j2,j3,q1,q3,q7,j0]
         ·rcases step53 k (255) with j0|j0
          ·linarith only[o0,o1,t3,t4,ya,ie,lm,high.eq,q0,q7,j0]
          ·linarith only[o0,o2,ut,ya,high.eq,q2,j4,y,q0,j2,j3,q3,q7,q9,j0]
      ·rcases step53 k (255) with q3|q3
       ·linarith only[o0,o1,t3,t4,ie,lm,high.w5,q0,f8,q3]
       ·rcases step53 r (257) with q7|q7
        ·linarith only[high.eq,q2,q0,f8,q3,q7]
        ·rcases splitGap53 h.q.hp (by decide) (128) with q9|q9
         ·linarith only[o0,q7,q9]
         ·linarith only[o0,o5,t3,t4,uv,q2,j4,y,q0,j2,j3,q1,q9]
    ·rcases splitGap53 h.q.hp (by decide) (128) with q4|q4
     ·linarith only[o0,o2,high.eq,high.w2,q2,q1,j6,q4]
     ·linarith only[o0,o5,av,ie,high.eq,q2,j4,y,q0,j2,j3,j6,q4]
   ·linarith only[o4,o8,o0,o5,t3,t4,uv,high.w2,high.w5,q2,j4,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o4,o8,o0,o5,o2,t3,t4,av,cm,la,high.eq,high.w2,j4,y]

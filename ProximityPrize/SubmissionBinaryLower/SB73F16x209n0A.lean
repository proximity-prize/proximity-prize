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
theorem SB73F16x209n0A:Rules53 .f 16 ⟨940608,940608,-1002496,316548,419452,-736000,-154556,0,99486,531392,0,102304,-283386,0,29394,0,5527⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g8:=h.q.he.2;have g9:=h.q.hv.1;have y2:=h.q.hc;have y3:=h.q.hL;have y4:=h.q.hi;have o3:=h.b0;have o4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[t0,re,erz,ezr,y2,y4,h.pay.pole.1,g9,l0,y0]
  ·linarith only[g9,erz,ezr,y2,y4,h.pay.pole.1,un,y3,y0,t0]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
   ·linarith only[g9,ez,kwz,q0,tf]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with q1|q1
    ·linarith only[o4,g8,kwz,ez,y2,o3,y4,uk,ut,y3,y0,q1]
    ·rcases h.vCases with q2|⟨q2,j3,j4,j9,f0,f5⟩
     ·rcases h.uCases with q4|⟨q4,q7,f1,f4,f6⟩
      ·rcases h.zeros60 with ⟨q8,q6⟩|⟨q8,q6⟩|⟨q8,q6,q9,j6⟩|⟨q8,q6,q9,j6⟩|⟨q8,q6,q9,j6⟩|⟨q8,q6,q9,j6⟩|⟨q8,q6,q9,j6⟩
       ·linarith only[q4,q0,q2,y2,o3,q8,y4,o4,y3,y0,g8,q1]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j1|j1
        ·linarith only[q4,ay,q0,q2,y2,o3,o4,y4,q6,ut,y3,y0,j1,q1]
        ·rcases step53 k (0) with f2|f2
         ·linarith only[g9,o4,f2,q0,y2,o3,ez,q4,ut,y3,y0,q1]
         ·linarith only[f2,ez,q0,y4,y2,q4,ut,y3,y0,q2,q1]
       ·linarith only[y4,g8,q6,y2,o3,q9,o4,q4,ut,y3,y0,q2,tf]
       ·linarith only[y4,q6,o4,y2,o3,q9,g8,q4,ut,y3,y0,q2,tf]
       ·linarith only[y4,g8,q6,y2,o3,q9,o4,q4,ut,y3,y0,q2,tf]
       ·linarith only[g8,o4,ez,q6,y2,o3,q9,q4,ut,y3,y0,y4,tf]
       ·linarith only[g8,ez,q6,y2,o3,o4,q9,q4,ut,y3,y0,y4,tf]
      ·linarith only[q2,g8,f6,y2,q7,q0,y4,y3,y0,um,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith only[q2,ez,kz,y4,y2,q0,uv,ut,y3,y0,kwz]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j7,j8⟩|⟨j7,j8⟩
  ·rcases more (by omega) with q0|q0
   ·linarith only[q0,av,h.so,h.q.ha,h.b0,h.q.hc,h.q.he.2,h.q.hi,j7,h.pay.pole.1,h.q.hv.1,h.q.hL,j8,hg]
   ·linarith only[j7,q0,h.so,h.q.hi,h.q.hv.2,h.q.hc,h.b0,h.q.he.2,uv,ut,h.q.hL,j8,hg]
  ·linarith only[h.so,j7,h.q.hv.2,h.q.hi,her,gr,h.b0,ie,uv,ut,h.q.hL,j8,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g3:=h.pay.pole.1;have g8:=h.q.he.2;have g9:=h.q.hv.1;have y1:=h.q.hv.2;have y2:=h.q.hc;have y4:=h.q.hi;have o3:=h.b0;have o4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q3|q3
  ·specialize eqn q3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[hk,y4,o4,h.q.ha,q0,y2,o3,g8,av,g3,g9,wax0,wax1,lmu,hg]
    ·linarith only[o4,hk,y1,y4,q0,y2,o3,g8,uv,ut,wax0,wax1,lmu,hg]
   ·rcases nu with q0|q0
    ·linarith only[hk,y4,o4,h.q.ha,q0,y2,o3,g8,av,g3,g9,hg,wax0,wax3,wax1]
    ·linarith only[o4,hk,y1,y4,q0,y2,o3,g8,uv,ut,hg,wax0,wax3,wax1]
   ·rcases nu with q0|q0
    ·linarith only[hk,y4,o4,h.q.ha,wax0,y2,o3,g8,av,g3,g9,hg,q0,lmu,wax3]
    ·rcases splitGap53 h.q.hp (by decide) (3) with q1|q1
     ·linarith only[o4,hk,g8,wax0,y2,o3,y1,q1,um,ut,hg,q0,lmu,wax3]
     ·linarith only[o4,hk,y1,y4,q3,o3,ie,uv,ut,cm,wax1,q1,wax3]
   ·linarith only[ue,re,rv,ur,q3,o3,o4,y4,uk,ut,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[hk,y4,o4,h.q.ha,q0,av,o3,g8,cm,g3,g9,y,re,lmu,q3]
   ·rcases h.bucket hg with q1|⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5⟩
    ·linarith only[q1,q3]
    ·linarith only[o4,hk,y4,q0,g8,o3,g3,q5,ue,ut,y,rv,lmu,q3]
    ·rcases h.vCases with q2|⟨q2,j3,j4,j9,f0,f5⟩
     ·rcases nearDiv53 nuq with q4|⟨q4,q7⟩
      ·linarith only[o4,q5,g8,q2,q0,hk,o3,y4,ut,y,q4,lmu,um,q1]
      ·linarith only[q4,re,rv,ur,ue,o3,o4,y4,uk,ut,q7,q5,y,q1]
     ·have vr:=hv q2
      rcases nearDiv53 nuq with q4|⟨q4,q7⟩
      ·linarith only[o4,q5,y1,q0,hk,o3,y4,g8,uv,ut,y,q4,lmu,q1]
      ·linarith only[vr,q4,ie,y4,g8,o3,o4,uv,ut,q7,hk,q5,y,q1]
    ·linarith only[o4,hk,y4,q5,q0,o3,g3,g8,ue,ut,y,rv,lmu,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.q.he.1;have g8:=h.q.he.2;have g9:=h.q.hv.1;have y1:=h.q.hv.2;have y2:=h.q.hc;have y3:=h.q.hL;have y4:=h.q.hi;have y6:=h.q.ha;have o3:=h.b0;have o4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q3|⟨q3,j5⟩|⟨q3,j5⟩|⟨q3,j5⟩
  ·specialize one q3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[hw,high.eq,y1,y6,o3,g9,o4,wax0,hg]
   ·linarith only[g9,high.eq,y1,hw,y6,wax0,o3,o4,hg]
   ·linarith only[hw,high.eq,h.pay.pole.1,o3,g9,av,y2,o4,hg,la,ut,wax1,wax2,wax0]
   ·rcases step53 r (14) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (6) with q1|q1
     ·linarith only[q1,high.eq,o4,g9,y6,y1,hg,wax0,o3,g8]
     ·linarith only[q1,high.eq,q0,y6,o4,o3,ie,hg,g9,wax0]
    ·rcases h.vCases with q1|⟨q1,q5,j0,j2,f3,f7⟩
     ·rcases h.uCases with q2|⟨q2,j3,j4,j9,f0⟩
      ·linarith only[g8,y4,q2,q0,q3,o3,q1,o4,cm,high.eq,ut,y3,wax1,la]
      ·linarith only[o4,um,wax0,y4,y2,o3,q1,j4,hg,j3,high.eq,y3,wax1,g8]
     ·rcases splitGap53 h.q.hp (by decide) (7) with q2|q2
      ·linarith only[g8,j2,q2,hg,q5,high.eq,wax0]
      ·linarith only[ie,high.eq,q2,hw,y4,q3,q1,q5]
   ·linarith only[high.eq,av,o4,la,o3,y2,g7,hg,h.pay.pole.1,ut,wax1,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·rcases step53 k (9) with q1|q1
     ·linarith only[o4,y1,g9,y6,o3,high.eq,hg,q1,wax0]
     ·rcases step53 i (0) with q2|q2
      ·linarith only[g9,la,q0,y6,high.eq,o3,g8,hg,q2,wax0]
      ·linarith only[g8,q1,y6,high.eq,y2,y1,cm,q2,av,ut,y3,wax2,wax0]
    ·rcases h.vCases with q1|⟨q1,q5,j0,j2,f3,f7⟩
     ·rcases h.uCases with q2|⟨q2,j3,j4,j9,f0⟩
      ·rcases h.highCash64 high with ⟨q4,q7⟩|q4|⟨q4,q7,f1,f4⟩|⟨q4,q7,f1,f4⟩
       ·linarith only[o4,y4,q1,cm,q3,o3,g7,q0,q2,y3,wax2,q4,wax0]
       ·linarith only[q0,high.eq,g7,q1,q3,cm,y4,q2,ut,y3,wax2,q4,wax0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
        ·linarith only[ay,q7,q8]
        ·rcases step53 r (12) with j1|j1
         ·linarith only[g9,high.eq,o4,q7,j1,o3,ie,hg,q0,wax0]
         ·linarith only[q0,o4,y4,q3,o3,j1,cm,q2,ut,y3,wax2,q1,wax0]
       ·linarith only[g8,high.eq,f1,y4,o3,y2,o4,g9,q2,ut,y3,wax2,hg,wax0]
      ·linarith only[g8,high.eq,o4,q1,j4,y2,o3,hg,y4,j3,um,y3,wax2,wax0]
     ·linarith only[av,high.eq,q0,q3,ie,cm,y4,q1,ut,y3,wax2,q5,wax0]
   ·rcases h.vCases with q0|⟨q0,f8,f9,g0,g1,g2⟩
    ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j0,j2⟩|⟨q1,q5,j0,j2⟩|⟨q1,q5,j0,j2,f3⟩|⟨q1,q5,j0,j2,f3⟩
     ·linarith only[g8,q0,cm,y6,lm,q3,y4,q1,high.eq,av,wax1,wax2,wax0]
     ·rcases step53 k (13) with q2|q2
      ·rcases step53 r (10) with q4|q4
       ·linarith only[g9,hg,y1,q5,y6,high.eq,q4,lm]
       ·linarith only[high.eq,q5,q2,y1,q4,q3,cm,j0,q1,ut,wax1,wax2,wax0]
      ·linarith only[q0,j0,q2,high.eq,y6,g8,cm,y4,av,ut,wax1,wax2,wax0]
     ·rcases step53 k (13) with q2|q2
      ·linarith only[q2,g8,q0,lm,q3,high.eq,q5,wax0]
      ·linarith only[q2,cm,high.eq,y6,y2,q0,g8,q1,ut,wax1,wax2,y4,wax0]
     ·linarith only[q0,lm,g7,ie,q3,cm,high.eq,q1,ut,wax1,wax2,q5,wax0]
     ·linarith only[y4,high.eq,cm,lm,q3,ie,q5,q0,q1,ut,wax1,wax2,wax0]
    ·linarith only[q0,y4,high.eq,q3,g8,cm,high.w2,uv,ut,wax1,wax2,f8,wax0]
   ·rcases se q3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[y4,lm,g8,av,q3,high.eq,cm,high.w2,ut,y3,y7,uv,wax0]
    ·linarith only[ge8,y4,lm,g8,high.eq,q3,av,cm,high.w2,ut,y3,wax1,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,la,j5,high.w2,lm,o3,g8,o4,y4,ut,y3,y,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,j5,la,high.w2,lm,high.eq,o3,g8,o4,y4,ut,y3,y,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,la,high.w2,j5,lm,o3,g8,o4,y4,ut,y3,y,q3]

import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 7200
theorem joined71x92h256:Rules53 .p 256 ⟨227275727,3000,-214840750,88521965,89050853,-44120268,-57757872,0,7442177,5000,0,15648490,-42288581,100,1611854,2800336,4591072⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have f7:=h.pay.pole.1;have g1:=h.q.he.1;have g3:=h.q.hv.1;have g4:=h.q.hv.2;have g5:=h.q.hc;have g6:=h.q.hL;have g8:=h.q.hr;have y0:=h.q.hX;have y3:=h.cz;have y4:=h.bi;have y6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q1,q3,q9⟩|⟨q2,q1,q3,q9,j3⟩|⟨q2,q1⟩|⟨q2,q1,q3⟩|⟨q2,q1⟩|⟨q2,q1,q3⟩|⟨q2,q1,q3⟩|⟨q2,q1⟩
  ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,q8,j4⟩|⟨q0,q5,q8,j4⟩|⟨q0,q5,q8,j4⟩|⟨q0,q5,q8,j4⟩|⟨q0,q5,q8,j4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
    ·linarith only[g5,g1,g3,g4,y4,y6,y3,ezr,q2,q1,q3,q9,q0,q4]
    ·rcases step53 k (-1) with q6|q6
     ·linarith only[g5,g1,g3,g8,y6,y3,un,ez,q2,q1,q3,q9,q4,q6]
     ·linarith only[g5,g1,g4,y4,y6,y3,un,ezr,q2,q1,q3,q9,q4,q6]
   ·rcases step53 k (-1) with q4|q4
    ·linarith only[g5,g3,g4,g8,y6,y3,f7,ut,ez,q2,q1,q3,q9,q4]
    ·rcases h.vCases with q6|⟨q6,j5,j7,f0,f1,j8⟩
     ·rcases step53 r (0) with j1|j1
      ·linarith only[g5,h.q.hi,y4,y3,f7,re,ut,q2,q1,q3,q9,q4,q6,j1]
      ·linarith only[g5,y4,y3,f7,ut,ez,erz,q2,q1,q3,q9,q4,q6,j1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      linarith only[g5,h.q.hi,y4,y3,f7,q2,q1,q3,q9,q5,q6,j5,j8,ve,vr]
   ·linarith only[g5,g3,g4,y4,y6,y3,f7,ut,ez,q2,q1,q3,q9,q5,q8]
   ·linarith only[g5,g3,g4,y4,y6,y3,f7,ut,ez,q2,q1,q3,q9,q5,q8]
   ·linarith only[g5,g3,g4,y4,y6,y3,f7,ut,ez,q2,q1,q3,q9,q5,q8]
   ·linarith only[g5,g3,g4,y4,y6,y3,f7,ut,ez,q2,q1,q3,q9,q5,q8]
   ·linarith only[g5,g3,g4,y4,y6,y3,f7,ut,ez,q2,q1,q3,q9,q5,q8]
  ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,q8,j4⟩|⟨q0,q5,q8,j4⟩|⟨q0,q5,q8,j4⟩|⟨q0,q5,q8,j4⟩|⟨q0,q5,q8,j4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
    ·linarith only[g5,g1,g3,g4,y4,y6,ezr,q2,q1,q3,q9,j3,q0,q4]
    ·rcases step53 k (-1) with q6|q6
     ·linarith only[g5,g1,g3,g8,y6,un,ez,q2,q1,q3,q9,j3,q4,q6]
     ·linarith only[g5,g1,g4,y4,y6,un,ezr,q2,q1,q3,q9,j3,q4,q6]
   ·rcases step53 k (-1) with q4|q4
    ·linarith only[g5,g3,g4,g8,y6,f7,ut,ez,q2,q1,q3,q9,j3,q4]
    ·rcases h.vCases with q6|⟨q6,j5,j7,f0,f1,j8⟩
     ·rcases step53 r (0) with j1|j1
      ·linarith only[g5,h.q.hi,y4,f7,re,ut,q2,q1,q3,q9,j3,q4,q6,j1]
      ·linarith only[g5,y4,f7,ut,ez,erz,q2,q1,q3,q9,j3,q4,q6,j1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      linarith only[g5,h.q.hi,y4,f7,q2,q1,q3,q9,j3,q5,q6,j5,j8,ve,vr]
   ·linarith only[g5,g3,g4,y4,y6,f7,ut,ez,q2,q1,q3,q9,j3,q5,q8]
   ·linarith only[g5,g3,g4,y4,y6,f7,ut,ez,q2,q1,q3,q9,j3,q5,q8]
   ·linarith only[g5,g3,g4,y4,y6,f7,ut,ez,q2,q1,q3,q9,j3,q5,q8]
   ·linarith only[g5,g3,g4,y4,y6,f7,ut,ez,q2,q1,q3,q9,j3,q5,q8]
   ·linarith only[g5,g3,g4,y4,y6,f7,ut,ez,q2,q1,q3,q9,j3,q5,q8]
  ·linarith only[g5,g6,y0,g1,g3,g4,g8,y4,y3,un,ut,erz,q2,q1]
  ·linarith only[g5,g6,y0,g1,g3,g4,g8,y4,un,ut,erz,q2,q1,q3]
  ·linarith only[g5,g6,y0,g1,g3,g4,g8,y4,y3,un,ut,erz,q2,q1]
  ·linarith only[g5,g6,g3,g4,y4,y6,y3,un,ut,ez,kwz,q2,q1,q3]
  ·linarith only[g5,g6,y0,g3,g4,y4,y6,un,ut,ez,kwz,q2,q1,q3]
  ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
   ·linarith only[g3,ez,kwz,q2,q0]
   ·linarith only[g5,g6,y0,g1,g3,g4,y4,y6,y3,un,ut,kwz,q1,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g2:=h.q.he.2;have g3:=h.q.hv.1;have g4:=h.q.hv.2;have y0:=h.q.hX;have y3:=h.cz;have y4:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q1⟩|⟨q2,q1,q3⟩|⟨q2,q1,q3⟩|⟨q2,q1⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,y0,g2,g3,g4,h.q.hK,y4,h.so,y3,un,ut,cm,hg,q1,q0]
   ·linarith only[h.q.hL,y0,g2,g3,g4,h.q.ha,y4,h.so,y3,un,ut,cm,hg,q2,q1,q0]
  ·linarith only[h.q.hL,y0,g3,g4,y4,h.so,y3,un,ut,cm,ie,gr,her,q1,q3]
  ·rcases h.vCases with q0|⟨q0,q5,q8,j4,f6,f4⟩
   ·rcases h.bucket hg with q4|⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0⟩
    ·linarith only[h.q.hc,y0,g2,y4,y3,un,ut,ef,her,hw,q2,q1,q3,q0,q4]
    ·linarith only[y0,g2,g3,g4,y4,h.so,y3,un,ut,gr,q2,q1,q3,q4,j0]
    ·linarith only[y0,g2,g3,g4,y4,h.so,y3,un,ut,gr,q2,q1,q3,q4,j0]
    ·linarith only[y0,g2,g3,g4,y4,h.so,y3,un,ut,gr,q2,q1,q3,q4,j0]
   ·linarith only[y0,g4,y4,h.so,y3,h.pay.pole.1,cm,ie,gr,her,q2,q1,q3,q0,f4]
  ·linarith only[h.q.hL,y0,g2,g4,y4,y3,un,ut,uv,cm,ef,gr,hw,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g2:=h.q.he.2;have g3:=h.q.hv.1;have g4:=h.q.hv.2;have g5:=h.q.hc;have y3:=h.cz;have y4:=h.bi;have y6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[g5,g2,g3,g4,h.q.ha,y4,y6,y3,un,ut,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[g5,g2,g3,g4,y4,y6,y3,un,ut,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[g5,g2,g3,g4,h.q.ha,y4,y6,y3,un,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[g5,g2,g3,g4,y4,y6,y3,un,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[g5,g2,g3,g4,h.q.ha,y4,y6,y3,un,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[g5,g2,g3,g4,y4,y6,y3,un,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases step53 w (1) with q0|q0
    ·rcases h.vCases with q4|⟨q4,j0,j6,j9,f3,f5⟩
     ·rcases step53 k (-1) with q6|q6
      ·linarith only[g3,h.q.hs,re,ie,hk,q0,q6]
      ·linarith only[g5,y4,y6,y3,re,un,ut,hk,q7,wax0,wax1,wax2,q0,q4,q6]
     ·have vr:=hv q4
      linarith only[g5,g2,g4,y4,y6,y3,h.pay.pole.1,hs,q7,wax0,wax1,wax2,q4,f5,vr]
    ·linarith only[g5,g2,g3,y4,y6,y3,un,ut,ie,hk,q7,wax0,wax1,wax2,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[g2,g3,g4,h.q.ha,y4,y6,y3,un,ut,cm,hk,hL,lmu,xmu,q7,y,q0]
   ·linarith only[g3,g4,y4,y6,y3,re,un,ut,cm,ie,hk,lmu,xmu,q7,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have f7:=h.pay.pole.1;have g2:=h.q.he.2;have g3:=h.q.hv.1;have g4:=h.q.hv.2;have g5:=h.q.hc;have g6:=h.q.hL;have g9:=h.q.ha;have y0:=h.q.hX;have y3:=h.cz;have y4:=h.bi;have y6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,j2⟩|⟨q7,j2⟩|⟨q7,j2⟩
  ·specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[g3,g4,g9,h.b0,y6,hg,hw,high.eq,wax0]
   ·linarith only[g3,g4,g9,h.b0,y6,hg,hw,high.eq,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (127) with q0|q0
    ·linarith only[g2,g3,g4,g9,h.b0,y6,hg,high.eq,wax0,q0]
    ·linarith only[g3,g4,h.b0,y6,ie,hw,wax0,q0]
   ·linarith only[g5,g6,y0,g3,g4,y4,y6,y3,un,ut,hg,ie,la,high.eq,wax0,wax1]
   ·linarith only[g5,g3,g4,y4,y6,y3,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[g5,g6,g3,g4,y4,y6,y3,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2]
   ·linarith only[g5,y0,g2,g3,g4,y4,y3,un,ut,lm,high.eq,high.w2,q7,wax0,wax1,wax2]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[g5,g6,y0,g2,g3,g4,y4,y3,un,ut,lm,high.eq,high.w2,q7,wax0,wax1]
    ·linarith only[g5,g6,y0,g2,g3,g4,y4,y3,un,ut,lm,high.eq,high.w2,q7,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q7 with q0|⟨q0,q5⟩|q0
   ·linarith only[g6,y0,g3,g4,y4,y6,y3,un,ut,ie,la,high.eq,q7,j2,y,q0]
   ·linarith only[y0,g3,g4,y4,y6,y3,un,ut,ie,la,high.eq,q7,j2,y,q0,q5]
   ·linarith only[g6,y0,g2,g3,g4,y4,y3,un,ut,lm,high.eq,high.w2,q7,j2,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q7 with q0|⟨q0,q5,q8⟩|q0
   ·linarith only[g6,y0,g3,g4,y4,y6,y3,un,ut,ie,la,high.eq,q7,j2,y,q0]
   ·rcases h.mains60 high with ⟨q4,j0⟩|⟨q4,j0,j6,j9⟩|⟨q4,j0,j6,j9⟩|⟨q4,j0,j6,j9,f3⟩|⟨q4,j0,j6,j9,f3⟩
    ·rcases h.uCases with q6|⟨q6,j5,j7,f0,f1⟩
     ·rcases splitGap53 h.modT (by decide) (0) with j1|j1
      ·linarith only[q4,q6,j1]
      ·rcases splitGap53 h.q.hp (by decide) (255) with f2|f2
       ·linarith only[g2,g3,g4,g9,lm,q7,f2]
       ·linarith only[g3,g4,y4,y6,y3,un,ie,q7,j2,y,q0,q5,q8,j1,f2]
     ·linarith only[g2,g3,g4,y4,y6,y3,um,high.eq,q7,j2,y,q0,q5,q8,q4,j7]
    ·rcases splitGap53 h.q.hp (by decide) (255) with q6|q6
     ·linarith only[g2,g3,g4,g9,lm,q7,q6]
     ·linarith only[y4,y6,y3,f7,ut,ie,high.eq,q7,j2,y,q0,q5,q8,j0,j6,q6]
    ·rcases h.vCases with q6|⟨q6,j5,j7,f0,f1,j8⟩
     ·rcases step53 b (0) with j1|j1
      ·linarith only[h.q.hi,y3,f7,ut,lm,la,high.eq,q7,j2,y,q0,q5,q8,j0,q6,j1]
      ·linarith only[g2,y4,j0,q6,j1]
     ·linarith only[g2,h.q.hi,high.w2,j6,q6,j5]
    ·linarith only[g3,g4,y4,y6,y3,f7,ut,ie,high.eq,q7,j2,y,q0,q5,q8,j0]
    ·linarith only[g3,g4,y4,y6,y3,f7,ut,ie,high.eq,q7,j2,y,q0,q5,q8,j0]
   ·linarith only[g6,y0,g2,g3,g4,y4,y3,un,ut,lm,high.eq,high.w2,q7,j2,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g6,y0,g3,g4,y4,y6,y3,un,ut,cm,ie,lm,la,high.eq,j2,y]

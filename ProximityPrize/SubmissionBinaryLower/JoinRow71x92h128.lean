import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 7200
theorem joined71x92h128:Rules53 .p 128 ⟨227275727,3000,-214840750,88521965,89050853,-44120268,-57757872,0,7442177,5000,0,15648490,-42288581,100,1611854,2800336,4591072⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g2:=h.pay.pole.1;have g6:=h.q.he.1;have g8:=h.q.hv.1;have g9:=h.q.hv.2;have y0:=h.q.hc;have y1:=h.q.hL;have y3:=h.q.hr;have y5:=h.q.hX;have y9:=h.cz;have o0:=h.bi;have o2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q1,q5,j0⟩|⟨q2,q1,q5,j0,j5⟩|⟨q2,q1⟩|⟨q2,q1,q5⟩|⟨q2,q1⟩|⟨q2,q1,q5⟩|⟨q2,q1,q5⟩|⟨q2,q1⟩
  ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,q9,j6⟩|⟨q0,q6,q9,j6⟩|⟨q0,q6,q9,j6⟩|⟨q0,q6,q9,j6⟩|⟨q0,q6,q9,j6⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
    ·linarith only[y0,g6,g8,g9,o0,o2,y9,ezr,q2,q1,q5,j0,q0,q3]
    ·rcases step53 k (-1) with q4|q4
     ·linarith only[y0,g6,g8,y3,o2,y9,un,ez,q2,q1,q5,j0,q3,q4]
     ·linarith only[y0,g6,g9,o0,o2,y9,un,ezr,q2,q1,q5,j0,q3,q4]
   ·rcases step53 k (-1) with q3|q3
    ·linarith only[y0,g8,g9,y3,o2,y9,g2,ut,ez,q2,q1,q5,j0,q3]
    ·rcases h.vCases with q4|⟨q4,j1,j4,j7,f2,f0⟩
     ·rcases step53 r (0) with q8|q8
      ·linarith only[y0,h.q.hi,o0,y9,g2,re,ut,q2,q1,q5,j0,q3,q4,q8]
      ·linarith only[y0,o0,y9,g2,ut,ez,erz,q2,q1,q5,j0,q3,q4,q8]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[y0,h.q.hi,o0,y9,g2,q2,q1,q5,j0,q6,q4,j1,f0,ve,vr]
   ·linarith only[y0,g8,g9,o0,o2,y9,g2,ut,ez,q2,q1,q5,j0,q6,q9]
   ·linarith only[y0,g8,g9,o0,o2,y9,g2,ut,ez,q2,q1,q5,j0,q6,q9]
   ·linarith only[y0,g8,g9,o0,o2,y9,g2,ut,ez,q2,q1,q5,j0,q6,q9]
   ·linarith only[y0,g8,g9,o0,o2,y9,g2,ut,ez,q2,q1,q5,j0,q6,q9]
   ·linarith only[y0,g8,g9,o0,o2,y9,g2,ut,ez,q2,q1,q5,j0,q6,q9]
  ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,q9,j6⟩|⟨q0,q6,q9,j6⟩|⟨q0,q6,q9,j6⟩|⟨q0,q6,q9,j6⟩|⟨q0,q6,q9,j6⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
    ·linarith only[y0,g6,g8,g9,o0,o2,ezr,q2,q1,q5,j0,j5,q0,q3]
    ·rcases step53 k (-1) with q4|q4
     ·linarith only[y0,g6,g8,y3,o2,un,ez,q2,q1,q5,j0,j5,q3,q4]
     ·linarith only[y0,g6,g9,o0,o2,un,ezr,q2,q1,q5,j0,j5,q3,q4]
   ·rcases step53 k (-1) with q3|q3
    ·linarith only[y0,g8,g9,y3,o2,g2,ut,ez,q2,q1,q5,j0,j5,q3]
    ·rcases h.vCases with q4|⟨q4,j1,j4,j7,f2,f0⟩
     ·rcases step53 r (0) with q8|q8
      ·linarith only[y0,h.q.hi,o0,g2,re,ut,q2,q1,q5,j0,j5,q3,q4,q8]
      ·linarith only[y0,o0,g2,ut,ez,erz,q2,q1,q5,j0,j5,q3,q4,q8]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[y0,h.q.hi,o0,g2,q2,q1,q5,j0,j5,q6,q4,j1,f0,ve,vr]
   ·linarith only[y0,g8,g9,o0,o2,g2,ut,ez,q2,q1,q5,j0,j5,q6,q9]
   ·linarith only[y0,g8,g9,o0,o2,g2,ut,ez,q2,q1,q5,j0,j5,q6,q9]
   ·linarith only[y0,g8,g9,o0,o2,g2,ut,ez,q2,q1,q5,j0,j5,q6,q9]
   ·linarith only[y0,g8,g9,o0,o2,g2,ut,ez,q2,q1,q5,j0,j5,q6,q9]
   ·linarith only[y0,g8,g9,o0,o2,g2,ut,ez,q2,q1,q5,j0,j5,q6,q9]
  ·linarith only[y0,y1,y5,g6,g8,g9,y3,o0,y9,un,ut,erz,q2,q1]
  ·linarith only[y0,y1,y5,g6,g8,g9,y3,o0,un,ut,erz,q2,q1,q5]
  ·linarith only[y0,y1,y5,g6,g8,g9,y3,o0,y9,un,ut,erz,q2,q1]
  ·linarith only[y0,y1,g8,g9,o0,o2,y9,un,ut,ez,kwz,q2,q1,q5]
  ·linarith only[y0,y1,y5,g8,g9,o0,o2,un,ut,ez,kwz,q2,q1,q5]
  ·rcases splitGap53 h.q.hp (by decide) (31) with q0|q0
   ·linarith only[g8,ez,kwz,q2,q0]
   ·rcases splitMultiple53 hb0 (by decide) (-3) with q3|q3
    ·linarith only[y0,y1,y5,g8,g9,o0,o2,y9,un,ut,ez,kwz,q1,q3]
    ·rcases h.zeros60 with ⟨q4,j1⟩|⟨q4,j1⟩|⟨q4,j1,j4,j7⟩|⟨q4,j1,j4,j7⟩|⟨q4,j1,j4,j7⟩|⟨q4,j1,j4,j7⟩|⟨q4,j1,j4,j7⟩
     ·rcases h.uCases with q8|⟨q8,f3,f6,f7,f8⟩
      ·linarith only[y0,y1,y5,g6,g8,g9,o0,o2,y9,q1,q0,q3,q4,q8]
      ·linarith only[y0,y1,y5,g9,o0,y9,uv,uk,ez,q2,q1,q0,q4,q8]
     ·rcases step53 k (-1) with q8|q8
      ·linarith only[y0,y1,y5,g6,g8,o2,y9,g2,ut,ez,q1,q0,q3,q8]
      ·linarith only[y0,y1,y5,g6,o0,o2,y9,g2,ut,ez,q2,q1,q0,q8]
     ·linarith only[y0,y1,y5,g8,g9,o0,o2,y9,g2,ut,ez,q2,q1,j1,j4]
     ·linarith only[y0,y1,y5,g8,g9,o0,o2,y9,g2,ut,ez,q2,q1,j1,j4]
     ·linarith only[y0,y1,y5,g8,g9,o0,o2,y9,g2,ut,ez,q2,q1,j1,j4]
     ·linarith only[y0,y1,y5,g8,g9,o0,o2,y9,g2,ut,ez,q2,q1,j1,j4]
     ·linarith only[y0,y1,y5,g8,g9,o0,o2,y9,g2,ut,ez,q2,q1,j1,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.q.he.2;have g8:=h.q.hv.1;have g9:=h.q.hv.2;have y5:=h.q.hX;have y9:=h.cz;have o0:=h.bi;have o2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q1⟩|⟨q2,q1,q5⟩|⟨q2,q1,q5⟩|⟨q2,q1⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,y5,g7,g8,g9,h.q.hK,o0,o2,y9,un,ut,cm,hg,q1,q0]
   ·linarith only[h.q.hL,y5,g7,g8,g9,h.q.ha,o0,o2,y9,un,ut,cm,hg,q2,q1,q0]
  ·linarith only[h.q.hL,y5,g8,g9,o0,o2,y9,un,ut,cm,ie,gr,her,q1,q5]
  ·rcases h.vCases with q0|⟨q0,q6,q9,j6,g1,f4⟩
   ·rcases h.bucket hg with q3|⟨q3,j2⟩|⟨q3,j2⟩|⟨q3,j2⟩
    ·linarith only[h.q.hc,y5,g7,o0,y9,un,ut,ef,her,hw,q2,q1,q5,q0,q3]
    ·linarith only[y5,g7,g8,g9,o0,o2,y9,un,ut,gr,q2,q1,q5,q3,j2]
    ·linarith only[y5,g7,g8,g9,o0,o2,y9,un,ut,gr,q2,q1,q5,q3,j2]
    ·linarith only[y5,g7,g8,g9,o0,o2,y9,un,ut,gr,q2,q1,q5,q3,j2]
   ·rcases hf with q3|q3
    ·linarith only[y5,g7,g9,o0,o2,y9,h.pay.pole.1,cm,hg,q2,q1,q5,q0,f4,q3]
    ·linarith only[y5,g7,g9,o0,o2,y9,h.pay.pole.1,cm,hg,q2,q1,q5,q0,q6,f4,q3]
  ·linarith only[h.q.hL,y5,g7,g9,o0,y9,un,ut,uv,cm,ef,gr,hw,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.q.he.2;have g8:=h.q.hv.1;have g9:=h.q.hv.2;have y0:=h.q.hc;have y9:=h.cz;have o0:=h.bi;have o2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[y0,g7,g8,g9,h.q.ha,o0,o2,y9,un,ut,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[y0,g7,g8,g9,o0,o2,y9,un,ut,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[y0,g7,g8,g9,h.q.ha,o0,o2,y9,un,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[y0,g7,g8,g9,o0,o2,y9,un,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[y0,g7,g8,g9,h.q.ha,o0,o2,y9,un,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[y0,g7,g8,g9,o0,o2,y9,un,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases step53 w (1) with q0|q0
    ·rcases h.vCases with q3|⟨q3,j2,j9,f1,f5,f9⟩
     ·rcases step53 k (-1) with q4|q4
      ·linarith only[g8,h.q.hs,re,ie,hk,q0,q4]
      ·linarith only[y0,o0,o2,y9,re,un,ut,hk,q7,wax0,wax1,wax2,q0,q3,q4]
     ·have vr:=hv q3
      linarith only[y0,g7,g9,o0,o2,y9,h.pay.pole.1,hs,q7,wax0,wax1,wax2,q3,f9,vr]
    ·linarith only[y0,g7,g8,o0,o2,y9,un,ut,ie,hk,q7,wax0,wax1,wax2,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[g7,g8,g9,h.q.ha,o0,o2,y9,un,ut,cm,hk,hL,lmu,xmu,q7,y,q0]
   ·linarith only[g8,g9,o0,o2,y9,re,un,ut,cm,ie,hk,lmu,xmu,q7,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g2:=h.pay.pole.1;have g7:=h.q.he.2;have g8:=h.q.hv.1;have g9:=h.q.hv.2;have y0:=h.q.hc;have y1:=h.q.hL;have y4:=h.q.ha;have y5:=h.q.hX;have y9:=h.cz;have o0:=h.bi;have o2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,j3⟩|⟨q7,j3⟩|⟨q7,j3⟩
  ·specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[g8,g9,y4,h.b0,o2,hg,hw,high.eq,wax0]
   ·linarith only[g8,g9,y4,h.b0,o2,hg,hw,high.eq,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
    ·linarith only[g7,g8,g9,y4,h.b0,o2,hg,high.eq,wax0,q0]
    ·linarith only[g8,g9,h.b0,o2,ie,hw,wax0,q0]
   ·linarith only[y0,y1,y5,g8,g9,o0,o2,y9,un,ut,hg,ie,la,high.eq,wax0,wax1]
   ·rcases step53 r (102) with q0|q0
    ·linarith only[y0,g8,g9,y4,y9,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,q0]
    ·linarith only[y0,g7,g8,g9,o0,o2,y9,un,ut,q7,wax0,wax1,wax2,wax3,q0]
   ·rcases splitGap53 h.q.hp (by decide) (44) with q0|q0
    ·linarith only[y0,y1,g7,g8,g9,y4,y9,un,ut,hg,la,high.eq,wax0,wax1,wax2,q0]
    ·linarith only[y0,y1,g8,g9,o0,o2,y9,un,ut,ie,q7,wax0,wax1,wax2,q0]
   ·linarith only[y0,y5,g7,g8,g9,o0,y9,un,ut,lm,high.eq,high.w2,q7,wax0,wax1,wax2]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[y0,y1,y5,g7,g8,g9,o0,y9,un,ut,lm,high.eq,high.w2,q7,wax0,wax1]
    ·linarith only[y0,y1,y5,g7,g8,g9,o0,y9,un,ut,lm,high.eq,high.w2,q7,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q7 with q0|⟨q0,q6⟩|q0
   ·linarith only[y1,y5,g8,g9,o0,o2,y9,un,ut,ie,la,high.eq,q7,j3,y,q0]
   ·linarith only[y5,g8,g9,o0,o2,y9,un,ut,ie,la,high.eq,q7,j3,y,q0,q6]
   ·linarith only[y1,y5,g7,g8,g9,o0,y9,un,ut,lm,high.eq,high.w2,q7,j3,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q7 with q0|⟨q0,q6,q9⟩|q0
   ·linarith only[y1,y5,g8,g9,o0,o2,y9,un,ut,ie,la,high.eq,q7,j3,y,q0]
   ·rcases h.mains60 high with ⟨q3,j2⟩|⟨q3,j2,j9,f1⟩|⟨q3,j2,j9,f1⟩|⟨q3,j2,j9,f1,f5⟩|⟨q3,j2,j9,f1,f5⟩
    ·rcases h.uCases with q4|⟨q4,j1,j4,j7,f2⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
      ·linarith only[q3,q4,q8]
      ·rcases splitGap53 h.q.hp (by decide) (127) with j8|j8
       ·linarith only[g7,g8,g9,y4,lm,q7,j8]
       ·linarith only[g8,g9,o0,o2,y9,un,ie,q7,j3,y,q0,q6,q9,q8,j8]
     ·rcases h.cash67 with q8|⟨q8,f3⟩
      ·linarith only[q3,q8]
      ·rcases step53 r (257) with j8|j8
       ·linarith only[g8,g9,ie,lm,q7,j4,j8]
       ·linarith only[g7,g8,g9,o0,o2,y9,um,q7,j3,y,q0,q6,q9,q3,j8]
    ·rcases splitGap53 h.q.hp (by decide) (127) with q4|q4
     ·linarith only[g7,g8,g9,y4,lm,q7,q4]
     ·rcases h.vCases with q8|⟨q8,f3,f6,f7,f8,g0⟩
      ·linarith only[g9,o0,y9,g2,ut,high.eq,q7,j3,y,q0,q6,q9,j2,j9,q4,q8]
      ·linarith only[g7,g9,o0,y9,g2,high.eq,high.w2,q7,j3,y,q0,q6,q9,q8,f3,g0]
    ·rcases h.vCases with q4|⟨q4,j1,j4,j7,f2,f0⟩
     ·rcases step53 b (0) with q8|q8
      ·linarith only[h.q.hi,y9,g2,ut,lm,la,high.eq,q7,j3,y,q0,q6,q9,j2,q4,q8]
      ·linarith only[g7,o0,j2,q4,q8]
     ·linarith only[g7,h.q.hi,high.w2,j9,q4,j1]
    ·linarith only[g8,g9,o0,o2,y9,g2,ut,ie,high.eq,q7,j3,y,q0,q6,q9,j2]
    ·linarith only[g8,g9,o0,o2,y9,g2,ut,ie,high.eq,q7,j3,y,q0,q6,q9,j2]
   ·linarith only[y1,y5,g7,g8,g9,o0,y9,un,ut,lm,high.eq,high.w2,q7,j3,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y1,y5,g8,g9,o0,o2,y9,un,ut,cm,ie,lm,la,high.eq,j3,y]

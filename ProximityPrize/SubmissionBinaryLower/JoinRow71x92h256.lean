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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q1,q3,q8⟩|⟨q2,q1,q3,q8,j1⟩|⟨q2,q1⟩|⟨q2,q1,q3⟩|⟨q2,q1⟩|⟨q2,q1,q3⟩|⟨q2,q1,q3⟩|⟨q2,q1⟩
  ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,q7,j2⟩|⟨q0,q5,q7,j2⟩|⟨q0,q5,q7,j2⟩|⟨q0,q5,q7,j2⟩|⟨q0,q5,q7,j2⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ezr,q2,q1,q3,q8,q0,q4]
    ·rcases step53 k (-1) with q6|q6
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.cz,un,ez,q2,q1,q3,q8,q4,q6]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,un,ezr,q2,q1,q3,q8,q4,q6]
   ·rcases step53 k (-1) with q4|q4
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.cz,h.pay.pole.1,ut,ez,q2,q1,q3,q8,q4]
    ·rcases h.vCases with q6|⟨q6,j3,j5,j8,j9,j6⟩
     ·rcases step53 r (0) with j0|j0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,re,ut,q2,q1,q3,q8,q4,q6,j0]
      ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,ez,erz,q2,q1,q3,q8,q4,q6,j0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,q2,q1,q3,q8,q5,q6,j3,j6,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,q2,q1,q3,q8,q5,q7]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,q2,q1,q3,q8,q5,q7]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,q2,q1,q3,q8,q5,q7]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,q2,q1,q3,q8,q5,q7]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,q2,q1,q3,q8,q5,q7]
  ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,q7,j2⟩|⟨q0,q5,q7,j2⟩|⟨q0,q5,q7,j2⟩|⟨q0,q5,q7,j2⟩|⟨q0,q5,q7,j2⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,ezr,q2,q1,q3,q8,j1,q0,q4]
    ·rcases step53 k (-1) with q6|q6
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,un,ez,q2,q1,q3,q8,j1,q4,q6]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,un,ezr,q2,q1,q3,q8,j1,q4,q6]
   ·rcases step53 k (-1) with q4|q4
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pole.1,ut,ez,q2,q1,q3,q8,j1,q4]
    ·rcases h.vCases with q6|⟨q6,j3,j5,j8,j9,j6⟩
     ·rcases step53 r (0) with j0|j0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,re,ut,q2,q1,q3,q8,j1,q4,q6,j0]
      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ez,erz,q2,q1,q3,q8,j1,q4,q6,j0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,q2,q1,q3,q8,j1,q5,q6,j3,j6,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,q2,q1,q3,q8,j1,q5,q7]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,q2,q1,q3,q8,j1,q5,q7]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,q2,q1,q3,q8,j1,q5,q7]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,q2,q1,q3,q8,j1,q5,q7]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,q2,q1,q3,q8,j1,q5,q7]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,erz,q2,q1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,un,ut,erz,q2,q1,q3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,erz,q2,q1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ez,kwz,q2,q1,q3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,ez,kwz,q2,q1,q3]
  ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
   ·linarith only[h.q.hv.1,ez,kwz,q2,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,kwz,q1,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q1⟩|⟨q2,q1,q3⟩|⟨q2,q1,q3⟩|⟨q2,q1⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,un,ut,cm,hg,q1,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,q2,q1,q0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,cm,ie,gr,her,q1,q3]
  ·rcases h.vCases with q0|⟨q0,q5,q7,j2,f4,f2⟩
   ·rcases h.bucket hg with q4|⟨q4,q9⟩|⟨q4,q9⟩|⟨q4,q9⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,un,ut,ef,her,hw,q2,q1,q3,q0,q4]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,gr,q2,q1,q3,q4,q9]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,gr,q2,q1,q3,q4,q9]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,gr,q2,q1,q3,q4,q9]
   ·linarith only[h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,cm,ie,gr,her,q2,q1,q3,q0,f2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,uv,cm,ef,gr,hw,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g0:=h.q.he.2;have g1:=h.q.hv.1;have g2:=h.q.hv.2;have g3:=h.q.hc;have y0:=h.cz;have y1:=h.bi;have y3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[g3,g0,g1,g2,h.q.ha,y1,y3,y0,un,ut,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[g3,g0,g1,g2,y1,y3,y0,un,ut,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[g3,g0,g1,g2,h.q.ha,y1,y3,y0,un,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[g3,g0,g1,g2,y1,y3,y0,un,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[g3,g0,g1,g2,h.q.ha,y1,y3,y0,un,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[g3,g0,g1,g2,y1,y3,y0,un,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases step53 w (1) with q0|q0
    ·rcases h.vCases with q4|⟨q4,q9,j4,j7,f1,f3⟩
     ·rcases step53 k (-1) with q6|q6
      ·linarith only[g1,h.q.hs,re,ie,hk,q0,q6]
      ·linarith only[g3,y1,y3,y0,re,un,ut,hk,g0x0,wax0,wax1,wax2,q0,q4,q6]
     ·have vr:=hv q4
      linarith only[g3,g0,g2,y1,y3,y0,h.pay.pole.1,hs,g0x0,wax0,wax1,wax2,q4,f3,vr]
    ·linarith only[g3,g0,g1,y1,y3,y0,un,ut,ie,hk,g0x0,wax0,wax1,wax2,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[g0,g1,g2,h.q.ha,y1,y3,y0,un,ut,cm,hk,hL,lmu,xmu,g0x0,y,q0]
   ·linarith only[g1,g2,y1,y3,y0,re,un,ut,cm,ie,hk,lmu,xmu,g0x0,y,q0]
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
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (127) with q0|q0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,hw,wax0,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with q0|⟨q0,q5⟩|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ie,la,high.eq,g0x0,g0x1,y,q0]
   ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ie,la,high.eq,g0x0,g0x1,y,q0,q5]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,lm,high.eq,high.w2,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q0|⟨q0,q5,q7⟩|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,ie,la,high.eq,g0x0,g0x1,y,q0]
   ·rcases h.mains60 high with ⟨q4,q9⟩|⟨q4,q9,j4,j7⟩|⟨q4,q9,j4,j7⟩|⟨q4,q9,j4,j7,f1⟩|⟨q4,q9,j4,j7,f1⟩
    ·rcases h.uCases with q6|⟨q6,j3,j5,j8,j9⟩
     ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
      ·linarith only[q4,q6,j0]
      ·rcases splitGap53 h.q.hp (by decide) (255) with f0|f0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,f0]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ie,g0x0,g0x1,y,q0,q5,q7,j0,f0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,um,high.eq,g0x0,g0x1,y,q0,q5,q7,q4,j5]
    ·rcases splitGap53 h.q.hp (by decide) (255) with q6|q6
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q6]
     ·linarith only[h.bi,h.so,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,g0x1,y,q0,q5,q7,q9,j4,q6]
    ·rcases h.vCases with q6|⟨q6,j3,j5,j8,j9,j6⟩
     ·rcases step53 b (0) with j0|j0
      ·linarith only[h.q.hi,h.cz,h.pay.pole.1,ut,lm,la,high.eq,g0x0,g0x1,y,q0,q5,q7,q9,q6,j0]
      ·linarith only[h.q.he.2,h.bi,q9,q6,j0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j4,q6,j3]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,g0x1,y,q0,q5,q7,q9]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ie,high.eq,g0x0,g0x1,y,q0,q5,q7,q9]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,lm,high.eq,high.w2,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,cm,ie,lm,la,high.eq,g0x1,y]

import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P

section UnitLocalA64At1024x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalA64At1024x65_0:Rules53 .a 1024 ⟨18639843,17484404,-16421113,4946886,8621966,-13568252,0,0,4505203,50,246860,3638874,-8037976,2213976,464825,214595,368996⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q1,q6,g1⟩|⟨q2,q1,q6,g1,y1⟩|⟨q2,q1⟩|⟨q2,q1,q6⟩|⟨q2,q1⟩|⟨q2,q1,q6⟩|⟨q2,q1,q6⟩|⟨q2,q1⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q2,q1,q6,g1]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,q2,q1,q6,g1,y1]
  ·rcases h.zeros60 with ⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,q2,q1,q9]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,rb,ez,ezr,q2,q1,q9]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,erz,q2,q1,q0,q5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,q2,q1,q5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,re,ut,erz,q2,q1,q0,j1,q5]
   ·rcases h.noGPay with q3|⟨q3,j3⟩|q3
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q3]
    ·linarith only[q0,q3]
    ·rcases step53 k (289) with q4|q4
     ·rcases step53 p (4059) with q7|q7
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q2,q1,q5,q4,q7]
      ·rcases step53 k (288) with q8|q8
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q2,q1,q5,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,q7,q8]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,q2,q1,q5,q3,q4]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,q2,q1,q5]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ut,rb,ez,ezr,erz,q2,q1,q6]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,rb,ez,ezr,erz,q2,q1]
  ·rcases splitGap53 h.q.hp (by decide) (127) with q0|q0
   ·linarith only[h.q.hv.1,ez,kwz,q2,q0]
   ·rcases h.neg hz with q3|⟨q3,j3⟩
    ·rcases h.vCases with q4|⟨q4,j2,g5,g2,g7,g0⟩
     ·rcases h.uCases with q7|⟨q7,j8,j9,g3,y4⟩
      ·rcases h.zeros60 with ⟨q8,j4⟩|⟨q8,j4⟩|⟨q8,j4,j6,j7⟩|⟨q8,j4,j6,j7⟩|⟨q8,j4,j6,j7⟩|⟨q8,j4,j6,j7⟩|⟨q8,j4,j6,j7⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,q2,q1,q6,q0,q4,q7,q8]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j5|j5
        ·rcases step53 r (256) with j0|j0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,q1,q6,q0,q4,q7,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ay,ez,q2,q1,q6,q4,q7,j4,j5,j0]
        ·rcases step53 w (0) with j0|j0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,q2,q1,q6,q0,q4,q7,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ez,q2,q1,q6,q7,j0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,q2,q1,q6,q4,q7,j4,j6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,q2,q1,q6,q4,q7,j4,j6,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,q2,q1,q6,q4,q7,j4,j6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,q2,q1,q6,q4,q7,j4,j6,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,q2,q1,q6,q4,q7,j4,j6,j7]
      ·rcases h.fix with q8|⟨q8,j4,j6⟩
       ·linarith only[j8,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,ez,q2,q1,q6,q3,q4,q7,j9,j6]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,q2,q1,q6,q3,q4,g2,g0,ve]
    ·rcases h.vCases with q4|⟨q4,j2,g5,g2,g7,g0⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,um,ut,kwz,q2,q1,q6,q0,q3,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,q2,q1,q6,j3,q4,g0,ve]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,uk,ez,kwz,q2,q1,q6]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ez,kwz,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q1⟩|⟨q2,q1,q6⟩|⟨q2,q1,q6⟩|⟨q2,q1⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,q1,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q2,q1,q0]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,q2,q6,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,q1,q6,q0]
  ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,q2,q1,q6]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have t0:=h.q.he.2;have t3:=h.q.hc;have t5:=h.q.hi;have w0:=h.cz;have w3:=h.b0;have w4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t3,t0,t5,h.q.ha,w3,w4,w0,o8,o5,ut,av,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[t3,t0,t5,w3,w4,w0,o8,o5,un,uv,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t3,t0,t5,h.q.ha,w3,w4,w0,o8,o5,ut,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t3,t0,t5,w3,w4,w0,o8,o5,un,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t3,t0,t5,h.q.ha,w3,w4,w0,o8,o5,ut,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t3,t0,t5,w3,w4,w0,o8,o5,un,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q9,j1,q5,g8,y5⟩
    ·rcases step53 w (0) with q3|q3
     ·linarith only[t3,t5,h.bi,w0,o8,re,ut,ur,ue,hk,g0x0,wax0,wax1,wax2,q0,q3]
     ·linarith only[t3,t0,h.q.hv.1,w3,w4,w0,o8,re,ut,uk,hs,g0x0,wax0,wax1,wax2,q3]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·linarith only[t0,vr,q3]
     ·linarith only[t3,t0,t5,w3,w4,w0,o8,o5,hk,g0x0,wax0,wax1,wax2,q0,y5,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t0,t5,h.q.hv.1,w3,w4,w0,o8,o5,un,av,ue,cm,hs,lmu,xmu,g0x0,y,q0]
   ·rcases nearDiv53 nuq with q3|⟨q3,j3⟩
    ·linarith only[t0,t5,h.bi,w0,o8,ut,uv,cm,ie,hk,hs,lmu,xmu,g0x0,y,q0,q3]
    ·rcases h.bucket hg with q4|⟨q4,j2⟩|⟨q4,j2⟩|⟨q4,j2⟩
     ·linarith only[g0x0,q4]
     ·linarith only[t0,t5,w3,w4,w0,o8,o5,ut,ue,hk,rv,xmu,g0x0,y,q3,j3,j2]
     ·rcases h.vCases with q7|⟨q7,j8,j9,g3,y4,y6⟩
      ·rcases step53 w (0) with q8|q8
       ·linarith only[t5,h.bi,w0,o8,re,ut,ur,ue,hk,xmu,y,q3,j3,q4,j2,q7,q8]
       ·linarith only[t0,h.q.hv.1,w3,w4,w0,o8,re,ut,uk,hs,xmu,y,q3,j3,q4,j2,q8]
      ·have vr:=hv q7
       rcases splitGap53 h.q.hp (by decide) (0) with q8|q8
       ·linarith only[t0,vr,q8]
       ·linarith only[t0,t5,w3,w4,w0,o8,o5,hk,xmu,y,q3,j3,q4,j2,q7,y6,q8]
     ·linarith only[t0,t5,w3,w4,w0,o8,o5,ut,ue,cm,hk,rv,xmu,y,q3,j3,j2]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5,g8⟩|⟨q0,q9,j1,q5,g8⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q9]
    ·rcases splitGap53 h.q.hp (by decide) (340) with q3|q3
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,q3]
     ·rcases h.vCases with q4|⟨q4,j2,g5,g2,g7,g0⟩
      ·rcases step53 k (853) with q7|q7
       ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q0,j1,q5,q3,q4,q7]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q5,q4,q7]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,q5,q4,j2,g0]
    ·rcases h.vCases with q3|⟨q3,j3,y8,y3,y9,g9⟩
     ·rcases step53 k (853) with q4|q4
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q9,q3,q4]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q5,q3,q4]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j1,q3,j3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q9,q5]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q9,q5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalA64At1024x65

section UnitLocalA64At128x65
namespace ProximityPrize.SubmissionBinaryLower
namespace _FC582_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def F:=T (a (a (a (a (a (a (a (a (a (a (a (a (m 1856333212 (s v0 v1)) (m 1750982119 v1)) (m (-1644500558) v2)) (m 507145820 v3)) (m 851673963 (s v4 v5))) (m (-1358812763) v6)) (m 479419312 v7)) (m 24721644 v8)) (m 351891787 v9)) (m 233610604 v10)) (m 42686987 v11)) (m 14497267 v12)) (m 38933434 v13)) z0
def b:=L z0 v7
def c:=L z0 v0
def h:=L v1 v0
def b3:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v14)
def o:=L z0 v10
def f:=L z0 v8
def e:=L z0 v9
def N:=L z0 v5
def bu:=L (a v6 v5) (a v4 v0)
def W:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def br:=L (a v6 (m 2 v2)) (a (s v4 v14) v0)
def d7:=E (a (s v3 v4) v14) z0
def d:=L z0 v11
def K:=L z0 v12
def be:=L z0 v13
def y:=L (k 128) v10
def bB:=L (m (-6) (k 128)) v13
def l:=L (n (k 128)) v11
def A:=L (m (-2) (k 128)) v12
def B:=L z0 v6
def t:=L z0 v2
def bg:=L (a v0 v2) z1
def bh:=L z0 v4
def bZ:=L z0 v14
def fC:=L (a (a (s (s (s (m 8 v3) (m 4 v15)) (k 34)) (m 31 v0)) v14) v6) v8
def bt:=L (a v6 (m 2 v2)) (a (s v4 v15) v0)
def b6:=E (m 4 (a (s v3 v4) v15)) (k 128)
def r:=L (m (-4) (k 128)) v13
def fJ:=L (a (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6)) (m 18 v9)) (m 10 v5)) v8
def j:=L v6 z1
def bc:=L v14 (a (a (m 2 v4) v0) z1)
def g:=L (m 2 v5) v9
def es:=L (s (m 5 (s (s (s (m 8 v3) (m 4 v15)) (k 34)) (m 31 v0))) (m 40 v4)) (m 3 (a (a v8 (m 8 v9)) (m 4 v5)))
def b1:=L (a (a v6 v0) v2) z1
def et:=L v3 (s v14 (m 2 v15))
def bE:=L v6 v4
def b7:=L v9 z0
def eu:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)) (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v8)
def ev:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)) (m 20 (s (a v14 (k 3)) (m 4 v15)))) (m 2 v8)
def ew:=L (a v4 (m 2 v15)) (m 2 v14)
def ex:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)) (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v8)
def i:=L z0 v1
def fK:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v6)
def fL:=L (s (m 2 v6) (m 2 v0)) v7
def fM:=L v6 (a v4 v0)
def fN:=E (m 4 (a (s v3 v4) v6)) (k 128)
def fP:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def ey:=L v0 z0
def dv:=L (k 2) v0
def bF:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)) (m 10 (a (s (s (m 7 v14) (m 12 v15)) (m 4 v4)) (k 3)))) (m 2 v8)
def d0:=L v3 (k 35)
def dh:=L v8 (k 479)
def ez:=L v14 (k 2)
def eA:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v8 (k 34)) (m 31 v0)))
def eB:=L (a (k 2) z1) v14
def M:=L v2 z0
def eC:=L v6 z0
def eD:=L (a z0 z1) v6
def fQ:=L (a (k 2) z1) v0
def fR:=E v0 z1
def eE:=L v3 (k 34)
def eF:=L (a (k 479) z1) v8
def eG:=L (a (k 34) z1) v3
def d3:=E (m 4 (a (s v3 v4) v14)) (k 128)
def dj:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 10 (a (s (s (m 7 v15) (m 12 v14)) (m 4 v4)) (k 3)))) (m 2 v8)
def eH:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v8 (k 34)) (m 31 v0)))
def eJ:=L (a (k 35) z1) v3
def eK:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)) (m 20 (a (s (s (m 3 v14) (m 5 v15)) (m 2 v4)) z1))) (m 2 v8)
def dk:=L (s (m 5 (s (s (s (m 8 v3) (m 4 v14)) (k 34)) (m 31 v0))) (m 40 v4)) (m 3 (a (a v8 (m 8 v9)) (m 4 v5)))
def eL:=L (m 2 (k 128)) (m 4 (a (s v3 v4) v14))
def fS:=L (a (a v4 v0) v1) z1
def fT:=L z0 (a (a v2 v5) v0)
def fU:=E (m 4 (a (s v2 v3) v5)) (n (k 128))
def fV:=L (s v3 v4) (m 2 (k 15))
def b2:=E (m 4 (a (s v3 v4) v14)) (n (k 128))
def q:=L (n (k 128)) v12
def bG:=L (m 2 (a (k 15) z1)) (s v4 v6)
def O:=L v5 z0
def dw:=L (k 2) v9
def d1:=L z0 (a (a v3 v14) v0)
def eM:=L v14 z0
def dx:=L (n v0) v3
def eN:=L v15 (a z1 (s v15 v16))
def eP:=L v3 (s v15 (m 2 v14))
def eQ:=L (s v15 v16) (m 2 z0)
def dl:=L (a z0 z1) v14
def dy:=L (a (a (s (s (s (m 8 v3) (m 4 v14)) (k 34)) (m 31 v0)) v15) v6) v8
def bH:=L (a (s v15 (m 2 v14)) z1) v3
def bJ:=L (a v4 (m 2 v14)) (m 2 v15)
def eR:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a v15 (k 3)) (m 4 v14)))) (m 2 v8)
def eS:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (s (m 3 v15) (m 5 v14)) (m 2 v4)) z1))) (m 2 v8)
def bq:=L v5 (a v3 v0)
def eT:=L z1 v5
def eU:=L (k 3) v15
def dz:=L (a (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 18 v9)) (m 10 v5)) v8
def bv:=E v2 z1
def eV:=L (k 4) (s (m 2 v3) v14)
def dm:=E v6 z0
def eW:=L (m 2 v2) (a v3 v0)
def dA:=L v2 (a v3 v14)
def dB:=L (m 4 (a (s v3 v4) v14)) (m (-2) (k 128))
def dC:=L (a (m (-6) (k 128)) (m 0 (m 4 (a (s v3 v4) v14)))) v13
def x:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1856333212 (s v0 v1)) (m 1750982119 v1)) (m (-1644500558) v2)) (m 507145820 v3)) (m 851673963 (s v4 v5))) (m (-1358812763) v6)) (m 479419312 v7)) (m 10 v6)) (m 24721644 v8)) (m 351891787 v9)) (m (-798233262) v10)) (m 233610604 v11)) (m 42686987 v12)) (m 14497267 v13)) (m 38933434 v14)) z0
def w:=L (m (-2) (k 128)) v13
def bb:=L (a v2 v5) z1
def b8:=L (s v10 (k 128)) v7
def dD:=L (a (m (-6) (k 128)) (m 0 (m 4 (a (s v3 v4) v15)))) v14
def d4:=L (s (m 2 v10) v0) v4
def bd:=L z0 v15
def bj:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v16)
def U:=L (a v2 (m 3 v5)) v15
def dE:=L (m 4 (a (s v3 v4) v16)) z0
def dF:=L (a (m (-6) (k 128)) (m 0 (m 4 (a (s v3 v4) v16)))) v14
def d5:=L (a (m 2 v10) v15) (a v16 v4)
def V:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v15)
def dG:=L z0 (m 4 (a (s v3 v4) v15))
def J:=L (m (-6) (k 128)) v14
def dH:=L (m 4 (a (s v3 v4) v16)) (k 128)
def d6:=L v10 v4
def d8:=L (a (k 128) v6) v4
def dJ:=E (m 4 (a (s v3 v4) v15)) (m 2 (k 128))
def bw:=L (a (a (s (s (s (m 8 v3) (m 4 v15)) (k 34)) (m 31 v0)) v16) v6) v8
def bl:=L (a v2 (m 3 v5)) v16
def dK:=L v15 v4
def dL:=L (m 3 (k 128)) (m 4 (a (s v3 v4) v15))
def bP:=E v3 (s v4 v16)
def bQ:=L (n (k 128)) v13
def dM:=L v17 (k 128)
def bk:=L (m (-2) (k 128)) v14
def bx:=L (m 4 (s (s (a v15 (m 2 v10)) v16) v4)) v17
def b9:=E v3 (s v4 v15)
def dN:=L v16 (k 128)
def bs:=L (s (m 4 v10) (m 2 (a v4 v0))) v16
def dP:=L v17 (m 2 (k 128))
def bz:=L (m 2 (k 128)) v12
def bR:=L (m 0 (k 128)) v14
def dQ:=L v16 (m 2 (k 128))
def dR:=L v17 (m 3 (k 128))
def d9:=L (k 128) v13
def da:=L (m 7 (k 128)) v14
def dS:=L v16 (m 3 (k 128))
def bS:=L (m 2 v5) (a v4 v0)
def b0:=E v10 (k 128)
def db:=L (m 4 (k 128)) v12
def dc:=L (m 3 (k 128)) v13
def dd:=L (m 15 (k 128)) v14
def dT:=L v15 z0
def dU:=L (m 3 v15) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def dV:=L (a z0 z1) v15
def dW:=L v1 z1
def eX:=L (s v0 v1) (m 2 z0)
def dX:=L (m 2 (a z0 z1)) (s v4 v6)
def dY:=L (m 3 v16) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def dZ:=L (s v17 (k 128)) v12
def e0:=L (s v17 (m 2 (k 128))) v13
def bT:=L (m 2 (k 128)) v10
def e1:=L (a (m (-4) (k 128)) (m 2 v17)) v14
def e2:=L (s v16 (k 128)) v12
def bm:=L (s v16 (m 2 (k 128))) v13
def bn:=L (a (m (-4) (k 128)) (m 2 v16)) v14
def e3:=L v16 (s (m 4 v10) (k 128))
def eY:=L (m 2 (k 128)) v0
def eZ:=E v0 (k 128)
def bU:=L (m 2 v2) v4
def bA:=L (m 4 v10) v12
def bK:=L (m 4 v10) v16
def de:=E v7 v10
def bV:=E v10 (m 3 (k 128))
def bW:=L (m 2 v10) (m 3 v7)
def df:=L (m 4 (k 128)) v7
def e4:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def e5:=L (k 128) v5
def e6:=L (a v4 z1) v7
def e7:=E v7 (s (a (m 2 v5) v6) v4)
def f0:=E (m 4 (a (s v3 v4) v7)) (m 0 (k 128))
def f1:=E (m 4 (a (s v3 v4) v7)) (m 1 (k 128))
def bf:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v16) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def e8:=L (a v4 z1) v16
def b5:=E v16 (s (a (m 2 v10) v15) v4)
def e9:=E (m 4 (a (s v3 v4) v16)) (m 2 (k 128))
def ea:=E (m 4 (a (s v3 v4) v16)) (m 3 (k 128))
def eb:=E (m 4 (a (s v3 v4) v16)) (m 4 (k 128))
def ec:=L (m 3 (k 128)) v14
def ba:=E v15 (s (a (m 2 v10) v16) v4)
def bL:=E (m 4 (a (s v3 v4) v15)) (m 5 (k 128))
def f2:=L (s v4 v6) (m 2 (k 44))
def f3:=L (m 2 (a (k 44) z1)) (s v4 v6)
def bX:=L (a (m 3 (s v16 v0)) v6) (m 2 (s (m 3 v4) (m 2 v10)))
def bM:=L v15 (s (a (m 2 v4) v0) (m 4 v2))
def bN:=E (m 4 (a (s v3 v4) v15)) (m 6 (k 128))
def ed:=L (a (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v16) v6)) (m 18 v9)) (m 10 v5)) v8
def dn:=L z0 (s (a (s (m 2 v4) v15) v6) v16)
def f4:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v15) z1) v6) v16)
def dg:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v15)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v15) z1) v6) v16))) (m 2 v8)
def f5:=L v8 (k 373)
def bp:=L (a (m 3 (s v15 v0)) v6) (m 2 (s (m 3 v4) (m 2 v10)))
def bC:=E (m 4 (a (s v3 v4) v16)) (m 6 (k 128))
def ee:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v16) z1) v6) v15)
def f6:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a (s (m 2 v4) v16) z1) v6) v15))) (m 2 v8)
def dp:=L (a (k 373) z1) v8
def dq:=L v1 z0
def bD:=L v16 (s (a (m 2 v4) v0) (m 4 v2))
def f7:=L (a z0 z1) v1
def dr:=E v16 z1
def ds:=L v3 z1
def ef:=L (k 128) v4
def eg:=L (a (m 3 (s v5 v0)) v3) (m 2 (s (m 3 v2) (m 2 v4)))
def eh:=L (k 2) (s (a (m 3 v3) v1) (m 2 v0))
def f8:=L v2 (k 85)
def f9:=L (a (k 85) z1) v0
def fa:=L (s v0 v1) (m 2 (k 42))
def fb:=L (m 5 v16) (a (a (s (a (m 4 v10) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def ej:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v8)
def d2:=L (m 2 (a (k 42) z1)) (s v4 v6)
def fc:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def fd:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def fe:=E v1 z1
def ff:=E v5 z1
def b4:=L (a v0 v2) v6
def dt:=L (s (a (a (s (m 2 v4) v16) z1) v6) v15) z0
def du:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v8
def ek:=L (m 7 (k 128)) (m 4 (a (s v3 v4) v15))
def el:=L (m 8 (k 128)) (m 4 (a (s v3 v4) v15))
def em:=E v10 (m 2 (k 128))
def bY:=L (m (-4) (k 128)) v14
def en:=L (m 4 (k 128)) v10
def D:=T (a (a (a (a (a (a (a (a (a (a (a (a (m 1861387531 (s v0 v1)) (m 1714236277 v1)) (m (-1642905854) v2)) (m 498890462 v3)) (m 858617053 (s v4 v5))) (m (-1357500495) v6)) (m 499773498 v7)) (m 24697785 v8)) (m 359825042 v9)) (m 242416276 v10)) (m 42570387 v11)) (m 10479192 v12)) (m 40401046 v13)) z0
def fg:=L v14 (a v4 v0)
def ep:=L v5 z1
def fh:=L v14 (n z1)
def z:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1861387531 (s v0 v1)) (m 1714236277 v1)) (m (-1642905854) v2)) (m 498890462 v3)) (m 858617053 (s v4 v5))) (m (-1357500495) v6)) (m 499773498 v7)) (m 1642935864 v6)) (m 24697785 v8)) (m 359825042 v9)) (m (-807726815) v10)) (m 242416276 v11)) (m 42570387 v12)) (m 10479192 v13)) (m 40401046 v14)) z0
def fj:=L v6 (s (a (s (s (a (s (m 2 v3) v15) (m 4 v0)) (m 4 v2)) v1) v4) v15)
def fk:=E (m 4 (a (s v3 v4) v16)) (m 5 (k 128))
def fl:=L v4 (k 89)
def er:=L (a (k 89) z1) v4
def fm:=L v16 z0
def fp:=L v3 (k 83)
def fq:=L (a z0 z1) v16
def fr:=L (a (k 83) z1) v3
def fs:=L (k 3) v16
def ft:=L v4 z1
def fu:=L (a v0 v1) z1
def fv:=E v7 (s (a (m 2 v6) v8) v3)
def fw:=E v6 (k 128)
def fx:=E (m 4 (a (s v2 v3) v7)) (m 6 (k 128))
def fy:=L z0 (s (a (s (m 2 v3) v7) v4) v8)
def fz:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v7)) v8) v4)) (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v8)) (m 20 (s (a (a (s (m 2 v3) v7) z1) v4) v8))) (m 2 v5)
def fA:=L (s v3 v4) (m 2 (k 42))
def fB:=L v5 (k 373)
def fD:=L (s v4 v6) (m 2 (k 42))
def fE:=L v8 (k 399)
def fF:=L (a (k 399) z1) v8
def fG:=L (s v2 v3) (m 2 (k 42))
def fH:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
@[reducible] def c0:List FQ.C:=[p [ey,dv] [1,1],p [fQ,fR] [1,1],p [dv,ey] [1,1],p [eY,eZ] [1,1]]
@[reducible] def c1:List FQ.C:=[p [dW,dv,eX] [1,1,1],p [dW,f9,fa] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [i,fS,fT,fU,fV] [4,4,4,1,4],p [ds,N,ef,eg,eh,dq,f8] [7,6,8,2,3,3,12],p [ds,c,fc,fd,fe,ff] [2,1,1,1,-3,1],p [ds,N,ef,eg,eh,dq,fG] [19,6,8,2,3,3,12]]
@[reducible] def c3:List FQ.C:=[p [N,t,bg,i,fK,fL,fM,fN,fP] [1,51,43,2,2,1,4,-1,1],p [t,bg,B,i,e4,e5,e6,e7,f0] [14,6,1,2,2,2,5,-1,1],p [t,bg,B,i,e4,e5,e6,e7,f1] [14,6,1,2,2,2,5,-1,1]]
@[reducible] def c4:List FQ.C:=[p [ft,i,fu,fv,fw,fx,fy,fz,fA,fB] [20,42,42,25,50,-10,15,1,5,2]]
@[reducible] def c5:List FQ.C:=[p [F,b,l,A,j,c,t,h,o,e,N,W,r,eF,eG] [1,479419312,42686987,14497267,507138800,1750982119,58847368,105351093,233610604,351891787,851673963,851673963,38933434,24721644,507145820],p [D,b,l,A,j,c,t,h,o,e,N,W,r,eF,eG] [1,499773498,42570387,10479192,498883442,1714236277,74328252,147151254,242416276,359825042,858617053,858617053,40401046,24697785,498890462]]
@[reducible] def c6:List FQ.C:=[p [F,b,c,h,b3,o,f,e,N,bu,W,br,d7,d,K,be] [1,479419312,707270305,105347583,3510,233610604,24721644,351891787,315111479,536569504,315107969,507135290,-507138800,42686987,14497267,38933434],p [F,b,c,h,b3,f,e,N,bu,W,br,d7,d,K,y,bB] [1,479419312,707270305,105347583,3510,24721644,351891787,315111479,536569504,315107969,507135290,-507138800,42686987,14497267,233610604,38933434],p [F,b,l,A,B,t,bh,h,g,dk,b1,W,br,d3,y,bB] [2,958838624,85373974,28994534,983618185,3057723264,72158897,210702186,308237270,16481096,1055763042,642323269,2003157400,-418383870,467221208,77866868],p [F,b,l,A,B,t,bh,h,o,g,dk,b1,W,br,eL,bB] [2,958838624,85373974,28994534,983618185,3057723264,72158897,210702186,467221208,308237270,16481096,1055763042,642323269,2003157400,418383870,77866868],p [F,b,l,j,c,i,b3,o,f,b2,q,r,bG,M,O,dw] [3,1438257936,128060961,1014270580,4047562176,191092541,507145820,700831812,74164932,-126786455,43491801,116800302,3062167709,2904918394,2555021889,1055675361],p [F,b,l,c,h,o,f,e,d1,b2,q,r,bG,M,O,eM] [1,479419312,42686987,1750975099,105351093,233610604,24721644,351891787,7020,-126784700,14497267,38933434,1358812763,1644500558,851673963,507145820],p [F,b,l,j,t,i,b3,o,f,e,b1,b2,q,r,O,dl] [4,1917677248,170747948,4707665202,5020141882,2296235194,2717639566,934442416,98886576,1407567148,727585850,851673963,57989068,155733736,3406695852,6124335418],p [F,b,l,c,h,o,f,e,b2,q,r,bv,eV,O,dm,bZ] [4,1917677248,170747948,7003928476,421404372,934442416,98886576,1407567148,851673963,57989068,155733736,6578002232,2717639566,3406695852,5435251052,6124335418],p [F,b,l,c,h,o,f,e,eW,b2,q,r,bv,O,dm,dA] [4,1917677248,170747948,4975345196,421404372,934442416,98886576,1407567148,2028583280,851673963,57989068,155733736,-885860180,3406695852,5435251052,3406695852],p [F,b,l,A,j,c,i,b3,f,g,bq,b1,d1,b2,y,bB] [12,5753031744,512243844,173967204,2319833356,18519059224,172808608,1437021724,296659728,4222701444,1774684668,13985919800,11657109280,2555021889,2803327248,467201208],p [F,b,l,A,j,c,i,b3,o,f,g,bq,b1,d1,dB,dC] [12,5753031744,512243844,173967204,2319833356,18519059224,172808608,1437021724,2803327248,296659728,4222701444,1774684668,13985919800,11657109280,2555021889,467201208],p [D,b,c,h,b3,o,f,e,N,bu,W,br,d7,d,K,be] [1,499773498,679294737,147147744,3510,242416276,24697785,359825042,322569485,536054588,322565975,498879932,-498883442,42570387,10479192,40401046],p [D,b,c,h,b3,f,e,N,bu,W,br,d7,d,K,y,bB] [1,499773498,679294737,147147744,3510,24697785,359825042,322569485,536054588,322565975,498879932,-498883442,42570387,10479192,242416276,40401046],p [D,b,l,A,B,t,bh,h,g,dk,b1,W,br,d3,y,bB] [2,999546996,85140774,20958384,1012938223,3060742498,96400037,294302508,324485524,16465190,1109324220,632922669,1985692324,-414097131,484832552,80802092],p [D,b,l,A,B,t,bh,h,o,g,dk,b1,W,br,eL,bB] [2,999546996,85140774,20958384,1012938223,3060742498,96400037,294302508,484832552,324485524,16465190,1109324220,632922669,1985692324,414097131,80802092],p [D,b,l,j,c,i,b3,o,f,b2,q,r,bG,M,O,dw] [6,2998640988,255422322,1995519728,8174982414,114873400,997780924,1454497656,148186710,-249445231,62875152,242406276,6149483242,5866311428,5151702318,2158950252],p [D,b,l,B,c,h,o,f,e,b2,q,r,bG,M,O,eM] [2,999546996,85140774,14040,3428472554,294302508,484832552,49395570,719650084,-249445231,20958384,80802092,2715015030,3285811708,1717234106,997780924],p [D,b,l,j,t,i,b3,o,f,e,b1,b2,q,r,O,dl] [4,1999093992,170281548,4730507014,4987931670,2126410014,2715015030,969665104,98791140,1439300168,699494966,858617053,41916768,161604184,3434468212,6149483242],p [D,b,l,c,h,o,f,e,b2,q,r,bZ,bv,eV,O,dm] [4,1999093992,170281548,6856945108,588605016,969665104,98791140,1439300168,858617053,41916768,161604184,6149483242,6571623416,2715015030,3434468212,5430001980],p [D,b,l,c,h,o,f,ep,g,d1,b2,q,r,bG,fh,M] [2,999546996,85140774,3428458514,294302508,484832552,49395570,277933938,719650084,14040,-249441721,20958384,80802092,2715000990,997780924,3285811708],p [D,b,l,c,h,o,f,e,eW,b2,q,r,dA,bv,O,dm] [4,1999093992,170281548,4861383260,588605016,969665104,98791140,1439300168,1995561848,858617053,41916768,161604184,3434468212,-853968492,3434468212,5430001980],p [D,b,l,A,j,c,h,b3,f,g,bq,b1,d1,b2,y,bB] [12,5997281976,510844644,125750304,2333911580,18236839504,326121076,1439693972,296373420,4317900504,1667603628,13956094360,11743098608,2575851159,2908995312,484812552],p [D,b,l,A,j,c,h,b3,o,f,g,bq,b1,d1,dB,dC] [12,5997281976,510844644,125750304,2333911580,18236839504,326121076,1439693972,2908995312,296373420,4317900504,1667603628,13956094360,11743098608,2575851159,484812552]]
@[reducible] def c7:List FQ.C:=[p [F,b,l,A,B,t,bg,bh,bZ,h,o,fC,W,bt,b6,r,fJ] [18,8629547616,768365766,260950806,14658839378,47656474153,2727659453,2014297642,1852556740,1896319674,4204990872,93097805,5905606732,31359305640,-5987269670,700801812,351891787],p [F,b,l,A,j,c,h,o,bc,e,g,es,b1,W,b6,r,et] [2,958838624,85373974,28994534,143106576,804273742,210702186,467221208,2003157400,72158897,236078373,16481096,1860036784,714482166,-919173220,77866868,2003157400],p [F,b,l,A,c,t,bh,h,o,bc,bE,g,bt,b6,r,b7,eu] [2,958838624,85373974,28994534,707714230,1211746564,618055140,210702186,467221208,247216440,96427026,851673963,2497590280,-500789350,77866868,147890389,24721644],p [F,b,l,A,j,c,t,h,o,bc,e,N,W,bt,b6,r,ev] [1,479419312,42686987,14497267,185405310,601073555,578706128,105351093,233610604,370824660,351891787,851673963,851673963,259929380,-250394675,38933434,12360822],p [F,b,l,A,c,t,bZ,h,o,bE,g,bt,b6,r,b7,ew,ex] [2,958838624,85373974,28994534,707686150,222936964,28080,210702186,467221208,838048266,851673963,1755969040,-500789350,77866868,147890389,370810620,24721644],p [F,b,l,A,t,h,o,bc,e,N,W,b6,r,bF,d0,dh,ez] [229,109787022448,9775320023,3319874143,205654587292,24125400297,53496828316,232592577655,80583219223,387211877547,291122607537,-100227575950,8915756386,4009103038,124409789500,2356949600,88135665385],p [F,b,l,A,h,o,bc,g,b6,r,b7,bF,eA,d0,eB,M,eC] [420,201356111040,17928534540,6088852140,44247459060,98116453680,510255558720,178851532230,-119713253495,16352042280,31056981690,4835943681,237067706,62931314100,126936079830,690690234360,545336303525],p [F,b,l,A,t,h,o,bc,g,b1,b6,r,b7,bF,d0,dh,eD] [20,9588386240,853739740,289945340,35994569946,2107021860,4672212080,68133917040,8516739630,68884581106,-21291849075,778668680,1478903890,851673963,40957521380,1208915046,45966695661],p [F,b,l,A,j,c,h,o,bc,e,N,b1,W,b6,r,bF,eE] [1,479419312,42686987,14497267,256965618,678547347,105351093,233610604,988865760,351891787,357241083,435585512,604457523,-309020550,38933434,12360822,234503500],p [F,b,l,A,j,c,h,o,e,N,b1,W,d3,r,dj,eH,eJ] [9,4314773808,384182883,130475403,2477501522,13028986443,948159837,2102495436,3167026083,3215169747,3920269608,5440117707,20601370,350400906,12360822,65924384,7778126100],p [F,b,l,A,j,c,h,o,bc,e,N,b1,W,bt,b6,r,eK] [1,479419312,42686987,14497267,269678558,764016747,105351093,233610604,865257540,351891787,357241083,410159632,604457523,12712940,-250394675,38933434,12360822],p [F,b,l,j,c,i,b3,o,e,dy,b2,q,r,M,O,bH,bJ] [6,2876515872,256121922,8004546714,1865270064,926061250,1558167808,1401663624,2111350722,148329864,2870398909,86983602,233600604,3634332116,5110043778,12594773852,6371551858],p [F,b,l,j,c,i,b3,o,e,b2,q,r,M,O,bH,bJ,eR] [6,2876515872,256121922,7782051918,4238547888,629401522,1261508080,1401663624,2111350722,2870398909,86983602,233600604,4820971028,5110043778,14968051676,6371551858,74164932],p [F,b,l,j,c,i,b3,o,e,b2,q,r,M,O,bH,bJ,dj] [6,2876515872,256121922,7782051918,3496898568,876617962,1508724520,1401663624,2111350722,3303027679,86983602,233600604,3832105268,5110043778,16204133876,5135469658,74164932],p [F,b,l,j,c,i,b3,o,e,b2,q,r,M,O,bH,bJ,eS] [6,2876515872,256121922,7782051918,2755249248,1123834402,1755940960,1401663624,2111350722,3364831789,86983602,233600604,2843239508,5110043778,15956917436,5382686098,74164932],p [F,b,l,j,c,h,o,f,bq,b2,q,r,bG,M,eT,eU,dz] [18,8629547616,768365766,14406875205,1275546162,1896319674,4204990872,93097805,30242131980,1759458935,260950806,700801812,8292295594,29601010044,18430918516,1759458935,351891787],p [x,q,w,j,c,dx,h,d,f,e,N,bb,b8,y,dD,d4] [1,42686987,14497267,1358812753,392162336,507145820,105351093,233610604,24721644,351891787,792826595,1644500558,479419312,1384533976,38933434,851673963],p [x,q,w,j,c,i,V,d,f,e,N,bb,b8,y,dG,J,d4] [3,128060961,43491801,4076438259,985394467,191092541,507145820,700831812,74164932,1055675361,349896505,2904918394,1438257936,5167893568,126786455,116800302,3062167709],p [x,w,j,c,bg,i,V,d,f,g,bb,b8,d6,d8,dJ,K,J] [3,43491801,1970712400,6508809403,2461247227,191092541,507145820,700831812,74164932,1055675361,443671167,1438257936,956441850,2105725859,-126786455,128060961,116800302],p [x,b,c,h,d,f,bE,g,bS,bu,b9,b0,db,dc,dd,M,dT] [1,479419312,1603098760,105351093,233610604,24721644,1210936424,351891787,7030,147876329,-507145820,798233262,42686987,14497267,38933434,1644500558,507145820],p [x,b,j,t,i,V,d,f,bE,g,bq,dU,b0,db,dc,dd,dV] [2,958838624,2573690482,1266846412,148553245,359255431,467221208,49443288,143935024,703783574,295780778,779706451,1596466524,85373974,28994534,77866868,2698374784],p [x,b,j,c,i,V,d,f,e,b9,b0,db,dc,dd,bv,O,dX] [3,1438257936,1014270550,4047562176,191092541,507145820,700831812,74164932,1055675361,-507145820,2394699786,128060961,43491801,116800302,2904918394,2555021889,3062167709],p [D,b,l,A,t,bh,h,o,dy,U,b1,W,br,fg,d3,r,dz] [18,8995922964,766266966,188625456,14056965516,4817027942,2648722572,4363492968,84735088,1883860298,3356886634,3102637820,16091624158,15494727734,-6012727675,727218828,359825042],p [D,b,l,A,j,c,h,o,bc,e,g,es,b1,W,b6,r,et] [2,999546996,85140774,20958384,158511988,717842076,294302508,484832552,1985692324,96400037,228085487,16465190,1827166296,729322706,-910520212,80802092,1985692324],p [D,b,l,A,c,t,bh,h,o,bc,bE,g,bt,b6,r,b7,eu] [2,999546996,85140774,20958384,652451110,1179528640,617458665,294302508,484832552,246977850,111864041,858617053,2479648024,-496423081,80802092,138966969,24697785],p [D,b,l,A,j,c,t,h,o,bc,e,N,W,bt,b6,r,ev] [2,999546996,85140774,20958384,370452735,1146406810,1156306952,294302508,484832552,740933550,719650084,1717234106,1717234106,503825224,-496423081,80802092,24697785],p [D,b,l,A,c,t,bZ,h,o,bE,g,bt,b6,r,b7,ew,ex] [2,999546996,85140774,20958384,652423030,191673400,28080,294302508,484832552,852769511,858617053,1738742554,-496423081,80802092,138966969,370452735,24697785],p [D,b,l,A,t,h,o,bc,e,N,W,b6,r,bF,d0,dh,ez] [229,114448131042,9748618623,2399734968,206236226184,33697637166,55513327204,227611155601,82399934618,385838361613,291230833375,-98183899900,9251839534,3927355996,121395443962,2198919227,86577324079],p [D,b,l,A,h,o,bc,g,b6,r,b7,bF,eA,d0,eB,M,eC] [420,209904869160,17879562540,4401260640,61803526680,101814835920,490366987500,180309581130,-112978175635,16968439320,29183063490,4597645593,392592838,42769171260,128444232630,690020458680,545199015745],p [D,b,l,A,t,h,o,bc,g,b1,b6,r,b7,bF,d0,dh,eD] [20,9995469960,851407740,209583840,37608437846,2943025080,4848325520,68689364240,8586170530,70466554926,-21465426325,808020920,1389669690,858617053,41539213940,1223278406,47609630291],p [D,b,l,A,j,c,h,o,bc,e,N,b1,W,b6,r,bF,eE] [2,999546996,85140774,20958384,528978763,1254597680,294302508,484832552,1975822800,719650084,729322706,839254896,1223278406,-617444625,80802092,24697785,484086176],p [D,b,l,A,j,c,h,o,e,N,b1,W,d3,r,dj,eH,eJ] [18,8995922964,766266966,188625456,5090112667,25122138720,2648722572,4363492968,6476850756,6563904354,7553294064,11009505654,41162975,727218828,24697785,131721520,15401452416]]
@[reducible] def c8:List FQ.C:=[p [D,b,l,A,j,c,h,o,bc,e,N,b1,W,bt,b6,r,eK] [2,999546996,85140774,20958384,538848287,1471966958,294302508,484832552,1728844950,719650084,729322706,819515848,1223278406,9869524,-496423081,80802092,24697785],p [D,b,l,j,c,i,b3,o,e,dy,b2,q,r,M,O,bH,bJ] [12,5997281976,510844644,15993632520,3902281188,1316449340,3082264388,2908995312,4317900504,296373420,5774081705,125750304,484812552,7385812696,10303404636,25289470948,12792922184],p [D,b,l,j,c,i,b3,o,e,b2,q,r,M,O,bH,bJ,eR] [12,5997281976,510844644,15549072390,8644255908,723702500,2489517548,2908995312,4317900504,5774081705,125750304,484812552,9756800056,10303404636,30031445668,12792922184,148186710],p [D,b,l,j,c,i,b3,o,e,b2,q,r,M,O,bH,bJ,dj] [6,2998640988,255422322,7774536195,3581194404,608829100,1491736624,1454497656,2158950252,3319252090,62875152,242406276,3890488628,5151702318,16250612084,5161571842,74093355],p [D,b,l,j,c,i,b3,o,e,b2,q,r,M,O,bH,bJ,eS] [12,5997281976,510844644,15549072390,5680521708,1711613900,3477428948,2908995312,4317900504,6761993105,125750304,484812552,5805154456,10303404636,32007268468,10817099384,148186710],p [D,b,l,j,h,o,f,bq,b1,b2,q,r,bZ,M,eT,eU,dz] [36,17991845928,1532533932,29327999472,5297445144,8726985936,169470176,77656273900,15943767928,7727553477,377250912,1454437656,16517212228,43200842816,53942560832,3598250420,719650084],p [z,q,w,c,bg,h,d,f,e,g,bq,b8,y,b4,dD,d4] [2,85140774,20958384,3999269232,2714940970,294302508,484832552,49395570,359923493,359726591,997780924,999546996,2818561578,570870738,80802092,1717234106],p [z,q,w,c,bg,i,V,d,f,g,bb,b8,y,b4,dG,J,d4] [6,255422322,62875152,7058008786,3319897400,114873400,997780924,1454497656,148186710,2158950252,833801814,2998640988,10451246582,1712612214,249445231,242406276,6149483242],p [z,w,c,h,d,f,g,bb,b8,y,b4,fj,d6,d8,dJ,K,J] [4,41916768,9380467414,89714554,969665104,98791140,1439300168,555867876,1999093992,321983652,4020193692,498890462,1553796920,2379561754,-249445231,170281548,161604184],p [z,b,B,c,bh,i,V,d,f,g,bS,b9,bU,b0,db,dc,dd] [6,2998640988,1712612214,7758081507,2799426621,114873400,997780924,1454497656,148186710,2158950252,416900907,-997780924,2933155714,4846360890,255422322,62875152,242406276],p [z,b,q,t,i,V,d,f,e,b4,b0,bL,be,bk,er,O,fp] [3,1499320494,127711161,4514880145,1705369138,2146822900,727248828,74093355,1079475126,856306107,2423180445,-536705725,31437576,121203138,4722674059,2575851159,4943797314]]
@[reducible] def c9:List FQ.C:=[p [F,b,l,dx,b3,o,f,e,eN,b1,q,r,bG,M,O,eP,eQ,dl] [1,479419312,42686987,2047418733,105351093,233610604,24721644,351891787,1750975099,507138800,14497267,38933434,851673963,715957386,851673963,1750975099,1750975099,3607301291],p [x,q,w,j,c,bd,i,bj,d,f,e,g,U,b8,y,dE,dF,d5] [10,426869870,144972670,13588127530,7367538502,4607054662,2678420276,3731931206,2336106040,247216440,1536469189,1982448681,1517280756,4794193120,9060531336,598101053,389334340,6124335418],p [x,q,w,j,c,bd,i,bj,d,f,e,g,U,b8,y,dH,J,d5] [10,426869870,144972670,13588127530,7367538502,4607054662,2678420276,3731931206,2336106040,247216440,1536469189,1982448681,1517280756,4794193120,9060531336,598101053,389334340,6124335418],p [x,q,w,j,c,bg,h,d,bw,g,bb,bl,b8,d6,d8,dK,dL,J] [1,42686987,14497267,900117672,2530664612,1546053457,105351093,233610604,24721644,351891787,73725457,24721644,479419312,318813950,433973437,803805548,176229743,38933434],p [x,b,j,c,i,V,d,f,e,N,bb,y,b9,K,bQ,dN,bk,bs] [6,2876515872,8152876518,1970788934,382185082,1014291640,1401663624,148329864,2111350722,699793010,5809836788,7459271264,-1014291640,256121922,86983602,3062167709,233600604,3062167709],p [x,b,j,c,i,V,d,f,e,N,bb,y,b9,dQ,bz,be,bR,bs] [6,2876515872,8152876518,1970788934,382185082,1014291640,1401663624,148329864,2111350722,699793010,5809836788,7459271264,-1014291640,3062167709,256121922,86983602,233600604,3062167709],p [x,b,j,c,i,V,d,f,e,N,bb,y,b9,dS,bz,d9,da,bs] [6,2876515872,8152876518,1970788934,382185082,1014291640,1401663624,148329864,2111350722,699793010,5809836788,7459271264,-1014291640,3062167709,256121922,86983602,233600604,3062167709],p [x,j,c,i,V,d,f,e,N,bb,b8,b9,e2,bm,bT,bn,bs,e3] [6,8152876518,1970788934,382185082,1014291640,1401663624,148329864,2111350722,699793010,5809836788,2876515872,-1014291640,256121922,86983602,1328343228,233600604,3062167709,2251860977],p [x,j,c,i,V,d,f,e,g,bu,b9,bU,bm,bT,bn,bA,bK,de] [6,4933459494,4875707328,382185082,1014291640,1401663624,148329864,1166037345,945313377,3219417024,-1014291640,2904918394,86983602,1328343228,233600604,256121922,554184810,-2876515872],p [x,c,h,d,f,bE,g,bS,bu,b9,bm,bn,bA,bK,bV,bW,M,dT] [3,4809296280,316053279,700831812,74164932,3632809272,1055675361,21090,443628987,-1521437460,43491801,116800302,128060961,277092405,-184752302,479419312,4933501674,1521437460],p [x,j,t,i,V,d,f,bE,g,bq,dU,bm,bn,bA,bK,bV,bW,dV] [6,7721071446,3800539236,445659735,1077766293,1401663624,148329864,431805072,2111350722,887342334,2339119353,86983602,233600604,256121922,554184810,-369504604,958838624,8095124352],p [x,j,c,i,V,d,f,e,b9,bm,bn,bA,bK,bV,bW,bv,O,dX] [3,1014270550,4047562176,191092541,507145820,700831812,74164932,1055675361,-507145820,43491801,116800302,128060961,277092405,-184752302,479419312,2904918394,2555021889,3062167709],p [x,j,c,i,V,d,f,e,g,bu,b8,b9,bU,bm,bn,bA,bK,df] [6,4933459494,4875707328,382185082,1014291640,1401663624,148329864,1166037345,945313377,3219417024,1548172644,-1014291640,2904918394,86983602,233600604,256121922,554184810,1328343228],p [x,b,w,j,t,i,d,f,e,g,U,y,bf,e8,b5,e9,K,J] [2,958838624,28994534,1789458900,811255968,1645631026,467221208,49443288,433495601,270287973,387590660,1035048008,928166606,454450912,-1315757266,210510393,85373974,77866868],p [x,b,q,w,j,c,t,i,d,f,e,g,U,y,bf,b5,ea,bR] [10,4794193120,426869870,144972670,9856196324,3635607296,875123456,6410351482,2336106040,247216440,2849154373,669763497,2392404212,4266338216,3731931206,-6124335418,598101053,389334340],p [x,b,j,c,t,i,d,f,e,g,U,y,bf,b5,eb,K,bQ,ec] [10,4794193120,9856196324,3635607296,875123456,6410351482,2336106040,247216440,2849154373,669763497,2392404212,4266338216,3731931206,-6124335418,598101053,426869870,144972670,389334340],p [x,b,q,j,t,i,V,d,f,e,N,bl,y,ba,bL,be,bk,f2] [3,1438257936,128060961,7760207510,6539393350,1540279933,1856333212,700831812,74164932,1055675361,9587664639,4047562176,5700424566,-4047562176,547807241,43491801,116800302,3683769251],p [x,b,q,j,c,i,V,d,f,e,N,bl,y,ba,bL,be,bk,f3] [1,479419312,42686987,1029737420,934199050,202026961,307378054,233610604,24721644,351891787,393291063,414988342,31743422,-414988342,26902572,14497267,38933434,329075333],p [x,b,w,j,bg,h,d,bw,bb,bl,bX,ba,bM,b0,bN,K,J,ed] [162,77665928544,2348557254,120224084639,37461301966,17066877066,37844917848,837880245,17544788529,29585377549,83230570687,236779345172,45454405588,269950196040,-53885427030,6915291894,6307216308,3167026083],p [x,b,w,t,bg,h,d,g,ba,b0,bN,K,J,b7,dn,f4,dg,f5] [30,14382579360,434918010,324501520146,324555274066,3160532790,7008318120,12775109445,173394218250,370735434360,-70118406030,1280609610,1168003020,2218355835,57798143050,49281262820,6631481238,12521313156],p [x,b,w,bd,d,g,bp,b5,b0,bC,K,J,b7,ee,f6,dp,M,dq] [538,257927589856,7799529646,353860543832,125682504952,229100296047,25332340494,126657920330,581435973640,-119878095160,22965599006,20946187492,39782514641,352854460310,5166698237,2966847998,531886839894,56678888034],p [x,b,w,j,t,bd,h,d,g,b5,bD,b0,bC,K,J,b7,dp,f7] [6,2876515872,86983602,8152876518,5060721476,689056286,7406068066,1401663624,2555021889,-689056286,3731931206,3411287000,-760718730,256121922,233600604,443671167,148329864,6773961508],p [x,b,w,j,c,h,d,e,ba,bM,b0,bN,K,J,dg,bv,dr,O] [3,1438257936,43491801,4076438259,1335084302,316053279,700831812,1055675361,644337617,2360398483,3683375020,-751184025,128060961,116800302,37082466,-4508092258,273512957,2555021889],p [x,b,w,j,c,h,d,g,bp,fb,b0,bC,K,J,b7,ej,M,d2] [2,958838624,28994534,1411049452,707714230,210702186,467221208,851673963,82405480,499518056,3264916828,-500789350,85373974,77866868,147890389,24721644,3783433996,1214000222],p [x,b,w,t,bg,h,d,g,b4,bp,b5,b0,bC,K,J,b7,dt,du] [6,2876515872,86983602,1196538798,3504976394,632106558,1401663624,2555021889,7558565752,6151502572,15569411898,11322213080,-2244017370,256121922,233600604,443671167,3626745138,148329864],p [x,b,w,j,t,h,d,g,b4,bp,b5,b0,bC,K,J,b7,dt,du] [6,2876515872,86983602,3504976394,1196538798,632106558,1401663624,2555021889,11063542146,6151502572,15569411898,11322213080,-2244017370,256121922,233600604,443671167,3626745138,148329864],p [x,b,q,w,j,t,h,d,e,bw,g,bl,bX,ba,bM,b0,ek,J] [3,1438257936,128060961,43491801,3408838345,377194155,316053279,700831812,703037046,74164932,352638315,616581753,593434982,1237888125,1173528519,2496736108,528689229,116800302],p [x,b,q,w,j,t,h,d,e,bw,g,bl,bX,ba,bM,b0,J,el] [3,1438257936,128060961,43491801,3408838345,377194155,316053279,700831812,703037046,74164932,352638315,616581753,593434982,1237888125,1173528519,2496736108,116800302,528689229],p [x,q,w,j,c,i,d,f,e,g,U,bp,bf,b5,bD,em,de,bY] [42,1792853454,608885214,44220316384,24792574260,16875378534,9811645368,1038309048,12754059477,2025395577,10573171764,2199757022,10650062220,-14623962918,3973900698,-24656768024,-20135611104,1635204228],p [x,q,w,j,c,i,d,f,e,g,U,bp,bf,b5,bD,bV,bW,bY] [42,1792853454,608885214,44220316384,24792574260,16875378534,9811645368,1038309048,12754059477,2025395577,10573171764,2199757022,10650062220,-14623962918,3973900698,-17944897656,6711870368,1635204228],p [x,q,w,j,c,i,d,f,e,g,U,bp,bf,b5,bD,en,df,bY] [42,1792853454,608885214,44220316384,24792574260,16875378534,9811645368,1038309048,12754059477,2025395577,10573171764,2199757022,10650062220,-14623962918,3973900698,4521156920,20135611104,1635204228],p [D,b,l,dx,b3,o,f,e,eN,b1,q,r,bG,M,O,eP,eQ,dl] [1,499773498,42570387,1918817211,147151254,242416276,24697785,359825042,1714229257,498883442,10479192,40401046,858617053,555417396,858617053,1714229257,1714229257,3575609768]]
@[reducible] def c10:List FQ.C:=[p [z,q,w,B,c,bd,i,bj,d,f,e,g,U,b8,y,dE,dF,d5] [10,425703870,104791920,2854353690,7475487448,4571608518,2241283414,3712795954,2424162760,246977850,1671977241,1926273179,1577874724,4997734980,9219433314,609171822,404010460,6149483242],p [z,q,w,B,c,bd,i,bj,d,f,e,g,U,b8,y,dH,J,d5] [10,425703870,104791920,2854353690,7475487448,4571608518,2241283414,3712795954,2424162760,246977850,1671977241,1926273179,1577874724,4997734980,9219433314,609171822,404010460,6149483242],p [z,q,w,c,bg,h,d,bw,g,bb,bl,b8,b4,d6,d8,dK,dL,J] [2,85140774,20958384,5003878794,1582657410,294302508,484832552,49395570,719650084,129747228,49395570,999546996,1524011500,615906634,903745192,1590527764,348236371,80802092],p [z,b,c,i,V,d,f,e,g,bb,y,b4,b9,K,bQ,dN,bk,bs] [6,2998640988,3738111386,114873400,997780924,1454497656,148186710,1659948700,499001552,4153699214,7452605594,1712612214,-997780924,255422322,62875152,3074741621,242406276,3074741621],p [z,b,c,i,V,d,f,e,g,bb,y,b4,b9,dQ,bz,be,bR,bs] [6,2998640988,3738111386,114873400,997780924,1454497656,148186710,1659948700,499001552,4153699214,7452605594,1712612214,-997780924,3074741621,255422322,62875152,242406276,3074741621],p [z,b,c,i,V,d,f,e,g,bb,y,b4,b9,dS,bz,d9,da,bs] [6,2998640988,3738111386,114873400,997780924,1454497656,148186710,1659948700,499001552,4153699214,7452605594,1712612214,-997780924,3074741621,255422322,62875152,242406276,3074741621],p [z,c,bg,i,V,d,f,g,bb,b8,b4,b9,e2,bm,bT,bn,bs,e3] [6,7058008786,3319897400,114873400,997780924,1454497656,148186710,2158950252,833801814,2998640988,1712612214,-997780924,255422322,62875152,1364720202,242406276,3074741621,2271631595],p [z,B,c,bh,i,V,d,f,g,bS,b9,bU,bm,bT,bn,bA,bK,de] [6,1712612214,7758081507,2799426621,114873400,997780924,1454497656,148186710,2158950252,416900907,-997780924,2933155714,62875152,1364720202,242406276,255422322,547687704,-2998640988],p [z,B,c,bh,i,V,d,f,g,bS,b9,bU,bm,bn,bA,bK,bV,bW] [6,1712612214,7758081507,2799426621,114873400,997780924,1454497656,148186710,2158950252,416900907,-997780924,2933155714,62875152,242406276,255422322,547687704,-365173206,999546996],p [z,B,c,bh,i,V,d,f,g,bS,b8,b9,bU,bm,bn,bs,bA,df] [6,1712612214,6662706099,1704051213,114873400,997780924,1454497656,148186710,2158950252,416900907,1633920786,-997780924,2933155714,62875152,242406276,547687704,255422322,1364720202],p [z,b,w,t,i,d,f,e,g,U,y,b4,bf,e8,b5,e9,K,J] [12,5997281976,125750304,27504868698,15408768152,2908995312,296373420,453282963,3864617541,858056518,9197974456,12012516028,8587291600,10329841138,-9445348118,2796974414,510844644,484812552],p [z,b,q,w,B,c,t,i,d,f,e,g,U,y,bf,b5,ea,bR] [10,4997734980,425703870,104791920,6567149644,3762691494,858812564,5954079368,2424162760,246977850,2960196087,638054333,2436687288,4221698334,3712795954,-6149483242,609171822,404010460],p [z,b,B,c,t,i,d,f,e,g,U,y,bf,b5,eb,K,bQ,ec] [10,4997734980,6567149644,3762691494,858812564,5954079368,2424162760,246977850,2960196087,638054333,2436687288,4221698334,3712795954,-6149483242,609171822,425703870,104791920,404010460],p [z,b,q,t,i,d,f,e,N,U,y,b4,bf,b5,fk,be,bk,fl] [6,2998640988,255422322,18917354918,7704384076,1454497656,148186710,2158950252,11630144166,5593948828,14928828366,6006258014,4293645800,-9887594628,1398487207,62875152,242406276,10329841138],p [z,b,q,B,c,h,d,f,e,ba,b0,bL,be,bk,er,M,O,fm] [2,999546996,85140774,570870738,3428472554,294302508,484832552,49395570,719650084,997780924,3611015478,-249445231,20958384,80802092,3712795954,3285811708,1717234106,997780924],p [z,b,q,B,c,h,d,f,e,y,ba,bL,be,bk,M,O,fq,fr] [8,3998187984,340563096,2283482952,13713890216,1177210032,1939330208,197582280,2878600336,407121904,-3434468212,858617053,83833536,323208368,13143246832,6868936424,3434468212,7425591908],p [z,b,q,B,c,i,V,d,f,ep,y,ba,bL,be,bk,M,dw,fs] [5,2498867490,212851935,1427176845,3737743724,1120641707,1856397977,1212081380,123488925,4293085265,2110849167,-3074741621,304585911,52395960,202005230,788937362,1799125210,3074741621],p [z,b,q,c,i,V,d,f,e,y,b4,ba,bL,be,bk,bv,dr,O] [5,2498867490,212851935,5164920569,1120641707,1856397977,1212081380,123488925,1799125210,2110849167,1427176845,-3074741621,304585911,52395960,202005230,-638239483,-3074741621,4293085265],p [z,b,w,B,c,h,d,bw,bl,b4,bX,ba,bM,b0,bN,K,J,ed] [54,26987768892,565876368,19470777032,15190340016,7946167716,13090478904,254205264,11856856534,31466275558,29871961770,83410609670,11348446006,90950620270,-18038183025,2298800898,2181656484,1079475126],p [z,b,w,bd,h,d,g,y,bp,b5,bD,bC,K,J,b7,ee,fD,dp] [32,15992751936,335334144,38891066080,4708840128,7757320832,13737872848,11498040722,5064067875,-8544513651,9354659631,-3991123696,1362252384,1292833472,2223471504,15154348804,44506697291,790329120],p [z,b,w,h,d,g,b4,ba,b0,bN,K,J,b7,dn,dg,d2,M,fE] [62,30985956876,649709904,9123377748,15029809112,26617128643,13765476184,86922821797,223924706124,-36315689151,2639363994,2504864852,4307976039,58339934807,2858288699,54408418113,88094686764,4185314728],p [z,b,w,B,c,h,d,g,ba,b0,bN,K,J,b7,dn,d2,M,fF] [2,999546996,20958384,2288104844,3428472554,294302508,484832552,858617053,498890462,2613234554,-249445231,85140774,80802092,138966969,498890462,2216124568,3285811708,49395570],p [z,b,w,c,h,d,e,b4,ba,b0,bN,K,J,dg,d2,bv,dr,O] [2,999546996,20958384,7662743676,294302508,484832552,719650084,5271578092,1985692324,5586838278,-496423081,85140774,80802092,24697785,4700707354,-1985766384,1738714474,1717234106],p [z,b,w,c,h,d,g,bp,b5,b0,bC,K,J,b7,fH,ej,M,d2] [18,8995922964,188625456,13199004002,2648722572,4363492968,7727553477,8179877622,22316832216,26453236614,-4467807729,766266966,727218828,1250702721,3663472006,222280065,37681378678,6563904354],p [z,b,w,B,t,h,d,g,b4,bp,b5,b0,bC,K,J,b7,dt,du] [6,2998640988,62875152,6161224412,1452350382,882907524,1454497656,2575851159,11309785506,6161094086,15554380590,11310745726,-2230202793,255422322,242406276,416900907,3669835218,148186710],p [z,b,q,w,B,c,t,h,d,bw,g,bl,bX,ba,bM,b0,ek,J] [6,2998640988,255422322,62875152,2061422090,790299132,7618342902,882907524,1454497656,148186710,2158950252,277933938,200623166,472122270,4299461022,4988112766,1044709113,242406276],p [z,b,q,w,B,c,t,h,d,bw,g,bl,bX,ba,bM,b0,J,el] [6,2998640988,255422322,62875152,2061422090,790299132,7618342902,882907524,1454497656,148186710,2158950252,277933938,200623166,472122270,4299461022,4988112766,242406276,1044709113],p [z,q,w,B,c,t,i,d,f,e,g,U,bf,b5,bD,em,de,bY] [2,85140774,20958384,1069761200,1321098666,740322880,703478416,484832552,49395570,470204853,249445231,406114548,498890462,-905005010,406114548,-1194103386,-999546996,80802092],p [z,q,w,B,c,t,i,d,f,e,g,U,bf,b5,bD,bV,bW,bY] [2,85140774,20958384,1069761200,1321098666,740322880,703478416,484832552,49395570,470204853,249445231,406114548,498890462,-905005010,406114548,-860921054,333182332,80802092],p [z,q,w,B,c,t,i,d,f,e,g,U,bf,b5,bD,en,df,bY] [2,85140774,20958384,1069761200,1321098666,740322880,703478416,484832552,49395570,470204853,249445231,406114548,498890462,-905005010,406114548,194556390,999546996,80802092]]
@[reducible] def c11:List FQ.C:=[p [x,b,j,c,bd,i,bj,d,f,e,g,U,y,bP,K,bQ,dM,bk,bx] [20,9588386240,27176255060,14735077004,9214109324,5356840552,7463862412,4672212080,494432880,3072938378,3964897362,3034561512,8532676432,4784808424,853739740,289945340,3062167709,778668680,3062167709],p [x,b,j,c,bd,i,bj,d,f,e,g,U,y,bP,dP,bz,be,bR,bx] [20,9588386240,27176255060,14735077004,9214109324,5356840552,7463862412,4672212080,494432880,3072938378,3964897362,3034561512,8532676432,4784808424,3062167709,853739740,289945340,778668680,3062167709],p [x,b,j,c,bd,i,bj,d,f,e,g,U,y,bP,dR,bz,d9,da,bx] [20,9588386240,27176255060,14735077004,9214109324,5356840552,7463862412,4672212080,494432880,3072938378,3964897362,3034561512,8532676432,4784808424,3062167709,853739740,289945340,778668680,3062167709],p [x,j,c,bd,i,bj,d,f,e,N,U,bu,b8,dY,dZ,e0,bT,e1,bx] [3,3715292990,2065803443,876513022,444665451,760718730,700831812,74164932,1055675361,38424706,744100442,361145269,1438257936,286631578,128060961,43491801,2284785078,116800302,405153366],p [z,b,B,c,bd,i,bj,d,f,g,U,y,b4,bP,K,bQ,dM,bk,bx] [20,9995469960,3479404392,17180277884,11372520024,4482566828,7425591908,4848325520,493955700,7196500840,926446460,8443396668,2229302988,4873374576,851407740,209583840,3074741621,808020920,3074741621],p [z,b,B,c,bd,i,bj,d,f,g,U,y,b4,bP,dP,bz,be,bR,bx] [20,9995469960,3479404392,17180277884,11372520024,4482566828,7425591908,4848325520,493955700,7196500840,926446460,8443396668,2229302988,4873374576,3074741621,851407740,209583840,808020920,3074741621],p [z,b,B,c,bd,i,bj,d,f,g,U,y,b4,bP,dR,bz,d9,da,bx] [20,9995469960,3479404392,17180277884,11372520024,4482566828,7425591908,4848325520,493955700,7196500840,926446460,8443396668,2229302988,4873374576,3074741621,851407740,209583840,808020920,3074741621],p [z,B,c,bh,bd,i,bj,d,f,e,U,bq,b8,dY,dZ,e0,bT,e1,bx] [2,570870738,1654180770,256193724,507347076,191170339,485472847,484832552,49395570,719650084,563466292,26835230,999546996,195113507,85140774,20958384,1525720102,80802092,267703342]]
end _FC582_0
private theorem _k0:FQ.allOk 1 _FC582_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _FC582_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 6 _FC582_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 8 _FC582_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 9 _FC582_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 14 _FC582_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 15 _FC582_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 16 _FC582_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 16 _FC582_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 17 _FC582_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 17 _FC582_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 18 _FC582_0.c11=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalA64At128x65_0:Rules53 .a 128 ⟨1856333212,1750982119,-1644500558,507145820,851673963,-1358812763,0,0,479419312,10,24721644,351891787,-798233262,233610604,42686987,14497267,38933434⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q1,q6,g1⟩|⟨q2,q1,q6,g1,y1⟩|⟨q2,q1⟩|⟨q2,q1,q6⟩|⟨q2,q1⟩|⟨q2,q1,q6⟩|⟨q2,q1,q6⟩|⟨q2,q1⟩
  ·exact _P fun z=>FQ.f15 _k6 0 z h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz q2 q1 q6 g1
  ·exact _P fun z=>FQ.f15 _k6 1 z h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz q2 q1 q6 g1 y1
  ·rcases h.zeros60 with ⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5⟩
   ·exact _P fun z=>FQ.f16 _k7 0 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz q2 q1 q9
   ·exact _P fun z=>FQ.f16 _k7 1 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut rb ez ezr q2 q1 q9
   ·exact _P fun z=>FQ.f16 _k7 2 z h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit re ut erz q2 q1 q0 q5
   ·exact _P fun z=>FQ.f16 _k7 3 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz q2 q1 q5
   ·exact _P fun z=>FQ.f16 _k7 4 z h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz re ut erz q2 q1 q0 j1 q5
   ·rcases h.noGPay with q3|⟨q3,j3⟩|q3
    ·exact _P fun z=>FQ.f8 _k3 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw q2 q3
    ·exact _P fun z=>FQ.f1 _k0 0 q0 q3
    ·rcases step53 k (35) with q4|q4
     ·rcases step53 p (479) with q7|q7
      ·rcases step53 a (2) with q8|q8
       ·exact _P fun z=>FQ.f16 _k7 5 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr q2 q1 q5 q4 q7 q8
       ·rcases h.vCases with j5|⟨j5,o0,o1,o2,o3,o4⟩
        ·rcases step53 e (0) with j0|j0
         ·exact _P fun z=>FQ.f16 _k7 6 z h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut q2 q1 q0 q5 q3 q4 q8 j5 j0
         ·exact _P fun z=>FQ.f16 _k7 7 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit ut ez q2 q1 q0 q5 q4 q7 j0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j5
         exact _P fun z=>FQ.f1 _k0 1 q8 o0
      ·rcases step53 k (34) with q8|q8
       ·exact _P fun z=>FQ.f16 _k7 8 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr q2 q1 q5 q8
       ·exact _P fun z=>FQ.f14 _k5 0 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr q1 q7 q8
     ·exact _P fun z=>FQ.f16 _k7 9 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 un ez ezr q2 q1 q5 q3 q4
   ·exact _P fun z=>FQ.f16 _k7 10 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz q2 q1 q5
  ·exact _P fun z=>FQ.f15 _k6 2 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi ut rb ez ezr erz q2 q1 q6
  ·exact _P fun z=>FQ.f15 _k6 3 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut rb ez ezr erz q2 q1
  ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
   ·exact _P fun z=>FQ.f6 _k2 0 h.q.hv.1 ez kwz q2 q0
   ·rcases h.vCases with q3|⟨q3,j3,y8,y3,y9,g9⟩
    ·rcases h.uCases with q4|⟨q4,j2,g5,g2,g7⟩
     ·rcases h.zeros60 with ⟨q7,j8⟩|⟨q7,j8⟩|⟨q7,j8,j9,g3⟩|⟨q7,j8,j9,g3⟩|⟨q7,j8,j9,g3⟩|⟨q7,j8,j9,g3⟩|⟨q7,j8,j9,g3⟩
      ·exact _P fun z=>FQ.f15 _k6 4 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos q2 q1 q6 q0 q3 q4 q7
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
       ·rcases step53 w (0) with j5|j5
        ·exact _P fun z=>FQ.f15 _k6 5 z h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kwz q2 q1 q6 q0 q3 q4 j5
        ·exact _P fun z=>FQ.f17 _k9 0 z h.q.hc h.q.hL h.q.hK h.so h.cz h.pay.pos h.pay.pole.1 ay ez q1 q6 q0 q3 q4 j8 q8 j5
       ·rcases step53 w (0) with j5|j5
        ·exact _P fun z=>FQ.f15 _k6 5 z h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kwz q2 q1 q6 q0 q3 q4 j5
        ·exact _P fun z=>FQ.f15 _k6 6 z h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez q2 q1 q6 q4 j5
      ·exact _P fun z=>FQ.f16 _k7 11 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor q2 q1 q6 q3 q4 j8 j9
      ·exact _P fun z=>FQ.f16 _k7 12 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 q2 q1 q6 q3 q4 j8 j9 g3
      ·exact _P fun z=>FQ.f16 _k7 11 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor q2 q1 q6 q3 q4 j8 j9
      ·exact _P fun z=>FQ.f16 _k7 13 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 q2 q1 q6 q3 q4 j8 j9 g3
      ·exact _P fun z=>FQ.f16 _k7 14 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 q2 q1 q6 q3 q4 j8 j9 g3
     ·rcases h.fix with q7|⟨q7,j8,j9⟩
      ·exact _P fun z=>FQ.f1 _k0 2 j2 q7
      ·exact _P fun z=>FQ.f16 _k7 15 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk q2 q1 q6 q0 q3 q4 g5 j9
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
     rcases h.neg hz with q4|⟨q4,j2⟩
     ·exact _P fun z=>FQ.f15 _k6 7 z h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 q2 q1 q6 q3 y3 g9 ve q4
     ·exact _P fun z=>FQ.f15 _k6 8 z h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz q2 q1 q6 q3 g9 ve j2
  ·exact _P fun z=>FQ.f15 _k6 9 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk ez kwz q2 q1 q6
  ·exact _P fun z=>FQ.f15 _k6 10 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz q2 q1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q1⟩|⟨q2,q1,q6⟩|⟨q2,q1,q6⟩|⟨q2,q1⟩
  ·rcases hf with q0|q0
   ·exact _P fun z=>FQ.f16 _k7 16 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 un uv cm hg q1 q0
   ·exact _P fun z=>FQ.f17 _k9 1 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg q2 q1 q0
  ·rcases hf with q0|q0
   ·exact _P fun z=>FQ.f16 _k7 17 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg q2 q6 q0
   ·exact _P fun z=>FQ.f17 _k9 2 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg q1 q6 q0
  ·exact _P fun z=>FQ.f16 _k7 18 z h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm gr her q2 q1 q6
  ·exact _P fun z=>FQ.f17 _k9 3 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw q2 q1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have t0:=h.q.he.2;have t3:=h.q.hc;have t5:=h.q.hi;have w0:=h.cz;have w3:=h.b0;have w4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact _P fun z=>FQ.f18 _k11 0 z t3 t0 t5 h.q.ha w3 w4 w0 o8 o5 ut av hg hk hL hX wax0 wax1 q0
    ·exact _P fun z=>FQ.f17 _k9 4 z t3 t0 t5 w3 w4 w0 o8 o5 un uv hg hk hL hX wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact _P fun z=>FQ.f18 _k11 1 z t3 t0 t5 h.q.ha w3 w4 w0 o8 o5 ut av hg hk wax0 wax1 wax2 wax3 q0
    ·exact _P fun z=>FQ.f17 _k9 5 z t3 t0 t5 w3 w4 w0 o8 o5 un uv hg hk wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact _P fun z=>FQ.f18 _k11 2 z t3 t0 t5 h.q.ha w3 w4 w0 o8 o5 ut av hg hk wax0 wax1 wax2 wax3 q0
    ·exact _P fun z=>FQ.f17 _k9 6 z t3 t0 t5 w3 w4 w0 o8 o5 un uv hg hk wax0 wax1 wax2 wax3 q0
   ·rcases h.vCases with q0|⟨q0,q9,j1,q5,g8,y5⟩
    ·rcases step53 w (0) with q3|q3
     ·exact _P fun z=>FQ.f16 _k7 19 z t3 t5 h.bi w0 o8 re ut ur ue hk g0x0 wax0 wax1 wax2 q0 q3
     ·exact _P fun z=>FQ.f16 _k7 20 z t3 t0 h.q.hv.1 w3 w4 w0 o8 re ut uk hs g0x0 wax0 wax1 wax2 q3
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·exact _P fun z=>FQ.f2 _k1 0 t0 vr q3
     ·exact _P fun z=>FQ.f16 _k7 21 z t3 t0 t5 w3 w4 w0 o8 o5 hk g0x0 wax0 wax1 wax2 q0 y5 q3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact _P fun z=>FQ.f18 _k11 3 z t0 t5 h.q.ha w3 w4 w0 o8 o5 un av ue cm hs lmu xmu g0x0 y q0
   ·rcases nearDiv53 nuq with q3|⟨q3,j3⟩
    ·exact _P fun z=>FQ.f17 _k9 7 z t0 t5 w3 w4 w0 o8 o5 un uv cm hk lmu xmu g0x0 y q0 q3
    ·rcases h.bucket hg with q4|⟨q4,j2⟩|⟨q4,j2⟩|⟨q4,j2⟩
     ·exact _P fun z=>FQ.f1 _k0 3 g0x0 q4
     ·exact _P fun z=>FQ.f17 _k9 8 z t0 t5 w3 w4 w0 o8 o5 ut ue hk rv xmu g0x0 y q3 j3 j2
     ·rcases h.vCases with q7|⟨q7,j8,j9,g3,y4,y6⟩
      ·rcases step53 w (0) with q8|q8
       ·exact _P fun z=>FQ.f17 _k9 9 z t5 h.bi w0 o8 re ut ur ue hk xmu y q3 j3 q4 j2 q7 q8
       ·exact _P fun z=>FQ.f17 _k9 10 z t0 h.q.hv.1 w3 w4 w0 o8 re ut uk hs xmu y q3 j3 q4 j2 q8
      ·have vr:=hv q7
       rcases splitGap53 h.q.hp (by decide) (0) with q8|q8
       ·exact _P fun z=>FQ.f2 _k1 0 t0 vr q8
       ·exact _P fun z=>FQ.f17 _k9 11 z t0 t5 w3 w4 w0 o8 o5 hk xmu y q3 j3 q4 j2 q7 y6 q8
     ·exact _P fun z=>FQ.f17 _k9 12 z t0 t5 w3 w4 w0 o8 o5 ut ue cm hk rv xmu y q3 j3 j2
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
   ·exact _P fun z=>FQ.f8 _k3 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k3 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact _P fun z=>FQ.f17 _k9 13 z h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2
   ·exact _P fun z=>FQ.f17 _k9 14 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·exact _P fun z=>FQ.f17 _k9 15 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (44) with q0|q0
    ·exact _P fun z=>FQ.f17 _k9 16 z h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg high.eq wax0 wax1 wax2 q0
    ·exact _P fun z=>FQ.f17 _k9 17 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg high.eq wax0 wax1 wax2 q0
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5,g8⟩|⟨q0,q9,j1,q5,g8⟩
    ·exact _P fun z=>FQ.f17 _k9 18 z h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 q9
    ·rcases step53 p (373) with q3|q3
     ·exact _P fun z=>FQ.f17 _k9 19 z h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 q0 q9 j1 q5 q3
     ·rcases h.vCases with q4|⟨q4,j2,g5,g2,g7,g0⟩
      ·rcases step53 b (0) with q7|q7
       ·exact _P fun z=>FQ.f17 _k9 20 z h.q.hc h.q.hX h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 q0 j1 q5 q3 q4 q7
       ·exact _P fun z=>FQ.f17 _k9 21 z h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 q0 q3 q7
      ·exact _P fun z=>FQ.f17 _k9 22 z h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 q5 q4 j2 g0
    ·rcases h.vCases with q3|⟨q3,j3,y8,y3,y9,g9⟩
     ·rcases step53 r (85) with q4|q4
      ·exact _P fun z=>FQ.f6 _k2 1 h.q.he.2 h.q.ha hg lm q9 q3 q4
      ·rcases splitGap53 h.q.hp (by decide) (42) with q7|q7
       ·exact _P fun z=>FQ.f2 _k1 1 h.q.he.2 q4 q7
       ·exact _P fun z=>FQ.f17 _k9 23 z h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm high.w5 g0x0 wax0 wax1 wax2 q0 q5 q3 q7
     ·exact _P fun z=>FQ.f6 _k2 2 h.q.he.2 h.q.hi high.w2 j1 q3 j3
    ·exact _P fun z=>FQ.f17 _k9 24 z h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 q0 q9 q5
    ·exact _P fun z=>FQ.f17 _k9 25 z h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 q0 q9 q5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>FQ.f17 _k9 26 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax0 wax1
    ·exact _P fun z=>FQ.f17 _k9 27 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k9 28 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k9 29 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k9 30 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
theorem cLocalA64At128x65_1:Rules53 .a 128 ⟨1861387531,1714236277,-1642905854,498890462,858617053,-1357500495,0,0,499773498,1642935864,24697785,359825042,-807726815,242416276,42570387,10479192,40401046⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q1,q6,g1⟩|⟨q2,q1,q6,g1,y1⟩|⟨q2,q1⟩|⟨q2,q1,q6⟩|⟨q2,q1⟩|⟨q2,q1,q6⟩|⟨q2,q1,q6⟩|⟨q2,q1⟩
  ·exact _P fun z=>FQ.f15 _k6 11 z h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz q2 q1 q6 g1
  ·exact _P fun z=>FQ.f15 _k6 12 z h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz q2 q1 q6 g1 y1
  ·rcases h.zeros60 with ⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5⟩
   ·exact _P fun z=>FQ.f16 _k7 22 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor av ez ezr erz hz.hw q2 q1 q9
   ·exact _P fun z=>FQ.f16 _k7 23 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut rb ez ezr q2 q1 q9
   ·exact _P fun z=>FQ.f16 _k7 24 z h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit re ut erz q2 q1 q0 q5
   ·exact _P fun z=>FQ.f16 _k7 25 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz q2 q1 q5
   ·exact _P fun z=>FQ.f16 _k7 26 z h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz re ut erz q2 q1 q0 j1 q5
   ·rcases h.noGPay with q3|⟨q3,j3⟩|q3
    ·exact _P fun z=>FQ.f8 _k3 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw q2 q3
    ·exact _P fun z=>FQ.f1 _k0 0 q0 q3
    ·rcases step53 k (35) with q4|q4
     ·rcases step53 p (479) with q7|q7
      ·rcases step53 a (2) with q8|q8
       ·exact _P fun z=>FQ.f16 _k7 27 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr q2 q1 q5 q4 q7 q8
       ·rcases h.vCases with j5|⟨j5,o0,o1,o2,o3,o4⟩
        ·rcases step53 e (0) with j0|j0
         ·exact _P fun z=>FQ.f16 _k7 28 z h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut q2 q1 q0 q5 q3 q4 q8 j5 j0
         ·exact _P fun z=>FQ.f16 _k7 29 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit ut ez q2 q1 q0 q5 q4 q7 j0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j5
         exact _P fun z=>FQ.f1 _k0 1 q8 o0
      ·rcases step53 k (34) with q8|q8
       ·exact _P fun z=>FQ.f16 _k7 30 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr q2 q1 q5 q8
       ·exact _P fun z=>FQ.f14 _k5 1 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr q1 q7 q8
     ·exact _P fun z=>FQ.f16 _k7 31 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 un ez ezr q2 q1 q5 q3 q4
   ·exact _P fun z=>FQ.f16 _k8 0 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz q2 q1 q5
  ·exact _P fun z=>FQ.f15 _k6 13 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi ut rb ez ezr erz q2 q1 q6
  ·exact _P fun z=>FQ.f15 _k6 14 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut rb ez ezr erz q2 q1
  ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
   ·exact _P fun z=>FQ.f6 _k2 0 h.q.hv.1 ez kwz q2 q0
   ·rcases h.neg hz with q3|⟨q3,j3⟩
    ·rcases h.vCases with q4|⟨q4,j2,g5,g2,g7,g0⟩
     ·rcases h.uCases with q7|⟨q7,j8,j9,g3,y4⟩
      ·rcases h.zeros60 with ⟨q8,j4⟩|⟨q8,j4⟩|⟨q8,j4,j6,j7⟩|⟨q8,j4,j6,j7⟩|⟨q8,j4,j6,j7⟩|⟨q8,j4,j6,j7⟩|⟨q8,j4,j6,j7⟩
       ·exact _P fun z=>FQ.f15 _k6 15 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos q2 q1 q6 q0 q4 q7 q8
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j5|j5
        ·rcases step53 w (0) with j0|j0
         ·exact _P fun z=>FQ.f15 _k6 16 z h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 q2 q1 q6 q0 q4 q7 j0
         ·exact _P fun z=>FQ.f17 _k9 31 z h.q.hc h.q.hL h.q.hK h.so h.cz h.pay.pos h.pay.pole.1 ay ez q1 q6 q0 q4 q7 j4 j5 j0
        ·rcases step53 w (0) with j0|j0
         ·exact _P fun z=>FQ.f15 _k6 16 z h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 q2 q1 q6 q0 q4 q7 j0
         ·exact _P fun z=>FQ.f15 _k6 17 z h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez q2 q1 q6 q7 j0
       ·exact _P fun z=>FQ.f16 _k8 1 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor q2 q1 q6 q4 q7 j4 j6
       ·exact _P fun z=>FQ.f16 _k8 2 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 q2 q1 q6 q4 q7 j4 j6 j7
       ·exact _P fun z=>FQ.f16 _k8 1 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor q2 q1 q6 q4 q7 j4 j6
       ·exact _P fun z=>FQ.f16 _k8 3 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 q2 q1 q6 q4 q7 j4 j6 j7
       ·exact _P fun z=>FQ.f16 _k8 4 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 q2 q1 q6 q4 q7 j4 j6 j7
      ·rcases h.fix with q8|⟨q8,j4,j6⟩
       ·exact _P fun z=>FQ.f1 _k0 2 j8 q8
       ·exact _P fun z=>FQ.f16 _k8 5 z h.q.hc h.q.hL h.q.he.2 h.bi h.cz h.pay.pos uk ez q2 q1 q6 q3 q4 q7 j9 j6
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      exact _P fun z=>FQ.f15 _k6 18 z h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 q2 q1 q6 q3 q4 g2 g0 ve
    ·rcases h.vCases with q4|⟨q4,j2,g5,g2,g7,g0⟩
     ·exact _P fun z=>FQ.f15 _k6 19 z h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos um ut kwz q2 q1 q6 q0 q3 q4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      exact _P fun z=>FQ.f15 _k6 20 z h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz q2 q1 q6 j3 q4 g0 ve
  ·exact _P fun z=>FQ.f15 _k6 21 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.pay.pos ut uk ez kwz q2 q1 q6
  ·exact _P fun z=>FQ.f15 _k6 22 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uk ez kwz q2 q1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q1⟩|⟨q2,q1,q6⟩|⟨q2,q1,q6⟩|⟨q2,q1⟩
  ·rcases hf with q0|q0
   ·exact _P fun z=>FQ.f16 _k8 6 z h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut uk cm hg ie q1 q0
   ·exact _P fun z=>FQ.f17 _k10 0 z h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg q2 q1 q0
  ·rcases hf with q0|q0
   ·exact _P fun z=>FQ.f16 _k8 7 z h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg ie q2 q6 q0
   ·exact _P fun z=>FQ.f17 _k10 1 z h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg q1 q6 q0
  ·exact _P fun z=>FQ.f16 _k8 8 z h.q.hX h.q.hi h.bi h.cz h.pay.pos ut uv cm hg ie ef gr her q2 q1 q6
  ·exact _P fun z=>FQ.f17 _k10 2 z h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw q2 q1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t3:=h.q.hc;have t5:=h.q.hi;have t6:=h.q.hr;have w0:=h.cz;have w3:=h.b0;have w4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=t6;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact _P fun z=>FQ.f18 _k11 4 z t3 o9 t5 h.q.ha w3 w4 w0 o8 ut av hg ie hk hL hX wax0 wax1 q0
    ·exact _P fun z=>FQ.f17 _k10 3 z t3 t5 w3 w4 w0 o8 o5 ut uv hg ie hk hL hX wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact _P fun z=>FQ.f18 _k11 5 z t3 o9 t5 h.q.ha w3 w4 w0 o8 ut av hg ie hk wax0 wax1 wax2 wax3 q0
    ·exact _P fun z=>FQ.f17 _k10 4 z t3 t5 w3 w4 w0 o8 o5 ut uv hg ie hk wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact _P fun z=>FQ.f18 _k11 6 z t3 o9 t5 h.q.ha w3 w4 w0 o8 ut av hg ie hk wax0 wax1 wax2 wax3 q0
    ·exact _P fun z=>FQ.f17 _k10 5 z t3 t5 w3 w4 w0 o8 o5 ut uv hg ie hk wax0 wax1 wax2 wax3 q0
   ·exact _P fun z=>FQ.f16 _k8 9 z t3 o9 t5 t6 w3 w4 w0 o8 ut ur hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact _P fun z=>FQ.f18 _k11 7 z o9 t5 t6 h.q.ha w3 w4 w0 o8 o5 av uk cm hs lmu xmu g0x0 y q0
   ·rcases nearDiv53 nuq with q3|⟨q3,j3⟩
    ·exact _P fun z=>FQ.f17 _k10 6 z t5 h.q.hv.2 w3 w4 w0 o8 ut uv cm ie hk lmu xmu g0x0 y q0 q3
    ·rcases h.bucket hg with q4|⟨q4,j2⟩|⟨q4,j2⟩|⟨q4,j2⟩
     ·exact _P fun z=>FQ.f1 _k0 3 g0x0 q4
     ·exact _P fun z=>FQ.f17 _k10 7 z o9 t5 t6 w3 w4 w0 o8 ut ur hk rv xmu g0x0 y q3 j3 j2
     ·exact _P fun z=>FQ.f17 _k10 8 z o9 t5 t6 w3 w4 w0 o8 ut ur hk rv xmu y q3 j3 q4 j2
     ·exact _P fun z=>FQ.f17 _k10 9 z o9 t5 t6 w3 w4 w0 o8 ut ur cm hk rv xmu y q0 q3 j2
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
   ·exact _P fun z=>FQ.f8 _k3 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k3 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact _P fun z=>FQ.f17 _k10 10 z h.q.hc h.q.hX h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg ie la hw high.eq wax0 wax1 wax2
   ·exact _P fun z=>FQ.f17 _k10 11 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·exact _P fun z=>FQ.f17 _k10 12 z h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (89) with q0|q0
    ·exact _P fun z=>FQ.f17 _k10 13 z h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 wax2 q0
    ·rcases h.vCases with q3|⟨q3,j3,y8,y3,y9,g9⟩
     ·rcases h.uCases with q4|⟨q4,j2,g5,g2,g7⟩
      ·rcases step53 a (0) with q7|q7
       ·exact _P fun z=>FQ.f17 _k10 14 z h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 q0 q3 q4 q7
       ·rcases step53 k (83) with q8|q8
        ·exact _P fun z=>FQ.f16 _k8 10 z h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 q0 q4 q8
        ·exact _P fun z=>FQ.f17 _k10 15 z h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 q3 q4 q7 q8
      ·exact _P fun z=>FQ.f17 _k10 16 z h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 q3 j2 g5
     ·exact _P fun z=>FQ.f17 _k10 17 z h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 q3 j3 g9
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5,g8⟩|⟨q0,q9,j1,q5,g8⟩
    ·exact _P fun z=>FQ.f17 _k10 18 z h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 q9
    ·rcases splitGap53 h.q.hp (by decide) (42) with q3|q3
     ·rcases step53 p (373) with q4|q4
      ·exact _P fun z=>FQ.f9 _k4 0 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 q9 q5 q3 q4
      ·exact _P fun z=>FQ.f17 _k10 19 z h.q.hc h.q.hX h.q.ha h.bi h.cz ut hg lm high.eq high.w2 wax0 wax1 wax2 q0 j1 q3 q4
     ·rcases h.vCases with q4|⟨q4,j2,g5,g2,g7,g0⟩
      ·rcases step53 p (399) with q7|q7
       ·exact _P fun z=>FQ.f17 _k10 20 z h.q.hc h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 q0 q9 q5 q3 q4 q7
       ·exact _P fun z=>FQ.f17 _k10 21 z h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 q0 q9 q3 q4 q7
      ·exact _P fun z=>FQ.f17 _k10 22 z h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 q5 q3 q4 j2 g0
    ·rcases h.vCases with q3|⟨q3,j3,y8,y3,y9,g9⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with q4|q4
      ·exact _P fun z=>FQ.f6 _k2 3 h.q.he.2 h.q.ha hg lm q9 q3 q4
      ·exact _P fun z=>FQ.f17 _k10 23 z h.q.hc h.q.hX h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 q0 q9 q5 q3 q4
     ·exact _P fun z=>FQ.f6 _k2 2 h.q.he.2 h.q.hi high.w2 j1 q3 j3
    ·exact _P fun z=>FQ.f17 _k10 24 z h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 q0 q9 q5
    ·exact _P fun z=>FQ.f17 _k10 24 z h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 q0 q9 q5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>FQ.f17 _k10 25 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 wax0 wax1
    ·exact _P fun z=>FQ.f17 _k10 26 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k10 27 z h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k10 28 z h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k10 29 z h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalA64At128x65

section UnitLocalA64At2048x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalA64At2048x65_0 {P:ℤ} (hp0:2048≤P):Rules53 .a P ⟨1864460724,1748271510,-1641936221,493870932,862838681,-1356702593,0,0,447693488,10,24683277,364648723,-804163387,2883519037,46960473,21971481,36694337⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q1,q6,g1⟩|⟨q2,q1,q6,g1,y1⟩|⟨q2,q1⟩|⟨q2,q1,q6⟩|⟨q2,q1⟩|⟨q2,q1,q6⟩|⟨q2,q1,q6⟩|⟨q2,q1⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,q2,q1,q6,g1]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,hmin,ezr,erz,kz,q2,q1,q6,g1,y1]
  ·rcases h.zeros60 with ⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,hmin,ez,ezr,erz,q2,q1,q9]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,rb,hmin,ez,ezr,q2,q1,q9]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,ezr,erz,hz.hw,q2,q1,q5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,q2,q1,q5]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ue,hmin,ezr,erz,q2,q1,j1,q5]
   ·rcases h.noGPay with q3|⟨q3,j3⟩|q3
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,q2,q3]
    ·linarith only[q0,q3]
    ·rcases step53 k (579) with q4|q4
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,q2,q1,q5,q4]
     ·rcases splitMultiple53 h.hd (by decide) (128) with q7|q7
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,q2,q1,q5,q3,q4,q7]
      ·rcases step53 k (584) with q8|q8
       ·rcases step53 p (8209) with j5|j5
        ·rcases step53 e (0) with j0|j0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ezr,q2,q1,q5,q7,q8,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,q2,q1,q0,q5,q7,q8,j5,j0]
        ·rcases splitMultiple53 h.hd (by decide) (129) with j0|j0
         ·rcases step53 k (583) with g6|g6
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q2,q1,q5,q7,g6]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,q1,j5,j0,g6]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q2,q1,q5,q8,j0]
       ·rcases splitMultiple53 hwke (by decide) (258) with j5|j5
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,q2,q1,q5,q3,q8,j5]
        ·rcases splitMultiple53 h4 (by decide) (129) with j0|j0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,uv,ez,q2,q1,q5,q3,q8,j5,j0]
         ·rcases step53 k (588) with g6|g6
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q2,q1,q5,j0,g6]
          ·rcases splitMultiple53 h.hd (by decide) (130) with y2|y2
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,q2,q1,q5,q3,g6,y2]
           ·rcases step53 k (593) with y0|y0
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q2,q1,q5,y2,y0]
            ·rcases splitMultiple53 hwke (by decide) (262) with d10x0|d10x0
             ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,q2,q1,q5,q3,y0,d10x0]
             ·rcases splitMultiple53 h4 (by decide) (131) with d11x0|d11x0
              ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,uv,ez,q2,q1,q5,q3,y0,d10x0,d11x0]
              ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,q2,q1,q5,q3,d11x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,q2,q1,q5]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,rb,hmin,ez,ezr,erz,q2,q1,q6]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,rb,hmin,ezr,erz,q2,q1]
  ·rcases splitMultiple53 hwke (by decide) (-1) with q0|q0
   ·linarith only[h.q.hv.1,ez,kwz,q0]
   ·rcases h.neg hz with q3|⟨q3,j3⟩
    ·rcases h.vCases with q4|⟨q4,j2,g5,g2,g7,g0⟩
     ·rcases h.uCases with q7|⟨q7,j8,j9,g3,y4⟩
      ·rcases h.zeros60 with ⟨q8,j4⟩|⟨q8,j4⟩|⟨q8,j4,j6,j7⟩|⟨q8,j4,j6,j7⟩|⟨q8,j4,j6,j7⟩|⟨q8,j4,j6,j7⟩|⟨q8,j4,j6,j7⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,hmin,q2,q1,q6,q0,q4,q7,q8]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j5|j5
        ·rcases step53 e (0) with j0|j0
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,q2,q1,q6,q0,q3,q7,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ay,hmin,q2,q1,q6,q0,q4,q7,j4,j5,j0]
        ·rcases step53 w (0) with j0|j0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,q2,q1,q6,q0,q4,q7,j0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,ez,q2,q1,q6,q7,j0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hmin,q2,q1,q6,q4,q7,j4,j6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,q2,q1,q6,q4,q7,j4,j6,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hmin,q2,q1,q6,q4,q7,j4,j6]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,q2,q1,q6,q4,q7,j4,j6,j7]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,q2,q1,q6,q4,q7,j4,j6,j7]
      ·rcases h.fix with q8|⟨q8,j4,j6⟩
       ·linarith only[j8,q8]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,hmin,ez,q2,q1,q6,q3,q4,q7,j9,j6]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,q2,q1,q6,q3,q4,g2,g0,ve]
    ·rcases h.vCases with q4|⟨q4,j2,g5,g2,g7,g0⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,um,ut,hmin,kwz,q2,q1,q6,q0,q3,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,q2,q1,q6,q3,j3,q4,g0,ve]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uk,hmin,ez,kwz,q2,q1,q6]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,hmin,ez,kz,kwz,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q1⟩|⟨q2,q1,q6⟩|⟨q2,q1,q6⟩|⟨q2,q1⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,hmin,hg,ie,q1,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,q2,q1,q0]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,ie,q2,q6,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,q1,q6,q0]
  ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hmin,ie,gr,her,q2,q1,q6]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hmin,ie,gr,her,hw,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t3:=h.q.hc;have t5:=h.q.hi;have w0:=h.cz;have w3:=h.b0;have w4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t3,t0,t5,t1,h.q.ha,w3,w4,w0,o8,o5,av,hmin,hg,hk,lmu,xmu,wax0,wax1,q0]
    ·linarith only[t3,t0,t5,h.q.hv.2,w3,w4,w0,o8,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t3,t0,t5,t1,h.q.ha,w3,w4,w0,o8,o5,av,hmin,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t3,t0,t5,h.bi,w0,o8,o5,un,uv,hmin,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t3,t0,t5,t1,h.q.ha,w3,w4,w0,o8,o5,av,hmin,hg,hk,lmu,xmu,wax0,wax3,q0]
    ·linarith only[t3,t0,t5,h.bi,w0,o8,o5,un,uv,hmin,hg,hk,hs,lmu,xmu,wax0,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q9,j1,q5,g8,y5⟩
    ·rcases step53 w (0) with q3|q3
     ·linarith only[t3,t5,h.q.hr,h.bi,w0,o8,o5,un,ue,hmin,hk,g0x0,wax0,wax1,wax2,q0,q3]
     ·linarith only[t3,t0,t1,w3,w4,w0,o8,re,ut,ue,hmin,hs,g0x0,wax0,wax1,wax2,q3]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·linarith only[t0,vr,q3]
     ·linarith only[t3,t0,t5,w3,w4,w0,o8,o5,hmin,hk,g0x0,wax0,wax1,wax2,q0,y5,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t0,t5,t1,w3,w4,w0,o8,o5,un,av,ue,cm,hmin,hs,lmu,xmu,g0x0,y,q0]
   ·rcases nearDiv53 nuq with q3|⟨q3,j3⟩
    ·linarith only[t0,t5,h.q.hv.2,h.bi,w0,o8,ut,uv,cm,hmin,hk,hs,lmu,xmu,g0x0,y,q0,q3]
    ·rcases h.bucket hg with q4|⟨q4,j2⟩|⟨q4,j2⟩|⟨q4,j2⟩
     ·linarith only[hmin,g0x0,q4]
     ·linarith only[t0,t5,h.bi,w0,o8,o5,ut,ue,hmin,hk,hs,rv,xmu,g0x0,y,q3,j3,j2]
     ·rcases h.vCases with q7|⟨q7,j8,j9,g3,y4,y6⟩
      ·rcases step53 w (0) with q8|q8
       ·linarith only[t5,h.bi,w0,o8,re,ut,ur,ue,cm,hmin,hk,xmu,y,q3,j3,q4,q7,q8]
       ·linarith only[t0,t1,w3,w4,w0,o8,re,ut,ue,cm,hmin,hs,xmu,y,q3,j3,q4,q8]
      ·have vr:=hv q7
       rcases splitGap53 h.q.hp (by decide) (0) with q8|q8
       ·linarith only[t0,vr,q8]
       ·linarith only[t0,t5,w3,w4,w0,o8,o5,cm,hmin,hk,xmu,y,q3,j3,q4,q7,y6,q8]
     ·linarith only[t0,t5,w3,w4,w0,o8,o5,ut,ue,cm,hmin,hk,rv,xmu,y,q3,j3,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5⟩|⟨q0,q9,j1,q5,g8⟩|⟨q0,q9,j1,q5,g8⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,q9]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,q0,j1,q5]
    ·rcases h.vCases with q3|⟨q3,j3,y8,y3,y9,g9⟩
     ·rcases step53 r (1365) with q4|q4
      ·linarith only[h.q.he.2,h.q.ha,hmin,hg,lm,q9,q3,q4]
      ·rcases splitMultiple53 hkpe (by decide) (427) with q7|q7
       ·linarith only[h.q.hi,h.q.ha,lm,high.eq,high.w2,g0x0,wax0,q9,q4,q7]
       ·rcases splitMultiple53 hgap (by decide) (342) with q8|q8
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q5,q3,q7,q8]
        ·rcases splitMultiple53 hwke (by decide) (2226) with j5|j5
         ·rcases splitMultiple53 htri (by decide) (-1) with j0|j0
          ·linarith only[h.q.he.2,h.q.ha,lm,q9,q3,j0]
          ·linarith only[h.q.he.2,high.eq,g0x0,wax0,q8,j5,j0]
         ·rcases splitMultiple53 hgre (by decide) (1) with j0|j0
          ·rcases splitMultiple53 h.hd (by decide) (128) with g6|g6
           ·linarith only[high.eq,g0x0,wax0,q8,j5,g6]
           ·rcases splitMultiple53 hgap (by decide) (344) with y2|y2
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q5,q3,g6,y2]
            ·rcases splitMultiple53 hkpe (by decide) (431) with y0|y0
             ·linarith only[h.q.ha,lm,high.eq,g0x0,wax0,q9,q3,j0,y2,y0]
             ·rcases splitMultiple53 hgap (by decide) (345) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q5,q3,y0,d10x0]
              ·rcases splitMultiple53 hwke (by decide) (2246) with d11x0|d11x0
               ·linarith only[high.eq,g0x0,wax0,j0,d10x0,d11x0]
               ·rcases splitMultiple53 h.hd (by decide) (129) with d12x0|d12x0
                ·linarith only[high.eq,g0x0,wax0,d10x0,d11x0,d12x0]
                ·rcases step53 k (1733) with d13x0|d13x0
                 ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q9,q3,d12x0,d13x0]
                 ·rcases splitMultiple53 hwke (by decide) (2253) with d14x0|d14x0
                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,wax2,q0,q5,q3,d13x0,d14x0]
                  ·rcases splitMultiple53 h4 (by decide) (780) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q5,q3,d13x0,d14x0,d15x0]
                   ·rcases splitMultiple53 hkpe (by decide) (434) with d16x0|d16x0
                    ·linarith only[h.q.hi,h.q.ha,lm,high.eq,high.w2,g0x0,wax0,q9,d15x0,d16x0]
                    ·rcases splitGap53 h.q.hp (by decide) (694) with d17x0|d17x0
                     ·linarith only[h.q.he.2,hg,high.eq,wax0,d15x0,d16x0,d17x0]
                     ·rcases splitMultiple53 hwke (by decide) (2259) with d18x0|d18x0
                      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q5,q3,d17x0,d18x0]
                      ·rcases splitMultiple53 hkpe (by decide) (435) with d19x0|d19x0
                       ·linarith only[h.q.hi,h.q.ha,lm,high.eq,g0x0,wax0,q9,q3,d18x0,d19x0]
                       ·rcases splitMultiple53 hgap (by decide) (348) with d20x0|d20x0
                        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q5,q3,d19x0,d20x0]
                        ·rcases splitMultiple53 hkpe (by decide) (436) with d21x0|d21x0
                         ·linarith only[h.q.ha,lm,high.eq,g0x0,wax0,q9,q3,j0,d20x0,d21x0]
                         ·rcases splitMultiple53 hgap (by decide) (349) with d22x0|d22x0
                          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q5,q3,d21x0,d22x0]
                          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q5,q3,j0,d22x0]
          ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,q9,j0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,j1,q3,j3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q9,q5]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q9,q5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,lm,la,high.eq,high.w2,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalA64At2048x65

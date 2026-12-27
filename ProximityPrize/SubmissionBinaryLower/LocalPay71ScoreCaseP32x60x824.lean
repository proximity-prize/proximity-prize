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
theorem pay71ScoreCaseP32x60x824:Rules53 .p 32 ⟨21154794155,5577398577,-24570021570,6091435566,6193592719,-3125109000,-3668396288,0,321572142,5000,0,6000,-3268964386,1482053253,267738187,50818005,340927270⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q4,q3,q7,j2⟩|⟨q4,q3,q7,j2,g3⟩|⟨q4,q3⟩|⟨q4,q3,q7⟩|⟨q4,q3⟩|⟨q4,q3,q7⟩|⟨q4,q3,q7⟩|⟨q4,q3⟩
  ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,q9,j8⟩|⟨q0,q5,q9,j8⟩|⟨q0,q5,q9,j8⟩|⟨q0,q5,q9,j8⟩|⟨q0,q5,q9,j8⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ezr,q4,q3,q7,j2,q0,q1]
    ·rcases step53 k (-1) with q2|q2
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.cz,re,ezr,q4,q3,q7,j2,q1,q2]
     ·rcases h.vCases with q6|⟨q6,j5,f1,f2,f5,g4⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.bi,h.cz,uk,ezr,erz,q3,q7,j2,q1,q2,q6]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       linarith only[q0,f5]
   ·rcases step53 k (-1) with q1|q1
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.cz,h.pay.pole.1,un,ezr,q4,q3,q7,j2,q1]
    ·rcases h.vCases with q2|⟨q2,j6,f3,f6,f7,g0⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,erz,q3,q7,j2,q0,q1,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,q4,q3,q7,j2,q5,q2,j6,g0,ve,vr]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,ezr,q4,q3,q7,j2,q5,q9]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,ezr,q4,q3,q7,j2,q5,q9]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,ezr,q4,q3,q7,j2,q5,q9]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,ezr,q4,q3,q7,j2,q5,q9]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,ezr,q4,q3,q7,j2,q5,q9]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.bi,h.so,un,ut,ez,ezr,q4,q3,q7,j2,g3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,un,ut,ez,ezr,erz,hz.hw,q4,q3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,un,ut,ez,ezr,erz,hz.hw,q4,q3,q7]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,q4,q3]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,ut,uv,uk,ez,kz,kwz,q4,q3,q7]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,ut,uv,uk,ez,kz,kwz,q4,q3,q7]
  ·rcases h.vCases with q0|⟨q0,q5,q9,j8,f8,j7⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with q1|q1
    ·linarith only[h.q.hv.1,ez,kwz,q4,q1]
    ·rcases splitMultiple53 hb0 (by decide) (-3) with q2|q2
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,ut,uk,ez,kwz,q3,q0,q2]
     ·rcases h.uCases with q6|⟨q6,j5,f1,f2,f5⟩
      ·rcases h.zeros60 with ⟨q8,j1⟩|⟨q8,j1⟩|⟨q8,j1,j3,f0⟩|⟨q8,j1,j3,f0⟩|⟨q8,j1,j3,f0⟩|⟨q8,j1,j3,f0⟩|⟨q8,j1,j3,f0⟩
       ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
        ·linarith only[q6,q8,j0]
        ·rcases step53 k (-1) with j9|j9
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,q3,q1,q2,q6,j0,j9]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,q4,q3,q0,q1,q6,j0,j9]
       ·rcases step53 k (-1) with j0|j0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,q3,q1,q2,q6,j0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,q4,q3,q0,q1,q6,j0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ez,q4,q3,q0,q6,j1,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ez,q4,q3,q0,q6,j1,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ez,q4,q3,q0,q6,j1,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ez,q4,q3,q0,q6,j1,j3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ez,q4,q3,q0,q6,j1,j3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,uk,ez,q4,q3,q0,q1,q6,j5]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    rcases h.neg hz with q1|⟨q1,j4⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,q4,q3,q0,j8,j7,ve,q1]
    ·rcases splitGap53 h.q.hp (by decide) (8) with q2|q2
     ·linarith only[q4,q0,ve,j4,q2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,kz,q3,q0,j7,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q4,q3⟩|⟨q4,q3,q7⟩|⟨q4,q3,q7⟩|⟨q4,q3⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uk,cm,hg,q3,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,un,ut,av,cm,hg,q4,q3,q0]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.bi,h.so,h.cz,ut,uv,cm,hg,q3,q7,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,av,cm,hg,q3,q7,q0]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.bi,h.so,h.cz,ut,uv,cm,hg,q4,q3,q7,q0]
   ·rcases step53 r (33) with q1|q1
    ·rcases h.vCases with q2|⟨q2,j6,f3,f6,f7,g0⟩
     ·linarith only[h.q.hX,h.q.ha,h.bi,h.cz,ut,av,cm,ie,ef,her,hw,q4,q3,q7,q0,q2]
     ·linarith only[hg,q4,q0,q1,j6,f6]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,un,ut,av,cm,q4,q3,q7,q0,q1]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,ut,uv,cm,ef,gr,hw,q4,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y0:=h.q.he.2;have y3:=h.q.hc;have o1:=h.cz;have o2:=h.bi;have o4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[y3,y0,o2,o4,o1,un,ut,uv,av,hg,ie,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[y3,y0,o2,o4,o1,un,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[y3,y0,o2,o4,o1,un,ut,uv,av,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[y3,y0,o2,o4,o1,un,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[y3,y0,o2,o4,o1,un,ut,uv,av,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[y3,y0,o2,o4,o1,un,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q5,q9,j8,f8,j7⟩
    ·linarith only[y3,o2,o4,o1,re,ut,uk,ie,hk,hs,g0x0,wax0,wax1,wax2,q0]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith only[y0,vr,q1]
     ·linarith only[y3,h.q.hi,o2,o4,o1,h.pay.pole.1,ie,hk,g0x0,wax0,wax1,wax2,q0,j7,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[y0,h.q.hv.2,h.b0,o2,o4,o1,un,ut,av,cm,hk,hL,hX,lmu,g0x0,y,q0]
   ·linarith only[y0,h.q.hv.2,o2,o4,o1,ut,uv,ue,cm,hk,rv,lmu,xmu,g0x0,y,q0]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.bi,h.so,h.cz,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.bi,h.so,h.cz,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (11) with q0|q0
    ·rcases h.vCases with q1|⟨q1,j4,f4,f9,g1,g2⟩
     ·rcases h.uCases with q2|⟨q2,j6,f3,f6,f7⟩
      ·rcases step53 r (22) with q6|q6
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pole.1,hg,ie,la,high.eq,wax0,wax1,wax2,q2,q6]
       ·rcases h.highCash64 high with ⟨q8,j1⟩|q8|⟨q8,j1,j3,f0⟩|⟨q8,j1,j3,f0⟩
        ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
         ·linarith only[q2,q8,j0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j9|j9
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ay,high.eq,g0x0,wax0,wax1,wax2,q1,q2,q6,j0,j9]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,ya,hg,high.eq,wax0,wax1,wax2,q0,q2,j0,j9]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,q1,q2,q6,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,q0,q2,j1]
        ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,wax0,q0,j3]
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,q0,f3]
     ·linarith only[h.q.he.2,hg,high.eq,wax0,q0,j4,f9]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,ie,g0x0,wax0,wax1,wax2,q0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.bi,h.cz,ut,uv,high.w2,high.w5,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q0|⟨q0,q5,q9,j8,f8,j7⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,q0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,q0,q5,j7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.bi,h.cz,ut,uv,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q0|⟨q0,q5,q9,j8,f8,j7⟩
   ·rcases h.uCases with q1|⟨q1,j4,f4,f9,g1⟩
    ·rcases hb2 g0x0 with q2|⟨q2,j6⟩|q2
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ie,la,high.eq,g0x0,g0x1,y,q0,q1,q2]
     ·linarith only[h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ie,la,high.eq,g0x0,g0x1,y,q0,q1,q2,j6]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,lm,high.eq,high.w2,g0x0,g0x1,y,q0,q1,q2]
    ·rcases hb2 g0x0 with q2|⟨q2,j6⟩|q2
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,um,high.eq,g0x0,g0x1,y,q0,j4,f4,q2]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,um,high.eq,g0x0,g0x1,y,q0,j4,f4,q2,j6]
     ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,um,ie,lm,high.eq,g0x0,g0x1,y,q0,j4,f4,q2]
   ·rcases hb2 g0x0 with q1|⟨q1,j4⟩|q1
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,high.eq,g0x0,g0x1,y,q0,q5,j7,q1]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,high.eq,g0x0,g0x1,y,q0,q5,j7,q1,j4]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,q0,q5,j7,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with q0|⟨q0,q5,q9⟩|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.bi,h.so,h.cz,ut,av,la,high.eq,g0x0,g0x1,y,q0]
   ·rcases h.vCases with q1|⟨q1,j4,f4,f9,g1,g2⟩
    ·rcases h.uCases with q2|⟨q2,j6,f3,f6,f7⟩
     ·rcases h.mains60 high with ⟨q6,j5⟩|⟨q6,j5,f1,f2⟩|⟨q6,j5,f1,f2⟩|⟨q6,j5,f1,f2,f5⟩|⟨q6,j5,f1,f2,f5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
       ·linarith only[q2,q6,q8]
       ·rcases splitGap53 h.q.hp (by decide) (31) with j0|j0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,j0]
        ·linarith only[h.q.he.1,h.bi,h.so,h.cz,ie,g0x0,g0x1,y,q0,q5,q9,q1,q2,q8,j0]
      ·rcases splitGap53 h.q.hp (by decide) (31) with q8|q8
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,q8]
       ·linarith only[h.q.he.1,h.bi,h.so,h.cz,h.pay.pole.1,ie,g0x0,g0x1,y,q0,q5,q9,q1,q2,q8]
      ·rcases step53 b (0) with q8|q8
       ·linarith only[h.q.hi,h.cz,h.pay.pole.1,lm,la,high.eq,g0x0,g0x1,y,q0,q5,q9,q1,q2,j5,q8]
       ·linarith only[h.q.he.2,h.bi,q1,j5,q8]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ie,high.eq,g0x0,g0x1,y,q0,q5,q9,q2,j5]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ie,high.eq,g0x0,g0x1,y,q0,q5,q9,q2,j5]
     ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,um,high.eq,g0x0,g0x1,y,q0,q5,q9,q1,j6,f3]
    ·rcases splitGap53 h.q.hp (by decide) (32) with q2|q2
     ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,q1,j4,q2]
     ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,g0x1,y,q0,q5,q9,q1,j4,g2,q2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.bi,h.cz,ut,uv,high.w2,high.w5,g0x0,g0x1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

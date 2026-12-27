import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalWide71PriceCaseG64y60x300r2
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem wide71PriceCaseG64y60x300r2:Rules53 .g 64 ⟨7251321926,3000,-13145841479,2617707940,4121636399,-2778498355,-1750205960,306264229,136827515,120,52107883,200,-2060912279,10,173522635,0,152575820⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g7:=h.pay.pos;have g8:=h.q.he.1;have y0:=h.q.hv.1;have y1:=h.q.hv.2;have y2:=h.q.hc;have y3:=h.q.hL;have y5:=h.q.hr;have o0:=h.limit;have o1:=h.cz;have o2:=h.bi;have o4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q4,j5,j8⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩
  ·rcases h.zeros60 with ⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9,j2,j3⟩|⟨q1,q9,j2,j3⟩|⟨q1,q9,j2,j3⟩|⟨q1,q9,j2,j3⟩|⟨q1,q9,j2,j3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[y2,g8,y0,y1,o2,o4,o1,g7,av,ay,ezr,q3,q4,j8,q1,q0]
    ·rcases step53 k (-1) with q2|q2
     ·linarith only[y2,y0,y1,y5,o4,o1,g7,uk,yn,ez,q3,q4,j8,q0,q2]
     ·linarith only[y2,g8,y1,o2,o4,o1,g7,un,yn,ezr,q3,q4,j8,q0,q2]
   ·rcases step53 k (-1) with q0|q0
    ·linarith only[y2,y0,y1,y5,o4,o1,g7,ut,yn,ez,q3,q4,j8,q1,q0]
    ·rcases h.vCases with q2|⟨q2,j1,f6,f0,f7,f8⟩
     ·rcases step53 r (0) with q5|q5
      ·linarith only[y2,h.q.hi,o2,o1,g7,re,ut,yn,q3,q4,j8,q1,q0,q2,q5]
      ·linarith only[y2,o2,o1,g7,ut,ay,ez,erz,q3,q4,j8,q1,q9,q0,q2,q5]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith only[y2,h.q.hi,o2,o1,g7,g4,yn,q3,q4,j8,q9,q2,j1,f8,ve,vr]
   ·linarith only[y2,y1,o2,o4,o1,g7,g4,un,yn,ez,ezr,q3,q4,j8,q9,j2]
   ·linarith only[y2,y1,o2,o1,g7,ut,av,yn,erz,kz,q3,q4,j8,q1,q9,j2]
   ·linarith only[y2,y1,o2,o4,o1,g7,g4,un,yn,ez,ezr,q3,q4,j8,q9,j2]
   ·linarith only[y2,y1,o2,o4,o1,ut,yn,ez,erz,q3,q4,j8,q1,q9,j2,j3]
   ·linarith only[y2,y1,o2,o4,o1,ut,yn,ez,erz,q3,q4,j8,q1,q9,j2,j3]
  ·rcases h.noGPay with q1|⟨q1,q9⟩|q1
   ·linarith only[y2,y3,g8,y0,y1,o2,o1,g7,um,ut,ay,erz,az,q3,q4,q1]
   ·linarith only[y2,y3,g8,y1,y5,o2,o1,h.pay.floor,av,yn,ezr,erz,hz.hw,q3,q4,q9]
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j4,j0⟩|⟨q0,q7,j4,j0⟩|⟨q0,q7,j4,j0⟩|⟨q0,q7,j4,j0⟩|⟨q0,q7,j4,j0⟩
    ·linarith only[y2,y3,g8,y1,y5,o2,o1,av,yn,ezr,erz,hz.hw,q3,q4,q1,q7]
    ·linarith only[y2,y3,y1,o2,o1,o0,g4,un,uv,ay,ez,ezr,q3,q4,q1,q7]
    ·linarith only[y2,y3,g8,y1,o2,o1,g4,un,yn,ay,ezr,erz,hz.hw,q3,q4,j0]
    ·linarith only[y2,y3,g8,y1,y5,o2,o1,o0,ut,ay,ezr,erz,q3,q4,q0,j0]
    ·linarith only[y2,y3,g8,y0,y1,y5,o2,o1,ut,yn,erz,q3,q4,q0,j4,j0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j1⟩|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q7,q2]
     ·linarith only[y2,y3,g8,y0,y1,y5,o2,o1,ut,ay,erz,q3,q4,q0,j0,q2]
     ·linarith only[y2,y3,g8,y1,y5,o2,o1,o0,ut,ay,erz,q3,q4,q0,q2,j1]
     ·linarith only[y2,y3,g8,y1,y5,o2,o1,ut,ay,erz,hz.hw,q3,q4,q0,j0,q2]
     ·linarith only[y2,y3,g8,y1,o2,o1,g4,un,ay,ezr,erz,hz.hw,q3,q4,j0,q2]
     ·linarith only[y2,y3,g8,y1,o2,o1,g4,un,ay,ezr,erz,hz.hw,q3,q4,j0,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j1⟩|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q7,q2]
     ·linarith only[y2,y3,g8,y0,y5,o2,o1,ut,ay,ez,erz,q3,q4,q0,j0,q2]
     ·linarith only[y2,y3,g8,y1,y5,o2,o1,o0,ut,ay,erz,q3,q4,q0,q2,j1]
     ·linarith only[y2,y3,g8,y1,y5,o2,o1,ut,ay,erz,hz.hw,q3,q4,q0,j0,q2]
     ·linarith only[y2,y3,g8,y1,o2,o1,g4,un,ay,ezr,erz,hz.hw,q3,q4,j0,q2]
     ·linarith only[y2,y3,g8,y1,o2,o1,g4,un,ay,ezr,erz,hz.hw,q3,q4,j0,q2]
  ·linarith only[y2,y3,y0,y1,o2,o1,ut,yn,ay,rb,ezr,erz,az,hz.hw,q3,q4]
  ·linarith only[y2,y3,y1,o2,o1,ut,yn,ay,rb,ez,ezr,erz,az,hz.hw,q3,q4]
  ·linarith only[y2,y3,y1,o2,o1,g7,ut,av,uk,yn,ay,ez,kz,kwz,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g6:=h.pay.floor;have g7:=h.pay.pos;have g9:=h.q.he.2;have y0:=h.q.hv.1;have y1:=h.q.hv.2;have y3:=h.q.hL;have y4:=h.q.hi;have y6:=h.q.ha;have o1:=h.cz;have o2:=h.bi;have o4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4,j5⟩|⟨q3,q4,j5⟩|⟨q3,q4⟩
  ·rcases hf with q1|q1
   ·linarith only[y3,g9,y4,y1,o2,o1,g7,g4,g6,un,av,uk,yn,cm,hg,q4,q1]
   ·linarith only[y3,g9,y0,y1,y6,o2,o4,o1,g7,g4,av,uk,yn,cm,hg,q4,q1]
  ·rcases h.far1 hg more q3 with q1|q1
   ·rcases hf with q0|q0
    ·linarith only[y3,g9,y1,o2,o4,o1,g7,um,ut,uv,av,ay,cm,hg,q3,q4,q0]
    ·rcases splitGap53 h.q.hp (by decide) (34) with q2|q2
     ·linarith only[g9,y0,y1,y6,h.b0,o4,hg,q3,q0,q2]
     ·rcases h.vCases with q5|⟨q5,j6,f1,f4,g0,g1⟩
      ·rcases h.bucket hg with q8|⟨q8,f3⟩|⟨q8,f3⟩|⟨q8,f3⟩
       ·linarith only[h.q.hc,y3,y1,o2,o4,o1,g7,ut,av,ay,ie,q3,q4,q0,q2,q5,q8]
       ·linarith only[y3,g9,y0,y1,y6,o2,o4,o1,g7,g4,av,yn,q3,q4,q0,q8,f3]
       ·linarith only[y3,g9,y0,y1,y6,o2,o4,o1,g7,g4,av,yn,q3,q4,q0,q8,f3]
       ·linarith only[y3,g9,y0,y1,y6,o2,o4,o1,g7,g4,av,yn,q3,q4,q0,q8,f3]
      ·rcases splitGap53 h.q.hp (by decide) (35) with q8|q8
       ·linarith only[g9,hg,q3,q0,j6,f4,q8]
       ·linarith only[y3,g9,y1,o2,o4,o1,g7,g4,yn,cm,q3,q4,q0,q5,j6,g1,q8]
   ·linarith only[y3,g9,y4,y1,o2,o4,o1,g7,ut,uv,yn,cm,gr,q3,q4,q1]
  ·rcases id hp with q1|⟨q1,q9⟩|q1
   ·linarith only[q3,q1]
   ·linarith only[g9,y4,y1,o2,o4,o1,g7,g4,uv,yn,cm,gr,her,q3,j5,q9]
   ·linarith only[y3,g9,y4,y1,o2,o1,g4,g6,uv,av,yn,cm,gr,her,hw,j5,q1]
  ·linarith only[y3,g9,y4,y1,o2,o1,g6,ut,uv,av,yn,cm,gr,her,hw,q3,j5]
  ·linarith only[y3,g9,y4,y1,o2,o1,g6,ut,uv,av,yn,cm,gr,her,hw,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g7:=h.pay.pos;have g9:=h.q.he.2;have y0:=h.q.hv.1;have y1:=h.q.hv.2;have y2:=h.q.hc;have o1:=h.cz;have o2:=h.bi;have o4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[y2,g9,y0,y1,h.q.ha,o2,o4,o1,g7,g4,av,yn,hg,hk,hL,wax0,wax1,q1]
    ·linarith only[y2,g9,y1,o2,o4,o1,g7,um,ut,uv,av,ay,hg,hk,hL,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[y2,g9,y0,y1,h.q.ha,o2,o4,o1,g7,g4,av,yn,hg,hk,wax0,wax1,wax3,q1]
    ·linarith only[y2,g9,y1,o2,o4,o1,g7,um,ut,uv,av,ay,hg,hk,wax0,wax1,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[y2,g9,y0,y1,h.q.ha,o2,o4,o1,g7,g4,av,yn,hg,hk,wax0,wax1,wax3,q1]
    ·linarith only[y2,g9,y1,o2,o4,o1,g7,um,ut,uv,av,ay,hg,hk,wax0,wax1,wax3,q1]
   ·rcases h.vCases with q1|⟨q1,q9,j2,j3,f2,f5⟩
    ·rcases h.uCases with q0|⟨q0,q7,j4,j0,f9⟩
     ·rcases step53 w (1) with q2|q2
      ·rcases step53 k (-1) with q5|q5
       ·linarith only[y0,h.q.hs,re,ie,hk,q2,q5]
       ·linarith only[y2,g9,o2,o4,o1,g7,g4,re,yn,hk,q6,wax0,wax2,q1,q0,q5]
      ·linarith only[y2,g9,y0,y1,o2,o4,o1,g7,g4,yn,hk,q6,wax0,wax2,q0,q2]
     ·rcases h.cash67 with q2|⟨q2,j1⟩
      ·linarith only[q7,q2]
      ·linarith only[y2,g9,y1,o2,o1,uk,ue,ay,hk,q6,wax0,wax2,q1,q0,q7,j4,j1]
    ·have vr:=hv q1
     rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·linarith only[g9,vr,q0]
     ·linarith only[y2,y1,o2,o4,o1,g7,g4,yn,ie,hk,q6,wax0,wax2,q1,f5,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[g9,y0,y1,h.q.ha,o2,o4,o1,g7,g4,av,yn,cm,hk,hL,lmu,q6,y,q1]
   ·linarith only[g9,y1,o2,o4,o1,g7,re,ut,uv,av,ay,cm,hk,rv,lmu,q6,y,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g6:=h.pay.floor;have g7:=h.pay.pos;have g9:=h.q.he.2;have y0:=h.q.hv.1;have y1:=h.q.hv.2;have y2:=h.q.hc;have y3:=h.q.hL;have y6:=h.q.ha;have o1:=h.cz;have o2:=h.bi;have o4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,j7⟩|⟨q6,j7⟩|⟨q6,j7⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[y0,y1,y6,h.b0,o4,hg,hw,high.eq,wax0]
   ·linarith only[y0,y1,y6,h.b0,o4,hg,hw,high.eq,wax0]
   ·linarith only[y2,y0,y1,o4,o1,g7,ut,av,yn,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases h.uCases with q1|⟨q1,q9,j2,j3,f2⟩
    ·rcases step53 r (57) with q0|q0
     ·linarith only[y2,y3,y0,y1,y6,o1,g7,g4,yn,hg,ie,la,high.eq,wax0,wax1,q1,q0]
     ·rcases h.vCases with q2|⟨q2,j1,f6,f0,f7,f8⟩
      ·linarith only[y2,y3,g9,y1,o2,o4,o1,g7,g4,ay,high.eq,q6,wax0,wax1,q1,q0,q2]
      ·linarith only[y2,y3,g9,y1,o2,o4,o1,g7,g4,yn,hg,high.eq,wax0,wax1,q1,q2,j1]
    ·linarith only[y2,y3,g9,y0,y1,o2,o4,o1,g7,um,ay,hg,high.eq,wax0,wax1,q9,j2]
   ·linarith only[y2,g9,y0,y1,o2,o4,o1,g7,ut,av,yn,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases h.uCases with q1|⟨q1,q9,j2,j3,f2⟩
    ·rcases step53 r (44) with q0|q0
     ·linarith only[y0,y1,y6,h.b0,o4,hg,high.eq,wax0,q0]
     ·rcases h.vCases with q2|⟨q2,j1,f6,f0,f7,f8⟩
      ·linarith only[y2,y3,g9,y1,o2,o4,o1,g7,g4,yn,q6,wax0,wax2,q1,q0,q2]
      ·linarith only[y2,y3,g9,y1,o2,o4,o1,g7,g4,yn,hg,high.eq,wax0,wax2,q1,q2,j1]
    ·linarith only[y2,y3,g9,y0,y1,o2,o4,o1,g7,um,ay,hg,high.eq,wax0,wax2,q9,j2]
   ·rcases h.vCases with q1|⟨q1,q9,j2,j3,f2,f5⟩
    ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j4,j0⟩|⟨q0,q7,j4,j0⟩|⟨q0,q7,j4,j0,f9⟩|⟨q0,q7,j4,j0,f9⟩
     ·linarith only[y2,g9,y1,o2,o1,g6,av,yn,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q1,q7]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q2|q2
      ·linarith only[g9,y0,y1,y6,hg,lm,q2]
      ·rcases step53 p (158) with q5|q5
       ·linarith only[y2,y0,y1,o2,o1,ut,ay,high.eq,q6,wax0,wax1,wax2,q0,q7,j4,j0,q5]
       ·linarith only[y2,y1,o2,o1,ut,yn,high.eq,q6,wax0,wax1,wax2,q1,q0,q7,j4,q2,q5]
     ·linarith only[y2,g9,y6,o2,o1,ut,yn,lm,high.eq,q6,wax0,wax1,wax2,q1,q0,q7,j0]
     ·linarith only[y2,y1,o2,o1,ut,ay,ie,lm,high.eq,q6,wax0,wax1,wax2,q1,q0,q7,j0]
     ·linarith only[y2,y1,o2,o1,ut,ay,ie,lm,high.eq,q6,wax0,wax1,wax2,q1,q0,q7,j0]
    ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j4,j0⟩|⟨q0,q7,j4,j0⟩|⟨q0,q7,j4,j0,f9⟩|⟨q0,q7,j4,j0,f9⟩
     ·linarith only[f2,q0]
     ·linarith only[y2,g9,y1,o2,o1,g4,yn,high.eq,high.w2,q6,wax0,wax1,wax2,q1,q9,f5,j0]
     ·linarith only[g9,h.q.hi,high.w2,q1,q9,j4]
     ·linarith only[ie,high.w2,q1,q9,q7]
     ·linarith only[ie,high.w2,q1,q9,q7]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,j2,j3⟩|⟨q1,q9,j2,j3⟩|⟨q1,q9,j2,j3,f2⟩|⟨q1,q9,j2,j3,f2⟩
     ·linarith only[y2,y3,g9,y1,o2,o1,g6,uv,av,ay,lm,high.eq,high.w2,q6,wax0,y7,q9]
     ·linarith only[y2,y3,g9,y0,y1,o2,o1,ut,yn,high.eq,high.w2,q6,wax0,y7,q1,j2,j3]
     ·linarith only[y2,y3,g9,o2,o1,ut,ay,ie,lm,high.eq,high.w2,q6,wax0,y7,q1,q9,j3]
     ·linarith only[y2,y3,y1,o2,o1,ut,ay,ie,lm,high.eq,q6,wax0,y7,q1,q9,j2,j3]
     ·linarith only[y2,y3,y1,o2,o1,ut,ay,ie,lm,high.eq,q6,wax0,y7,q1,q9,j2,j3]
    ·rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,j2,j3⟩|⟨q1,q9,j2,j3⟩|⟨q1,q9,j2,j3,f2⟩|⟨q1,q9,j2,j3,f2⟩
     ·linarith only[y2,y3,g9,y1,o2,o1,g6,uv,av,ay,lm,high.eq,high.w2,q6,wax1,ge8,q9]
     ·linarith only[y2,y3,g9,y0,y1,o2,o1,ut,yn,high.eq,high.w2,q6,wax1,ge8,q1,j2,j3]
     ·linarith only[y2,y3,g9,o2,o1,ut,ay,ie,lm,high.eq,high.w2,q6,wax1,ge8,q1,q9,j3]
     ·linarith only[y2,y3,y1,o2,o1,ut,ay,ie,lm,high.eq,q6,wax1,ge8,q1,q9,j2,j3]
     ·linarith only[y2,y3,y1,o2,o1,ut,ay,ie,lm,high.eq,q6,wax1,ge8,q1,q9,j2,j3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q1|⟨q1,q9,j2,j3,f2,f5⟩
   ·rcases hb2 q6 with q0|⟨q0,q7⟩|q0
    ·linarith only[y3,g9,y0,y1,o2,o4,o1,g7,ut,av,yn,la,high.eq,q6,j7,y,q0]
    ·linarith only[g9,y0,y1,o2,o4,o1,g7,ut,av,yn,la,high.eq,q6,j7,y,q0,q7]
    ·rcases h.mains60 high with ⟨q2,j1⟩|⟨q2,j1,f6,f0⟩|⟨q2,j1,f6,f0⟩|⟨q2,j1,f6,f0,f7⟩|⟨q2,j1,f6,f0,f7⟩
     ·linarith only[y3,g9,y1,o2,o1,g7,av,yn,lm,high.eq,high.w2,q6,j7,y,q1,q0,j1]
     ·rcases step53 p (53) with q5|q5
      ·linarith only[y3,g9,y0,y1,o2,o1,ut,yn,high.eq,q6,j7,y,q0,q2,j1,f0,q5]
      ·linarith only[y3,g9,y0,y1,o2,o1,ut,yn,high.eq,high.w2,q6,j7,y,q0,q2,j1,q5]
     ·linarith only[y3,g9,y6,o2,o1,ut,yn,lm,high.eq,q6,j7,y,q1,q0,q2,j1,f0]
     ·linarith only[y3,y1,o2,o1,ut,ay,ie,lm,high.eq,q6,j7,y,q1,q0,q2,j1,f0]
     ·linarith only[y3,y1,o2,o1,ut,ay,ie,lm,high.eq,q6,j7,y,q1,q0,q2,j1,f0]
   ·rcases hb2 q6 with q0|⟨q0,q7⟩|q0
    ·linarith only[y3,g9,y1,o2,o4,o1,g7,g4,yn,high.eq,q6,j7,y,q1,q9,f5,q0]
    ·linarith only[g9,y1,o2,o4,o1,g7,g4,yn,high.eq,q6,j7,y,q1,q9,f5,q0,q7]
    ·linarith only[y3,g9,y1,o2,o1,g4,g6,yn,high.eq,high.w2,q6,j7,y,q1,q9,f5,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q6 with q1|⟨q1,q9,j2⟩|q1
   ·linarith only[y3,g9,y0,y1,o2,o4,o1,g7,ut,av,yn,la,high.eq,q6,j7,y,q1]
   ·linarith only[g9,y0,y1,o2,o4,o1,g7,ut,av,yn,la,high.eq,q6,j7,y,q1,q9]
   ·linarith only[y3,g9,y1,o2,o1,g6,ut,av,yn,ay,lm,high.eq,high.w2,q6,j7,y,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y3,g9,y1,o2,o4,o1,g7,ut,av,yn,lm,la,high.eq,high.w2,q6,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalWide71PriceCaseG64y60x300r2
section ProofsLocalA512Price72
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofA6463x292tA5r1:Rules53 .a 512 ⟨31020188877,28671698368,-32674994521,9252307227,17420862983,-26673169809,0,0,7098620893,40000000120,589436765,1624199126,-15963209875,11146319472,1091229008,855541381,602111327⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g6:=h.pay.floor;have g7:=h.pay.pos;have g8:=h.q.he.1;have g9:=h.q.he.2;have y0:=h.q.hv.1;have y1:=h.q.hv.2;have y2:=h.q.hc;have y3:=h.q.hL;have y4:=h.q.hi;have y5:=h.q.hr;have y8:=h.q.hX;have o0:=h.limit;have o1:=h.cz;have o2:=h.bi;have o3:=h.b0;have o4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q4,j5,j8⟩|⟨q3,q4,j5,j8,g2⟩|⟨q3,q4⟩|⟨q3,q4,j5⟩|⟨q3,q4⟩|⟨q3,q4,j5⟩|⟨q3,q4,j5⟩|⟨q3,q4⟩
  ·linarith only[y2,y4,y0,h.q.hs,o2,o1,g7,g4,re,ezr,erz,q3,q4,j5,j8]
  ·linarith only[y2,y4,y0,h.q.hs,o2,g7,g4,re,ezr,erz,q3,q4,j5,j8,g2]
  ·rcases h.noGPay with q1|⟨q1,q9⟩|q1
   ·linarith only[g8,y0,y1,o3,o4,az,hz.hw,q3,q1]
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·linarith only[q1,q0]
    ·linarith only[y2,y3,y8,y4,y0,o2,o1,g6,un,ezr,erz,az,hz.hw,q3,q4,q7]
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j4,j0⟩|⟨q0,q7,j4,j0⟩|⟨q0,q7,j4,j0⟩|⟨q0,q7,j4,j0⟩|⟨q0,q7,j4,j0⟩
    ·rcases h.cash67 with q2|⟨q2,j1⟩
     ·linarith only[q0,q2]
     ·linarith only[y2,y3,y8,y4,y0,o2,o1,un,ezr,erz,az,hz.hw,q3,q4,q1,j1]
    ·linarith only[y2,y3,y8,g9,y4,o2,o1,o0,g4,un,ez,ezr,q3,q4,q1,q7]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j1⟩|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q7,q2]
     ·linarith only[y2,y3,y8,g8,y4,y0,y5,o2,o1,ut,erz,q3,q4,q0,j0,q2]
     ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q2]
     ·linarith only[y2,y3,y8,g8,y0,o2,o1,o0,g4,un,ezr,erz,q3,q4,q2,j1]
     ·linarith only[y2,y3,y8,g8,y1,y5,o2,o1,ut,erz,hz.hw,q3,q4,q0,j4,q2]
     ·linarith only[y2,y3,y8,g8,y0,y1,o2,o1,o0,g4,un,ezr,erz,q3,q4,q2]
     ·linarith only[y2,y3,y8,g8,y0,y1,o2,o1,o0,g4,un,ezr,erz,q3,q4,q2]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q7,q2]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j6⟩|q5|q5|q5
      ·linarith only[q0,q5]
      ·linarith only[q7,q5]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f3⟩|q8|q8|q8
       ·linarith only[q0,q8]
       ·linarith only[q7,q8]
       ·linarith only[y2,y3,y8,g8,y4,y5,o2,o1,ut,erz,hz.hw,q3,q4,q0,q5,q8]
       ·linarith only[y2,y3,y8,g8,y1,y5,o2,o1,o0,ut,erz,hz.hw,q3,q4,q0,q8]
       ·linarith only[y2,y3,y8,y5,o2,o1,o0,ut,ezr,erz,q3,q4,q0,q2,q8,f3]
       ·linarith only[y2,y3,y8,g8,y5,o2,o1,ut,ezr,erz,q3,q4,q0,j4,j0,q8]
       ·linarith only[y2,y3,y8,y1,y5,o2,o1,o0,ut,ezr,erz,q3,q4,q0,q2,q8]
       ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q8]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f3⟩|q8|q8|q8
       ·linarith only[q0,q8]
       ·linarith only[q7,q8]
       ·linarith only[y2,y3,y8,y4,y5,o2,o1,ut,ezr,erz,q3,q4,q0,q2,j6,q8]
       ·linarith only[y2,y3,y8,g8,y1,y5,o2,o1,o0,ut,erz,hz.hw,q3,q4,q0,q8]
       ·linarith only[y2,y3,y8,y1,y5,o2,o1,o0,ut,ezr,erz,q3,q4,q0,q2,f3]
       ·linarith only[y2,y3,y8,g8,y5,o2,o1,ut,ezr,erz,q3,q4,q0,j4,j0,q8]
       ·linarith only[y2,y3,y8,y1,y5,o2,o1,o0,ut,ezr,erz,q3,q4,q0,q2,q8]
       ·linarith only[y2,y3,y8,y1,y5,o2,o1,o0,ut,erz,hz.hw,q3,q4,q0,q2,q8]
      ·linarith only[y2,y3,y8,y4,y5,o2,o1,ut,av,erz,q3,q4,q0,j0,q2,q5]
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f3⟩|q8|q8|q8
       ·linarith only[q0,q8]
       ·linarith only[q7,q8]
       ·linarith only[y2,y3,y8,y4,y5,o2,o1,ut,ezr,erz,q3,q4,q0,q2,q5,q8]
       ·linarith only[y2,y3,y8,g8,y1,y5,o2,o1,o0,ut,erz,hz.hw,q3,q4,q0,q8]
       ·linarith only[y2,y3,y8,y1,y5,o2,o1,o0,ut,ezr,erz,q3,q4,q0,q2,f3]
       ·linarith only[y2,y3,y8,g8,y5,o2,o1,ut,ezr,erz,q3,q4,q0,j4,j0,q8]
       ·linarith only[y2,y3,y8,y1,y5,o2,o1,o0,ut,ezr,erz,q3,q4,q0,q2,q8]
       ·linarith only[y2,y3,y8,y1,y5,o2,o1,o0,ut,erz,hz.hw,q3,q4,q0,q2,q8]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q5]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j6⟩|q5|q5|q5
      ·linarith only[q0,q5]
      ·linarith only[q7,q5]
      ·linarith only[y2,y3,y8,y4,y0,o2,o1,g4,un,ezr,erz,q3,q4,j0,q2,q5]
      ·linarith only[y2,y3,y8,y4,y0,o2,o1,g4,un,ezr,erz,hz.hw,q3,q4,q2,q5]
      ·linarith only[y2,y3,y8,y4,y0,o2,o1,g4,un,ezr,erz,hz.hw,q3,q4,j0,q5]
      ·linarith only[y2,y3,y8,g8,y4,y0,o2,o1,g4,un,ezr,erz,q3,q4,q2,q5]
      ·linarith only[y2,y3,y8,y5,o2,o1,re,ut,ezr,erz,q3,q4,q0,j4,q2,q5]
    ·linarith only[y2,y3,y8,y0,y5,o2,o1,ut,ez,ezr,erz,q3,q4,q0,j4,j0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j1⟩|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q7,q2]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j6⟩|q5|q5|q5
      ·linarith only[q0,q5]
      ·linarith only[q7,q5]
      ·linarith only[y2,y3,y8,g8,y4,y0,y5,o2,o1,ut,erz,q3,q4,q0,q2,q5]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q5]
      ·linarith only[y2,y3,y8,y0,y5,o2,o1,o0,ut,ezr,erz,q3,q4,q0,q5,j6]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,ut,ez,erz,q3,q4,q0,j0,q5]
      ·linarith only[y2,y3,y8,g8,y5,o2,o1,o0,ut,ez,ezr,erz,q3,q4,q0,q5]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q5]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j6⟩|q5|q5|q5
      ·linarith only[q0,q5]
      ·linarith only[q7,q5]
      ·linarith only[y2,y3,y8,y4,y0,y5,o2,o1,ut,ezr,erz,q3,q4,q0,j1,q5]
      ·linarith only[y2,y3,y8,g8,y1,y5,o2,o1,o0,ut,erz,hz.hw,q3,q4,q0,q5]
      ·linarith only[y2,y3,y8,y0,y5,o2,o1,o0,ut,ez,ezr,erz,q3,q4,q0,j6]
      ·linarith only[y2,y3,y8,g8,y1,y5,o2,o1,ut,erz,hz.hw,q3,q4,q0,j0,q5]
      ·linarith only[y2,y3,y8,g8,y5,o2,o1,o0,ut,ez,ezr,erz,q3,q4,q0,q5]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q5]
     ·linarith only[y2,y3,y8,g8,y1,y5,o2,o1,ut,erz,hz.hw,q3,q4,q0,j0,q2]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j6⟩|q5|q5|q5
      ·linarith only[q0,q5]
      ·linarith only[q7,q5]
      ·linarith only[y2,y3,y8,y4,y0,y5,o2,o1,ut,ezr,erz,q3,q4,q0,q2,q5]
      ·linarith only[y2,y3,y8,g8,y5,o2,o1,o0,ut,ez,erz,hz.hw,q3,q4,q0,q5]
      ·linarith only[y2,y3,y8,y5,o2,o1,o0,re,ut,ez,ezr,erz,q3,q4,q0,j6]
      ·linarith only[y2,y3,y8,g8,y1,y5,o2,o1,ut,erz,hz.hw,q3,q4,q0,j0,q5]
      ·linarith only[y2,y3,y8,y0,y1,y5,o2,o1,o0,ut,ezr,erz,q3,q4,q0,q5]
      ·linarith only[y2,y3,y8,y0,y1,y5,o2,o1,o0,ut,erz,hz.hw,q3,q4,q0,q5]
     ·linarith only[y2,y3,y8,y0,y1,y5,o2,o1,o0,ut,erz,hz.hw,q3,q4,q0,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j1⟩|q2|q2|q2
     ·linarith only[q0,q2]
     ·linarith only[q7,q2]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j6⟩|q5|q5|q5
      ·linarith only[q0,q5]
      ·linarith only[q7,q5]
      ·linarith only[y2,y3,y8,g8,y4,y0,y5,o2,o1,ut,erz,q3,q4,q0,q2,q5]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,o0,ut,erz,q3,q4,q0,q5]
      ·linarith only[y2,y3,y8,y0,y5,o2,o1,o0,ut,ezr,erz,q3,q4,q0,q5,j6]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,ut,ez,erz,q3,q4,q0,j0,q5]
      ·linarith only[y2,y3,y8,g8,y5,o2,o1,o0,ut,ez,ezr,erz,q3,q4,q0,q5]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q5]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j6⟩|q5|q5|q5
      ·linarith only[q0,q5]
      ·linarith only[q7,q5]
      ·linarith only[y2,y3,y8,y4,y0,y5,o2,o1,ut,ezr,erz,q3,q4,q0,j1,q5]
      ·linarith only[y2,y3,y8,g8,y1,y5,o2,o1,o0,ut,erz,hz.hw,q3,q4,q0,q5]
      ·linarith only[y2,y3,y8,y0,y5,o2,o1,o0,ut,ez,ezr,erz,q3,q4,q0,j6]
      ·linarith only[y2,y3,y8,g8,y0,y1,y5,o2,o1,ut,erz,q3,q4,q0,j0,q5]
      ·linarith only[y2,y3,y8,g8,y5,o2,o1,o0,ut,ez,ezr,erz,q3,q4,q0,q5]
      ·linarith only[y2,y3,y8,g8,y0,y5,o2,o1,o0,ut,ez,erz,q3,q4,q0,q5]
     ·linarith only[y2,y3,y8,y0,y1,y5,o2,o1,ut,erz,hz.hw,q3,q4,q0,j0,q2]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j6⟩|q5|q5|q5
      ·linarith only[q0,q5]
      ·linarith only[q7,q5]
      ·linarith only[y2,y3,y8,y4,y0,y5,o2,o1,ut,ezr,erz,q3,q4,q0,q2,q5]
      ·linarith only[y2,y3,y8,g8,y5,o2,o1,o0,ut,ez,erz,hz.hw,q3,q4,q0,q5]
      ·linarith only[y2,y3,y8,y5,o2,o1,o0,re,ut,ez,ezr,erz,q3,q4,q0,j6]
      ·linarith only[y2,y3,y8,y0,y1,y5,o2,o1,ut,erz,hz.hw,q3,q4,q0,j0,q5]
      ·linarith only[y2,y3,y8,y0,y1,y5,o2,o1,o0,ut,ezr,erz,q3,q4,q0,q5]
      ·linarith only[y2,y3,y8,y0,y1,y5,o2,o1,o0,ut,erz,hz.hw,q3,q4,q0,q5]
     ·linarith only[y2,y3,y8,y0,y1,y5,o2,o1,o0,ut,erz,hz.hw,q3,q4,q0,q2]
  ·linarith only[y2,y3,y8,y0,o2,g6,re,rb,ez,ezr,erz,az,hz.hw,q3,q4,j5]
  ·linarith only[y2,y3,y8,y0,o2,o1,g6,re,rb,ez,ezr,erz,az,hz.hw,q3,q4]
  ·rcases h.vCases with q1|⟨q1,q9,j2,j3,f2,f5⟩
   ·rcases h.fix with q0|⟨q0,q7,j4⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with q2|q2
     ·linarith only[y0,ez,kwz,q3,q2]
     ·rcases h.zeros60 with ⟨q5,j6⟩|⟨q5,j6⟩|⟨q5,j6,f1,f4⟩|⟨q5,j6,f1,f4⟩|⟨q5,j6,f1,f4⟩|⟨q5,j6,f1,f4⟩|⟨q5,j6,f1,f4⟩
      ·linarith only[q0,q5]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
       ·rcases step53 r (128) with j9|j9
        ·linarith only[y2,y3,y4,h.q.hK,o2,o1,g7,ut,q4,j5,q1,q0,q2,j9]
        ·linarith only[y2,y3,g9,y4,o2,o1,g7,ut,ay,q3,q4,j5,q1,q0,j6,q8,j9]
       ·rcases step53 w (0) with j9|j9
        ·linarith only[y2,y3,y4,h.q.hK,o2,o1,g7,ut,q3,q4,j5,q1,q0,q2,j9]
        ·linarith only[y2,y3,g9,y0,o3,o4,o1,g7,ut,ez,q3,q4,j5,q0,j9]
      ·linarith only[y2,y3,g9,o3,o4,o1,g6,ut,ez,q3,q4,j5,q1,q0,j6,f1]
      ·linarith only[y2,y3,g9,y4,o3,o4,o1,ut,q3,q4,j5,q1,q0,j6,f1,f4]
      ·linarith only[y2,y3,g9,o3,o4,o1,g6,ut,ez,q3,q4,j5,q1,q0,j6,f1]
      ·linarith only[y2,y3,g9,y4,o3,o4,o1,ut,q3,q4,j5,q1,q0,j6,f1,f4]
      ·linarith only[y2,y3,g9,y4,o3,o4,o1,ut,q3,q4,j5,q1,q0,j6,f1,f4]
    ·rcases h.cash67 with q2|⟨q2,j1⟩
     ·linarith only[q0,q2]
     ·rcases h.uCases with q5|⟨q5,j6,f1,f4,g0⟩
      ·rcases splitGap53 h.q.hp (by decide) (63) with q8|q8
       ·linarith only[y0,ez,kwz,q3,q8]
       ·rcases splitGap53 h.modT (by decide) (0) with j9|j9
        ·linarith only[q0,q5,j9]
        ·linarith only[y2,y3,g9,y4,o3,o4,o1,g7,q3,q4,j5,q1,q5,q8,j9]
      ·rcases splitGap53 h.q.hp (by decide) (63) with q8|q8
       ·linarith only[y0,ez,kwz,q3,q8]
       ·rcases step53 T (10) with j9|j9
        ·linarith only[y2,y3,g9,y4,o2,o1,uk,q3,q4,j5,q1,j1,q5,f1,q8,j9]
        ·linarith only[y2,y3,g9,y4,o2,o1,g7,um,uk,q4,j5,q1,q8,j9]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
    rcases h.neg hz with q0|⟨q0,q7⟩
    ·linarith only[y2,y3,y4,o2,o1,g7,g4,q3,q4,j5,q1,j3,f5,ve,q0]
    ·linarith only[y2,y3,y4,o2,o1,g7,g4,kz,q3,q4,j5,q1,f5,ve,q7]
  ·linarith only[y2,y3,y8,y4,o2,g7,ut,uv,uk,ez,kz,kwz,q3,q4,j5]
  ·linarith only[y2,y3,y8,y4,o2,o1,g7,ut,uv,uk,ez,kz,kwz,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g7:=h.pay.pos;have y3:=h.q.hL;have y4:=h.q.hi;have y8:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q4⟩|⟨q3,q4,j5⟩|⟨q3,q4,j5⟩|⟨q3,q4⟩
  ·rcases hf with q1|q1
   ·linarith only[y3,y8,y4,h.bi,h.cz,g7,g4,un,uv,uk,cm,hg,ie,q4,q1]
   ·linarith only[y3,y8,h.q.he.1,y4,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,g7,g4,av,cm,hg,q3,q4,q1]
  ·rcases hf with q1|q1
   ·linarith only[y3,y8,h.q.he.1,y4,h.b0,h.so,h.cz,g7,ut,uv,cm,hg,ie,q3,j5,q1]
   ·linarith only[y3,y8,h.q.he.1,y4,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,g7,g4,av,cm,hg,q4,j5,q1]
  ·linarith only[y8,y4,h.b0,h.so,h.cz,g7,um,ut,uv,cm,hg,ie,gr,q3,q4,j5]
  ·linarith only[y3,y8,y4,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,gr,her,hw,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g7:=h.pay.pos;have g8:=h.q.he.1;have y0:=h.q.hv.1;have y2:=h.q.hc;have y4:=h.q.hi;have o1:=h.cz;have o3:=h.b0;have o4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[y2,g8,y4,y0,h.q.ha,o3,o4,o1,g7,g4,av,hg,hk,hL,hX,wax0,wax1,q1]
    ·linarith only[y2,g8,y4,o3,o4,o1,g7,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[y2,g8,y4,y0,h.q.ha,o3,o4,o1,g7,g4,av,hg,hk,wax0,wax1,wax2,wax3,q1]
    ·linarith only[y2,g8,y4,o3,o4,o1,g7,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[y2,g8,y4,y0,h.q.ha,o3,o4,o1,g7,g4,av,hg,hk,wax0,wax1,wax2,wax3,q1]
    ·linarith only[y2,g8,y4,o3,o4,o1,g7,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q1]
   ·linarith only[y2,y4,o3,o4,o1,g7,g4,un,ur,ie,hk,rv,q6,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[g8,y4,y0,h.q.ha,o3,o4,o1,g7,g4,av,cm,hk,hX,lmu,xmu,q6,y,q1]
   ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
    ·linarith only[g8,y4,o3,o4,o1,g7,ut,uv,cm,ie,hk,lmu,xmu,q6,y,q1,q0]
    ·rcases h.bucket hg with q2|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
     ·linarith only[q6,q2]
     ·linarith only[y4,o3,o4,o1,g7,g4,un,ur,ie,hk,rv,xmu,q6,y,q0,q7,j1]
     ·linarith only[y4,o3,o4,o1,g7,g4,un,ur,ie,hk,rv,xmu,y,q0,q7,q2,j1]
     ·linarith only[y4,o3,o4,o1,g7,g4,un,ur,ue,cm,ie,hk,xmu,y,q1,q0,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g4:=h.pay.pole.1;have g6:=h.pay.floor;have g7:=h.pay.pos;have g8:=h.q.he.1;have g9:=h.q.he.2;have y0:=h.q.hv.1;have y1:=h.q.hv.2;have y2:=h.q.hc;have y3:=h.q.hL;have y4:=h.q.hi;have y6:=h.q.ha;have y8:=h.q.hX;have o1:=h.cz;have o2:=h.bi;have o3:=h.b0;have o4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,j7⟩|⟨q6,j7⟩|⟨q6,j7⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[y0,y1,y6,o3,o4,hg,hw,high.eq,wax0]
   ·linarith only[y0,y1,y6,o3,o4,hg,hw,high.eq,wax0]
   ·linarith only[y2,y8,y0,y6,o3,o4,o1,g7,g4,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[y2,y3,y8,g8,y4,y0,y6,o3,o4,o1,g7,g4,av,hg,high.eq,wax0,wax1]
   ·linarith only[y2,g8,y4,y0,y6,o3,o4,o1,g7,g4,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (358) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (178) with q0|q0
     ·linarith only[g9,y0,y1,y6,o3,o4,hg,high.eq,wax0,q0]
     ·linarith only[y0,y6,o3,o4,hg,ie,high.eq,wax0,q1,q0]
    ·rcases h.uCases with q0|⟨q0,q7,j4,j0,f9⟩
     ·rcases h.vCases with q2|⟨q2,j1,f6,f0,f7,f8⟩
      ·rcases splitGap53 h.q.hp (by decide) (179) with q5|q5
       ·linarith only[y2,y3,y4,o3,o1,g7,g4,la,high.eq,q6,wax1,wax2,q1,q0,q2,q5]
       ·linarith only[y2,y3,g8,y4,o3,o4,o1,g7,g4,q6,wax0,wax1,wax2,q0,q2,q5]
      ·rcases splitGap53 h.q.hp (by decide) (179) with q5|q5
       ·linarith only[g9,hg,high.eq,wax0,j1,f0,q5]
       ·linarith only[y2,y3,y4,o2,o1,g4,g6,ie,high.eq,q6,wax0,wax1,wax2,q0,q2,j1,q5]
     ·rcases step53 k (333) with q2|q2
      ·linarith only[y2,y3,y0,o3,o4,o1,g7,um,hg,ie,high.eq,wax0,wax1,wax2,q7,j4,q2]
      ·linarith only[y2,y3,g8,y4,o2,o1,g7,uv,hg,high.eq,wax0,wax1,wax2,q0,q7,j4,q2]
   ·rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,j2,j3⟩|⟨q1,q9,j2,j3⟩|⟨q1,q9,j2,j3,f2⟩|⟨q1,q9,j2,j3,f2⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·linarith only[q1,q0]
     ·linarith only[y2,y8,g8,y4,o2,o1,g6,av,ie,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q7]
    ·rcases h.high72 high with ⟨q0,q7⟩|q0|⟨q0,q7,j4⟩|⟨q0,q7,j4⟩
     ·linarith only[q1,q0]
     ·rcases h.vCases with q2|⟨q2,j1,f6,f0,f7,f8⟩
      ·rcases step53 e (0) with q5|q5
       ·rcases step53 p (1679) with q8|q8
        ·linarith only[y0,ie,high.eq,q6,wax0,q9,j3,q0,q5,q8]
        ·linarith only[y2,y8,g8,y4,o2,o1,ut,high.eq,q6,wax0,wax1,wax2,q1,q9,q0,q2,q8]
       ·linarith only[y2,y8,o2,o1,ut,high.eq,q6,wax0,wax1,wax2,q1,q9,j2,j3,q0,q2,q5]
      ·linarith only[y2,y8,y4,o2,o1,g4,ie,high.eq,high.w2,q6,wax0,wax1,wax2,j3,q0,q2,f8]
     ·rcases splitGap53 h.q.hp (by decide) (170) with q2|q2
      ·linarith only[y2,y8,g9,y0,y1,y6,o2,o1,ut,high.w2,q6,wax0,wax1,wax2,q1,j4,q2]
      ·linarith only[y2,y8,y4,o2,o1,ut,ie,high.eq,q6,wax0,wax1,wax2,q1,q9,j2,j4,q2]
     ·rcases h.vCases with q2|⟨q2,j1,f6,f0,f7,f8⟩
      ·linarith only[y2,y8,y4,o2,o1,ut,lm,high.eq,q6,wax0,wax1,wax2,q1,q9,q7,j4,q2]
      ·linarith only[g9,y4,high.w2,q7,q2,j1]
    ·rcases h.vCases with q0|⟨q0,q7,j4,j0,f9,g3⟩
     ·linarith only[y2,y8,y4,y6,o2,o1,ut,lm,high.eq,q6,wax0,wax1,wax2,q1,q9,j3,q0]
     ·linarith only[g9,y4,high.w2,j2,q0,q7]
    ·linarith only[y2,y8,g8,y0,o2,o1,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q1,q9,j3]
    ·linarith only[y2,y8,g8,y0,o2,o1,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q1,q9,j3]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[y2,y3,y8,g8,y6,o2,o1,g4,g6,av,ie,lm,high.eq,high.w2,q6,wax0,wax1]
    ·linarith only[y2,y3,y8,g8,y6,o2,o1,g4,g6,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y3,y8,g8,y4,o3,o4,o1,g7,g4,un,av,lm,high.eq,high.w2,q6,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y3,y8,g8,y4,o3,o4,o1,g7,g4,un,av,lm,high.eq,high.w2,q6,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y3,y8,g8,y4,y0,o3,o4,o1,g7,g4,un,av,high.eq,high.w2,q6,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalA512Price72

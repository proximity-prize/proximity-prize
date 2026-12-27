import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsEarlyPsi72
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem earlyPsiPrice72:MixRules62 .psi 16 ⟨4158180365,3708783597,-3483441227,910822056,1967393006,-1552339566,-753687323,0,205291602,721773751,52364543,415283167,-993347641,10,119172177,0,57406570⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.pole.1;have y5:=h.pay.floor;have y6:=h.pay.pos;have y8:=h.q.he.1;have o0:=h.q.hv.1;have o2:=h.q.hc;have o3:=h.q.hL;have o4:=h.q.hi;have o5:=h.q.hr;have o9:=h.limit;have t0:=h.cz;have t1:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,f1,f9⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·linarith only[o2,y8,o4,t1,t0,y6,y3,uk,ur,ezr,erz,kwz,q5,f9]
  ·rcases h.zero67 with q1|q1|q1|⟨q1,q8⟩|q1|q1|q1
   ·rcases h.fix with q0|⟨q0,q6,j0⟩
    ·linarith only[q1,q0]
    ·linarith only[o2,o3,y8,o4,o0,o5,h.q.ha,t1,t0,y6,ur,erz,q3,q5,j0]
   ·linarith only[o2,o3,o4,h.q.hv.2,t1,t0,o9,y3,y5,un,ez,ezr,q3,q5,q1]
   ·rcases h.uCases with q0|⟨q0,q6,j0,j1,f2⟩
    ·linarith only[o2,o3,y8,o4,t1,t0,o9,y3,ezr,erz,hz.hw,q3,q5,q1,q0]
    ·linarith only[o2,o3,y8,o4,o0,t1,t0,y6,ezr,erz,q3,q5,q0,q6]
   ·linarith only[o2,o3,y8,o5,t1,t0,o9,y3,ur,ezr,erz,hz.hw,q3,q5,q8]
   ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,j0,j1⟩|⟨q0,q6,j0,j1⟩|⟨q0,q6,j0,j1⟩|⟨q0,q6,j0,j1⟩|⟨q0,q6,j0,j1⟩
    ·linarith only[o2,o3,y8,t1,t0,y6,un,ezr,erz,az,hz.hw,q3,q5,q1,q6]
    ·linarith only[o2,o3,y8,o4,t1,t0,o9,y3,un,uv,ezr,q3,q5,q1,q6]
    ·linarith only[o2,o3,y8,o4,o0,o5,t1,t0,ut,erz,q3,q5,q1,q0,j1]
    ·linarith only[o2,o3,y8,o4,o0,o5,t1,t0,ut,erz,q3,q5,q1,q0,j1]
    ·linarith only[o2,o3,y8,o0,o5,h.q.ha,t1,t0,ut,erz,q3,q5,q0,j0,j1]
    ·linarith only[o2,o3,y8,o4,o0,o5,t1,t0,ut,erz,q3,q5,q1,q0,j1]
    ·linarith only[o2,o3,y8,o4,o0,o5,t1,t0,ut,erz,q3,q5,q1,q0,j1]
   ·linarith only[o2,o3,y8,o0,o5,t1,t0,o9,y3,ur,ezr,erz,q3,q5,q1]
   ·linarith only[o2,o3,y8,o5,t1,t0,o9,y3,ur,ezr,erz,hz.hw,q3,q5,q1]
  ·rcases h.noGPay with q1|⟨q1,q8⟩|q1
   ·rcases h.zeros60 with ⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6,j0,j1⟩|⟨q0,q6,j0,j1⟩|⟨q0,q6,j0,j1⟩|⟨q0,q6,j0,j1⟩|⟨q0,q6,j0,j1⟩
    ·linarith only[o2,o3,y8,o5,t1,t0,y6,av,ezr,erz,hz.hw,q3,q5,q1,q6]
    ·linarith only[o2,o3,y8,o0,h.so,t0,o9,y6,ut,ez,q3,q5,q1,q0,q6]
    ·linarith only[o2,o3,y8,o0,o5,t1,t0,o9,ut,erz,q3,q5,q1,q0,j1]
    ·linarith only[o2,o3,y8,o5,t1,t0,o9,y3,ut,ezr,erz,q3,q5,q1,j1]
    ·linarith only[o2,o3,y8,o0,o5,t1,t0,ut,erz,q3,q5,q1,q0,j0,j1]
    ·linarith only[o2,o3,h.q.hv.2,t1,t0,o9,y3,un,ez,ezr,erz,q3,q5,q1,j1]
    ·linarith only[o2,o3,y8,h.q.hv.2,t1,t0,o9,y3,un,ezr,erz,q3,q5,q1,j1]
   ·linarith only[o2,o3,y8,o0,o5,t1,t0,y6,y5,av,ezr,erz,q3,q5,q8]
   ·linarith only[o2,o3,y8,t1,t0,y3,ut,av,ez,ezr,erz,hz.hw,q3,q5,q1]
  ·linarith only[o2,o3,y8,o0,t1,t0,y5,ut,rb,ez,ezr,erz,az,q3,q5]
  ·linarith only[o2,o3,o4,t1,h.so,t0,y6,ut,uk,ez,kz,kwz,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.pole.1;have y6:=h.pay.pos;have y9:=h.q.he.2;have o1:=h.q.hv.2;have o3:=h.q.hL;have o4:=h.q.hi;have t0:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,f1⟩|⟨q3,q5,f1⟩|⟨q3,q5⟩
  ·rcases hf with q1|q1
   ·linarith only[o3,y9,o4,o1,h.bi,h.so,t0,y6,y3,un,uk,cm,hg,q5,q1]
   ·linarith only[o3,y9,o4,h.q.hv.1,h.q.ha,h.b0,h.so,t0,y6,y3,av,cm,hg,q3,q5,q1]
  ·rcases h.far1 hg more q3 with q1|q1
   ·rcases hf with q0|q0
    ·linarith only[o3,y9,o4,o1,h.b0,h.so,t0,y6,ut,uv,cm,hg,q3,q5,q0]
    ·linarith only[o3,y9,o4,h.q.hv.1,h.q.ha,h.b0,h.so,t0,y6,y3,av,cm,hg,q3,q5,q0]
   ·linarith only[o3,y9,o4,o1,h.b0,h.so,t0,y6,ut,uv,cm,gr,q3,q5,q1]
  ·rcases id hp with q1|⟨q1,q8⟩|q1
   ·linarith only[q3,q1]
   ·linarith only[o4,o1,h.b0,h.so,t0,y6,ut,uv,cm,ie,gr,her,q3,f1,q8]
   ·linarith only[o3,y9,o4,o1,h.bi,t0,y6,ut,uv,cm,gr,her,hw,f1,q1]
  ·linarith only[o3,y9,o4,o1,h.bi,t0,h.pay.floor,ut,uv,av,cm,gr,her,hw,q3,f1]
  ·linarith only[o3,y9,o4,o1,h.bi,t0,h.pay.floor,ut,uv,av,cm,gr,her,hw,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.pole.1;have y6:=h.pay.pos;have y9:=h.q.he.2;have o0:=h.q.hv.1;have o2:=h.q.hc;have o4:=h.q.hi;have o6:=h.q.ha;have t0:=h.cz;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn2 q4
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·linarith only[o2,y9,o4,o0,o6,t2,t3,t0,y6,y3,av,hg,hs,lmu2,wax0,wax1,q1,q0]
     ·linarith only[o2,y9,o4,t2,t3,t0,y6,y3,un,uv,hg,hs,hL,wax0,wax1,q0]
    ·rcases nu with q0|q0
     ·linarith only[o2,y9,o4,o0,o6,t2,t3,t0,y6,y3,av,hg,hs,lmu2,wax0,wax1,q1,q0]
     ·linarith only[o2,y9,o4,t2,t3,t0,y6,y3,un,uv,hg,hs,hL,wax0,wax1,q0]
   ·rcases nu with q1|q1
    ·linarith only[o2,y9,o4,o0,o6,t2,t3,t0,y6,y3,av,hg,hs,wax0,wax1,wax3,q1]
    ·linarith only[o2,y9,o4,t2,t3,t0,y6,y3,un,uv,hg,hs,wax0,wax1,wax3,q1]
   ·rcases nu2 with q1|q1
    ·linarith only[o2,o4,o6,h.q.hs,h.bi,t3,t0,y6,y3,re,av,hs,rv,lmu2,q4,wax3,q1]
    ·rcases eqn2 with ⟨q0,q6⟩|⟨q0,q6,j0,j1⟩|⟨q0,q6,j0,j1⟩|⟨q0,q6,j0⟩
     ·linarith only[o2,y9,o4,t2,t3,t0,y6,y3,un,uv,hg,hs,wax1,wax3,q1,q0]
     ·linarith only[o2,y9,o4,t2,t3,t0,y6,y3,un,uv,hg,hs,wax1,wax3,q1,q0]
     ·linarith only[o2,y9,o4,t2,t3,t0,y6,y3,un,uv,hg,hs,wax1,wax3,q1,q0]
     ·linarith only[o2,h.q.he.1,o4,t3,t0,y6,y3,ut,uk,ue,hs,rv,q4,wax3,q0]
   ·linarith only[o2,h.q.he.1,o4,t3,t0,y6,y3,ut,uk,ue,hs,rv,q4,wax0,wax2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith only[y9,o4,o0,o6,t2,t3,t0,y6,y3,av,cm,hs,hL,lmu,q4,y,q0]
    ·linarith only[y9,o4,t2,t3,t0,y6,y3,un,av,ue,cm,hs,rv,lmu2,q4,y,q1,q0]
   ·rcases nu with q0|q0
    ·linarith only[y9,o4,o0,o6,t2,t3,t0,y6,ut,av,cm,hs,lmu2,lmu,q4,y,q1,q0]
    ·linarith only[y9,o4,t2,t3,t0,y6,y3,ut,ue,cm,hs,rv,lmu,q4,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.pole.1;have y5:=h.pay.floor;have y6:=h.pay.pos;have y8:=h.q.he.1;have y9:=h.q.he.2;have o0:=h.q.hv.1;have o1:=h.q.hv.2;have o2:=h.q.hc;have o3:=h.q.hL;have o4:=h.q.hi;have o6:=h.q.ha;have t0:=h.cz;have t1:=h.bi;have t2:=h.b0;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q4|⟨q4,j9⟩|⟨q4,j9⟩|⟨q4,j9⟩
  ·have extra:=mainY q4
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[o0,o1,o6,t2,t3,hg,hw,high.eq,wax0]
   ·linarith only[o0,o1,o6,t2,t3,hg,hw,high.eq,wax0]
   ·linarith only[o2,o0,t2,t3,t0,y6,y3,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with q1|q1
    ·linarith only[o2,o3,o0,o6,t2,t3,t0,y6,y3,av,hg,la,high.eq,wax0,wax1,q1]
    ·rcases h.uCases with q0|⟨q0,q6,j0,j1,f2⟩
     ·rcases h.vCases with q2|⟨q2,j3,j4,j6,f8,g0⟩
      ·linarith only[o2,o3,y9,o4,t2,t3,t0,y6,y3,q4,wax0,wax1,q1,q0,q2]
      ·linarith only[o2,o3,y9,o4,t2,t3,t0,y6,y3,hg,high.eq,wax0,wax1,q0,q2,j3]
     ·linarith only[o2,o3,y9,o4,o0,t2,t3,t0,y6,um,hg,high.eq,wax0,wax1,q6,j0]
   ·linarith only[o2,o4,o0,t2,t3,t0,y6,y3,ut,av,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (5) with q1|q1
    ·rcases step53 i (0) with q0|q0
     ·linarith only[y9,o0,o6,t2,hg,la,high.eq,wax0,q1,q0]
     ·rcases step53 r (10) with q2|q2
      ·linarith only[o0,o1,o6,t2,t3,hg,high.eq,wax0,q2]
      ·rcases h.uCases with q7|⟨q7,j5,j8,f4,g7⟩
       ·rcases step53 k (9) with q9|q9
        ·linarith only[o0,o1,t2,t3,wax0,q2,q9]
        ·linarith only[o2,o3,y9,o1,t1,t0,y6,y3,q4,wax0,wax2,q0,q2,q7,q9]
       ·linarith only[y9,o0,o1,t2,t3,hg,high.eq,wax0,q1,j8]
    ·rcases h.vCases with q0|⟨q0,q6,j0,j1,f2,g1⟩
     ·rcases h.uCases with q2|⟨q2,j3,j4,j6,f8⟩
      ·rcases h.highCash64 high with ⟨q7,j5⟩|q7|⟨q7,j5,j8,f4⟩|⟨q7,j5,j8,f4⟩
       ·linarith only[o2,o3,y8,o4,t2,t3,t0,y6,q4,wax0,wax2,q1,q0,q2,q7]
       ·linarith only[o2,o3,y8,o4,t1,t0,y6,y3,high.eq,q4,wax0,wax2,q1,q0,q2,q7]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
        ·linarith only[ay,j5,q9]
        ·rcases step53 r (12) with j7|j7
         ·linarith only[o0,t2,t3,hg,ie,high.eq,wax0,q1,j5,j7]
         ·linarith only[o2,o3,y9,o4,t2,t3,t0,y6,y3,q4,wax0,wax2,q0,q2,j7]
       ·linarith only[o2,o3,o4,t2,t3,t0,y6,y3,high.eq,q4,wax0,wax2,q1,q0,q2,j8]
      ·linarith only[o2,o3,y9,o4,o0,t2,t3,t0,y6,um,hg,high.eq,wax0,wax2,j3,j4]
     ·linarith only[o2,o3,o4,t1,t0,y6,y3,ie,high.eq,q4,wax0,wax2,q1,q0,q6,g1]
   ·rcases h.vCases with q1|⟨q1,q8,j2,f0,f5,f6⟩
    ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j0,j1⟩|⟨q0,q6,j0,j1⟩|⟨q0,q6,j0,j1,f2⟩|⟨q0,q6,j0,j1,f2⟩
     ·rcases h.cash67 with q2|⟨q2,j3⟩
      ·linarith only[q0,q2]
      ·linarith only[o2,y8,o4,t1,t0,av,lm,high.eq,high.w2,q4,wax0,wax1,wax2,q1,q0,j3]
     ·rcases splitGap53 h.q.hp (by decide) (4) with q2|q2
      ·linarith only[y9,o0,o1,o6,hg,lm,q2]
      ·rcases step53 r (10) with q7|q7
       ·linarith only[o6,hg,high.eq,q6,q2,q7]
       ·rcases step53 k (13) with q9|q9
        ·linarith only[o2,t1,t0,y6,ut,high.eq,q4,wax0,wax1,wax2,q1,q0,q6,j0,q7,q9]
        ·rcases step53 p (34) with j7|j7
         ·linarith only[o2,y9,t1,t0,ut,high.eq,q4,wax0,wax1,wax2,q1,q0,j0,j1,q9,j7]
         ·linarith only[o2,y9,o4,t1,t0,ut,q4,wax0,wax1,wax2,q1,q0,q7,q9,j7]
     ·rcases step53 k (13) with q2|q2
      ·linarith only[y9,lm,high.eq,q4,wax0,q1,q6,q2]
      ·rcases step53 p (34) with q7|q7
       ·rcases step53 a (0) with q9|q9
        ·linarith only[y9,high.eq,q4,wax0,q1,j0,j1,q2,q7,q9]
        ·linarith only[o2,y9,o4,t1,t0,ut,high.eq,q4,wax0,wax1,wax2,q1,q0,j1,q2,q9]
       ·linarith only[o2,y9,o4,o6,t1,t0,ut,hg,high.eq,wax0,wax1,wax2,q1,q0,q2,q7]
     ·linarith only[o2,y8,t1,t0,ut,ie,lm,high.eq,q4,wax0,wax1,wax2,q1,q0,q6,j1]
     ·linarith only[o2,y8,t1,t0,ut,ie,lm,high.eq,q4,wax0,wax1,wax2,q1,q0,q6,j1]
    ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j0,j1⟩|⟨q0,q6,j0,j1⟩|⟨q0,q6,j0,j1,f2⟩|⟨q0,q6,j0,j1,f2⟩
     ·linarith only[f5,q0]
     ·linarith only[o2,y9,o4,t1,t0,y3,high.eq,high.w2,q4,wax0,wax1,wax2,q1,q8,f6,j1]
     ·linarith only[y9,o4,high.w2,q1,q8,j0]
     ·linarith only[ie,high.w2,q1,q8,q6]
     ·linarith only[ie,high.w2,q1,q8,q6]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q1|⟨q1,q8,j2,f0,f5,f6⟩
     ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j0,j1⟩|⟨q0,q6,j0,j1⟩|⟨q0,q6,j0,j1,f2⟩|⟨q0,q6,j0,j1,f2⟩
      ·linarith only[o2,o3,t1,t0,y6,y5,av,ie,lm,high.eq,high.w2,q4,wax0,y7,q1,q6]
      ·linarith only[o2,o3,o6,t1,t0,ut,lm,high.eq,high.w2,q4,wax0,y7,q1,q0,j0,j1]
      ·linarith only[o2,o3,y9,o4,o6,t1,t0,ut,lm,high.eq,q4,wax0,y7,q1,q0,j1]
      ·linarith only[o2,o3,y8,t1,t0,ut,ie,lm,high.eq,q4,wax0,y7,q1,q0,q6,j1]
      ·linarith only[o2,o3,y8,t1,t0,ut,ie,lm,high.eq,q4,wax0,y7,q1,q0,q6,j1]
     ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,j0,j1⟩|⟨q0,q6,j0,j1⟩|⟨q0,q6,j0,j1,f2⟩|⟨q0,q6,j0,j1,f2⟩
      ·linarith only[f5,q0]
      ·linarith only[o2,o3,y9,o4,t1,t0,y3,high.eq,high.w2,q4,wax0,y7,q1,q8,f6,j1]
      ·linarith only[y9,o4,high.w2,q1,q8,j0]
      ·linarith only[ie,high.w2,q1,q8,q6]
      ·linarith only[ie,high.w2,q1,q8,q6]
    ·rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,j2,f0⟩|⟨q1,q8,j2,f0⟩|⟨q1,q8,j2,f0,f5⟩|⟨q1,q8,j2,f0,f5⟩
     ·linarith only[o2,o3,y9,t1,t0,y5,uv,av,ie,lm,high.eq,high.w2,q4,wax1,ge8,q8]
     ·linarith only[o2,o3,o4,t1,t0,ut,av,lm,high.eq,high.w2,q4,wax1,ge8,q1,j2,f0]
     ·linarith only[o2,o3,y9,o4,t1,t0,y3,ut,uv,high.eq,high.w2,high.w5,q4,wax1,ge8,f0]
     ·linarith only[o2,o3,y8,o4,t1,t0,ut,ie,lm,high.eq,q4,wax1,ge8,q1,q8,f0]
     ·linarith only[o2,o3,y8,o4,t1,t0,ut,ie,lm,high.eq,q4,wax1,ge8,q1,q8,f0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with q1|⟨q1,q8,j2,f0,f5,f6⟩
   ·rcases hb2 q4 with q0|⟨q0,q6⟩|q0
    ·linarith only[o3,o4,o0,o6,t2,t3,t0,y6,ut,av,la,high.eq,q4,j9,y,q0]
    ·linarith only[o4,o0,o6,t2,t3,t0,y6,ut,av,la,high.eq,q4,j9,y,q0,q6]
    ·linarith only[o3,y9,o4,o6,t1,t0,y6,ut,av,lm,high.eq,q4,j9,y,q1,q0]
   ·linarith only[o3,y9,o4,t2,t3,t0,y6,y3,high.eq,high.w2,q4,j9,y,q1,q8,f6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with q1|⟨q1,q8,j2,f0,f5,f6⟩
   ·rcases hb3 q4 with q0|⟨q0,q6,j0⟩|q0
    ·linarith only[o3,o4,o0,o6,t2,t3,t0,y6,ut,av,la,high.eq,q4,j9,y,q0]
    ·linarith only[o4,o6,t2,t0,y6,ut,av,lm,la,high.eq,high.w2,q4,j9,y,q1,q6]
    ·linarith only[o3,o4,o6,t1,t0,y6,y5,ut,av,lm,high.eq,q4,j9,y,q1,q0]
   ·rcases hb3 q4 with q0|⟨q0,q6,j0⟩|q0
    ·linarith only[o3,y9,o4,t2,t3,t0,y6,y3,high.eq,q4,j9,y,q1,q8,f6,q0]
    ·linarith only[y9,o4,t1,t0,y6,y3,high.eq,high.w2,q4,j9,y,q1,q8,f6,q0,q6]
    ·linarith only[o3,y9,o4,t1,t0,y3,y5,high.eq,high.w2,q4,j9,y,q1,q8,f6,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[o3,y9,o4,t2,t0,y6,y3,ut,av,cm,lm,la,high.eq,high.w2,j9,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsEarlyPsi72
section ProofsPriceJointAt16x70
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cost70U16x68:MixRules62 .aux 16 ⟨40000003000,40000003000,-15311858380,11796949376,11414621424,-16788445200,-3020390824,4197111300,3828589635,5000,0,6000,-10798634612,1975361188,1250000000,0,95581988⟩ 329226848:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,f1,f9⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·rcases compatibleZero67x0 (mix) q3 (by decide) with ⟨q1,q8,j2,f0⟩|⟨q1,q8,j2,f0,f5⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.cz,re,un,ut,yn,erz,kz,q3,q5,f9,f0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,re,un,ut,yn,erz,kz,q3,q5,f9,f0,f5]
  ·rcases compatibleZero67x1 (mix) q3 (by decide) with ⟨q1,q8⟩|⟨q1,q8,j2⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,re,un,ut,yn,erz,q3,q5,q8]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,re,un,ut,yn,erz,q3,q5,q8,j2]
  ·obtain ⟨q1,q8⟩:=compatibleZero67x2 (mix) q3 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,re,un,ut,yn,erz,q3,q5,q8]
  ·obtain ⟨q1,q8⟩:=compatibleZero67x3 (mix) q3 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,re,un,ut,yn,erz,q3,q5,q8]
  ·rcases compatibleZero67x4 (mix) q3 (by decide) with ⟨q1,q8,j2⟩|⟨q1,q8,j2⟩|⟨q1,q8⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,q3,q0]
    ·rcases h.vCases with q2|⟨q2,j3,j4,j6,f8,g0⟩
     ·rcases h.zeros60 with ⟨q7,j5⟩|⟨q7,j5⟩|⟨q7,j5,j8,f4⟩|⟨q7,j5,j8,f4⟩|⟨q7,j5,j8,f4⟩|⟨q7,j5,j8,f4⟩|⟨q7,j5,j8,f4⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,av,uk,ay,az,q5,q1,j2,q0,q2,q7]
      ·rcases step53 w (0) with q9|q9
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,ut,yn,kwz,q5,q1,j2,q0,q2,q9]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,ez,q3,q5,j2,j5,q9]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,q3,q5,j2,q2,j5,j8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,q3,q5,j2,q2,j5,j8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,q3,q5,j2,q2,j5,j8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,q3,q5,j2,q2,j5,j8]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,q3,q5,j2,q2,j5,j8]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,yn,kz,q3,q5,j2,q0,q2,g0,ve]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,yn,kwz,q3,q5,q8,j2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,kwz,q5,q1,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,f1⟩|⟨q3,q5,f1⟩|⟨q3,q5⟩
  ·rcases compatibleFar67x0 (costs53 mix hp) q3 (by decide) with ⟨q1,q8⟩|⟨q1,q8,j2⟩
   ·rcases hf with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.so,h.cz,un,ut,uv,yn,cm,hg,q5,q8,q0]
    ·rcases step53 k (6) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,cm,hg,q5,q8,q0,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,q3,q5,q8,q0,q2]
   ·rcases hf with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,cm,hg,q5,q1,j2,q0]
    ·rcases step53 k (6) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,cm,hg,q5,q1,j2,q0,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,q3,q5,j2,q0,q2]
  ·rcases h.far1 hg more q3 with q1|q1
   ·obtain ⟨q0,q6,j0⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
    rcases hf with q2|q2
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,cm,hg,q3,q5,j0,q2]
    ·rcases step53 w (14) with q7|q7
     ·rcases splitGap53 h.q.hp (by decide) (8) with q9|q9
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.ha,hg,q2,q7,q9]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,yn,cm,q3,q5,j0,q2,q7,q9]
     ·rcases h.bucket hg with q9|⟨q9,f3⟩|⟨q9,f3⟩|⟨q9,f3⟩
      ·rcases step53 k (7) with j7|j7
       ·rcases splitGap53 h.q.hp (by decide) (8) with f7|f7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,q3,q5,j0,q7,q9,f7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,ie,q3,q5,j0,q9,j7,f7]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,q3,q5,j0,q7,q9,j7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,q3,q5,j0,q2,q9,f3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,q3,q5,j0,q2,q9,f3]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,q3,q5,j0,q2,q9,f3]
   ·rcases h.bucket hg with q0|⟨q0,q6⟩|⟨q0,q6⟩|⟨q0,q6⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q1,q0]
    ·obtain ⟨q2,j3,j4⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,gr,q3,q5,q1,q6,j4]
    ·obtain ⟨q2,j3,j4⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,gr,q3,q5,q0,q6,j4]
    ·rcases hf with q2|q2
     ·obtain ⟨q7,j5,j8⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,q3,q5,q0,q6,q2,j8]
     ·obtain ⟨q7,j5,j8⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,q3,q5,q0,q6,q2,j8]
  ·rcases compatibleFar67x2 (costs53 mix hp) q3 (by decide) with ⟨q1,q8,j2⟩|⟨q1,q8⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,yn,cm,ef,gr,her,q3,f1,q8,j2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.cz,un,ut,uv,yn,cm,gr,her,hw,f1,q1,q8]
  ·obtain ⟨q1,q8⟩:=compatibleFar67x3 (costs53 mix hp) q3 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.cz,un,ut,uv,yn,cm,gr,her,hw,q3,f1,q8]
  ·obtain ⟨q1,q8⟩:=compatibleFar67x4 (costs53 mix hp) q3 (by decide)
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.cz,un,ut,uv,yn,cm,gr,her,hw,q3,q5,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn2 q4
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,hg,hk,hL,wax1,q1,q2,j3]
     ·obtain ⟨q2,j3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hg,hk,hL,wax0,wax1,q0,j3]
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hg,hk,hL,wax1,q1,q2,j3]
     ·obtain ⟨q2,j3⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hg,hk,hL,wax1,q1,q2,j3]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j3,j4,j6⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,hg,hk,wax1,wax3,q1,q2,j6]
     ·obtain ⟨q2,j3,j4,j6⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hg,hk,wax0,wax1,wax3,q0,j6]
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j3,j4,j6⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hg,hk,wax1,wax3,q1,q2,j6]
     ·obtain ⟨q2,j3,j4,j6⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hg,hk,wax1,wax3,q1,q2,j6]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j3,j4,j6⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,hg,hk,wax1,wax3,q1,q2,j6]
     ·obtain ⟨q2,j3,j4,j6⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,hg,hk,wax1,wax3,q1,q2,j6]
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j3,j4,j6⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,hg,hk,wax0,wax1,wax3,q0,j6]
     ·obtain ⟨q2,j3,j4,j6⟩:=eqn2
      rcases splitGap53 h.q.hp (by decide) (3) with q7|q7
      ·rcases step53 w (5) with q9|q9
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.2,h.cz,un,ut,yn,hg,hk,wax1,wax3,q1,q2,j6,q7,q9]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,hs,q7,q9]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hk,q4,wax1,wax3,j6,q7]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j3,j4⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,re,un,ut,yn,hk,lmu2,q4,wax2,q1,j4]
     ·obtain ⟨q2,j3,j4⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,re,un,ut,yn,hk,lmu2,q4,wax2,q1,j4]
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j3,j4⟩:=eqn2
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,re,un,ut,yn,hk,lmu,q4,wax2,q0,j4]
     ·obtain ⟨q2,j3,j4⟩:=eqn2
      rcases step53 w (0) with q7|q7
      ·rcases h.vCases with q9|⟨q9,f3,g2,g3,g4,g5⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hr,h.cz,re,un,ut,yn,hk,q4,wax0,wax2,j4,q7,q9]
       ·have vr:=hv q9
        linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,yn,hk,q4,wax0,wax2,j4,q7,q9,g5,vr]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hs,q4,wax0,wax2,j4,q7]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,yn,cm,hk,hL,lmu2,q4,y2,y,q1,q0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,re,un,ut,yn,cm,hk,lmu2,q4,y2,y,q1,q0]
   ·rcases nu with q0|q0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,re,un,ut,yn,cm,hk,lmu,q4,y2,y,q1,q0]
    ·rcases h.bucket hg with q2|⟨q2,j3⟩|⟨q2,j3⟩|⟨q2,j3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[q4,q2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,re,un,ut,yn,hk,lmu2,q4,y2,y,q1,q0,j3]
     ·rcases nearDiv53 nuq2 with q7|⟨q7,j5⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hk,lmu2,y2,y,q1,q0,q2,j3,q7]
      ·rcases nearDiv53 nuq with q9|⟨q9,f3⟩
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hk,y2,y,q0,q2,j3,q7,j5,q9]
       ·rcases step53 w (0) with j7|j7
        ·rcases h.vCases with f7|⟨f7,g8,g9,y0,y1,g6⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hr,h.cz,re,un,ut,yn,hk,y2,y,q2,j3,q7,j5,f3,j7,f7]
         ·have vr:=hv f7
          linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,yn,hk,y2,y,q2,j3,q7,j5,f3,j7,f7,g6,vr]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hs,y2,y,q2,j3,q7,j5,f3,j7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,re,un,ut,yn,cm,hk,lmu2,y2,y,q1,q0,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q4|⟨q4,j9⟩|⟨q4,j9⟩|⟨q4,j9⟩
  ·have extra:=mainY q4
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨q1,q8,j2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hg,la,hw,high.eq,wax0,wax1,wax2,j2]
   ·obtain ⟨q1,q8⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,un,ut,yn,hg,la,high.eq,wax0,wax1,q8]
   ·obtain ⟨q1,q8,j2,f0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,un,ut,yn,hg,la,high.eq,wax0,wax1,wax3,f0]
   ·obtain ⟨q1,q8,j2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (11) with q0|q0
    ·rcases step53 i (0) with q2|q2
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q0,q2]
     ·rcases step53 r (10) with q7|q7
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q7]
      ·rcases step53 k (9) with q9|q9
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,q7,q9]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.cz,un,ut,yn,q4,wax2,q1,j2,q2,q7,q9]
    ·rcases h.vCases with q2|⟨q2,j3,j4,j6,f8,g0⟩
     ·rcases h.highCash64 high with ⟨q7,j5⟩|q7|⟨q7,j5,j8,f4⟩|⟨q7,j5,j8,f4⟩
      ·rcases h.uCases with q9|⟨q9,f3,g2,g3,g4⟩
       ·rcases splitGap53 h.q.hp (by decide) (5) with j7|j7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q0,j7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,ay,high.eq,q4,wax0,wax2,j2,q2,q7,q9,j7]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,ay,hg,high.eq,wax0,wax2,j2,q7,g2]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q9|q9
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,q0,q9]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,un,ut,yn,high.eq,q4,wax0,wax2,j2,q2,q7,q9]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,j5,q9]
       ·rcases step53 r (12) with j7|j7
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,ya,hg,high.eq,wax0,wax2,j2,q9,j7]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,q4,wax0,wax2,j2,q9,j7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,hg,high.eq,wax0,wax2,j2,j8]
     ·rcases step53 r (12) with q7|q7
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[hg,high.eq,wax0,j3,j6,q7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,yn,high.eq,q4,wax0,wax2,j2,q2,j3,g0,q7]
   ·obtain ⟨q1,q8,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with q0|⟨q0,q6,j0,j1,f2,g1⟩
    ·rcases h.mains60 high with ⟨q2,j3⟩|⟨q2,j3,j4,j6⟩|⟨q2,j3,j4,j6⟩|⟨q2,j3,j4,j6,f8⟩|⟨q2,j3,j4,j6,f8⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.cz,av,yn,ay,lm,high.eq,q4,wax0,wax1,wax2,j2,q0,q2]
     ·rcases step53 k (13) with q7|q7
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.ha,h.cz,h.pay.pole.1,ut,yn,lm,high.eq,q4,wax0,wax1,wax2,j2,q0,j4,q7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,yn,high.eq,q4,wax1,wax2,j2,q0,j4,q7]
     ·rcases step53 k (13) with q7|q7
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,lm,high.eq,q4,wax0,q0,j3,q7]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,yn,high.eq,q4,wax0,wax1,wax2,j2,q0,q7]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,q4,wax0,wax1,wax2,j2,q0,j3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,q4,wax0,wax1,wax2,j2,q0,j3]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,q4,wax0,wax1,wax2,j2,q0,q6,g1]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q1,q8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,un,ut,av,yn,lm,high.eq,high.w2,q4,wax0,y7,q8]
    ·obtain ⟨q1,q8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,un,ut,av,yn,lm,high.eq,high.w2,q4,wax1,ge8,q8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,un,ut,yn,lm,la,high.eq,q4,j9,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,un,ut,yn,lm,la,high.eq,q4,j9,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,un,ut,yn,lm,la,high.eq,q4,j9,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPriceJointAt16x70

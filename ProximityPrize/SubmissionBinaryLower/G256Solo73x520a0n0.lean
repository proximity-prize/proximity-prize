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
theorem G256Solo73x520a0n0:Rules53 .g 256 ⟨79515674941994801871283837868912640,79515674941994801871283837868912640,-54423927540246513541614511062410240,-2802745472224895875272806966153520,43219162107901525586533361289712432,-40416416635676629711260554323558912,-2802745472224895875272806966153520,0,2062898417648530480682245377122613,54423927540246513541614511062410240,2208768748388744496424551051914240,3262953832847008915172632235782400,-22783828158509846623802928495818688,0,2130532948169163797836140055241772,1394286742682136834447618897722318,1119870681976308992123945731298294⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o3:=h.pay.floor;have o5:=h.q.he.1;have o7:=h.q.hv.1;have o8:=h.q.hv.2;have o9:=h.q.hc;have t0:=h.q.hL;have t1:=h.q.hi;have t2:=h.q.hr;have t4:=h.q.hX;have t5:=h.oddLimit;have t6:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q7,q5,f8,y3⟩|⟨q7,q5⟩|⟨q7,q5⟩|⟨q7,q5⟩|⟨q7,q5⟩
  ·linarith only[re,ezr,o9,q7,t1,h.pay.pos,o1,un,q5,f8,y3]
  ·rcases h.noGPay with q0|⟨q0,j3⟩|q0
   ·linarith only[h.so,hz.hw,o5,az,q0,h.b0,o7,o8,q7]
   ·rcases h.cash67 with q2|⟨q2,q8⟩
    ·linarith only[q0,q2]
    ·linarith only[o3,hz.hw,t2,ur,t5,o9,erz,q8,o7,av,t0,t4,q5,yn,q7]
   ·rcases h.zeros60 with ⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8,j7,j1⟩|⟨q2,q8,j7,j1⟩|⟨q2,q8,j7,j1⟩|⟨q2,q8,j7,j1⟩|⟨q2,q8,j7,j1⟩
    ·rcases h.cash67 with q3|⟨q3,j2⟩
     ·linarith only[q2,q3]
     ·linarith only[q0,hz.hw,az,av,o9,j2,erz,o8,ezr,t0,t4,q5,o7,q7]
    ·linarith only[q0,t6,ez,ezr,t2,o9,q8,o7,ut,t0,t4,q5,o5,q7]
    ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j2⟩|q3|q3|q3
     ·linarith only[q3,q2]
     ·linarith only[q3,q8]
     ·linarith only[j1,ezr,o5,erz,o9,hz.hw,t1,t2,ut,t0,t4,q5,q3,q7]
     ·rcases step53 a (87) with q1|q1
      ·rcases step53 r (42) with q6|q6
       ·linarith only[q3,erz,o9,hz.hw,o5,q6,q2,ut,t0,t4,q5,t6,q7]
       ·linarith only[q3,o5,q1,o9,o7,q6,o3,q2,ut,t0,t4,q5,erz,q7]
      ·linarith only[o5,o3,ez,erz,o7,o9,q1,q2,ut,t0,t4,q5,t6,q7]
     ·linarith only[o1,erz,o9,ezr,t6,j2,ut,o7,t0,t4,q5,o5,q7]
     ·linarith only[q3,o7,ezr,q2,o9,erz,o5,j7,ut,t0,t4,q5,q7]
     ·linarith only[q3,t6,ut,o9,o5,erz,ezr,o7,t0,t4,q5,o1,q7]
     ·linarith only[q3,t2,t6,erz,o9,o5,o7,ut,t0,t4,q5,ezr,q7]
    ·rcases h.zero67 with q3|q3|q3|⟨q3,j2⟩|q3|q3|q3
     ·linarith only[q3,q2]
     ·linarith only[q8,q3]
     ·linarith only[j1,o5,o7,t6,o9,t1,q3,erz,q2,ut,t0,t4,q5,q7]
     ·linarith only[t6,j2,t2,erz,o9,q2,o5,ezr,ut,t0,t4,q5,q7]
     ·linarith only[j1,q3,o5,t1,o9,q2,erz,ezr,ut,t0,t4,q5,t2,q7]
     ·linarith only[q3,erz,o5,ezr,o9,t6,q2,ut,t0,t4,q5,t2,q7]
     ·linarith only[q3,erz,t6,o5,o9,q2,o7,ut,t0,t4,q5,t2,q7]
    ·linarith only[j1,q2,re,j7,o9,erz,o7,ut,t0,t4,q5,q7]
    ·rcases h.vCases with q3|⟨q3,j2,f5,f3,g1,g4⟩
     ·rcases h.zero67 with q1|q1|q1|⟨q1,f1⟩|q1|q1|q1
      ·linarith only[q1,q2]
      ·linarith only[q1,q8]
      ·linarith only[j1,o7,t1,o9,t6,q1,erz,q2,ut,t0,t4,q5,o5,q7]
      ·linarith only[f1,erz,o5,o9,t6,ezr,o1,o7,t0,t4,q5,ut,q7]
      ·linarith only[j1,q1,o5,t2,o9,erz,t1,hz.hw,q2,ut,t0,t4,q5,q7]
      ·linarith only[q1,o5,t2,o9,erz,t6,ezr,q2,ut,t0,t4,q5,q7]
      ·linarith only[q1,o5,erz,o9,t6,t2,hz.hw,q2,ut,t0,t4,q5,q7]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      rcases h.zero67 with q1|q1|q1|⟨q1,f1⟩|q1|q1|q1
      ·linarith only[q1,q2]
      ·linarith only[q1,q8]
      ·linarith only[j1,t1,q3,ezr,o9,vr,q1,o5,o1,t0,t4,q5,j2,q7]
      ·linarith only[j1,f1,vr,ez,o9,t1,o5,uv,ut,t0,t4,q5,j2,q7]
      ·linarith only[j1,q1,ez,vr,o9,t1,o8,uv,ut,t0,t4,q5,j2,q7]
      ·linarith only[q1,vr,ez,o8,o9,t1,j1,uv,ut,t0,t4,q5,j2,q7]
      ·linarith only[q1,vr,ez,t1,o9,j1,o8,uv,ut,t0,t4,q5,j2,q7]
    ·rcases h.vCases with q3|⟨q3,j2,f5,f3,g1,g4⟩
     ·rcases h.zero67 with q1|q1|q1|⟨q1,f1⟩|q1|q1|q1
      ·linarith only[q1,q2]
      ·linarith only[q1,q8]
      ·linarith only[j1,o7,o9,t6,q1,erz,q2,ut,t0,t4,q5,o5,q7]
      ·linarith only[f1,o5,t2,ut,o9,ezr,erz,t6,o7,t0,t4,q5,q7]
      ·linarith only[j1,q1,hz.hw,o9,erz,t2,q2,ut,t0,t4,q5,o5,q7]
      ·linarith only[q1,t2,ezr,t6,o9,erz,q2,ut,t0,t4,q5,o5,q7]
      ·linarith only[q1,erz,o5,t6,o9,t2,q2,ut,t0,t4,q5,hz.hw,q7]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      rcases h.zero67 with q1|q1|q1|⟨q1,f1⟩|q1|q1|q1
      ·linarith only[q1,q2]
      ·linarith only[q1,q8]
      ·linarith only[j1,t1,o5,ezr,o9,vr,q1,un,o1,t0,t4,q5,j2,q7]
      ·linarith only[j1,f1,vr,ez,o9,t1,o5,uv,ut,t0,t4,q5,j2,q7]
      ·linarith only[j1,q1,ez,vr,o9,t1,o8,uv,ut,t0,t4,q5,j2,q7]
      ·linarith only[q1,o8,ez,vr,o9,t1,j1,uv,ut,t0,t4,q5,j2,q7]
      ·linarith only[q1,t1,ez,vr,o9,j1,o8,uv,ut,t0,t4,q5,j2,q7]
  ·rcases h.noGPay with q0|⟨q0,j3⟩|q0
   ·linarith only[h.so,hz.hw,az,q0,h.b0,o7,o8,o5,q7]
   ·rcases h.cash67 with q2|⟨q2,q8⟩
    ·linarith only[q0,q2]
    ·linarith only[o3,hz.hw,t2,ur,av,o9,erz,q8,o7,t5,t0,t4,q5,yn,q7]
   ·rcases h.zeros60 with ⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8,j7,j1⟩|⟨q2,q8,j7,j1⟩|⟨q2,q8,j7,j1⟩|⟨q2,q8,j7,j1⟩|⟨q2,q8,j7,j1⟩
    ·linarith only[q8,hz.hw,ez,az,o9,o7,o8,q0,um,t0,t4,q5,ezr,q7]
    ·linarith only[q0,t6,ez,ezr,t2,o9,q8,o7,ut,t0,t4,q5,o5,q7]
    ·linarith only[j1,erz,o7,o8,o9,hz.hw,t6,q2,ut,t0,t4,q5,q0,q7]
    ·linarith only[j1,ezr,ez,q0,o9,t1,o1,un,re,t0,t4,q5,t6,q7]
    ·linarith only[j1,q2,re,j7,o9,erz,o7,ut,t0,t4,q5,q7]
    ·linarith only[j1,q0,ez,t1,o9,ezr,o5,o1,ut,t0,t4,q5,t6,q7]
    ·linarith only[j1,q0,ez,t1,o9,ezr,o5,o1,ut,t0,t4,q5,t6,q7]
  ·rcases h.noGPay with q0|⟨q0,j3⟩|q0
   ·linarith only[h.so,hz.hw,az,q0,h.b0,o7,o8,o5,q7]
   ·rcases h.cash67 with q2|⟨q2,q8⟩
    ·linarith only[q0,q2]
    ·linarith only[o3,hz.hw,t2,ur,av,o9,erz,q8,o7,t5,t0,t4,q5,yn,q7]
   ·linarith only[q0,t2,ez,az,hz.hw,o9,o7,o8,ut,t0,t4,q5,ezr,q7]
  ·linarith only[ez,kwz,o9,t1,h.pay.pos,uv,ut,t0,t4,q5,h.q.he.2,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.floor;have o4:=h.pay.pos;have o5:=h.q.he.1;have o6:=h.q.he.2;have o7:=h.q.hv.1;have o8:=h.q.hv.2;have o9:=h.q.hc;have t0:=h.q.hL;have t1:=h.q.hi;have t4:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q7,q5⟩|⟨q7,q5⟩|⟨q7,q5,f8⟩|⟨q7,q5,f8⟩|⟨q7,q5⟩
  ·rcases h.fix with q0|⟨q0,j3,j9⟩
   ·rcases hf with q2|q2
    ·rcases step53 p (10189) with q3|q3
     ·rcases step53 w (-2566) with q1|q1
      ·linarith only[o7,h.q.ha,o3,q3,ie,o8,h.q.hK,q1]
      ·rcases h.vCases with q6|⟨q6,f4,g2,g8,g5,y4⟩
       ·rcases splitMultiple53 hb0 (by decide) (-49) with q9|q9
        ·linarith only[cm,o3,q6,h.q.hK,ie,q2,av,o6,q1,uk,ut,t0,t4,q5,q9]
        ·linarith only[q0,q2,o6,o3,q6,o9,av,ie,q9,h.q.hK,ut,t0,t4,q5,hg]
       ·linarith only[f4,q2,ie,q0,o3,o9,q6,o8,q3,uk,ut,t0,t4,q5,hg]
     ·rcases h.vCases with q1|⟨q1,f1,f6,f7,g6,g9⟩
      ·rcases h.bucket hg with q6|⟨q6,f4⟩|⟨q6,f4⟩|⟨q6,f4⟩
       ·rcases step53 w (-2566) with q9|q9
        ·rcases step53 p (10193) with j0|j0
         ·rcases splitMultiple53 hb0 (by decide) (-49) with j4|j4
          ·linarith only[j0,o8,h.q.hK,uk,ie,q6,o7,o3,cm,av,ut,t0,t4,q5,j4]
          ·linarith only[o7,lf,ut,o8,j4,q9,q0,j0]
         ·rcases splitMultiple53 hb0 (by decide) (-49) with j4|j4
          ·linarith only[lf,o6,q0,o7,ie,q6,av,o3,cm,uk,ut,t0,t4,q5,j4]
          ·linarith only[o7,q2,ie,lf,ut,o8,o9,j4,hg,q9,q0,t0,t4,q5]
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j0|j0
         ·linarith only[q3,o3,q1,h.q.hK,ie,q6,av,q9,cm,uk,ut,t0,t4,q5,j0]
         ·linarith only[q0,q2,j0,o3,q1,o9,av,ie,hg,h.q.hK,ut,t0,t4,q5,q3]
       ·linarith only[av,f4,o7,q0,ie,q2,o3,o6,q6,h.q.hK,ut,t0,t4,q5,lf]
       ·linarith only[av,f4,o7,q0,ie,q2,o3,o6,q6,h.q.hK,ut,t0,t4,q5,lf]
       ·linarith only[av,o7,q0,ie,f4,q2,o3,o6,q6,h.q.hK,ut,t0,t4,q5,lf]
      ·rcases splitGap53 h.q.hp (by decide) (255) with q6|q6
       ·linarith only[q2,o6,q6,q1,o8,hg]
       ·linarith only[q1,cm,h.q.hK,ie,o3,q2,f1,o6,q6,uv,q0,t0,t4,q5,lf]
    ·linarith only[q7,q2,o5,h.so,o7,o9,h.b0,t1,av,o4,h.pay.pole.1,un,t0,t4,q5,hg]
   ·rcases hf with q2|q2
    ·linarith only[o6,q2,j9,j3,o3,o9,av,ie,o4,h.q.ha,t0,t4,q5,uk,hg]
    ·linarith only[o5,q2,h.so,q7,o7,q0,o9,h.b0,av,t1,o4,un,t0,t4,q5,hg]
  ·rcases hf with q0|q0
   ·linarith only[q7,o8,t1,o9,ie,q0,o4,uv,ut,t0,t4,q5,hg]
   ·linarith only[h.so,q7,o7,o5,t1,o9,h.b0,av,q0,o4,h.pay.pole.1,un,t0,t4,q5,hg]
  ·linarith only[o4,ie,her,gr,o5,t1,uv,ut,t0,t4,f8,o9,q7]
  ·linarith only[hw,o3,ie,av,her,gr,ut,o5,uv,t1,t0,t4,f8,o9,q7]
  ·linarith only[hw,o3,ie,av,her,gr,uv,o5,t1,ut,t0,t4,q5,o9,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o4:=h.pay.pos;have o5:=h.q.he.1;have o7:=h.q.hv.1;have o9:=h.q.hc;have t1:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[hk,o5,h.so,o7,q0,o9,h.b0,t1,av,o4,o1,un,wax0,hX,wax1,lmu,hg]
    ·linarith only[hk,h.q.hv.2,t1,q0,o9,ie,o4,uv,ut,wax0,hX,wax1,lmu,hg]
   ·rcases nu with q0|q0
    ·linarith only[hk,o5,h.so,o7,q0,o9,h.b0,t1,av,o4,o1,un,wax3,wax0,hg,xmu,wax1]
    ·linarith only[hk,h.q.hv.2,t1,q0,o9,ie,o4,uv,ut,wax3,wax0,hg,xmu,wax1]
   ·rcases nu with q0|q0
    ·linarith only[hk,o5,h.so,o7,wax0,o9,h.b0,t1,av,o4,o1,un,hg,q0,xmu,lmu,wax3]
    ·linarith only[hk,h.q.hv.2,t1,wax0,o9,ie,o4,uv,ut,hg,q0,xmu,lmu,wax3]
   ·linarith only[re,hk,ie,q4,t1,o4,ue,ut,wax1,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[hk,o5,h.so,o7,q0,av,h.b0,t1,cm,o4,o1,un,y,hX,xmu,lmu,q4]
   ·linarith only[hk,t1,q0,ie,cm,o4,ur,ut,y,rv,xmu,lmu,uv,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o3:=h.pay.floor;have o4:=h.pay.pos;have o5:=h.q.he.1;have o6:=h.q.he.2;have o7:=h.q.hv.1;have o8:=h.q.hv.2;have o9:=h.q.hc;have t0:=h.q.hL;have t1:=h.q.hi;have t3:=h.q.ha;have t4:=h.q.hX;have t9:=h.b0;have w0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q4|⟨q4,j6⟩|⟨q4,j6⟩|⟨q4,j6⟩
  ·specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[hw,high.eq,t9,o8,o7,w0,t3,wax0,hg]
   ·linarith only[o7,t3,o8,wax0,t9,hw,w0,high.eq,hg]
   ·linarith only[hw,o7,ut,av,ie,w0,o9,t9,t3,hg,high.eq,o4,wax1,t4,wax2,wax0]
   ·rcases step53 r (230) with q0|q0
    ·linarith only[ie,high.eq,q0,t3,w0,o9,t9,o4,hg,o7,av,ut,t0,t4,wax1,wax0]
    ·rcases h.vCases with q2|⟨q2,q8,j7,j1,g3,y5⟩
     ·rcases h.uCases with q3|⟨q3,j2,f5,f3,g1⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with q1|q1
       ·linarith only[q1,o4,q0,wax0,q4,q2,q3,cm,ut,t0,t4,wax1,t1]
       ·linarith only[o5,q1,wax0,o4,t1,q4,q2,q3,cm,ut,t0,t4,wax1]
      ·linarith only[t1,w0,j2,q2,wax0,o9,t9,o4,f5,hg,high.eq,um,t0,t4,wax1,o5]
     ·rcases splitGap53 h.q.hp (by decide) (115) with q3|q3
      ·linarith only[q3,wax0,o6,j1,q8,hg,high.eq]
      ·linarith only[q3,o3,wax0,uv,q2,t1,q4,cm,high.eq,ut,t0,t4,wax1,q8,ie]
   ·linarith only[t9,high.eq,w0,o5,t1,o9,o7,o4,hg,av,o1,un,wax1,wax2,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
    ·linarith only[la,t9,av,o6,high.eq,o9,t3,o4,hg,q0,o7,ut,t0,wax1,wax2,wax0]
    ·rcases h.uCases with q2|⟨q2,q8,j7,j1,g3⟩
     ·linarith only[ie,q0,o4,cm,q4,t1,ut,t0,wax1,wax2,q2,wax0]
     ·linarith only[t9,high.eq,w0,o4,j7,t1,o9,o5,hg,q8,o7,t0,wax1,wax2,uv,wax0]
   ·rcases h.mains60 high with ⟨q0,j3⟩|⟨q0,j3,j9,j5⟩|⟨q0,j3,j9,j5⟩|⟨q0,j3,j9,j5,f9⟩|⟨q0,j3,j9,j5,f9⟩
    ·rcases h.cash67 with q2|⟨q2,q8⟩
     ·linarith only[q0,q2]
     ·rcases splitGap53 h.q.hp (by decide) (85) with q3|q3
      ·rcases splitGap53 h.modT (by decide) (87) with q1|q1
       ·rcases h.vCases with q6|⟨q6,f4,g2,g8,g5,y4⟩
        ·rcases step53 p (300) with q9|q9
         ·rcases step53 r (170) with j0|j0
          ·linarith only[j0,ie,t3,o8,high.eq,q1,q9,q8,lm,o7,un,wax0]
          ·linarith only[high.eq,cm,q6,j0,q1,q3,q4,q9,q8,lm,o8,wax1,t4,wax2,wax0]
         ·rcases step53 r (170) with j0|j0
          ·linarith only[ie,j0,t3,o7,lm,hg,o8]
          ·rcases h.uCases with j4|⟨j4,y0,g0,y1,y2⟩
           ·rcases splitGap53 h.modT (by decide) (86) with f0|f0
            ·rcases step53 k (213) with j8|j8
             ·linarith only[q6,high.eq,j8,j0,lm,q4,f0,q8,cm,q3,j4,wax1,t4,wax2,wax0]
             ·linarith only[f0,q6,q3,wax0,j8,o9,t3,q8,t1,cm,av,wax1,t4,wax2,high.eq]
            ·rcases step53 k (213) with j8|j8
             ·linarith only[q3,q1,j0,j8,cm,lm,q4,q6,q8,j4,high.eq,wax1,t4,wax2,wax0]
             ·linarith only[o6,q1,j8,high.eq,t1,o9,av,q8,un,hg,wax1,t4,wax2,q3,wax0]
           ·linarith only[o8,g0,lm,o7,hg,q3,o6]
        ·linarith only[g5,q0]
       ·rcases step53 p (283) with q6|q6
        ·rcases step53 r (170) with q9|q9
         ·linarith only[hg,o8,o7,q9,t3,lm,ie]
         ·rcases h.vCases with j0|⟨j0,y6,y8,y9,g7,o0⟩
          ·rcases h.uCases with j4|⟨j4,y0,g0,y1,y2⟩
           ·rcases step53 i (0) with f0|f0
            ·linarith only[q6,q9,high.eq,lm,q4,f0,q3,o3,wax0]
            ·rcases step53 T (355) with j8|j8
             ·rcases step53 k (212) with f2|f2
              ·linarith only[o8,o7,high.eq,lm,q4,ie,f2,wax0]
              ·linarith only[f2,o6,f0,q4,j8,q8,high.eq,un,q6,q3,wax0]
             ·rcases step53 k (212) with f2|f2
              ·linarith only[f2,o8,lm,high.eq,q4,ie,o7,wax0]
              ·linarith only[f2,j0,ie,cm,f0,q4,q8,high.eq,o3,j4,wax1,t4,wax2,q9,wax0]
           ·linarith only[hg,o8,g0,o7,lm,o6,q3]
          ·linarith only[g7,q1,un]
        ·rcases step53 r (170) with q9|q9
         ·linarith only[o7,hg,ie,o8,t3,lm,q9]
         ·rcases h.vCases with j0|⟨j0,y6,y8,y9,g7,o0⟩
          ·rcases h.uCases with j4|⟨j4,y0,g0,y1,y2⟩
           ·rcases step53 p (286) with f0|f0
            ·rcases step53 i (0) with j8|j8
             ·linarith only[high.eq,j8,f0,lm,q4,q9,o3,q3,wax0]
             ·linarith only[q9,q1,ie,j8,q4,o8,j4,cm,q6,wax1,t4,wax2,wax0]
            ·rcases step53 i (0) with j8|j8
             ·rcases step53 k (213) with f2|f2
              ·linarith only[q9,q3,f2,j8,lm,q4,high.eq,wax0]
              ·linarith only[q9,q1,high.eq,t1,j0,q4,j4,f2,o3,cm,wax1,t4,wax2,q3,wax0]
             ·linarith only[q9,q1,ie,j8,q4,o8,j4,f0,wax1,t4,wax2,cm,wax0]
           ·linarith only[g0,hg,o6,lm,o7,o8,q3]
          ·linarith only[g7,q1,un]
      ·rcases h.uCases with q1|⟨q1,f1,f6,f7,g6⟩
       ·rcases step53 k (213) with q6|q6
        ·linarith only[o7,cm,high.eq,ie,q4,q3,q8,o3,q6,q1,wax1,t4,wax2,lm,wax0]
        ·linarith only[o3,t1,wax0,high.eq,q4,high.w2,q8,ie,q6,q1,wax1,t4,wax2,q3,cm]
       ·rcases step53 k (213) with q6|q6
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q9|q9
         ·linarith only[o7,high.eq,q3,ay,lm,q4,q9,q6,ie,wax0]
         ·rcases step53 r (172) with j0|j0
          ·linarith only[o7,ie,lm,j0,q9,hg,q3,ya]
          ·linarith only[o7,cm,high.eq,high.w5,o3,q4,q8,j0,q6,um,wax1,t4,wax2,ie,wax0]
        ·rcases step53 r (172) with q9|q9
         ·linarith only[q6,f6,high.eq,q9,wax0,hg]
         ·linarith only[o3,t1,wax0,high.eq,q9,uv,q8,q6,q4,q1,wax1,t4,wax2,o5,cm]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q2|q2
     ·rcases step53 r (170) with q3|q3
      ·linarith only[o7,o8,j3,q3,lm,hg,high.eq,t3]
      ·rcases h.vCases with q1|⟨q1,f1,f6,f7,g6,g9⟩
       ·rcases step53 p (798) with q6|q6
        ·linarith only[j5,high.eq,o8,o7,q4,j3,o6,q6,q2,wax0]
        ·rcases step53 k (213) with q9|q9
         ·linarith only[high.eq,q2,q9,o8,q3,q4,cm,q6,j9,q0,ut,wax1,t4,wax2,wax0]
         ·rcases step53 p (834) with j0|j0
          ·rcases step53 i (0) with j4|j4
           ·linarith only[j5,j4,q2,q9,q4,high.eq,j0,o6,wax0]
           ·linarith only[j5,q2,j4,av,ie,cm,q4,q9,high.eq,wax0,ut,wax1,t4,wax2,o8]
          ·linarith only[high.eq,q2,av,t3,j9,o9,hg,j0,q3,o1,q1,wax1,t4,wax2,wax0]
       ·linarith only[high.eq,q1,f1,high.w2,hg,o8,q2,o6]
     ·rcases h.vCases with q3|⟨q3,j2,f5,f3,g1,g4⟩
      ·linarith only[j5,high.eq,q3,o5,t1,q4,j3,cm,q0,ut,wax1,t4,wax2,q2,wax0]
      ·linarith only[j5,ie,q3,high.eq,q4,t1,cm,q2,uv,ut,wax1,t4,wax2,j2,wax0]
    ·rcases h.vCases with q2|⟨q2,q8,j7,j1,g3,y5⟩
     ·rcases h.highCash64 high with ⟨q3,j2⟩|q3|⟨q3,j2,f5,f3⟩|⟨q3,j2,f5,f3⟩
      ·linarith only[q3,q0]
      ·rcases step53 k (213) with q1|q1
       ·linarith only[high.eq,q2,lm,q4,o6,j3,q1,wax0]
       ·rcases step53 r (171) with q6|q6
        ·rcases step53 p (834) with q9|q9
         ·linarith only[j5,q1,hg,wax0,j9,q9,o6,high.eq,q2,q6]
         ·linarith only[q1,hg,q9,j9,t3,o9,av,t1,high.eq,o1,q2,wax1,t4,wax2,wax0]
        ·linarith only[t1,q4,high.eq,q6,j9,o6,q3,q2]
      ·linarith only[q2,cm,f3,high.eq,j3,q4,t1,f5,q0,ut,wax1,t4,wax2,j2,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
       ·linarith only[j2,hg,lm,o6,j3,q2,q1]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q6|q6
        ·linarith only[f3,high.eq,t1,ay,cm,q4,q2,j3,q1,q0,ut,wax1,t4,wax2,q6,wax0]
        ·rcases step53 k (213) with q9|q9
         ·linarith only[high.w5,q1,q4,o6,j3,q9,q2,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (86) with j0|j0
          ·linarith only[f3,o6,q2,t1,j0,o9,q9,high.eq,ya,q0,ut,wax1,t4,wax2,q6,wax0]
          ·linarith only[f3,high.eq,high.w5,cm,q4,j0,t1,q2,q0,ut,wax1,t4,wax2,j3,wax0]
     ·linarith only[t1,j9,high.w2,o6,q2,q8]
    ·linarith only[j5,o7,o5,high.eq,lm,q4,j3,cm,q0,ut,wax1,t4,wax2,ie,wax0]
    ·linarith only[j5,o5,cm,j3,high.eq,q4,o7,lm,q0,ut,wax1,t4,wax2,ie,wax0]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,j3⟩|⟨q0,j3,j9,j5⟩|⟨q0,j3,j9,j5⟩|⟨q0,j3,j9,j5,f9⟩|⟨q0,j3,j9,j5,f9⟩
     ·rcases h.cash67 with q2|⟨q2,q8⟩
      ·linarith only[q0,q2]
      ·linarith only[o3,cm,o5,ie,high.eq,q4,t1,q8,high.w2,lm,av,t0,t4,y7,wax0]
     ·linarith only[j5,high.eq,o7,lm,o5,q4,cm,q0,ut,t0,t4,y7,high.w2,wax0]
     ·linarith only[j5,o8,cm,high.w5,high.w2,q4,o6,t1,uv,ut,t0,t4,y7,high.eq,wax0]
     ·linarith only[j5,o7,o5,high.eq,lm,q4,j3,cm,q0,ut,t0,t4,y7,ie,wax0]
     ·linarith only[j5,o7,cm,j3,o5,q4,high.eq,lm,q0,ut,t0,t4,y7,ie,wax0]
    ·rcases h.mains60 high with ⟨q0,j3⟩|⟨q0,j3,j9,j5⟩|⟨q0,j3,j9,j5⟩|⟨q0,j3,j9,j5,f9⟩|⟨q0,j3,j9,j5,f9⟩
     ·rcases h.cash67 with q2|⟨q2,q8⟩
      ·linarith only[q0,q2]
      ·linarith only[o3,cm,o5,ie,high.eq,q4,t1,q8,high.w2,av,lm,t0,t4,wax1,ge8]
     ·linarith only[j5,high.eq,high.w2,lm,o5,q4,cm,o7,q0,ut,t0,t4,wax1,ge8]
     ·linarith only[j5,o6,cm,high.w5,o8,q4,high.w2,t1,uv,ut,t0,t4,wax1,high.eq,ge8]
     ·linarith only[j5,lm,o5,high.eq,j3,q4,o7,cm,q0,ut,t0,t4,wax1,ie,ge8]
     ·linarith only[j5,o7,cm,j3,o5,q4,high.eq,lm,q0,ut,t0,t4,wax1,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q4 with q0|⟨q0,j3⟩|q0
   ·linarith only[av,high.eq,la,j6,t1,q0,t9,o5,w0,o4,o1,un,t0,t4,y,q4]
   ·linarith only[w0,t1,av,j6,high.eq,o5,t9,o4,q4,o7,o1,un,j3,t4,y,q0]
   ·rcases h.mains60 high with ⟨q2,q8⟩|⟨q2,q8,j7,j1⟩|⟨q2,q8,j7,j1⟩|⟨q2,q8,j7,j1,g3⟩|⟨q2,q8,j7,j1,g3⟩
    ·rcases h.cash67 with q3|⟨q3,j2⟩
     ·linarith only[q2,q3]
     ·rcases splitGap53 h.q.hp (by decide) (170) with q1|q1
      ·linarith only[j6,t3,o6,high.w2,lm,o7,o3,j2,o8,q1,av,t0,t4,y,q0]
      ·rcases h.uCases with q6|⟨q6,f4,g2,g8,g5⟩
       ·rcases splitGap53 h.modT (by decide) (42) with q9|q9
        ·rcases step53 k (362) with j0|j0
         ·linarith only[o7,j6,high.eq,j0,ie,q1,q4,lm,j2,q9,q6,t0,t4,y,q0]
         ·linarith only[q9,j6,q1,t1,high.eq,q6,j2,o5,ie,j0,t0,t4,y,lm,q4]
        ·rcases step53 k (362) with j0|j0
         ·linarith only[j0,j6,q1,o7,q4,lm,ie,j2,q6,o3,t0,t4,y,high.eq,q0]
         ·rcases step53 T (173) with j4|j4
          ·rcases step53 w (683) with f0|f0
           ·linarith only[q4,j6,o5,high.eq,t1,j0,j4,ie,j2,q1,q6,t0,t4,y,f0]
           ·linarith only[j0,j6,high.w2,f0,lm,t1,ie,j2,q6,o3,t0,t4,y,high.eq,q4]
          ·rcases splitGap53 h.modT (by decide) (43) with f0|f0
           ·linarith only[j4,q6,f0]
           ·rcases step53 w (683) with j8|j8
            ·linarith only[o5,j6,t1,f0,q4,q6,ie,q0,o3,q1,t0,t4,y,high.eq,j8]
            ·linarith only[j0,j6,high.eq,ie,high.w2,q6,j8,j2,o3,f0,t0,t4,y,lm,q4]
       ·rcases splitGap53 h.q.hp (by decide) (171) with q9|q9
        ·rcases step53 T (180) with j0|j0
         ·rcases splitGap53 h.modT (by decide) (44) with j4|j4
          ·linarith only[o3,j6,g2,j4,q9,q4,high.eq,j2,lm,q6,t0,t4,y,uv,q0]
          ·linarith only[j4,q6,j0]
         ·rcases step53 r (342) with j4|j4
          ·linarith only[o7,ie,lm,q4,g2,q1,j4]
          ·linarith only[j4,j6,q4,q9,j0,lm,high.eq,j2,q6,o3,t0,t4,y,uv,q0]
        ·linarith only[o3,j6,high.eq,high.w5,t1,q4,ie,j2,uv,o5,t0,t4,y,q9,q0]
    ·rcases splitGap53 h.q.hp (by decide) (170) with q3|q3
     ·rcases step53 p (373) with q1|q1
      ·linarith only[j1,o7,o8,q1,high.eq,q8,q4,o6,q3,q0]
      ·rcases step53 k (362) with q6|q6
       ·linarith only[q6,lm,j6,t3,q1,high.w2,q4,q3,high.eq,av,ut,t0,t4,y,q0]
       ·linarith only[j1,av,o8,j6,lm,q4,q6,q3,o6,high.eq,o1,un,t0,t4,y]
     ·rcases h.vCases with q1|⟨q1,f1,f6,f7,g6,g9⟩
      ·linarith only[j1,high.eq,q1,j6,t1,o5,q8,q4,q2,ut,t0,t4,y,q3,q0]
      ·linarith only[j1,high.eq,high.w2,j6,t1,q1,ie,q4,uv,ut,t0,t4,y,f1,q0]
    ·rcases h.vCases with q3|⟨q3,j2,f5,f3,g1,g4⟩
     ·rcases h.highCash64 high with ⟨q1,f1⟩|q1|⟨q1,f1,f6,f7⟩|⟨q1,f1,f6,f7⟩
      ·linarith only[q1,q2]
      ·rcases splitGap53 h.q.hp (by decide) (170) with q6|q6
       ·linarith only[q4,lm,q3,o6,q8,q6,t3]
       ·linarith only[t1,q3,j7,high.eq,q4,q8,q6,q1]
      ·linarith only[q3,j6,high.eq,f7,q8,q4,t1,f6,q2,ut,t0,t4,y,f1,q0]
      ·linarith only[f7,j6,q4,high.w5,lm,o6,q3,q2,ut,t0,t4,y,high.eq,q0]
     ·linarith only[j7,t1,high.w2,o6,q3,j2]
    ·linarith only[j1,o7,q4,high.eq,lm,q8,o5,j6,q2,ut,t0,t4,y,ie,q0]
    ·linarith only[j1,j6,o7,q8,high.eq,o5,q4,lm,q2,ut,t0,t4,y,ie,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q4 with q0|⟨q0,j3,j9⟩|q0
   ·linarith only[av,j6,la,q0,t1,high.eq,t9,o5,w0,o4,o1,un,t0,t4,y,q4]
   ·linarith only[o4,j6,t1,av,o5,high.eq,high.w2,o7,q4,o1,j3,j9,y,q0]
   ·linarith only[q0,q4,o7,ie,lm,high.eq,o3,o6,cm,high.w2,av,ut,t0,t4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,o5,high.w2,j6,lm,t1,o3,o4,o1,un,t0,t4,y,q4]

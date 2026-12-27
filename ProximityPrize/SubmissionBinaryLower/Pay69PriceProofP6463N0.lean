import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AlignPay73
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashP128x68pe5fa665aea:Rules53 .p 128 ⟨372644713,246056075,-345031592,82135787,201027874,-283147661,-82362464,0,25787149,566300322,5768224,8617532,-87062418,772414827,1356221,8990647,9111932⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have o9:=h.q.he.1;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t6:=h.q.hr;have t8:=h.q.hX;have w0:=h.limit;have w1:=h.cz;have w3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q1,q2,j0,f8⟩|⟨q1,q2,j0,f8,g5⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·linarith only[t3,t5,t1,w3,h.so,w1,o8,o5,re,ezr,erz,q1,q2,j0,f8]
  ·linarith only[t3,t5,t1,w3,h.so,o8,o5,re,ezr,erz,q1,q2,j0,f8,g5]
  ·rcases h.fix with q0|⟨q0,j2,j7⟩
   ·rcases h.zeros60 with ⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9,j8,j1⟩|⟨q5,q9,j8,j1⟩|⟨q5,q9,j8,j1⟩|⟨q5,q9,j8,j1⟩|⟨q5,q9,j8,j1⟩
    ·exfalso;linarith only[q0,q5]
    ·linarith only[t3,t4,t8,t2,w3,w1,w0,ut,uv,rb,ez,ezr,q1,q2,q0,q9]
    ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
     ·exfalso;linarith only[q0,q3]
     ·exfalso;linarith only[q9,q3]
     ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,ut,ez,erz,q1,q2,q0,j1,q3]
     ·linarith only[t3,t4,t8,o9,t1,t2,w3,w1,w0,ut,ezr,erz,q1,q2,q0,q3]
     ·linarith only[t3,t4,t8,o9,w3,w1,w0,o5,un,ez,ezr,erz,hz.hw,q1,q2,q3]
     ·linarith only[t3,t4,t8,o9,w3,w1,ut,ez,ezr,erz,hz.hw,q1,q2,q0,j8,q3]
     ·linarith only[t3,t4,t8,o9,w3,w1,w0,o5,un,ez,ezr,erz,hz.hw,q1,q2,q3]
     ·linarith only[t3,t4,t8,o9,w3,w1,w0,o5,un,ez,ezr,erz,hz.hw,q1,q2,q3]
    ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
     ·exfalso;linarith only[q0,q3]
     ·exfalso;linarith only[q9,q3]
     ·linarith only[t3,t4,t8,t5,t1,t6,w3,w1,o5,un,ezr,erz,q1,q2,j1,q3]
     ·linarith only[t3,t4,t8,o9,t1,w3,w1,w0,ut,ez,ezr,erz,q1,q2,q0,q3]
     ·linarith only[t3,t4,t8,o9,t1,t2,w3,w1,w0,o5,un,ezr,erz,q1,q2,q3]
     ·linarith only[t3,t4,t8,o9,t1,t2,w3,w1,o5,un,ezr,erz,q1,q2,j1,q3]
     ·linarith only[t3,t4,t8,o9,t1,t2,w3,w1,w0,o5,un,ezr,erz,q1,q2,q3]
     ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,w0,ut,ez,erz,q1,q2,q0,q3]
    ·linarith only[t3,t4,t8,t1,t2,w3,w1,ut,ezr,erz,hz.hw,q1,q2,q0,j8,j1]
    ·rcases h.vCases with q3|⟨q3,j4,f6,f1,g3,g4⟩
     ·rcases h.noGPay with q4|⟨q4,j5⟩|q4
      ·exfalso;linarith only[o9,t1,t2,h.b0,h.so,az,hz.hw,q1,q4]
      ·exfalso;linarith only[q0,q4]
      ·rcases h.zero67 with q6|q6|q6|⟨q6,f4⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[q9,q6]
       ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,g0⟩|q8|q8|q8
        ·exfalso;linarith only[q0,q8]
        ·exfalso;linarith only[q9,q8]
        ·linarith only[t3,t4,t8,t1,t6,w3,w1,re,ut,erz,q1,q2,q0,j1,q6,q8]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q8]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,g0]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,ut,erz,q1,q2,q0,j1,q8]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q8]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q8]
       ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,g0⟩|q8|q8|q8
        ·exfalso;linarith only[q0,q8]
        ·exfalso;linarith only[q9,q8]
        ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,erz,q1,q2,q0,j1,q3,f4,q8]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q8]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,g0]
        ·linarith only[t3,t4,t8,t2,w3,w1,re,ut,ez,hz.hw,q1,q2,q0,j1,q3,q8]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q8]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q8]
       ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,ez,hz.hw,q1,q2,q0,j1,q3,q6]
       ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,g0⟩|q8|q8|q8
        ·exfalso;linarith only[q0,q8]
        ·exfalso;linarith only[q9,q8]
        ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,erz,q1,q2,q0,j1,q3,q6,q8]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q8]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,g0]
        ·linarith only[t3,t4,t8,t2,w3,w1,re,ut,ez,hz.hw,q1,q2,q0,j1,q3,q8]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q8]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q8]
       ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,g0⟩|q8|q8|q8
        ·exfalso;linarith only[q0,q8]
        ·exfalso;linarith only[q9,q8]
        ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,erz,q1,q2,q0,j1,q3,q6,q8]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q8]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,g0]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,ut,erz,q1,q2,q0,j1,q8]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q8]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q8]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      linarith only[t3,t4,t8,t5,w3,w1,o5,rb,q1,q2,j1,q3,j4,g4,ve,vr]
    ·rcases h.zero67 with q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
     ·exfalso;linarith only[q0,q3]
     ·exfalso;linarith only[q9,q3]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·exfalso;linarith only[q0,q4]
      ·exfalso;linarith only[q9,q4]
      ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,ezr,erz,q1,q2,q0,j1,q3,q4]
      ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q4]
      ·linarith only[t3,t4,t8,o9,t6,w3,w1,w0,ut,ez,erz,q1,q2,q0,q4,j5]
      ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,ut,erz,q1,q2,q0,j1,q4]
      ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,w0,ut,ez,erz,q1,q2,q0,q4]
      ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q4]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·exfalso;linarith only[q0,q4]
      ·exfalso;linarith only[q9,q4]
      ·linarith only[t3,t4,t8,t1,t6,w3,w1,o5,un,ezr,hz.hw,q1,q2,j1,j4,q4]
      ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,w0,ut,ez,erz,q1,q2,q0,q4]
      ·linarith only[t3,t4,t8,t1,t2,w3,w1,w0,o5,un,ezr,erz,hz.hw,q1,q2,q4]
      ·linarith only[t3,t4,t8,t1,t2,w3,w1,o5,un,ezr,erz,hz.hw,q1,q2,j1,q4]
      ·linarith only[t3,t4,t8,t1,t2,w3,w1,w0,o5,un,ezr,erz,hz.hw,q1,q2,q4]
      ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q4]
     ·linarith only[t3,t4,t8,t1,t2,w3,w1,o5,un,ezr,erz,hz.hw,q1,q2,j1,q3]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·exfalso;linarith only[q0,q4]
      ·exfalso;linarith only[q9,q4]
      ·linarith only[t3,t4,t8,t1,t6,w3,w1,o5,un,ezr,hz.hw,q1,q2,j1,q3,q4]
      ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,w0,ut,ez,erz,q1,q2,q0,q4]
      ·linarith only[t3,t4,t8,t1,t2,w3,w1,w0,o5,un,ezr,erz,hz.hw,q1,q2,q4]
      ·linarith only[t3,t4,t8,t1,t2,w3,w1,o5,un,ezr,erz,hz.hw,q1,q2,j1,q4]
      ·linarith only[t3,t4,t8,o9,t1,t2,w3,w1,w0,o5,un,ezr,erz,q1,q2,q4]
      ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q4]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·exfalso;linarith only[q0,q4]
      ·exfalso;linarith only[q9,q4]
      ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,ezr,erz,q1,q2,q0,j1,q3,q4]
      ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q4]
      ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,j5]
      ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,ut,ez,erz,q1,q2,q0,j1,q4]
      ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q4]
      ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q4]
   ·rcases h.cash67 with q5|⟨q5,q9⟩
    ·exfalso;linarith only[q0,q5]
    ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,o7,av,ezr,erz,q1,q2,q9]
  ·linarith only[t3,t4,t8,t2,w3,o7,re,rb,ez,ezr,erz,az,hz.hw,q1,q2,j0]
  ·rcases h.noGPay with q0|⟨q0,j2⟩|q0
   ·exfalso;linarith only[o9,t1,t2,h.b0,h.so,az,hz.hw,q1,q0]
   ·rcases h.cash67 with q5|⟨q5,q9⟩
    ·exfalso;linarith only[q0,q5]
    ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,o7,av,ezr,erz,q1,q2,q9]
   ·linarith only[t3,t4,t8,o9,t1,t2,w3,w1,ut,av,ezr,erz,az,q1,q2,q0]
  ·linarith only[t3,t4,t5,w3,h.so,w1,o8,o5,ut,uk,ez,kwz,q1,q2,j0]
  ·linarith only[t3,t4,t8,t5,w3,h.so,o8,o5,ut,uk,ez,kwz,q1,q2,j0]
  ·linarith only[t3,t4,t8,t5,w3,h.so,w1,o8,o5,ut,uk,ez,kwz,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pos;have o9:=h.q.he.1;have t5:=h.q.hi;have t8:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·linarith only[h.q.hL,t8,o9,t5,h.bi,h.so,h.cz,o8,ut,uv,uk,cm,hg,ie,gr,q2]
  ·linarith only[h.q.hL,t8,o9,t5,h.bi,h.so,h.cz,o8,ut,uv,cm,hg,ie,gr,q2,j0]
  ·rcases hf with q0|q0
   ·linarith only[t8,o9,t5,h.bi,h.so,h.cz,o8,um,ut,cm,hg,ie,q1,q2,j0,q0]
   ·linarith only[t8,o9,t5,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,o8,h.pay.pole.1,av,cm,hg,q1,q2,j0,q0]
  ·linarith only[h.q.hL,t8,t5,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,hg,ie,gr,hw,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t1:=h.q.hv.1;have t3:=h.q.hc;have t5:=h.q.hi;have w1:=h.cz;have w3:=h.bi;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t3,o9,t5,t1,h.q.ha,w3,w6,w1,o8,o5,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[t3,o9,w3,w6,w1,o8,um,ut,uv,hg,ie,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t3,o9,t5,t1,h.q.ha,w3,w6,w1,o8,o5,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t3,o9,w3,w6,w1,o8,um,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t3,o9,t5,t1,h.q.ha,w3,w6,w1,o8,o5,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t3,o9,w3,w6,w1,o8,um,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith only[t3,o9,t5,w3,w6,w1,o8,o5,un,ur,hs,rv,q7,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o9,t5,t1,h.q.ha,w3,w6,w1,o8,o5,av,cm,hs,hL,hX,xmu,q7,y,q0]
   ·linarith only[o9,t5,w3,w6,w1,o8,o5,ut,ue,cm,ie,hs,lmu,xmu,q7,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have o9:=h.q.he.1;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t7:=h.q.ha;have t8:=h.q.hX;have w1:=h.cz;have w3:=h.bi;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,j9⟩|⟨q7,j9⟩|⟨q7,j9⟩
  ·specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t1,t2,t7,w4,w6,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t1,t2,t7,w4,w6,hg,hw,high.eq,wax0]
   ·linarith only[t3,t8,t1,t7,w4,w6,w1,o8,o5,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t3,t4,t8,o9,t5,t1,t7,w3,w6,w1,o8,o5,av,hg,high.eq,wax0,wax1]
   ·rcases step53 r (102) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (50) with q5|q5
     ·exfalso;linarith only[t0,t1,t2,t7,w4,w6,hg,high.eq,wax0,q5]
     ·exfalso;linarith only[t1,t7,w4,w6,hg,ie,high.eq,wax0,q0,q5]
    ·rcases h.uCases with q5|⟨q5,q9,j8,j1,g2⟩
     ·rcases splitGap53 h.q.hp (by decide) (51) with q3|q3
      ·rcases h.vCases with q4|⟨q4,j5,f3,f7,g7,y0⟩
       ·linarith only[t3,t5,w4,w1,o8,o5,hg,la,high.eq,wax0,wax1,wax2,wax3,q0,q5,q3,q4]
       ·exfalso;linarith only[t0,hg,high.eq,wax0,q3,j5,f7]
      ·rcases step53 w (154) with q4|q4
       ·linarith only[t3,o9,t5,w3,w1,o8,o5,ie,q7,wax0,wax1,wax2,wax3,q5,q3,q4]
       ·rcases step53 k (77) with q6|q6
        ·linarith only[t3,t1,w4,w6,w1,o8,o5,ie,q7,wax0,wax1,wax2,wax3,q5,q3,q6]
        ·linarith only[t3,t5,w3,w6,w1,o8,o5,ie,q7,wax0,wax1,wax2,wax3,q5,q4,q6]
     ·rcases step53 k (77) with q3|q3
      ·rcases step53 e (0) with q4|q4
       ·exfalso;linarith only[t1,w4,w6,hg,ie,high.eq,wax0,j8,q3,q4]
       ·linarith only[t3,t1,w3,w6,w1,o8,um,hg,high.eq,wax0,wax1,wax2,wax3,q9,j8,q3,q4]
      ·rcases h.fix with q4|⟨q4,j5,f3⟩
       ·exfalso;linarith only[q9,q4]
       ·rcases h.cash67 with q6|⟨q6,f4⟩
        ·exfalso;linarith only[q9,q6]
        ·linarith only[t3,o9,t5,w3,w1,o8,um,high.eq,q7,wax0,wax1,wax2,wax3,j8,q3,j5,f4]
   ·rcases step53 r (89) with q0|q0
    ·linarith only[t3,t4,t1,t7,w4,w6,w1,o8,o5,av,hg,ie,high.eq,wax0,wax1,wax2,q0]
    ·rcases h.uCases with q5|⟨q5,q9,j8,j1,g2⟩
     ·rcases step53 a (0) with q3|q3
      ·linarith only[t3,t4,o9,t5,w3,w1,o8,o5,un,av,high.eq,q7,wax0,wax1,wax2,q0,q3]
      ·rcases step53 k (83) with q4|q4
       ·linarith only[t3,t4,t1,w4,w6,w1,o8,o5,hg,ie,high.eq,wax1,wax2,q0,q5,q3,q4]
       ·linarith only[t3,t4,t5,w3,w6,w1,o8,o5,hg,ie,high.eq,wax0,wax1,wax2,q5,q3,q4]
     ·linarith only[t3,t4,o9,t5,t1,w3,w6,w1,o8,um,hg,high.eq,wax0,wax1,wax2,q9,j8]
   ·rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3,f9⟩|⟨q0,j2,j7,j3,f9⟩
    ·rcases h.cash67 with q5|⟨q5,q9⟩
     ·exfalso;linarith only[q0,q5]
     ·linarith only[t3,t8,o9,t5,w3,w1,o7,av,ie,lm,high.eq,high.w2,q7,wax0,wax1,wax2,q9]
    ·linarith only[t3,t8,o9,t5,t1,w3,w1,ut,high.eq,high.w2,q7,wax0,wax1,wax2,q0,j2,j3]
    ·linarith only[t3,t8,t5,w3,w1,ut,ie,lm,high.w2,high.w5,q7,wax0,wax1,wax2,q0,j2,j3]
    ·linarith only[t3,t8,o9,t1,w3,w1,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q0,j2,j3]
    ·linarith only[t3,t8,o9,t1,w3,w1,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q0,j2,j3]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3,f9⟩|⟨q0,j2,j7,j3,f9⟩
     ·rcases h.cash67 with q5|⟨q5,q9⟩
      ·exfalso;linarith only[q0,q5]
      ·rcases splitGap53 h.q.hp (by decide) (42) with q3|q3
       ·linarith only[t3,t4,t8,t0,t1,w3,w1,o7,av,ie,lm,high.w2,q7,wax0,wax1,q9,q3]
       ·rcases h.uCases with q4|⟨q4,j5,f3,f7,g7⟩
        ·rcases splitGap53 h.modT (by decide) (106) with q6|q6
         ·rcases step53 p (402) with q8|q8
          ·rcases step53 a (1) with j6|j6
           ·exfalso;linarith only[o9,t5,un,high.eq,q7,wax0,q9,q3,q6,q8,j6]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f0|f0
            ·exfalso;linarith only[ay,j6,f0]
            ·rcases step53 k (138) with f2|f2
             ·exfalso;linarith only[t1,un,ie,lm,high.eq,high.w5,q7,wax0,q9,q6,q8,f2]
             ·linarith only[t3,t4,t8,t5,w3,w1,ie,high.eq,high.w5,q7,wax1,eq7,q9,q4,q6,q8,f2]
          ·rcases step53 k (138) with j6|j6
           ·linarith only[t3,t4,t8,t1,w3,w1,ie,high.eq,high.w5,q7,wax0,wax1,q9,q3,q4,q6,j6]
           ·linarith only[t3,t4,t8,o9,t5,w3,w1,ie,high.eq,q7,wax1,eq7,q9,q3,q4,q6,j6]
         ·rcases step53 k (138) with q8|q8
          ·linarith only[t3,t4,t8,t1,w3,w1,o7,ie,high.eq,high.w5,q7,wax0,wax1,q9,q3,q4,q8]
          ·rcases step53 T (430) with j6|j6
           ·rcases splitGap53 h.modT (by decide) (107) with f0|f0
            ·linarith only[t3,t4,t8,o9,t5,w3,w1,ie,high.eq,q7,wax1,eq7,q9,q3,q4,q8,f0]
            ·exfalso;linarith only[un,j6,f0]
           ·rcases splitGap53 h.modT (by decide) (107) with f0|f0
            ·exfalso;linarith only[q4,j6,f0]
            ·linarith only[t3,t4,t8,o9,t5,w3,w1,o7,ie,high.eq,q7,wax1,eq7,q3,q4,q8,f0]
        ·rcases splitGap53 h.q.hp (by decide) (43) with q6|q6
         ·linarith only[t3,t4,t8,w3,w1,o7,uv,ie,lm,high.eq,q7,wax0,wax1,q9,q4,f3,q6]
         ·linarith only[t3,t4,t8,o9,w3,w1,o7,uv,ie,high.eq,high.w5,q7,wax0,wax1,q9,q4,q6]
     ·rcases splitGap53 h.q.hp (by decide) (42) with q5|q5
      ·linarith only[t3,t4,t8,t1,t2,t7,w3,w1,ut,high.eq,high.w2,q7,wax0,wax1,q0,j3,q5]
      ·rcases h.vCases with q3|⟨q3,j4,f6,f1,g3,g4⟩
       ·linarith only[t3,t4,t8,o9,t5,w3,w1,ut,high.eq,q7,wax0,wax1,q0,j2,j3,q5,q3]
       ·linarith only[t3,t4,t8,t5,w3,w1,o5,ie,high.eq,q7,wax0,wax1,j3,q5,q3,j4,g4]
     ·rcases h.vCases with q5|⟨q5,q9,j8,j1,g2,g8⟩
      ·linarith only[t3,t4,t8,t5,t7,w3,w1,ut,lm,high.eq,q7,wax0,wax1,q0,j2,j3,q5]
      ·exfalso;linarith only[t0,t5,high.w2,j7,q5,q9]
     ·linarith only[t3,t4,t8,o9,t1,w3,w1,ut,ie,lm,high.eq,q7,wax0,wax1,q0,j2,j3]
     ·linarith only[t3,t4,t8,o9,t1,w3,w1,ut,ie,lm,high.eq,q7,wax0,wax1,q0,j2,j3]
    ·linarith only[t3,t4,t8,o9,t7,w3,w1,o5,o7,av,ie,lm,high.eq,high.w2,q7,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q7 with q0|⟨q0,j2⟩|q0
   ·linarith only[t4,t8,o9,t5,t1,t7,w3,w6,w1,o8,o5,av,high.eq,q7,j9,y,q0]
   ·linarith only[t8,o9,t5,t1,t7,w3,w6,w1,o8,o5,av,high.eq,q7,j9,y,q0,j2]
   ·linarith only[t4,t8,o9,w3,w1,o5,o7,un,av,ie,lm,high.eq,high.w2,q7,j9,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q7 with q0|⟨q0,j2,j7⟩|q0
   ·linarith only[t4,t8,o9,t5,t1,t7,w3,w6,w1,o8,o5,av,high.eq,q7,j9,y,q0]
   ·linarith only[o9,t5,w3,w6,w1,o8,o5,un,av,lm,high.w2,q7,j9,y,q0,j2,j7]
   ·linarith only[t4,t8,o9,t7,w3,w1,o5,o7,av,ie,lm,high.eq,high.w2,q7,j9,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t4,t8,o9,t5,t1,w3,w6,w1,o8,o5,av,cm,lm,high.eq,high.w2,j9,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashP128x68p071c0ee606:Rules53 .p 128 ⟨378722316,244029131,-343114028,82596599,198989116,-281569715,-76108316,0,22222850,343122028,5739534,8511145,-92213512,17010103,3184881,7532401,9480464⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have o9:=h.q.he.1;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t6:=h.q.hr;have t8:=h.q.hX;have w0:=h.limit;have w1:=h.cz;have w3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q1,q2,j0,f8⟩|⟨q1,q2,j0,f8,g5⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·linarith only[t3,t1,w3,w1,o8,o5,re,uk,ue,ezr,erz,q1,q2,j0,f8]
  ·linarith only[t3,t1,w3,o8,o5,re,uk,ue,ezr,erz,q1,q2,j0,f8,g5]
  ·rcases h.fix with q0|⟨q0,j2,j7⟩
   ·rcases h.zeros60 with ⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9,j8,j1⟩|⟨q5,q9,j8,j1⟩|⟨q5,q9,j8,j1⟩|⟨q5,q9,j8,j1⟩|⟨q5,q9,j8,j1⟩
    ·exfalso;linarith only[q0,q5]
    ·linarith only[t3,t4,t8,t2,w3,w1,w0,ut,uv,rb,ez,ezr,q1,q2,q0,q9]
    ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
     ·exfalso;linarith only[q0,q3]
     ·exfalso;linarith only[q9,q3]
     ·linarith only[t3,t4,t8,t1,t6,w3,w1,ut,ez,erz,q1,q2,q0,j8,j1,q3]
     ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,w0,ut,ez,erz,q1,q2,q0,q3]
     ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,j4]
     ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,ut,erz,q1,q2,q0,j8,q3]
     ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q3]
     ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q3]
    ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
     ·exfalso;linarith only[q0,q3]
     ·exfalso;linarith only[q9,q3]
     ·linarith only[t3,t4,t8,t5,t1,t6,w3,w1,o5,un,ezr,erz,q1,q2,j1,q3]
     ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,w0,ut,ez,erz,q1,q2,q0,q3]
     ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,j4]
     ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,ut,erz,q1,q2,q0,j1,q3]
     ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q3]
     ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q3]
    ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,ut,ez,erz,q1,q2,q0,j8,j1]
    ·rcases h.vCases with q3|⟨q3,j4,f6,f1,g3,g4⟩
     ·rcases h.noGPay with q4|⟨q4,j5⟩|q4
      ·exfalso;linarith only[o9,t1,t2,h.b0,h.so,az,hz.hw,q1,q4]
      ·exfalso;linarith only[q0,q4]
      ·rcases h.alignedZero73 q5 q9 with ⟨q6,alignedPay⟩|⟨⟨q6,f4⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
       ·rcases alignedPay with q8|q8
        ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,ut,erz,q1,q2,q0,j1,q6,q8]
        ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q8]
       ·rcases alignedPay with q8|⟨q8,g0⟩
        ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,erz,q1,q2,q0,q3,q6,f4,q8]
        ·linarith only[t3,t4,t8,t6,w3,w1,w0,ut,ez,erz,q1,q2,q0,q3,q8,g0]
       ·linarith only[t3,t4,t8,t6,w3,w1,ut,ez,erz,hz.hw,q1,q2,q0,j1,q3,q6]
       ·rcases alignedPay with q8|q8
        ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,erz,q1,q2,q0,j1,q3,q6,q8]
        ·linarith only[t3,t4,t8,t6,w3,w1,w0,ut,ez,erz,hz.hw,q1,q2,q0,q3,q8]
       ·rcases alignedPay with q8|q8
        ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,erz,q1,q2,q0,j1,q3,q6,q8]
        ·linarith only[t3,t4,t8,t6,w3,w1,w0,ut,ez,erz,hz.hw,q1,q2,q0,q3,q8]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      linarith only[t3,t4,t8,t5,w3,w1,o5,rb,q1,q2,j1,q3,j4,g4,ve,vr]
    ·rcases h.alignedZero73 q5 q9 with ⟨q3,alignedPay⟩|⟨⟨q3,j4⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
     ·rcases alignedPay with q4|q4
      ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,ezr,erz,q1,q2,q0,j1,q3,q4]
      ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,w0,ut,ez,erz,q1,q2,q0,q4]
     ·rcases alignedPay with q4|⟨q4,j5⟩
      ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,ezr,erz,q1,q2,q0,j1,j4,q4]
      ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q4,j5]
     ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,ut,erz,hz.hw,q1,q2,q0,j1,q3]
     ·rcases alignedPay with q4|q4
      ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,ezr,erz,q1,q2,q0,j1,q3,q4]
      ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,w0,ut,erz,hz.hw,q1,q2,q0,q4]
     ·rcases alignedPay with q4|q4
      ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,ezr,erz,q1,q2,q0,j1,q3,q4]
      ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q4]
   ·rcases h.cash67 with q5|⟨q5,q9⟩
    ·exfalso;linarith only[q0,q5]
    ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,o7,av,ezr,erz,q1,q2,q9]
  ·linarith only[t3,t4,t8,o9,t1,t6,w3,o7,av,rb,ez,ezr,erz,q1,q2,j0]
  ·rcases h.noGPay with q0|⟨q0,j2⟩|q0
   ·exfalso;linarith only[o9,t1,t2,h.b0,h.so,az,hz.hw,q1,q0]
   ·rcases h.cash67 with q5|⟨q5,q9⟩
    ·exfalso;linarith only[q0,q5]
    ·linarith only[t3,t4,t8,t1,t6,w3,w1,o7,av,ez,ezr,erz,hz.hw,q1,q2,q9]
   ·linarith only[t3,t4,t8,o9,t1,w3,w1,ut,av,ez,ezr,erz,az,q1,q2,q0]
  ·linarith only[t3,t4,h.q.he.2,t5,w3,w1,o8,ut,uk,ez,kz,kwz,q1,q2,j0]
  ·linarith only[t3,t4,t8,h.q.he.2,t5,w3,o8,ut,uk,ez,kz,kwz,q1,q2,j0]
  ·linarith only[t3,t4,t8,t5,w3,h.so,w1,o8,o5,ut,uk,ez,kwz,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have t5:=h.q.hi;have t8:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,t8,h.q.he.2,t5,h.bi,h.so,h.cz,o8,o5,uv,uk,cm,hg,ie,q2,q0]
   ·linarith only[h.q.hL,t8,h.q.he.1,t5,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,o8,o5,av,cm,hg,q1,q2,q0]
  ·linarith only[h.q.hL,t8,t5,h.bi,h.so,h.cz,o8,um,ut,uv,cm,hg,ie,gr,q2,j0]
  ·rcases hf with q0|q0
   ·linarith only[t8,t5,h.bi,h.so,h.cz,o8,um,ut,uv,cm,hg,ie,q1,q2,j0,q0]
   ·linarith only[t8,h.q.he.1,t5,h.q.ha,h.bi,h.cz,o8,o5,av,cm,hg,ie,ef,q1,q2,j0,q0]
  ·linarith only[h.q.hL,t8,t5,h.q.hv.2,h.bi,h.cz,o5,h.pay.floor,uv,av,cm,ie,gr,her,hw,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t1:=h.q.hv.1;have t3:=h.q.hc;have t5:=h.q.hi;have w1:=h.cz;have w3:=h.bi;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t3,o9,t5,t1,h.q.ha,w3,w6,w1,o8,o5,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[t3,o9,w3,w6,w1,o8,um,ut,uv,hg,ie,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t3,o9,t5,t1,h.q.ha,w3,w6,w1,o8,o5,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t3,o9,w3,w6,w1,o8,um,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t3,o9,t5,t1,h.q.ha,w3,w6,w1,o8,o5,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t3,o9,w3,w6,w1,o8,um,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith only[t3,o9,t5,h.q.hs,w3,w1,o8,o5,uk,ur,hs,rv,q7,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o9,t5,t1,h.q.ha,w3,w6,w1,o8,o5,av,cm,hk,hL,hX,xmu,q7,y,q0]
   ·linarith only[o9,t5,w3,w6,w1,o8,o5,ur,cm,ie,hs,rv,lmu,xmu,q7,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have o9:=h.q.he.1;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t7:=h.q.ha;have t8:=h.q.hX;have w1:=h.cz;have w3:=h.bi;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,j9⟩|⟨q7,j9⟩|⟨q7,j9⟩
  ·specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t1,t2,t7,w4,w6,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t1,t2,t7,w4,w6,hg,hw,high.eq,wax0]
   ·linarith only[t3,t8,t1,t7,w4,w6,w1,o8,o5,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t3,t4,t8,o9,t5,t1,t7,w3,w6,w1,o8,o5,av,hg,high.eq,wax0,wax1]
   ·rcases step53 r (102) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (50) with q5|q5
     ·exfalso;linarith only[t0,t1,t2,t7,w4,w6,hg,high.eq,wax0,q5]
     ·exfalso;linarith only[t1,t7,w4,w6,hg,ie,high.eq,wax0,q0,q5]
    ·rcases h.uCases with q5|⟨q5,q9,j8,j1,g2⟩
     ·rcases h.vCases with q3|⟨q3,j4,f6,f1,g3,g4⟩
      ·rcases splitGap53 h.q.hp (by decide) (51) with q4|q4
       ·linarith only[t3,t5,w4,w1,o8,o5,hg,la,high.eq,wax0,wax1,wax2,wax3,q0,q5,q3,q4]
       ·linarith only[t3,o9,t5,w3,w6,w1,o8,o5,q7,wax0,wax1,wax2,wax3,q5,q3,q4]
      ·linarith only[t3,t5,w3,w6,w1,o8,o5,hg,ie,high.eq,wax0,wax1,wax2,wax3,q5,q3,j4]
     ·linarith only[t3,o9,t5,t1,w3,w6,w1,o8,um,hg,high.eq,wax0,wax1,wax2,wax3,q9,j8]
   ·rcases step53 r (89) with q0|q0
    ·linarith only[t3,t4,t1,t7,w4,w6,w1,o8,o5,av,hg,ie,high.eq,wax0,wax1,wax2,q0]
    ·rcases h.uCases with q5|⟨q5,q9,j8,j1,g2⟩
     ·rcases h.vCases with q3|⟨q3,j4,f6,f1,g3,g4⟩
      ·rcases step53 a (0) with q4|q4
       ·linarith only[t3,t4,o9,t5,w3,w1,o8,o5,high.eq,q7,wax0,wax1,wax2,q0,q5,q3,q4]
       ·rcases step53 k (83) with q6|q6
        ·rcases step53 e (0) with q8|q8
         ·exfalso;linarith only[t1,w4,w6,ie,wax0,q0,q6,q8]
         ·linarith only[t3,t4,t1,w3,w6,w1,o8,o5,q7,wax0,wax1,wax2,q0,q5,q6,q8]
        ·linarith only[t3,t4,o9,t5,w3,w1,o8,o5,hg,high.eq,wax0,wax1,wax2,q5,q3,q4,q6]
      ·linarith only[t3,t4,t5,w3,w6,w1,o8,o5,hg,ie,high.eq,wax0,wax1,wax2,q5,q3,j4]
     ·linarith only[t3,t4,o9,t5,t1,w3,w6,w1,o8,um,hg,high.eq,wax0,wax1,wax2,q9,j8]
   ·rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3,f9⟩|⟨q0,j2,j7,j3,f9⟩
    ·linarith only[t3,t8,t0,t7,w3,w1,o7,av,ie,lm,high.eq,high.w2,q7,wax0,wax1,wax2,j2]
    ·linarith only[t3,t8,o9,t1,w3,w1,ut,ie,high.eq,high.w2,q7,wax0,wax1,wax2,q0,j2,j3]
    ·linarith only[t3,t8,t2,w3,w1,ut,uv,ie,high.eq,high.w2,high.w5,q7,wax0,wax1,wax2,q0,j3]
    ·linarith only[t3,t8,o9,t1,w3,w1,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q0,j2,j3]
    ·linarith only[t3,t8,o9,t1,w3,w1,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q0,j2,j3]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3,f9⟩|⟨q0,j2,j7,j3,f9⟩
     ·rcases h.cash67 with q5|⟨q5,q9⟩
      ·exfalso;linarith only[q0,q5]
      ·rcases h.vCases with q3|⟨q3,j4,f6,f1,g3,g4⟩
       ·rcases splitGap53 h.q.hp (by decide) (42) with q4|q4
        ·rcases splitGap53 h.modT (by decide) (110) with q6|q6
         ·linarith only[t3,t4,t8,t0,t1,t7,w3,w1,av,high.eq,high.w2,q7,wax0,wax1,q9,q4,q6]
         ·linarith only[t3,t4,t8,t0,t1,t2,w3,w1,o7,av,high.eq,high.w2,q7,wax0,wax1,q4,q6]
        ·rcases h.uCases with q6|⟨q6,f4,y1,y6,y8⟩
         ·rcases splitGap53 h.modT (by decide) (106) with q8|q8
          ·linarith only[t3,t4,t8,o9,t5,w3,w1,lm,high.eq,q7,wax0,wax1,q9,q3,q4,q6,q8]
          ·rcases step53 k (138) with j6|j6
           ·linarith only[t3,t4,t8,t1,w3,w1,o7,ie,high.eq,high.w5,q7,wax0,wax1,q9,q4,q6,j6]
           ·linarith only[t3,t4,t8,o9,t5,w3,w1,o7,high.eq,q7,wax1,eq7,q9,q3,q4,q6,j6]
         ·rcases splitGap53 h.q.hp (by decide) (43) with q8|q8
          ·linarith only[t3,t4,t8,w3,w1,o7,um,ie,lm,high.eq,q7,wax0,wax1,q9,q3,y1,q8]
          ·linarith only[t3,t4,t8,o9,w3,w1,o7,um,ie,high.eq,high.w5,q7,wax0,wax1,q9,q3,q8]
       ·exfalso;linarith only[q0,g3]
     ·linarith only[t3,t4,t8,o9,t1,w3,w1,ut,ie,high.eq,high.w2,q7,wax0,wax1,q0,j2,j3]
     ·rcases h.vCases with q5|⟨q5,q9,j8,j1,g2,g8⟩
      ·linarith only[t3,t4,t8,t0,t7,w3,w1,ut,lm,high.eq,q7,wax0,wax1,q0,j2,j3,q5]
      ·exfalso;linarith only[t0,t5,high.w2,j7,q5,q9]
     ·linarith only[t3,t4,t8,o9,t1,w3,w1,ut,ie,lm,high.eq,q7,wax0,wax1,q0,j2,j3]
     ·linarith only[t3,t4,t8,o9,t1,w3,w1,ut,ie,lm,high.eq,q7,wax0,wax1,q0,j2,j3]
    ·linarith only[t3,t4,t8,t2,t7,w3,w1,o5,o7,av,ie,lm,high.eq,high.w2,q7,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q7 with q0|⟨q0,j2⟩|q0
   ·linarith only[t4,t8,o9,t5,t1,t7,w3,w6,w1,o8,o5,av,high.eq,q7,j9,y,q0]
   ·linarith only[t8,o9,t5,t1,t7,w3,w6,w1,o8,o5,av,high.eq,q7,j9,y,q0,j2]
   ·linarith only[t4,t8,t0,w3,w1,o5,o7,un,av,ie,lm,high.eq,high.w2,q7,j9,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q7 with q0|⟨q0,j2,j7⟩|q0
   ·linarith only[t4,t8,o9,t5,t1,t7,w3,w6,w1,o8,o5,av,high.eq,q7,j9,y,q0]
   ·linarith only[o9,t5,t7,w3,w6,w1,o8,o5,av,lm,high.eq,high.w2,q7,j9,y,j2,j7]
   ·linarith only[t4,t8,t2,t7,w3,w1,o5,o7,av,ie,lm,high.eq,high.w2,q7,j9,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t4,t8,o9,t5,t1,t7,w3,w6,w1,o8,o5,av,cm,high.eq,high.w2,j9,y]
theorem cashP256x68p0044185d83:Rules53 .p 256 ⟨367298678,247839033,-346718336,81532786,203018882,-284535668,-74945220,0,21528051,412606331,5793461,8602435,-95050227,19172518,3380648,7761808,9708035⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have o9:=h.q.he.1;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t6:=h.q.hr;have t8:=h.q.hX;have w0:=h.limit;have w1:=h.cz;have w3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q1,q2,j0,f8⟩|⟨q1,q2,j0,f8,g5⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·linarith only[t3,t1,w3,w1,o8,o5,un,ue,ezr,erz,kwz,q1,q2,j0,f8]
  ·linarith only[t3,t1,w3,o8,o5,un,ue,ezr,erz,kwz,q1,q2,j0,f8,g5]
  ·rcases h.noGPay with q0|⟨q0,j2⟩|q0
   ·exfalso;linarith only[o9,t1,t2,h.b0,h.so,az,hz.hw,q1,q0]
   ·rcases h.cash67 with q5|⟨q5,q9⟩
    ·exfalso;linarith only[q0,q5]
    ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,o7,av,ez,ezr,erz,q1,q2,q9]
   ·rcases h.zeros60 with ⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9,j8,j1⟩|⟨q5,q9,j8,j1⟩|⟨q5,q9,j8,j1⟩|⟨q5,q9,j8,j1⟩|⟨q5,q9,j8,j1⟩
    ·rcases h.cash67 with q3|⟨q3,j4⟩
     ·exfalso;linarith only[q5,q3]
     ·linarith only[t3,t4,t8,t1,t6,w3,w1,ez,ezr,erz,az,hz.hw,q1,q2,q0,j4]
    ·linarith only[t3,t4,t8,t5,w3,w1,w0,o5,un,uv,ez,ezr,q1,q2,q0,q9]
    ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
     ·exfalso;linarith only[q5,q3]
     ·exfalso;linarith only[q9,q3]
     ·linarith only[t3,t4,t8,t1,t6,w3,w1,ut,ez,erz,q1,q2,q5,j8,j1,q3]
     ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,w0,ut,ez,erz,q1,q2,q5,q3]
     ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q5,j4]
     ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,ut,erz,q1,q2,q5,j8,q3]
     ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q5,q3]
     ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q5,q3]
    ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
     ·exfalso;linarith only[q5,q3]
     ·exfalso;linarith only[q9,q3]
     ·linarith only[t3,t4,t8,t5,t1,t6,w3,w1,o5,un,ezr,hz.hw,q1,q2,j1,q3]
     ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,w0,ut,ez,erz,q1,q2,q5,q3]
     ·linarith only[t3,t4,t8,o9,t1,t2,w3,w1,w0,o5,un,ezr,erz,q1,q2,q3]
     ·linarith only[t3,t4,t8,o9,t1,t2,w3,w1,o5,un,ezr,erz,q1,q2,j1,q3]
     ·linarith only[t3,t4,t8,o9,t1,t2,w3,w1,w0,o5,un,ezr,erz,q1,q2,q3]
     ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q5,q3]
    ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,ut,ez,erz,q1,q2,q5,j8,j1]
    ·rcases h.vCases with q3|⟨q3,j4,f6,f1,g3,g4⟩
     ·rcases h.alignedZero73 q5 q9 with ⟨q4,alignedPay⟩|⟨⟨q4,j5⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
      ·rcases alignedPay with q6|q6
       ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,ut,erz,q1,q2,q5,j1,q4,q6]
       ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q5,q6]
      ·rcases alignedPay with q6|⟨q6,f4⟩
       ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,erz,q1,q2,q5,q3,q4,j5,q6]
       ·linarith only[t3,t4,t8,t6,w3,w1,w0,ut,ez,erz,q1,q2,q5,q3,q6,f4]
      ·linarith only[t3,t4,t8,t6,w3,w1,ut,ez,erz,hz.hw,q1,q2,q5,j1,q3,q4]
      ·rcases alignedPay with q6|q6
       ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,erz,q1,q2,q5,j1,q3,q4,q6]
       ·linarith only[t3,t4,t8,t6,w3,w1,w0,ut,ez,erz,hz.hw,q1,q2,q5,q3,q6]
      ·rcases alignedPay with q6|q6
       ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,erz,q1,q2,q5,j1,q3,q4,q6]
       ·linarith only[t3,t4,t8,t6,w3,w1,w0,ut,ez,erz,hz.hw,q1,q2,q5,q3,q6]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      linarith only[t3,t4,t8,t5,w3,w1,o5,q1,q2,q0,j1,q3,j4,g4,ve,vr]
    ·rcases h.alignedZero73 q5 q9 with ⟨q3,alignedPay⟩|⟨⟨q3,j4⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
     ·rcases alignedPay with q4|q4
      ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,ezr,erz,q1,q2,q5,j1,q3,q4]
      ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q5,q4]
     ·rcases alignedPay with q4|⟨q4,j5⟩
      ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,ezr,erz,q1,q2,q5,j1,j4,q4]
      ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,w0,ut,erz,hz.hw,q1,q2,q5,j5]
     ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,ut,erz,hz.hw,q1,q2,q5,j1,q3]
     ·rcases alignedPay with q4|q4
      ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,ezr,erz,q1,q2,q5,j1,q3,q4]
      ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,w0,ut,erz,hz.hw,q1,q2,q5,q4]
     ·rcases alignedPay with q4|q4
      ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,ezr,erz,q1,q2,q5,j1,q3,q4]
      ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,w0,ut,erz,hz.hw,q1,q2,q5,q4]
  ·linarith only[t3,t4,t8,o9,t1,t2,t6,h.q.ha,w3,o7,rb,ezr,erz,q1,q2,j0]
  ·rcases h.noGPay with q0|⟨q0,j2⟩|q0
   ·exfalso;linarith only[o9,t1,t2,h.b0,h.so,az,hz.hw,q1,q0]
   ·rcases h.cash67 with q5|⟨q5,q9⟩
    ·exfalso;linarith only[q0,q5]
    ·linarith only[t3,t4,t8,t1,t6,h.q.ha,w3,w1,o7,ez,ezr,erz,hz.hw,q1,q2,q9]
   ·linarith only[t3,t4,t8,o9,t1,w3,w1,o5,ut,av,ez,ezr,erz,q1,q2,q0]
  ·linarith only[t3,t4,h.q.he.2,t5,w3,w1,o8,ut,uk,ez,kz,kwz,q1,q2,j0]
  ·linarith only[t3,t4,t8,h.q.he.2,t5,w3,o8,ut,uk,ez,kz,kwz,q1,q2,j0]
  ·linarith only[t3,t4,t8,t5,w3,h.so,w1,o8,ut,uk,ez,kz,kwz,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have t5:=h.q.hi;have t8:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,t8,t5,h.bi,h.so,h.cz,o8,o5,ut,uv,uk,cm,hg,ie,q2,q0]
   ·linarith only[h.q.hL,t8,h.q.he.1,t5,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,o8,o5,av,cm,hg,q1,q2,q0]
  ·linarith only[h.q.hL,t8,t5,h.bi,h.so,h.cz,o8,um,ut,uv,cm,hg,ie,gr,q2,j0]
  ·rcases hf with q0|q0
   ·linarith only[t8,t5,h.bi,h.so,h.cz,o8,um,ut,uv,cm,hg,ie,q1,q2,j0,q0]
   ·linarith only[t8,h.q.he.1,t5,h.q.ha,h.bi,h.cz,o8,o5,av,cm,hg,ie,ef,q1,q2,j0,q0]
  ·linarith only[h.q.hL,t8,t5,h.q.hv.2,h.bi,h.cz,o5,h.pay.floor,uv,av,cm,ie,gr,her,hw,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t1:=h.q.hv.1;have t3:=h.q.hc;have t5:=h.q.hi;have w1:=h.cz;have w3:=h.bi;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t3,o9,t5,t1,h.q.ha,w3,w6,w1,o8,o5,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[t3,o9,w3,w6,w1,o8,um,ut,uv,hg,ie,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t3,o9,t5,t1,h.q.ha,w3,w6,w1,o8,o5,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t3,o9,w3,w6,w1,o8,um,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t3,o9,t5,t1,h.q.ha,w3,w6,w1,o8,o5,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t3,o9,w3,w6,w1,o8,um,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith only[t3,o9,t5,h.q.hs,w3,w1,o8,o5,uk,ur,hs,rv,q7,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o9,t5,t1,h.q.ha,w3,w6,w1,o8,o5,av,cm,hk,hL,hX,xmu,q7,y,q0]
   ·linarith only[o9,t5,w3,w6,w1,o8,o5,ur,cm,ie,hs,rv,lmu,xmu,q7,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have o9:=h.q.he.1;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t7:=h.q.ha;have t8:=h.q.hX;have w1:=h.cz;have w3:=h.bi;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,j9⟩|⟨q7,j9⟩|⟨q7,j9⟩
  ·specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t1,t2,t7,w4,w6,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t1,t2,t7,w4,w6,hg,hw,high.eq,wax0]
   ·linarith only[t3,t8,t1,t7,w4,w6,w1,o8,o5,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t3,t4,t8,o9,t5,t1,t7,w3,w6,w1,o8,o5,av,hg,high.eq,wax0,wax1]
   ·rcases splitGap53 h.q.hp (by decide) (102) with q0|q0
    ·rcases step53 r (204) with q5|q5
     ·exfalso;linarith only[t1,t2,t7,w4,w6,hg,high.eq,wax0,q5]
     ·rcases h.uCases with q3|⟨q3,j4,f6,f1,g3⟩
      ·linarith only[t3,t5,w4,w1,o8,o5,yn,ya,hg,la,high.eq,wax0,wax1,wax2,wax3,q0,q5,q3]
      ·exfalso;linarith only[t0,t1,t2,w4,w6,hg,high.eq,wax0,q0,f6]
    ·rcases h.uCases with q5|⟨q5,q9,j8,j1,g2⟩
     ·linarith only[t3,o9,t5,w3,w6,w1,o8,o5,ie,q7,wax0,wax1,wax2,wax3,q0,q5]
     ·linarith only[t3,o9,t5,t1,w3,w6,w1,o8,um,hg,high.eq,wax0,wax1,wax2,wax3,q9,j8]
   ·rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
    ·rcases step53 k (165) with q5|q5
     ·exfalso;linarith only[t1,t2,t7,w4,w6,hg,high.eq,wax0,q5]
     ·linarith only[t3,t4,t1,t7,w4,w1,o8,o5,av,hg,la,high.eq,wax0,wax1,wax2,q0,q5]
    ·rcases h.uCases with q5|⟨q5,q9,j8,j1,g2⟩
     ·rcases h.highCash64 high with ⟨q3,j4⟩|q3|⟨q3,j4,f6,f1⟩|⟨q3,j4,f6,f1⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·exfalso;linarith only[q5,q3,q4]
       ·rcases step53 k (166) with q6|q6
        ·linarith only[t3,t4,t1,w4,w6,w1,o8,ie,q7,wax0,wax1,wax2,q0,q5,q4,q6]
        ·linarith only[t3,t4,t5,w3,w6,w1,o8,ie,q7,wax0,wax1,wax2,q0,q5,q4,q6]
      ·linarith only[t3,t4,o9,t5,w3,w1,o8,o5,ie,high.eq,q7,wax0,wax1,wax2,q0,q5,q3]
      ·linarith only[t3,t4,o9,t5,t1,w3,w6,w1,o8,o5,hg,high.eq,wax0,wax1,wax2,q5,j4]
      ·linarith only[t3,t4,t0,t1,w4,w6,w1,o5,o7,hg,ie,high.eq,wax0,wax1,wax2,q5,f6]
     ·linarith only[t3,t4,o9,t5,t1,w3,w6,w1,o8,um,hg,high.eq,wax0,wax1,wax2,q9,j8]
   ·rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3,f9⟩|⟨q0,j2,j7,j3,f9⟩
    ·linarith only[t3,t8,o9,t7,w3,w1,o7,av,ie,lm,high.eq,high.w2,q7,wax0,wax1,wax2,j2]
    ·linarith only[t3,t8,o9,t1,w3,w1,ut,ie,high.eq,high.w2,q7,wax0,wax1,wax2,q0,j2,j3]
    ·linarith only[t3,t8,t5,w3,w1,ut,ie,lm,high.eq,high.w2,high.w5,q7,wax0,wax1,wax2,q0,j3]
    ·linarith only[t3,t8,o9,t1,w3,w1,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q0,j2,j3]
    ·linarith only[t3,t8,o9,t1,w3,w1,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q0,j2,j3]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3,f9⟩|⟨q0,j2,j7,j3,f9⟩
     ·rcases h.cash67 with q5|⟨q5,q9⟩
      ·exfalso;linarith only[q0,q5]
      ·rcases splitGap53 h.q.hp (by decide) (85) with q3|q3
       ·rcases splitGap53 h.modT (by decide) (215) with q4|q4
        ·rcases step53 r (170) with q6|q6
         ·exfalso;linarith only[t1,t2,t7,hg,ie,lm,q6]
         ·rcases h.vCases with q8|⟨q8,g0,y9,o0,y2,o1⟩
          ·rcases h.uCases with j6|⟨j6,y3,y4,o2,o3⟩
           ·rcases step53 k (277) with f0|f0
            ·rcases step53 b (0) with f2|f2
             ·linarith only[t3,t4,t8,w1,lm,high.eq,q7,wax0,wax1,q9,q3,q4,q6,q8,j6,f0,f2]
             ·linarith only[t3,t4,t8,w3,w1,lm,high.eq,q7,wax0,wax1,q9,q3,q4,q6,q8,j6,f2]
            ·linarith only[t3,t4,t8,t5,t7,w3,w1,q7,wax1,eq7,q9,q3,q4,q6,q8,j6,f0]
           ·exfalso;linarith only[t0,t1,t2,hg,lm,q3,y4]
          ·exfalso;linarith only[q0,y2]
        ·rcases step53 r (170) with q6|q6
         ·exfalso;linarith only[t1,t2,t7,hg,ie,lm,q6]
         ·rcases h.vCases with q8|⟨q8,g0,y9,o0,y2,o1⟩
          ·rcases h.uCases with j6|⟨j6,y3,y4,o2,o3⟩
           ·rcases step53 T (867) with f0|f0
            ·rcases splitGap53 h.modT (by decide) (216) with f2|f2
             ·rcases step53 p (798) with g1|g1
              ·rcases step53 b (0) with f5|f5
               ·linarith only[t3,t4,t8,w1,lm,high.eq,q7,wax0,wax1,q9,q3,q6,q8,j6,f2,g1,f5]
               ·rcases step53 p (795) with g9|g9
                ·exfalso;linarith only[t1,un,ie,lm,high.eq,q7,wax0,q9,q3,q6,f2,g9]
                ·rcases step53 k (276) with y5|y5
                 ·exfalso;linarith only[t1,t2,ie,lm,high.eq,q7,wax0,y5]
                 ·exfalso;linarith only[t0,w3,un,high.eq,q7,eq7,q9,q3,f2,g1,f5,y5]
              ·rcases step53 b (0) with f5|f5
               ·linarith only[t3,t4,t8,w1,o7,lm,high.eq,q7,wax0,wax1,q3,q4,q6,q8,j6,g1,f5]
               ·rcases step53 k (276) with g9|g9
                ·exfalso;linarith only[t1,t2,ie,lm,high.eq,q7,wax0,g9]
                ·linarith only[t3,t4,t8,w3,w1,high.eq,q7,wax1,eq7,q9,q3,q6,q8,j6,f2,f5,g9]
             ·exfalso;linarith only[un,f0,f2]
            ·rcases step53 k (276) with f2|f2
             ·exfalso;linarith only[t1,t2,ie,lm,high.eq,q7,wax0,f2]
             ·rcases step53 p (795) with g1|g1
              ·rcases step53 b (0) with f5|f5
               ·linarith only[t3,t4,t8,w1,o7,high.eq,q7,wax1,eq7,q3,q6,q8,j6,f0,f2,g1,f5]
               ·linarith only[t3,t4,t8,w3,w1,o7,high.eq,q7,wax1,eq7,q9,q3,q6,q8,j6,f2,f5]
              ·rcases step53 b (0) with f5|f5
               ·linarith only[t3,t4,t8,w1,o7,lm,high.eq,q7,wax0,wax1,q3,q6,q8,j6,f0,g1,f5]
               ·linarith only[t3,t4,t8,w3,w1,high.eq,q7,wax1,eq7,q9,q3,q6,q8,j6,f2,g1,f5]
           ·exfalso;linarith only[t0,t1,t2,hg,lm,q3,y4]
          ·exfalso;linarith only[un,q4,y2]
       ·rcases h.vCases with q4|⟨q4,j5,f3,f7,g7,y0⟩
        ·rcases h.uCases with q6|⟨q6,f4,y1,y6,y8⟩
         ·rcases step53 p (816) with q8|q8
          ·rcases step53 T (852) with j6|j6
           ·rcases step53 k (277) with f0|f0
            ·exfalso;linarith only[t1,un,ie,lm,high.eq,high.w5,q7,wax0,q9,q8,j6,f0]
            ·linarith only[t3,t4,t8,w3,w1,o7,ie,high.eq,q7,wax1,eq7,q9,q4,q6,q8,j6,f0]
           ·rcases step53 k (277) with f0|f0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with f2|f2
             ·exfalso;linarith only[t1,ay,ie,lm,high.eq,q7,wax0,q3,f0,f2]
             ·rcases splitGap53 h.modT (by decide) (214) with g1|g1
              ·rcases step53 r (172) with f5|f5
               ·exfalso;linarith only[t1,ya,hg,ie,lm,q3,f2,f5]
               ·linarith only[t3,t4,t8,t1,w3,w1,ie,high.eq,high.w5,q7,wax0,wax1,q9,q6,f0,g1,f5]
              ·rcases step53 r (172) with f5|f5
               ·exfalso;linarith only[t1,ya,hg,ie,lm,q3,f2,f5]
               ·linarith only[t3,t4,t8,t1,w3,w1,o7,ie,high.eq,high.w5,q7,wax0,wax1,q9,q6,f0,f5]
            ·linarith only[t3,t4,t8,w3,w1,o7,ie,high.eq,q7,wax1,eq7,q9,q3,q4,q6,q8,f0]
          ·rcases step53 k (277) with j6|j6
           ·linarith only[t3,t4,t8,t1,w3,w1,ie,high.eq,high.w5,q7,wax0,wax1,q9,q3,q6,q8,j6]
           ·linarith only[t3,t4,t8,o9,t5,w3,w1,o7,high.eq,q7,wax1,eq7,q9,q3,q4,q6,j6]
         ·rcases step53 k (277) with q8|q8
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j6|j6
           ·exfalso;linarith only[t1,ay,ie,lm,high.eq,q7,wax0,q3,q8,j6]
           ·rcases step53 r (172) with f0|f0
            ·exfalso;linarith only[t1,ya,hg,ie,lm,q3,j6,f0]
            ·rcases step53 e (0) with f2|f2
             ·exfalso;linarith only[t1,ie,high.w5,q7,wax0,q8,f0,f2]
             ·linarith only[t3,t4,t8,t2,w3,w1,o7,um,high.eq,high.w5,q7,wax0,wax1,q9,q4,f0,f2]
          ·rcases step53 r (172) with j6|j6
           ·exfalso;linarith only[hg,high.eq,eq7,y1,q8,j6]
           ·linarith only[t3,t4,t8,o9,t5,w3,w1,o7,um,high.eq,q7,wax1,eq7,q9,q4,q8,j6]
        ·exfalso;linarith only[q0,g7]
     ·rcases splitGap53 h.q.hp (by decide) (85) with q5|q5
      ·rcases step53 r (170) with q3|q3
       ·exfalso;linarith only[t1,t2,t7,hg,lm,high.eq,j2,q3]
       ·rcases h.vCases with q4|⟨q4,j5,f3,f7,g7,y0⟩
        ·linarith only[t3,t4,t8,w3,w1,ut,high.eq,q7,wax0,wax1,q0,j2,j7,j3,q5,q3,q4]
        ·exfalso;linarith only[t0,t2,hg,high.eq,high.w2,q5,q4,j5]
      ·linarith only[t3,t4,t8,t5,w3,w1,ut,ie,high.eq,q7,wax0,wax1,q0,j2,j7,j3,q5]
     ·rcases h.vCases with q5|⟨q5,q9,j8,j1,g2,g8⟩
      ·rcases step53 b (0) with q3|q3
       ·rcases step53 k (277) with q4|q4
        ·exfalso;linarith only[t0,lm,high.eq,q7,wax0,j2,q5,q4]
        ·linarith only[t3,t4,t8,t5,t7,w1,ut,high.eq,q7,wax1,eq7,q0,j7,j3,q5,q3,q4]
       ·exfalso;linarith only[t0,w3,j2,q5,q3]
      ·exfalso;linarith only[t0,t5,high.w2,j7,q5,q9]
     ·linarith only[t3,t4,t8,o9,t1,w3,w1,ut,ie,lm,high.eq,q7,wax0,wax1,q0,j2,j3]
     ·linarith only[t3,t4,t8,o9,t1,w3,w1,ut,ie,lm,high.eq,q7,wax0,wax1,q0,j2,j3]
    ·linarith only[t3,t4,t8,o9,t7,w3,w1,o5,o7,av,ie,lm,high.eq,high.w2,q7,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q7 with q0|⟨q0,j2⟩|q0
   ·linarith only[t4,t8,o9,t5,t1,t7,w3,w6,w1,o8,o5,av,high.eq,q7,j9,y,q0]
   ·linarith only[t8,o9,t5,t1,t7,w3,w6,w1,o8,o5,av,high.eq,q7,j9,y,q0,j2]
   ·linarith only[t4,t8,o9,t7,w3,w1,o5,o7,av,ie,lm,high.eq,high.w2,q7,j9,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q7 with q0|⟨q0,j2,j7⟩|q0
   ·linarith only[t4,t8,o9,t5,t1,t7,w3,w6,w1,o8,o5,av,high.eq,q7,j9,y,q0]
   ·linarith only[o9,t5,t7,w3,w6,w1,o8,o5,av,lm,high.eq,high.w2,q7,j9,y,j2,j7]
   ·linarith only[t4,t8,o9,t7,w3,w1,o5,o7,av,ie,lm,high.eq,high.w2,q7,j9,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t4,t8,o9,t5,t1,t7,w3,w6,w1,o8,o5,av,cm,high.eq,high.w2,j9,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashA64x68pbe0077f64c:Rules53 .a 64 ⟨291864385,186452201,-289107809,85726490,151202451,-236912941,471332,0,75120652,172711449,4926981,14187282,-140864409,37053641,8947800,4148452,6175590⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have o9:=h.q.he.1;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t6:=h.q.hr;have t8:=h.q.hX;have w0:=h.limit;have w1:=h.cz;have w3:=h.bi;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q1,q2,j0,f8⟩|⟨q1,q2,j0,f8,g5⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·linarith only[t3,t5,t1,w3,w1,o8,o5,un,ezr,erz,kz,q1,q2,j0,f8]
  ·linarith only[t3,t5,t1,w3,o8,o5,un,ezr,erz,kz,q1,q2,j0,f8,g5]
  ·rcases h.fix with q0|⟨q0,j2,j7⟩
   ·rcases h.noGPay with q5|⟨q5,q9⟩|q5
    ·linarith only[t3,t4,t8,o9,t1,w3,w1,o8,ut,ez,erz,az,q1,q2,q0,q5]
    ·exfalso;linarith only[q0,q5]
    ·rcases h.zeros60 with ⟨q3,j4⟩|⟨q3,j4⟩|⟨q3,j4,f6,f1⟩|⟨q3,j4,f6,f1⟩|⟨q3,j4,f6,f1⟩|⟨q3,j4,f6,f1⟩|⟨q3,j4,f6,f1⟩
     ·exfalso;linarith only[q0,q3]
     ·linarith only[t3,t4,t8,t0,t1,w3,w1,w0,o5,un,ez,ezr,q1,q2,q5,j4]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·exfalso;linarith only[q0,q4]
      ·exfalso;linarith only[j4,q4]
      ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,ut,ez,erz,q1,q2,q0,f1,q4]
      ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q4]
      ·linarith only[t3,t4,t8,o9,t1,w3,w1,w0,o5,un,ez,ezr,erz,q1,q2,j5]
      ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,ut,ez,erz,q1,q2,q0,f6,q4]
      ·linarith only[t3,t4,t8,o9,t1,w3,w1,w0,o5,un,ez,ezr,erz,q1,q2,q4]
      ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,w0,ut,ez,erz,q1,q2,q0,q4]
     ·rcases h.zero66 with q4|q4|q4|q4
      ·exfalso;linarith only[q0,q4]
      ·exfalso;linarith only[j4,q4]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f4⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[j4,q6]
       ·linarith only[t3,t4,t8,t5,t6,w3,w1,o5,un,ezr,hz.hw,q1,q2,f1,q4,q6]
       ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q6]
       ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q4,f4]
       ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,ut,erz,q1,q2,q0,f1,q4,q6]
       ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q4,q6]
       ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q4,q6]
      ·linarith only[t3,t4,t8,t0,t5,w3,w1,o5,un,ue,ezr,erz,q1,q2,f1,q4]
     ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,ut,ez,erz,q1,q2,q0,f6,f1]
     ·rcases h.neg hz with q4|⟨q4,j5⟩
      ·rcases h.vCases with q6|⟨q6,f4,y1,y6,y8,o4⟩
       ·rcases h.alignedZero73 q3 j4 with ⟨q8,alignedPay⟩|⟨⟨q8,g0⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
        ·rcases alignedPay with j6|j6
         ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,hz.hw,q1,q2,q0,f1,q6,q8,j6]
         ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,j6]
        ·rcases alignedPay with j6|⟨j6,y3⟩
         ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,hz.hw,q1,q2,q0,f1,q6,g0,j6]
         ·linarith only[t3,t4,t8,o9,t1,w3,w1,w0,re,ut,ez,erz,q1,q2,q0,y3]
        ·linarith only[t3,t4,t8,o9,t1,w3,w1,re,ut,ez,erz,q1,q2,q0,f1,q8]
        ·rcases alignedPay with j6|j6
         ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,hz.hw,q1,q2,q0,f1,q6,q8,j6]
         ·linarith only[t3,t4,t8,o9,t1,w3,w1,w0,re,ut,ez,erz,q1,q2,q0,j6]
        ·rcases alignedPay with j6|j6
         ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,hz.hw,q1,q2,q0,f1,q6,q8,j6]
         ·linarith only[t3,t4,t8,o9,t1,w3,w1,w0,re,ut,ez,erz,q1,q2,q0,j6]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        linarith only[t3,t4,t8,t5,w3,w1,o5,q1,q2,f1,q4,q6,f4,o4,ve,vr]
      ·rcases h.zero67 with q6|q6|q6|⟨q6,f4⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[j4,q6]
       ·linarith only[t3,t4,t8,o9,t5,t6,w3,w1,w0,o5,un,ezr,q1,q2,q4,q6]
       ·linarith only[t3,t4,t8,t5,t1,t6,w3,w1,w0,o5,un,ezr,q1,q2,q4,f4]
       ·linarith only[t3,t4,t8,o9,t5,t6,h.q.ha,w3,w1,o5,un,ezr,q1,q2,q4,q6]
       ·linarith only[t3,t4,t8,t5,t1,t6,w3,w1,w0,o5,un,ezr,q1,q2,q4,q6]
       ·linarith only[t3,t4,t8,t5,t1,t6,w3,w1,w0,o5,un,ezr,q1,q2,q4,q6]
     ·rcases h.alignedZero73 q3 j4 with ⟨q4,alignedPay⟩|⟨⟨q4,j5⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
      ·rcases alignedPay with q6|q6
       ·linarith only[t3,t4,t8,o9,t6,w3,w1,o5,un,ezr,hz.hw,q1,q2,f1,q4,q6]
       ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q6]
      ·rcases alignedPay with q6|⟨q6,f4⟩
       ·linarith only[t3,t4,t8,t1,t6,w3,w1,o5,un,ezr,hz.hw,q1,q2,f1,j5,q6]
       ·linarith only[t3,t4,t8,o9,t1,w3,w1,w0,o5,un,ez,ezr,erz,q1,q2,f4]
      ·linarith only[t3,t4,t8,o9,t1,w3,w1,o5,un,ez,ezr,erz,q1,q2,f1,q4]
      ·rcases alignedPay with q6|q6
       ·linarith only[t3,t4,t8,t1,t6,w3,w1,o5,un,ezr,hz.hw,q1,q2,f1,q4,q6]
       ·linarith only[t3,t4,t8,o9,t1,w3,w1,w0,o5,un,ez,ezr,erz,q1,q2,q6]
      ·rcases alignedPay with q6|q6
       ·linarith only[t3,t4,t8,t1,t6,w3,w1,o5,un,ezr,hz.hw,q1,q2,f1,q4,q6]
       ·linarith only[t3,t4,t8,o9,t1,w3,w1,w0,o5,un,ez,ezr,erz,q1,q2,q6]
   ·rcases h.cash67 with q5|⟨q5,q9⟩
    ·exfalso;linarith only[q0,q5]
    ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,o7,av,ezr,erz,q1,q2,q9]
  ·linarith only[t3,t4,t8,o9,t1,t2,t6,h.q.ha,w3,o7,rb,ezr,erz,q1,q2,j0]
  ·linarith only[t3,t4,t8,o9,t1,t6,h.q.ha,w3,w1,o7,rb,ez,ezr,erz,q1,q2]
  ·rcases h.vCases with q0|⟨q0,j2,j7,j3,f9,g6⟩
   ·rcases h.fix with q5|⟨q5,q9,j8⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with q3|q3
     ·exfalso;linarith only[t1,ez,kwz,q1,q3]
     ·rcases h.zeros60 with ⟨q4,j5⟩|⟨q4,j5⟩|⟨q4,j5,f3,f7⟩|⟨q4,j5,f3,f7⟩|⟨q4,j5,f3,f7⟩|⟨q4,j5,f3,f7⟩|⟨q4,j5,f3,f7⟩
      ·exfalso;linarith only[q5,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
       ·rcases step53 r (16) with q8|q8
        ·linarith only[t3,t4,t5,w3,w6,w1,o8,ut,q1,q2,j0,q0,q5,q3,q8]
        ·linarith only[t3,t4,t0,t5,w3,w1,o8,ut,ay,q1,q2,j0,q0,q5,j5,q6,q8]
       ·rcases step53 w (0) with q8|q8
        ·linarith only[t3,t4,t5,h.q.hK,w3,w1,o8,ut,q1,q2,j0,q0,q5,q3,q8]
        ·linarith only[t3,t4,t0,t1,h.b0,w6,w1,o8,ut,ez,q1,q2,j0,q5,q8]
      ·linarith only[t3,t4,t0,t5,w3,w6,w1,o8,ut,q1,q2,j0,q0,q5,j5,f3]
      ·linarith only[t3,t4,t0,t5,w3,w6,w1,ut,q1,q2,j0,q0,q5,j5,f3,f7]
      ·linarith only[t3,t4,t0,t5,w3,w6,w1,o8,ut,q1,q2,j0,q0,q5,j5,f3]
      ·linarith only[t3,t4,t0,w3,w6,w1,ut,ez,q1,q2,j0,q0,q5,j5,f3,f7]
      ·linarith only[t3,t4,t0,w3,w6,w1,ut,ez,q1,q2,j0,q0,q5,j5,f3,f7]
    ·rcases h.uCases with q3|⟨q3,j4,f6,f1,g3⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with q4|q4
      ·exfalso;linarith only[t1,ez,kwz,q1,q4]
      ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
       ·exfalso;linarith only[q5,q3,q6]
       ·linarith only[t3,t4,t0,t5,w3,w6,w1,o8,q1,q2,j0,q0,q3,q4,q6]
     ·rcases h.cash67 with q4|⟨q4,j5⟩
      ·exfalso;linarith only[q5,q4]
      ·rcases splitGap53 h.q.hp (by decide) (7) with q6|q6
       ·exfalso;linarith only[t1,ez,kwz,q1,q6]
       ·rcases step53 T (10) with q8|q8
        ·linarith only[t3,t4,t0,t5,w3,w1,uk,q1,q2,j0,q0,q3,f6,j5,q6,q8]
        ·linarith only[t3,t4,t0,t5,w3,w1,o8,um,uk,q1,q2,j0,q0,q6,q8]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    rcases h.neg hz with q5|⟨q5,q9⟩
    ·linarith only[t3,t4,t5,w3,w1,o8,o5,q1,q2,j0,q0,j3,g6,ve,q5]
    ·linarith only[t3,t4,t5,w3,w1,o8,o5,kz,q1,q2,j0,q0,g6,ve,q9]
  ·linarith only[t3,t4,t8,t5,w3,o8,ut,uv,uk,ez,kz,kwz,q1,q2,j0]
  ·linarith only[t3,t4,t8,t5,w3,w1,o8,ut,uv,uk,ez,kz,kwz,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have t0:=h.q.he.2;have t4:=h.q.hL;have t5:=h.q.hi;have t8:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·rcases hf with q0|q0
   ·linarith only[t4,t8,t0,t5,h.q.hv.2,h.bi,h.cz,o8,o5,h.pay.floor,uv,av,uk,cm,hg,q2,q0]
   ·linarith only[t4,t8,t0,t5,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,o8,o5,av,cm,hg,q1,q2,q0]
  ·rcases hf with q0|q0
   ·linarith only[t4,t8,t0,h.q.hv.2,h.bi,h.so,h.cz,o8,o5,ut,uv,cm,hg,q1,j0,q0]
   ·linarith only[t4,t8,t0,t5,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,o8,o5,av,cm,hg,q2,j0,q0]
  ·linarith only[t8,t5,h.bi,h.so,h.cz,o8,o5,ut,uv,cm,ie,gr,her,q1,q2,j0]
  ·linarith only[t4,t8,t5,h.q.hv.2,h.bi,h.cz,o5,h.pay.floor,uv,av,cm,ie,gr,her,hw,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t5:=h.q.hi;have w1:=h.cz;have w3:=h.bi;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t3,t0,t5,t1,h.q.ha,w3,w6,w1,o8,o5,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[t3,t0,t5,t2,w3,w6,w1,o8,ut,uv,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t3,t0,t5,t1,h.q.ha,w3,w6,w1,o8,o5,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t3,t0,t5,t2,w3,w6,w1,o8,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t3,t0,t5,t1,h.q.ha,w3,w6,w1,o8,o5,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t3,t0,t5,t2,w3,w6,w1,o8,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,j2,j7,j3,f9,g6⟩
    ·linarith only[t3,t5,h.q.hr,w3,w1,o8,o5,uk,ur,ue,hk,q7,wax0,wax1,wax2,q0]
    ·have vr:=hv q0
     linarith only[t3,t0,t5,w3,w6,w1,o8,o5,hk,q7,wax0,wax1,wax2,q0,g6,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t0,t5,t1,h.q.ha,w3,w6,w1,o8,o5,av,ue,cm,hs,lmu,xmu,q7,y,q0]
   ·rcases nearDiv53 nuq with q5|⟨q5,q9⟩
    ·linarith only[t0,t5,t2,w3,w6,w1,o8,ut,uv,cm,hk,lmu,xmu,q7,y,q0,q5]
    ·rcases h.bucket hg with q3|⟨q3,j4⟩|⟨q3,j4⟩|⟨q3,j4⟩
     ·exfalso;linarith only[q7,q3]
     ·linarith only[t5,w3,w6,w1,o8,ut,uv,ur,ue,hk,rv,xmu,q7,y,q5,q9,j4]
     ·rcases h.vCases with q4|⟨q4,j5,f3,f7,g7,y0⟩
      ·linarith only[t5,h.q.hr,w3,w1,o8,o5,uk,ur,ue,hk,xmu,y,q5,q9,q3,j4,q4]
      ·have vr:=hv q4
       linarith only[t0,t5,w3,w6,w1,o8,o5,hk,xmu,y,q5,q9,q3,j4,q4,y0,vr]
     ·linarith only[t5,w3,w6,w1,o8,ut,uv,ur,ue,cm,hk,rv,xmu,y,q5,q9,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t8:=h.q.hX;have w1:=h.cz;have w3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,j9⟩|⟨q7,j9⟩|⟨q7,j9⟩
  ·specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t1,t2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t1,t2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[t3,t8,t1,h.b0,h.so,w1,o8,o5,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t3,t4,t8,t5,t1,h.b0,h.so,w1,o8,o5,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[t3,t5,t1,h.b0,h.so,w1,o8,o5,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[t3,t4,t5,t1,h.b0,h.so,w1,o8,o5,ut,av,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3,f9⟩|⟨q0,j2,j7,j3,f9⟩
    ·rcases h.cash67 with q5|⟨q5,q9⟩
     ·exfalso;linarith only[q0,q5]
     ·linarith only[t3,t8,t5,w3,w1,o7,uv,av,ie,lm,high.eq,high.w2,q7,wax0,wax1,wax2,q9]
    ·rcases splitGap53 h.q.hp (by decide) (20) with q5|q5
     ·exfalso;linarith only[t0,t1,t2,h.q.ha,hg,lm,q5]
     ·linarith only[t3,t8,w3,w1,ut,ie,high.eq,high.w2,q7,wax0,wax1,wax2,q0,j2,j7,j3,q5]
    ·rcases h.vCases with q5|⟨q5,q9,j8,j1,g2,g8⟩
     ·linarith only[t3,t8,t0,h.q.ha,w3,w1,ut,lm,high.eq,q7,wax0,wax1,wax2,q0,j2,j3,q5]
     ·exfalso;linarith only[t0,t5,high.w2,j7,q5,q9]
    ·linarith only[t3,t8,t1,t2,w3,w1,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q0,j2,j3]
    ·linarith only[t3,t8,t1,t2,w3,w1,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q0,j2,j3]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t3,t4,t8,t2,w3,w1,o5,o7,un,av,ie,lm,high.eq,high.w2,q7,wax0,wax1]
    ·linarith only[t3,t4,t8,t0,t1,t2,w3,w1,o7,ut,av,lm,high.eq,high.w2,q7,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t4,t8,t0,t5,w3,w1,o8,o5,ut,av,lm,la,high.eq,high.w2,q7,j9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t4,t8,t0,t5,w3,w1,o8,o5,ut,av,lm,la,high.eq,high.w2,q7,j9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t4,t8,t0,t5,w3,w1,o8,o5,ut,av,lm,la,high.eq,high.w2,q7,j9,y]
theorem cashA128x68pdd6a721d8c:Rules53 .a 128 ⟨343962956,255621738,-354081061,103463816,187146575,-290594391,0,0,87258919,354089061,5903619,17539234,-173526086,43413406,11471502,6370938,7235551⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have o9:=h.q.he.1;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t6:=h.q.hr;have t8:=h.q.hX;have w0:=h.limit;have w1:=h.cz;have w3:=h.bi;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q1,q2,j0,f8⟩|⟨q1,q2,j0,f8,g5⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·linarith only[t3,t5,w3,w6,w1,o8,o5,un,ue,ezr,erz,q1,q2,j0,f8]
  ·linarith only[t3,t5,w3,w6,o8,o5,un,ue,ezr,erz,q1,q2,j0,f8,g5]
  ·rcases h.fix with q0|⟨q0,j2,j7⟩
   ·rcases h.zeros60 with ⟨q5,q9⟩|⟨q5,q9⟩|⟨q5,q9,j8,j1⟩|⟨q5,q9,j8,j1⟩|⟨q5,q9,j8,j1⟩|⟨q5,q9,j8,j1⟩|⟨q5,q9,j8,j1⟩
    ·exfalso;linarith only[q0,q5]
    ·linarith only[t3,t4,t8,t1,t2,w3,w1,w0,ut,rb,ez,ezr,q1,q2,q0,q9]
    ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j4⟩|q3|q3|q3
     ·exfalso;linarith only[q0,q3]
     ·exfalso;linarith only[q9,q3]
     ·linarith only[t3,t4,t8,t1,t6,w3,w1,ut,ez,erz,q1,q2,q0,j8,j1,q3]
     ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,w0,ut,ez,erz,q1,q2,q0,q3]
     ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,w0,ut,ezr,erz,q1,q2,q0,j4]
     ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,ut,erz,q1,q2,q0,j8,q3]
     ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,w0,re,ut,erz,q1,q2,q0,q3]
     ·linarith only[t3,t4,t8,o9,t1,t2,w3,w1,w0,o5,un,ezr,erz,q1,q2,q3]
    ·rcases h.zero66 with q3|q3|q3|q3
     ·exfalso;linarith only[q0,q3]
     ·exfalso;linarith only[q9,q3]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·exfalso;linarith only[q0,q4]
      ·exfalso;linarith only[q9,q4]
      ·rcases h.zero67 with q6|q6|q6|⟨q6,f4⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[q9,q6]
       ·linarith only[t3,t4,t8,o9,t6,w3,w1,ut,erz,hz.hw,q1,q2,q0,j1,q4,q6]
       ·linarith only[t3,t4,t8,t6,w3,w1,ut,ezr,erz,q1,q2,q0,j1,q3,q4,f4]
       ·linarith only[t3,t4,t8,t6,w3,w1,ut,ezr,erz,q1,q2,q0,j1,q3,q4,q6]
       ·linarith only[t3,t4,t8,t6,w3,w1,ut,ezr,erz,q1,q2,q0,j1,q3,q4,q6]
       ·linarith only[t3,t4,t8,t6,w3,w1,ut,ezr,erz,q1,q2,q0,j1,q3,q4,q6]
      ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q4]
      ·linarith only[t3,t4,t8,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q3,q4,j5]
      ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,ut,erz,q1,q2,q0,j1,q3,q4]
      ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q3,q4]
      ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q3,q4]
     ·linarith only[t3,t4,t8,t0,t5,t1,w3,w1,o5,un,ezr,erz,q1,q2,j1,q3]
    ·linarith only[t3,t4,t8,t1,w3,w1,o5,ut,ez,ezr,erz,hz.hw,q1,q2,j8,j1]
    ·rcases h.noGPay with q3|⟨q3,j4⟩|q3
     ·exfalso;linarith only[o9,t1,t2,h.b0,w6,az,hz.hw,q1,q3]
     ·exfalso;linarith only[q0,q3]
     ·rcases h.alignedZero73 q5 q9 with ⟨q4,alignedPay⟩|⟨⟨q4,j5⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
      ·rcases alignedPay with q6|q6
       ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,ut,erz,q1,q2,q0,j1,q4,q6]
       ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,w0,ut,ez,erz,q1,q2,q0,q6]
      ·rcases alignedPay with q6|⟨q6,f4⟩
       ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,ezr,erz,q1,q2,q0,q4,j5,q6]
       ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,w0,ut,ez,erz,q1,q2,q0,f4]
      ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,ut,erz,hz.hw,q1,q2,q0,j1,q4]
      ·rcases alignedPay with q6|q6
       ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,ezr,erz,q1,q2,q0,j1,q4,q6]
       ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,w0,ut,ez,erz,q1,q2,q0,q6]
      ·rcases alignedPay with q6|q6
       ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,ezr,erz,q1,q2,q0,j1,q4,q6]
       ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,w0,ut,ez,erz,q1,q2,q0,q6]
    ·rcases h.noGPay with q3|⟨q3,j4⟩|q3
     ·exfalso;linarith only[o9,t1,t2,h.b0,w6,az,hz.hw,q1,q3]
     ·exfalso;linarith only[q0,q3]
     ·rcases h.alignedZero73 q5 q9 with ⟨q4,alignedPay⟩|⟨⟨q4,j5⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
      ·rcases alignedPay with q6|q6
       ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,ut,erz,q1,q2,q0,j1,q4,q6]
       ·linarith only[t3,t4,t8,o9,t1,t2,t6,w3,w1,w0,ut,erz,q1,q2,q0,q6]
      ·rcases alignedPay with q6|⟨q6,f4⟩
       ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,ezr,erz,q1,q2,q0,j1,j5,q6]
       ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,w0,ut,ez,erz,q1,q2,q0,f4]
      ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,ut,erz,hz.hw,q1,q2,q0,j1,q4]
      ·rcases alignedPay with q6|q6
       ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,ezr,erz,q1,q2,q0,j1,q4,q6]
       ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,w0,ut,ez,erz,q1,q2,q0,q6]
      ·rcases alignedPay with q6|q6
       ·linarith only[t3,t4,t8,t6,w3,w1,re,ut,ezr,erz,q1,q2,q0,j1,q4,q6]
       ·linarith only[t3,t4,t8,t1,t2,t6,w3,w1,w0,ut,ez,erz,q1,q2,q0,q6]
   ·rcases h.cash67 with q5|⟨q5,q9⟩
    ·exfalso;linarith only[q0,q5]
    ·linarith only[t3,t4,t8,o9,t1,t6,w3,w1,o7,av,ur,ezr,erz,q1,q2,q9]
  ·linarith only[t3,t4,t8,t1,t2,w3,o7,re,rb,ez,ezr,az,hz.hw,q1,q2,j0]
  ·linarith only[t3,t4,t8,t1,t2,w3,w1,o7,re,rb,ez,ezr,az,hz.hw,q1,q2]
  ·rcases h.vCases with q0|⟨q0,j2,j7,j3,f9,g6⟩
   ·rcases h.fix with q5|⟨q5,q9,j8⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q3|q3
     ·exfalso;linarith only[t1,ez,kwz,q1,q3]
     ·rcases h.zeros60 with ⟨q4,j5⟩|⟨q4,j5⟩|⟨q4,j5,f3,f7⟩|⟨q4,j5,f3,f7⟩|⟨q4,j5,f3,f7⟩|⟨q4,j5,f3,f7⟩|⟨q4,j5,f3,f7⟩
      ·exfalso;linarith only[q5,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
       ·rcases step53 w (0) with q8|q8
        ·linarith only[t3,t4,t5,w3,w1,o8,ut,kwz,q1,q2,j0,q0,q5,q3,q8]
        ·linarith only[t3,t4,t1,h.b0,w6,w1,o8,ut,ay,ez,q2,j0,q5,q3,j5,q6,q8]
       ·rcases step53 w (0) with q8|q8
        ·linarith only[t3,t4,t5,w3,w1,o8,ut,kwz,q1,q2,j0,q0,q5,q3,q8]
        ·linarith only[t3,t4,t0,t1,h.b0,w6,w1,o8,ut,ez,q1,q2,j0,q5,q8]
      ·linarith only[t3,t4,t0,w3,w6,w1,o7,ut,ez,q1,q2,j0,q0,q5,j5,f3]
      ·linarith only[t3,t4,t0,t5,w3,w6,w1,ut,q1,q2,j0,q0,q5,j5,f3,f7]
      ·linarith only[t3,t4,t0,w3,w6,w1,o7,ut,ez,q1,q2,j0,q0,q5,j5,f3]
      ·linarith only[t3,t4,t0,t5,w3,w6,w1,ut,q1,q2,j0,q0,q5,j5,f3,f7]
      ·linarith only[t3,t4,t0,t5,w3,w6,w1,ut,q1,q2,j0,q0,q5,j5,f3,f7]
    ·rcases h.cash67 with q3|⟨q3,j4⟩
     ·exfalso;linarith only[q5,q3]
     ·rcases h.uCases with q4|⟨q4,j5,f3,f7,g7⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with q6|q6
       ·exfalso;linarith only[t1,ez,kwz,q1,q6]
       ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
        ·exfalso;linarith only[q5,q4,q8]
        ·linarith only[t3,t4,t0,t5,w3,w6,w1,o8,q1,q2,j0,q0,q4,q6,q8]
      ·rcases splitGap53 h.q.hp (by decide) (15) with q6|q6
       ·exfalso;linarith only[t1,ez,kwz,q1,q6]
       ·rcases step53 T (10) with q8|q8
        ·linarith only[t3,t4,t0,t5,w3,w1,uk,q1,q2,j0,q0,j4,q4,f3,q6,q8]
        ·linarith only[t3,t4,t0,t5,w3,w1,o8,um,uk,q2,j0,q0,q6,q8]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    rcases h.neg hz with q5|⟨q5,q9⟩
    ·linarith only[t3,t4,t5,w3,w1,o8,o5,q1,q2,j0,q0,j3,g6,ve,q5]
    ·linarith only[t3,t4,t5,w3,w1,o8,o5,kz,q1,q2,j0,q0,g6,ve,q9]
  ·linarith only[t3,t4,t8,t5,w3,o8,ut,uv,uk,ez,kz,kwz,q1,q2,j0]
  ·linarith only[t3,t4,t8,t5,w3,w1,o8,ut,uv,uk,ez,kz,kwz,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have t4:=h.q.hL;have t8:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q1,q2⟩|⟨q1,q2,j0⟩|⟨q1,q2,j0⟩|⟨q1,q2⟩
  ·rcases hf with q0|q0
   ·linarith only[t4,t8,h.q.hi,h.bi,h.cz,o8,o5,un,uv,uk,cm,hg,ie,q2,q0]
   ·linarith only[t4,t8,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,o8,o5,av,cm,hg,q1,q2,q0]
  ·rcases hf with q0|q0
   ·linarith only[t4,t8,h.q.hi,h.bi,h.so,h.cz,o8,o5,ut,uv,cm,hg,ie,q1,j0,q0]
   ·linarith only[t4,t8,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,o8,o5,av,cm,hg,q2,j0,q0]
  ·linarith only[t8,h.b0,h.bi,h.so,h.cz,o8,ut,uv,cm,hg,ie,gr,her,q1,q2,j0]
  ·linarith only[t4,t8,h.q.he.2,h.b0,h.bi,h.cz,o5,h.pay.floor,uv,av,cm,ie,gr,her,hw,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o8:=h.pay.pos;have o9:=h.q.he.1;have t1:=h.q.hv.1;have t3:=h.q.hc;have t5:=h.q.hi;have w1:=h.cz;have w3:=h.bi;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t3,o9,t5,t1,h.q.ha,w3,w6,w1,o8,o5,av,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[t3,t5,w3,w6,w1,o8,o5,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t3,o9,t5,t1,h.q.ha,w3,w6,w1,o8,o5,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t3,t5,w3,w6,w1,o8,o5,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t3,o9,t5,t1,h.q.ha,w3,w6,w1,o8,o5,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t3,t5,w3,w6,w1,o8,o5,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith only[t3,o9,t5,h.q.hr,w3,w6,w1,o8,ut,ur,hk,rv,q7,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o9,t5,t1,h.q.ha,w3,w6,w1,o8,o5,av,ur,cm,hs,lmu,xmu,q7,y,q0]
   ·rcases nearDiv53 nuq with q5|⟨q5,q9⟩
    ·linarith only[t5,w3,w6,w1,o8,o5,ut,uv,cm,ie,hk,lmu,xmu,q7,y,q0,q5]
    ·rcases h.bucket hg with q3|⟨q3,j4⟩|⟨q3,j4⟩|⟨q3,j4⟩
     ·exfalso;linarith only[q7,q3]
     ·linarith only[o9,t5,h.q.hr,w3,w6,w1,o8,ut,ur,hk,rv,xmu,q7,y,q5,q9,j4]
     ·linarith only[o9,t5,h.q.hr,w3,w6,w1,o8,ut,ur,hk,rv,xmu,y,q5,q9,q3,j4]
     ·linarith only[o9,t5,w3,w6,w1,o8,o5,ur,cm,hk,rv,xmu,y,q0,q5,q9,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pole.1;have o7:=h.pay.floor;have o8:=h.pay.pos;have o9:=h.q.he.1;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t8:=h.q.hX;have w1:=h.cz;have w3:=h.bi;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,j9⟩|⟨q7,j9⟩|⟨q7,j9⟩
  ·specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t1,t2,h.q.ha,w4,w6,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t1,t2,h.q.ha,w4,w6,hg,hw,high.eq,wax0]
   ·linarith only[t3,t8,t1,w4,w6,w1,o8,o5,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t3,t4,t8,o9,t5,t1,w4,w6,w1,o8,o5,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[t3,o9,t5,t1,w4,w6,w1,o8,o5,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with q0|q0
    ·linarith only[t3,t4,t1,w4,w1,o8,o5,un,av,hg,ie,la,high.eq,wax0,wax1,wax2,q0]
    ·rcases h.vCases with q5|⟨q5,q9,j8,j1,g2,g8⟩
     ·rcases h.uCases with q3|⟨q3,j4,f6,f1,g3⟩
      ·rcases step53 a (0) with q4|q4
       ·linarith only[t3,t4,o9,t5,w3,w1,o8,o5,high.eq,q7,wax0,wax1,wax2,q0,q5,q3,q4]
       ·rcases step53 k (83) with q6|q6
        ·linarith only[t3,t4,t1,w4,w6,w1,o8,o5,ie,q7,wax0,wax1,wax2,q0,q3,q6]
        ·linarith only[t3,t4,o9,t5,w3,w1,o8,o5,hg,high.eq,wax0,wax1,wax2,q5,q3,q4,q6]
      ·linarith only[t3,t4,o9,t5,w3,w6,w1,o8,um,hg,high.eq,wax0,wax1,wax2,q5,j4,f6]
     ·linarith only[t3,t4,t5,w3,w6,w1,o8,o5,hg,ie,high.eq,wax0,wax1,wax2,q5,q9,g8]
   ·rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3,f9⟩|⟨q0,j2,j7,j3,f9⟩
    ·rcases h.cash67 with q5|⟨q5,q9⟩
     ·exfalso;linarith only[q0,q5]
     ·linarith only[t3,t8,o9,t5,w3,w1,o7,av,ie,lm,high.eq,high.w2,q7,wax0,wax1,wax2,q9]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q5|q5
     ·rcases step53 p (373) with q3|q3
      ·exfalso;linarith only[h.q.he.2,t1,t2,high.eq,q7,wax0,j2,j3,q5,q3]
      ·linarith only[t3,t8,h.q.ha,w3,w1,ut,lm,high.eq,high.w2,q7,wax0,wax1,wax2,q0,j7,q5,q3]
     ·linarith only[t3,t8,t5,w3,w1,ut,ie,high.eq,q7,wax0,wax1,wax2,q0,j2,j7,j3,q5]
    ·rcases h.vCases with q5|⟨q5,q9,j8,j1,g2,g8⟩
     ·linarith only[t3,t8,h.q.he.2,h.q.ha,w3,w1,ut,lm,high.eq,q7,wax0,wax1,wax2,q0,j2,j3,q5]
     ·exfalso;linarith only[h.q.he.2,t5,high.w2,j7,q5,q9]
    ·linarith only[t3,t8,o9,t1,w3,w1,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q0,j2,j3]
    ·linarith only[t3,t8,o9,t1,w3,w1,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q0,j2,j3]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t3,t4,t8,t1,t2,w3,w1,o7,ut,av,ie,lm,high.eq,high.w2,q7,wax0,wax1]
    ·linarith only[t3,t4,t8,t1,t2,w3,w1,o7,ut,av,ie,lm,high.eq,high.w2,q7,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t4,t8,o9,t5,w4,w6,w1,o8,o5,av,lm,la,high.eq,high.w2,q7,j9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t4,t8,o9,t5,w4,w6,w1,o8,o5,av,lm,la,high.eq,high.w2,q7,j9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t4,t8,o9,t5,t1,w3,w6,w1,o8,o5,av,la,high.eq,high.w2,q7,j9,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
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
theorem cost702x151q3:Rules53 .p 1024 ⟨1615002398,1131579059,-1586520287,344122791,949960865,-1294067657,-316103236,0,89797542,5000,28973267,43346964,-458369276,3122079569,18450097,37043138,45574246⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pole.1;have o5:=h.pay.floor;have o6:=h.pay.pos;have o7:=h.q.he.1;have o9:=h.q.hv.1;have t0:=h.q.hv.2;have t1:=h.q.hc;have t2:=h.q.hL;have t3:=h.q.hi;have t4:=h.q.hr;have t6:=h.q.hX;have t8:=h.limit;have t9:=h.cz;have w0:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q1,j6,g3⟩|⟨q2,q1,j6,g3,g8⟩|⟨q2,q1⟩|⟨q2,q1,j6⟩|⟨q2,q1⟩|⟨q2,q1,j6⟩|⟨q2,q1,j6⟩|⟨q2,q1⟩
  ·linarith only[t1,t3,o9,w0,h.so,t9,o6,o3,re,ezr,erz,q2,q1,j6,g3]
  ·linarith only[t1,t3,o9,w0,h.so,o6,o3,re,ezr,erz,q2,q1,j6,g3,g8]
  ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
   ·exfalso;linarith only[o7,o9,t0,h.b0,h.so,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q3|⟨q3,q9⟩
    ·exfalso;linarith only[q0,q3]
    ·linarith only[t1,t2,t6,o9,t0,w0,t9,o5,re,av,ezr,erz,hz.hw,q2,q1,q9]
   ·rcases h.zeros60 with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,f2,j4⟩|⟨q3,q9,f2,j4⟩|⟨q3,q9,f2,j4⟩|⟨q3,q9,f2,j4⟩|⟨q3,q9,f2,j4⟩
    ·rcases h.cash67 with q5|⟨q5,j1⟩
     ·exfalso;linarith only[q3,q5]
     ·linarith only[t1,t2,t6,o9,t0,w0,t9,re,av,ezr,erz,hz.hw,q2,q1,q0,j1]
    ·linarith only[t1,t2,t6,h.q.he.2,t3,w0,t9,t8,o3,un,ez,ezr,q2,q1,q0,q9]
    ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j1⟩|q5|q5|q5
     ·exfalso;linarith only[q3,q5]
     ·exfalso;linarith only[q9,q5]
     ·linarith only[t1,t2,t6,o9,t4,w0,t9,ut,ez,erz,q2,q1,q3,f2,j4,q5]
     ·linarith only[t1,t2,t6,o7,o9,t4,w0,t9,t8,ut,ez,erz,q2,q1,q3,q5]
     ·linarith only[t1,t2,t6,o7,w0,t9,t8,o3,un,ez,ezr,erz,hz.hw,q2,q1,j1]
     ·linarith only[t1,t2,t6,o7,t4,w0,t9,ut,ez,erz,hz.hw,q2,q1,q3,f2,q5]
     ·linarith only[t1,t2,t6,o7,w0,t9,t8,o3,un,ez,ezr,erz,hz.hw,q2,q1,q5]
     ·linarith only[t1,t2,t6,o7,w0,t9,t8,o3,un,ez,ezr,erz,hz.hw,q2,q1,q5]
    ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j1⟩|q5|q5|q5
     ·exfalso;linarith only[q3,q5]
     ·exfalso;linarith only[q9,q5]
     ·linarith only[t1,t2,t6,t3,o9,t4,w0,t9,o3,un,ezr,erz,q2,q1,j4,q5]
     ·linarith only[t1,t2,t6,o7,o9,t4,w0,t9,t8,ut,ez,erz,q2,q1,q3,q5]
     ·linarith only[t1,t2,t6,o7,o9,t4,w0,t9,t8,ut,ez,erz,q2,q1,q3,j1]
     ·linarith only[t1,t2,t6,o7,o9,t0,w0,t9,o3,un,ezr,erz,q2,q1,j4,q5]
     ·linarith only[t1,t2,t6,o7,o9,t4,w0,t9,t8,ut,ez,erz,q2,q1,q3,q5]
     ·linarith only[t1,t2,t6,o7,o9,t4,w0,t9,t8,ut,ez,erz,q2,q1,q3,q5]
    ·linarith only[t1,t2,t6,o7,o9,t4,w0,t9,ut,ez,erz,q2,q1,q3,f2,j4]
    ·rcases h.vCases with q5|⟨q5,j1,f1,j7,g4,g0⟩
     ·rcases h.alignedZero73 q3 q9 with ⟨q4,alignedPay⟩|⟨⟨q4,j5⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
      ·rcases alignedPay with q6|q6
       ·linarith only[t1,t2,t6,o7,o9,t4,w0,t9,ut,erz,q2,q1,q3,j4,q4,q6]
       ·linarith only[t1,t2,t6,o7,o9,t0,t4,w0,t9,t8,ut,erz,q2,q1,q3,q6]
      ·rcases alignedPay with q6|⟨q6,f4⟩
       ·linarith only[t1,t2,t6,t4,w0,t9,re,ut,erz,q2,q1,q3,j4,q5,j5,q6]
       ·linarith only[t1,t2,t6,o7,o9,t0,t4,w0,t9,t8,ut,erz,q2,q1,q3,f4]
      ·linarith only[t1,t2,t6,o7,o9,t0,t4,w0,t9,ut,erz,q2,q1,q3,j4,q4]
      ·rcases alignedPay with q6|q6
       ·linarith only[t1,t2,t6,t4,w0,t9,re,ut,erz,q2,q1,q3,j4,q5,q4,q6]
       ·linarith only[t1,t2,t6,o7,o9,t0,t4,w0,t9,t8,ut,erz,q2,q1,q3,q6]
      ·rcases alignedPay with q6|q6
       ·linarith only[t1,t2,t6,t4,w0,t9,re,ut,erz,q2,q1,q3,j4,q5,q4,q6]
       ·linarith only[t1,t2,t6,o7,o9,t0,t4,w0,t9,t8,ut,erz,q2,q1,q3,q6]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
      rcases h.zero67 with q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·exfalso;linarith only[q3,q4]
      ·exfalso;linarith only[q9,q4]
      ·linarith only[t1,t2,t6,t3,w0,t9,o3,q2,q1,j4,q5,j1,g0,ve,vr,q4]
      ·linarith only[t1,t2,t6,t3,w0,t9,o3,q2,q1,j4,q5,j1,g0,ve,vr,j5]
      ·linarith only[t1,t2,t6,t3,w0,t9,o3,q2,q1,j4,q5,j1,g0,ve,vr,q4]
      ·linarith only[t1,t2,t6,t3,w0,t9,o3,q2,q1,j4,q5,j1,g0,ve,vr,q4]
      ·linarith only[t1,t2,t6,t3,w0,t9,o3,q2,q1,j4,q5,j1,g0,ve,vr,q4]
    ·rcases h.alignedZero73 q3 q9 with ⟨q5,alignedPay⟩|⟨⟨q5,j1⟩,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩
     ·rcases alignedPay with q4|q4
      ·linarith only[t1,t2,t6,t4,w0,t9,re,ut,ezr,erz,q2,q1,q3,j4,q5,q4]
      ·linarith only[t1,t2,t6,o7,o9,t0,t4,w0,t9,t8,ut,erz,q2,q1,q3,q4]
     ·rcases alignedPay with q4|⟨q4,j5⟩
      ·linarith only[t1,t2,t6,t4,w0,t9,re,ut,ezr,erz,q2,q1,q3,j4,j1,q4]
      ·linarith only[t1,t2,t6,o7,o9,t0,t4,w0,t9,t8,ut,erz,q2,q1,q3,j5]
     ·linarith only[t1,t2,t6,o7,o9,t0,w0,t9,o3,un,ezr,erz,q2,q1,j4,q5]
     ·rcases alignedPay with q4|q4
      ·linarith only[t1,t2,t6,t4,w0,t9,o3,re,ut,ezr,erz,q2,q1,j4,q5,q4]
      ·linarith only[t1,t2,t6,o7,o9,t0,t4,w0,t9,t8,ut,erz,q2,q1,q3,q4]
     ·rcases alignedPay with q4|q4
      ·linarith only[t1,t2,t6,t4,w0,t9,re,ut,ezr,erz,q2,q1,q3,j4,q5,q4]
      ·linarith only[t1,t2,t6,o7,o9,t0,t4,w0,t9,t8,ut,erz,q2,q1,q3,q4]
  ·linarith only[t1,t2,t6,t0,w0,o5,re,av,rb,ez,ezr,erz,hz.hw,q2,q1,j6]
  ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
   ·exfalso;linarith only[o7,o9,t0,h.b0,h.so,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q3|⟨q3,q9⟩
    ·exfalso;linarith only[q0,q3]
    ·linarith only[t1,t2,t6,o9,w0,t9,o5,re,av,ez,ezr,erz,hz.hw,q2,q1,q9]
   ·rcases h.zeros60 with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,f2,j4⟩|⟨q3,q9,f2,j4⟩|⟨q3,q9,f2,j4⟩|⟨q3,q9,f2,j4⟩|⟨q3,q9,f2,j4⟩
    ·linarith only[t1,t2,t6,o7,w0,t9,av,ez,ezr,erz,az,hz.hw,q2,q1,q0,q9]
    ·linarith only[t1,t2,t6,h.q.he.2,t3,w0,t9,t8,o3,un,ez,ezr,q2,q1,q0,q9]
    ·linarith only[t1,t2,t6,o7,w0,t9,t8,ut,ez,ezr,erz,hz.hw,q2,q1,q3,j4]
    ·linarith only[t1,t2,t6,o9,t4,w0,t9,t8,o3,un,ez,ezr,erz,q2,q1,j4]
    ·linarith only[t1,t2,t6,o7,o9,t4,w0,t9,ut,ez,erz,q2,q1,q3,f2,j4]
    ·linarith only[t1,t2,t6,t3,w0,t9,t8,o3,un,uv,ez,ezr,q2,q1,q0,j4]
    ·linarith only[t1,t2,t6,h.q.he.2,t3,w0,t9,t8,o3,un,ez,ezr,erz,q2,q1,j4]
  ·linarith only[t1,t2,t3,w0,t9,o6,ut,uv,uk,ez,kz,kwz,q2,q1,j6]
  ·linarith only[t1,t2,t6,t3,w0,o6,ut,uv,uk,ez,kz,kwz,q2,q1,j6]
  ·linarith only[t1,t2,t6,t3,w0,t9,o6,ut,uv,uk,ez,kz,kwz,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pole.1;have o6:=h.pay.pos;have o8:=h.q.he.2;have o9:=h.q.hv.1;have t3:=h.q.hi;have t6:=h.q.hX;have t9:=h.cz;have w0:=h.bi;have w3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q1⟩|⟨q2,q1,j6⟩|⟨q2,q1,j6⟩|⟨q2,q1⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,t6,o8,t3,h.q.hK,w0,w3,t9,o6,o3,uv,cm,hg,ie,q1,q0]
   ·linarith only[h.q.hL,t6,o8,t3,o9,h.q.ha,w0,w3,t9,o6,o3,av,cm,hg,q2,q1,q0]
  ·linarith only[h.q.hL,t6,o8,t3,w0,w3,t9,o6,o3,un,uv,cm,gr,her,q1,j6]
  ·rcases hf with q0|q0
   ·linarith only[t6,o8,w0,w3,t9,o6,um,ut,uv,cm,hg,ie,q2,q1,j6,q0]
   ·rcases h.vCases with q3|⟨q3,q9,f2,j4,g5,g1⟩
    ·rcases h.bucket hg with q5|⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1⟩
     ·rcases h.uCases with q4|⟨q4,j5,f5,f9,o1⟩
      ·rcases step53 k (512) with q6|q6
       ·linarith only[h.q.hc,t6,o9,w0,w3,t9,o6,o3,ef,her,q2,q1,j6,q5,q4,q6]
       ·linarith only[h.q.hc,t6,o8,t3,w0,t9,o6,o3,her,q2,q1,j6,q3,q5,q4,q6]
      ·rcases splitGap53 h.q.hp (by decide) (512) with q6|q6
       ·exfalso;linarith only[o8,hg,hw,q0,f5,q6]
       ·linarith only[h.q.hc,t6,o8,t3,w0,w3,t9,o6,um,q2,q1,j6,q3,q5,j5,q6]
     ·linarith only[t6,o8,t3,o9,h.q.ha,w0,w3,t9,o6,o3,av,q2,q1,j6,q0,q5,j1]
     ·linarith only[t6,o8,t3,o9,h.q.ha,w0,w3,t9,o6,o3,av,q2,q1,j6,q0,q5,j1]
     ·linarith only[t6,o8,t3,o9,h.q.ha,w0,w3,t9,o6,o3,av,q2,q1,j6,q0,q5,j1]
    ·rcases step53 r (1025) with q5|q5
     ·exfalso;linarith only[hg,q2,q0,q9,j4,q5]
     ·rcases h.bucket hg with q4|⟨q4,j5⟩|⟨q4,j5⟩|⟨q4,j5⟩
      ·rcases splitGap53 h.q.hp (by decide) (512) with q6|q6
       ·exfalso;linarith only[o8,q5,q6]
       ·linarith only[h.q.hc,t6,o8,t3,w0,w3,t9,o6,o3,q2,q1,j6,q3,g1,q4,q6]
      ·linarith only[t6,o8,t3,w0,w3,t9,o6,o3,q2,q1,j6,q0,q3,q9,g1,q4,j5]
      ·linarith only[t6,o8,t3,w0,w3,t9,o6,o3,q2,q1,j6,q0,q3,q9,g1,q4,j5]
      ·linarith only[t6,o8,t3,w0,w3,t9,o6,o3,q2,q1,j6,q0,q3,q9,g1,q4,j5]
  ·linarith only[h.q.hL,t6,o8,t3,h.q.hv.2,w0,t9,o3,h.pay.floor,uv,av,cm,gr,her,hw,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pole.1;have o6:=h.pay.pos;have o8:=h.q.he.2;have o9:=h.q.hv.1;have t0:=h.q.hv.2;have t1:=h.q.hc;have t3:=h.q.hi;have t9:=h.cz;have w0:=h.bi;have w3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t1,o8,t3,o9,h.q.ha,w0,w3,t9,o6,o3,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[t1,o8,t0,w0,w3,t9,o6,um,ut,uv,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t1,o8,t3,o9,h.q.ha,w0,w3,t9,o6,o3,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t1,o8,t0,w0,w3,t9,o6,um,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t1,o8,t3,o9,h.q.ha,w0,w3,t9,o6,o3,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t1,o8,t0,w0,w3,t9,o6,um,ut,uv,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q8,j2,j8,f7,y4⟩
    ·rcases step53 w (0) with q3|q3
     ·linarith only[t1,t3,w0,t9,o6,o3,re,uk,ue,hk,q7,wax0,wax1,wax2,q0,q3]
     ·rcases h.uCases with q5|⟨q5,j1,f1,j7,g4⟩
      ·rcases step53 i (0) with q4|q4
       ·rcases step53 k (0) with q6|q6
        ·exfalso;linarith only[o9,h.b0,w3,q3,q4,q6]
        ·linarith only[t1,o8,t3,w0,t9,o6,o3,hk,q7,wax0,wax1,wax2,q0,q3,q5,q6]
       ·linarith only[t1,o8,w0,w3,t9,o6,o3,re,hk,q7,wax0,wax1,wax2,q0,q5,q4]
      ·rcases h.cash67 with q4|⟨q4,j5⟩
       ·exfalso;linarith only[j1,q4]
       ·linarith only[t1,o8,t0,w0,t9,o6,uk,ur,hk,q7,wax0,wax1,wax2,q0,q5,f1,j5]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·exfalso;linarith only[o8,vr,q3]
     ·linarith only[t1,o8,t3,w0,w3,t9,o6,o3,hs,q7,wax0,wax1,wax2,q0,y4,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o8,t3,o9,h.q.ha,w0,w3,t9,o6,o3,av,cm,hs,hX,lmu,xmu,q7,y,q0]
   ·linarith only[o8,t3,w0,w3,t9,o6,ut,uv,ue,cm,hs,rv,lmu,xmu,q7,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pole.1;have o5:=h.pay.floor;have o6:=h.pay.pos;have o8:=h.q.he.2;have o9:=h.q.hv.1;have t0:=h.q.hv.2;have t1:=h.q.hc;have t2:=h.q.hL;have t3:=h.q.hi;have t5:=h.q.ha;have t6:=h.q.hX;have t9:=h.cz;have w0:=h.bi;have w1:=h.b0;have w3:=h.so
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
   ·exfalso;linarith only[o9,t0,t5,w1,w3,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o9,t0,t5,w1,w3,hg,hw,high.eq,wax0]
   ·rcases h.uCases with q0|⟨q0,q8,j2,j8,f7⟩
    ·rcases step53 r (1023) with q3|q3
     ·exfalso;linarith only[o9,t0,t5,w1,w3,hg,high.eq,wax0,q3]
     ·rcases splitGap53 h.q.hp (by decide) (511) with q5|q5
      ·exfalso;linarith only[o8,q3,q5]
      ·exfalso;linarith only[o9,t0,w1,w3,ie,hw,wax0,q5]
    ·exfalso;linarith only[o9,t0,w1,w3,hg,hw,high.eq,wax0,j2]
   ·linarith only[t1,t2,t6,o8,t3,o9,w1,w3,t9,o6,ut,av,hg,la,high.eq,wax0,wax1]
   ·rcases h.uCases with q0|⟨q0,q8,j2,j8,f7⟩
    ·rcases step53 r (819) with q3|q3
     ·rcases step53 i (0) with q5|q5
      ·exfalso;linarith only[o9,t5,w1,w3,hg,high.eq,wax0,q3,q5]
      ·rcases step53 r (818) with q4|q4
       ·exfalso;linarith only[o9,t0,t5,w1,w3,hg,high.eq,wax0,q4]
       ·rcases step53 w (1229) with q6|q6
        ·linarith only[t1,o8,t0,w0,t9,o6,o3,q7,wax0,wax1,wax2,wax3,q0,q5,q4,q6]
        ·exfalso;linarith only[o9,t0,w1,w3,wax0,q3,q6]
     ·rcases h.vCases with q5|⟨q5,j1,f1,j7,g4,g0⟩
      ·rcases h.highCash64 high with ⟨q4,j5⟩|q4|⟨q4,j5,f5,f9⟩|⟨q4,j5,f5,f9⟩
       ·linarith only[t1,o8,t3,w0,w3,t9,o6,q7,wax0,wax1,wax2,wax3,q0,q3,q5,q4]
       ·linarith only[t1,o8,t3,w0,t9,o6,o3,high.eq,q7,wax0,wax1,wax2,wax3,q0,q3,q5,q4]
       ·linarith only[t1,o8,t3,w0,w3,t9,o6,o3,hg,high.eq,wax0,wax1,wax2,wax3,q0,q5,j5]
       ·linarith only[t1,o8,o9,t0,w1,w3,t9,o3,o5,hg,high.eq,wax0,wax1,wax2,wax3,q0,f5]
      ·rcases step53 r (820) with q4|q4
       ·exfalso;linarith only[hg,high.eq,wax0,j1,j7,q4]
       ·linarith only[t1,o8,t3,w0,t9,o6,o3,high.eq,q7,wax0,wax1,wax2,wax3,q0,q5,j1,q4]
    ·linarith only[t1,o8,t3,w0,w3,t9,o6,um,uv,hg,high.eq,wax0,wax1,wax2,wax3,q8,j2]
   ·rcases h.uCases with q0|⟨q0,q8,j2,j8,f7⟩
    ·linarith only[t1,t2,o8,t3,t5,w1,t9,o6,o3,av,hg,la,high.eq,wax0,wax1,wax2,q0]
    ·linarith only[t1,t2,o8,t3,w0,w3,t9,o6,um,uv,hg,high.eq,wax0,wax1,wax2,q8,j2]
   ·linarith only[t1,t6,o8,o9,t0,w0,t9,o3,o5,av,lm,high.eq,high.w2,q7,wax0,wax1,wax2]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j2,j8⟩|⟨q0,q8,j2,j8⟩|⟨q0,q8,j2,j8,f7⟩|⟨q0,q8,j2,j8,f7⟩
     ·rcases h.cash67 with q3|⟨q3,q9⟩
      ·exfalso;linarith only[q0,q3]
      ·rcases h.vCases with q5|⟨q5,j1,f1,j7,g4,g0⟩
       ·rcases splitGap53 h.q.hp (by decide) (340) with q4|q4
        ·exfalso;linarith only[o8,o9,t0,t5,hg,lm,q4]
        ·rcases h.uCases with q6|⟨q6,f4,g6,y1,o2⟩
         ·rcases step53 T (3427) with j0|j0
          ·rcases splitGap53 h.modT (by decide) (856) with j3|j3
           ·rcases step53 p (3358) with f0|f0
            ·rcases step53 b (0) with f3|f3
             ·rcases step53 i (0) with f6|f6
              ·exfalso;linarith only[h.q.he.1,o5,lm,high.eq,high.w5,q7,wax0,f0,f6]
              ·linarith only[t1,t2,t6,o8,t9,lm,high.eq,q7,wax0,wax1,q9,q5,q4,q6,j3,f3,f6]
             ·rcases step53 p (3355) with f6|f6
              ·rcases step53 a (1) with f8|f8
               ·exfalso;linarith only[o9,w0,un,ie,high.eq,q7,wax0,q9,q4,j3,f3,f6,f8]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y2|y2
                ·exfalso;linarith only[ay,f8,y2]
                ·rcases step53 k (1108) with g9|g9
                 ·exfalso;linarith only[o9,t0,ie,lm,high.eq,q7,wax0,g9]
                 ·linarith only[t1,t2,t6,o8,w0,t9,high.eq,q7,wax1,eq7,q9,q5,q6,j3,f3,f6,g9]
              ·rcases step53 k (1108) with f8|f8
               ·exfalso;linarith only[o9,t0,ie,lm,high.eq,q7,wax0,f8]
               ·linarith only[t1,t2,t6,o8,w0,t9,high.eq,q7,wax1,eq7,q9,q5,q6,j3,f0,f3,f8]
            ·rcases step53 b (0) with f3|f3
             ·rcases splitGap53 h.modT (by decide) (854) with f6|f6
              ·linarith only[t1,t2,t6,o8,t3,t9,lm,high.eq,q7,wax0,wax1,q9,q5,q4,q6,f3,f6]
              ·rcases step53 k (1109) with f8|f8
               ·linarith only[t1,t2,t6,o8,t9,lm,high.eq,q7,wax0,wax1,q9,q5,q4,q6,f0,f3,f8]
               ·linarith only[t1,t2,t6,o8,t3,t5,t9,o5,high.eq,q7,wax1,eq7,q9,q5,q6,f3,f8]
             ·rcases step53 k (1108) with f6|f6
              ·exfalso;linarith only[o9,t0,ie,lm,high.eq,q7,wax0,f6]
              ·linarith only[t1,t2,t6,o8,w0,t9,high.eq,q7,wax1,eq7,q9,q5,q4,q6,j3,f3,f6]
           ·exfalso;linarith only[un,j0,j3]
          ·rcases step53 k (1108) with j3|j3
           ·exfalso;linarith only[o9,t0,ie,lm,high.eq,q7,wax0,j3]
           ·rcases step53 p (3355) with f0|f0
            ·rcases step53 b (0) with f3|f3
             ·linarith only[t1,t2,t6,o8,t9,o5,high.eq,q7,wax1,eq7,q5,q4,q6,j0,j3,f0,f3]
             ·linarith only[t1,t2,t6,o8,w0,t9,o5,high.eq,q7,wax1,eq7,q9,q5,q4,q6,j3,f3]
            ·rcases step53 b (0) with f3|f3
             ·linarith only[t1,t2,t6,o8,t9,o5,lm,high.eq,q7,wax0,wax1,q5,q4,q6,j0,f0,f3]
             ·linarith only[t1,t2,t6,o8,w0,t9,high.eq,q7,wax1,eq7,q9,q5,q4,q6,j3,f0,f3]
         ·rcases splitGap53 h.q.hp (by decide) (341) with j0|j0
          ·exfalso;linarith only[o8,o9,t0,hg,lm,g6,j0]
          ·linarith only[t1,t2,t6,t0,w0,t9,o5,um,ie,high.eq,high.w5,q7,wax0,wax1,q9,q5,j0]
       ·exfalso;linarith only[q0,g4]
     ·rcases splitGap53 h.q.hp (by decide) (340) with q3|q3
      ·exfalso;linarith only[o8,o9,t0,t5,hg,lm,q3]
      ·rcases h.vCases with q5|⟨q5,j1,f1,j7,g4,g0⟩
       ·linarith only[t1,t2,t6,w0,t9,ut,ie,high.eq,q7,wax0,wax1,q0,q8,j2,j8,q3,q5]
       ·linarith only[t1,t2,t6,o8,t0,w0,t9,o3,high.eq,high.w2,q7,wax0,wax1,j8,q5,j1,g0]
     ·rcases h.vCases with q3|⟨q3,q9,f2,j4,g5,g1⟩
      ·rcases step53 b (0) with q5|q5
       ·rcases step53 i (0) with q4|q4
        ·linarith only[t1,t2,t6,o8,t5,t9,ut,lm,high.eq,q7,wax0,wax1,q0,j8,q3,q5,q4]
        ·exfalso;linarith only[o8,q8,q3,q4]
       ·exfalso;linarith only[o8,w0,q8,q3,q5]
      ·exfalso;linarith only[o8,t3,high.w2,j2,q3,q9]
     ·linarith only[t1,t2,t6,o9,t0,w0,t9,ut,ie,lm,high.eq,q7,wax0,wax1,q0,q8,j8]
     ·linarith only[t1,t2,t6,o8,o9,w0,t9,ut,ie,lm,high.eq,q7,wax0,wax1,q0,q8,j8]
    ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j2,j8⟩|⟨q0,q8,j2,j8⟩|⟨q0,q8,j2,j8,f7⟩|⟨q0,q8,j2,j8,f7⟩
     ·linarith only[t1,t2,t6,o8,o9,t0,w0,t9,o5,av,lm,high.eq,high.w2,q7,wax1,ge8,q8]
     ·linarith only[t1,t2,t6,o8,o9,t0,w0,t9,ut,high.eq,high.w2,q7,wax1,ge8,q0,j2,j8]
     ·linarith only[t1,t2,t6,o8,t0,w0,t9,ut,uv,high.eq,high.w2,high.w5,q7,wax1,ge8,q0,j8]
     ·linarith only[t1,t2,t6,o9,t0,w0,t9,ut,ie,lm,high.eq,q7,wax1,ge8,q0,q8,j8]
     ·linarith only[t1,t2,t6,o9,t0,w0,t9,ut,ie,lm,high.eq,q7,wax1,ge8,q0,q8,j8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q7 with q0|⟨q0,q8⟩|q0
   ·linarith only[t2,t6,o8,t3,o9,w1,w3,t9,o6,ut,av,la,high.eq,q7,j9,y,q0]
   ·linarith only[t6,o8,t3,o9,w1,w3,t9,o6,ut,av,la,high.eq,q7,j9,y,q0,q8]
   ·linarith only[t2,t6,o8,o9,t0,w0,t9,o3,o5,av,lm,high.eq,high.w2,q7,j9,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q7 with q0|⟨q0,q8,j2⟩|q0
   ·linarith only[t2,t6,o8,t3,o9,w1,w3,t9,o6,ut,av,la,high.eq,q7,j9,y,q0]
   ·rcases h.vCases with q3|⟨q3,q9,f2,j4,g5,g1⟩
    ·rcases h.uCases with q5|⟨q5,j1,f1,j7,g4⟩
     ·rcases splitGap53 h.q.hp (by decide) (1023) with q4|q4
      ·exfalso;linarith only[o8,o9,t0,t5,lm,q7,q4]
      ·rcases h.highCash64 high with ⟨q6,f4⟩|q6|⟨q6,f4,g6,y1⟩|⟨q6,f4,g6,y1⟩
       ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
        ·exfalso;linarith only[q5,q6,j0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j3|j3
         ·rcases step53 r (2048) with f0|f0
          ·linarith only[t3,o9,w0,t9,o6,high.w2,q7,j9,y,q0,q8,j2,q5,q4,j0,f0]
          ·linarith only[o8,t3,w0,t9,o6,ay,high.eq,q7,j9,y,q0,q8,j2,q3,q5,j0,j3,f0]
         ·rcases step53 k (2048) with f0|f0
          ·linarith only[o8,o9,w3,t9,o6,ya,lm,high.eq,q7,j9,y,q0,q8,j2,q5,j0,j3,f0]
          ·linarith only[o8,t3,w0,t9,o6,ya,high.eq,q7,j9,y,q0,q8,j2,q3,q5,j0,j3,f0]
       ·rcases h.mains60 high with ⟨j0,g2⟩|⟨j0,g2,g7,y0⟩|⟨j0,g2,g7,y0⟩|⟨j0,g2,g7,y0,y5⟩|⟨j0,g2,g7,y0,y5⟩
        ·rcases splitGap53 h.modT (by decide) (0) with j3|j3
         ·exfalso;linarith only[q5,j0,j3]
         ·rcases step53 r (2048) with f0|f0
          ·linarith only[t3,o9,w0,t9,o6,high.w2,q7,j9,y,q0,q8,j2,q5,q4,j3,f0]
          ·linarith only[o8,t3,w0,t9,o6,high.eq,q7,j9,y,q0,q8,j2,q3,q5,q6,j3,f0]
        ·rcases step53 r (2048) with j3|j3
         ·linarith only[t3,o9,w0,t9,o6,o3,high.w2,q7,j9,y,q0,q8,j2,q5,q4,j3]
         ·linarith only[o8,t3,w0,t9,o6,o3,high.eq,q7,j9,y,q0,q8,j2,q3,q5,q6,j3]
        ·rcases step53 w (4096) with j3|j3
         ·linarith only[t3,w0,t9,o6,o3,high.eq,q7,j9,y,q0,q8,j2,q3,q5,q4,g7,j3]
         ·exfalso;linarith only[o9,w1,w3,high.eq,q7,q0,q4,q6,g2,j3]
        ·exfalso;linarith only[o9,ie,lm,high.eq,q6,g2]
        ·exfalso;linarith only[o9,ie,lm,high.eq,q6,g2]
       ·linarith only[t0,w0,t9,o6,o3,ie,high.eq,q7,j9,y,q0,q8,j2,q3,q5,f4,g6]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
        ·exfalso;linarith only[ay,f4,j0]
        ·rcases step53 k (2048) with j3|j3
         ·rcases step53 i (0) with f0|f0
          ·exfalso;linarith only[o9,w1,w3,high.eq,q7,q0,f4,j3,f0]
          ·linarith only[o8,w0,w3,t9,o6,o3,q7,j9,y,q0,q8,j2,q3,q5,q4,f0]
         ·linarith only[o8,t3,w0,t9,o6,o3,high.eq,q7,j9,y,q0,q8,j2,q3,q5,f4,j3]
     ·rcases splitGap53 h.q.hp (by decide) (1024) with q4|q4
      ·exfalso;linarith only[o8,o9,t0,lm,q7,f1,q4]
      ·linarith only[o8,t3,w0,w3,t9,o6,um,q7,j9,y,q0,q8,j2,q3,j1,q4]
    ·rcases splitGap53 h.q.hp (by decide) (1024) with q5|q5
     ·exfalso;linarith only[o8,t0,high.eq,high.w2,q7,q3,q9,q5]
     ·linarith only[t3,w0,t9,o3,o5,ie,high.eq,q7,j9,y,q0,q8,j2,q3,q9,g1,q5]
   ·linarith only[t2,t6,o8,o9,t0,w0,t9,o3,o5,av,lm,high.eq,high.w2,q7,j9,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t2,t6,o8,t3,w0,w3,t9,o6,ut,av,cm,lm,la,high.eq,high.w2,j9,y]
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
theorem cost702x95q5:Rules53 .p 64 ⟨851484255,423538807,-73340623,143868408,402054236,-545906645,-133956028,0,34835557,382083002,13405010,24134119,-191439248,50160562,9367859,6821578,22251513⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pole.1;have o5:=h.pay.floor;have o6:=h.pay.pos;have o7:=h.q.he.1;have o8:=h.q.he.2;have o9:=h.q.hv.1;have t1:=h.q.hc;have t2:=h.q.hL;have t3:=h.q.hi;have t4:=h.q.hr;have t6:=h.q.hX;have t8:=h.limit;have t9:=h.cz;have w0:=h.bi;have w3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q1,j6,g3⟩|⟨q2,q1,j6,g3,g8⟩|⟨q2,q1⟩|⟨q2,q1,j6⟩|⟨q2,q1⟩|⟨q2,q1,j6⟩|⟨q2,q1,j6⟩|⟨q2,q1⟩
  ·linarith only[t1,o9,w0,w3,t9,o6,o3,un,ue,ezr,erz,q2,q1,j6,g3]
  ·linarith only[t1,o9,w0,w3,o6,o3,un,ue,ezr,erz,q2,q1,j6,g3,g8]
  ·rcases h.fix with q0|⟨q0,q8,j2⟩
   ·rcases h.noGPay with q3|⟨q3,q9⟩|q3
    ·linarith only[t1,t2,t6,o7,o9,w0,t9,o6,ut,ez,az,hz.hw,q2,q1,q0,q3]
    ·exfalso;linarith only[q0,q3]
    ·rcases h.zeros60 with ⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1,f1,j7⟩|⟨q5,j1,f1,j7⟩|⟨q5,j1,f1,j7⟩|⟨q5,j1,f1,j7⟩|⟨q5,j1,f1,j7⟩
     ·exfalso;linarith only[q0,q5]
     ·linarith only[t1,t2,t6,o9,t4,w0,t9,t8,re,ut,ez,q2,q1,q0,q3,j1]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·exfalso;linarith only[q0,q4]
      ·exfalso;linarith only[j1,q4]
      ·linarith only[t1,t2,t6,o9,t4,w0,t9,ut,ez,erz,q2,q1,q0,f1,j7,q4]
      ·linarith only[t1,t2,t6,o7,o9,w0,t9,t8,o5,ut,ez,hz.hw,q2,q1,q0,q4]
      ·linarith only[t1,t2,t6,o7,o9,t4,w0,t9,t8,ut,ez,erz,q2,q1,q0,q4]
      ·linarith only[t1,t2,t6,o7,o9,t4,w0,t9,ut,ez,erz,q2,q1,q0,f1,q4]
      ·linarith only[t1,t2,t6,o7,o9,t4,w0,t9,t8,ut,ez,erz,q2,q1,q0,q4]
      ·linarith only[t1,t2,t6,o7,o9,t4,w0,t9,t8,ut,ez,erz,q2,q1,q0,q4]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j5⟩|q4|q4|q4
      ·exfalso;linarith only[q0,q4]
      ·exfalso;linarith only[j1,q4]
      ·linarith only[t1,t2,t6,o9,t4,w0,t9,o3,un,ezr,hz.hw,q2,q1,f1,j7,q4]
      ·linarith only[t1,t2,t6,o7,o9,w0,t9,t8,ut,ez,hz.hw,q2,q1,q0,j7,q4]
      ·linarith only[t1,t2,t6,o9,t4,w0,t9,t8,re,ut,ez,hz.hw,q2,q1,q0,j5]
      ·linarith only[t1,t2,t6,o9,t4,w0,t9,ut,ez,ezr,hz.hw,q2,q1,q0,j7,q4]
      ·linarith only[t1,t2,t6,o7,o9,t4,w0,t9,t8,ut,ez,hz.hw,q2,q1,q0,q4]
      ·linarith only[t1,t2,t6,o7,o9,t4,w0,t9,t8,ut,ez,hz.hw,q2,q1,q0,q4]
     ·linarith only[t1,t2,t6,o9,t4,w0,t9,ut,ez,erz,hz.hw,q2,q1,q0,f1,j7]
     ·rcases h.neg hz with q4|⟨q4,j5⟩
      ·rcases h.alignedZero73 q5 j1 with ⟨q6,alignedPay⟩|⟨⟨q6,f4⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
       ·rcases alignedPay with j0|j0
        ·linarith only[t1,t2,t6,o9,t4,w0,t9,re,ut,erz,q2,q1,q0,j7,q6,j0]
        ·linarith only[t1,t2,t6,o7,o9,w0,t9,t8,ut,ez,hz.hw,q2,q1,q0,j7,j0]
       ·rcases alignedPay with j0|⟨j0,g2⟩
        ·linarith only[t1,t2,t6,o9,t4,w0,t9,re,ut,erz,q2,q1,q0,j7,f4,j0]
        ·linarith only[t1,t2,t6,o9,t4,w0,t9,t8,re,ut,ez,hz.hw,q2,q1,q0,j0]
       ·linarith only[t1,t2,t6,o7,o9,t4,w0,t9,ut,ez,erz,q2,q1,q0,j7,q6]
       ·rcases alignedPay with j0|j0
        ·linarith only[t1,t2,t6,o9,t4,w0,t9,re,ut,erz,q2,q1,q0,j7,q6,j0]
        ·linarith only[t1,t2,t6,o7,o9,t4,w0,t9,t8,ut,ez,erz,q2,q1,q0,j0]
       ·rcases alignedPay with j0|j0
        ·linarith only[t1,t2,t6,o9,t4,w0,t9,re,ut,erz,q2,q1,q0,j7,q6,j0]
        ·linarith only[t1,t2,t6,o7,o9,t4,w0,t9,t8,ut,ez,hz.hw,q2,q1,q0,j0]
      ·rcases h.zero67 with q6|q6|q6|⟨q6,f4⟩|q6|q6|q6
       ·exfalso;linarith only[q0,q6]
       ·exfalso;linarith only[j1,q6]
       ·linarith only[t1,t2,t6,t3,o9,t4,w0,t9,t8,o3,un,ezr,q2,q1,q4,q6]
       ·linarith only[t1,t2,t6,t3,o9,t4,w0,t9,t8,o3,un,ezr,q2,q1,q4,f4]
       ·linarith only[t1,t2,t6,t3,o9,t4,h.q.ha,w0,t9,o3,un,ezr,q2,q1,q4,q6]
       ·linarith only[t1,t2,t6,t3,o9,t4,w0,t9,t8,o3,un,ezr,q2,q1,q4,q6]
       ·linarith only[t1,t2,t6,t3,o9,t4,w0,t9,t8,o3,un,ezr,q2,q1,q4,q6]
     ·rcases h.alignedZero73 q5 j1 with ⟨q4,alignedPay⟩|⟨⟨q4,j5⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
      ·rcases alignedPay with q6|q6
       ·linarith only[t1,t2,t6,o9,t4,w0,t9,o3,un,ezr,hz.hw,q2,q1,j7,q4,q6]
       ·linarith only[t1,t2,t6,o7,o9,w0,t9,t8,ut,ez,hz.hw,q2,q1,q0,j7,q6]
      ·rcases alignedPay with q6|⟨q6,f4⟩
       ·linarith only[t1,t2,t6,o9,t4,w0,t9,o3,un,ezr,hz.hw,q2,q1,j7,j5,q6]
       ·linarith only[t1,t2,t6,o9,t4,w0,t9,t8,re,ut,ez,hz.hw,q2,q1,q0,q6]
      ·linarith only[t1,t2,t6,o7,o9,t4,w0,t9,ut,ez,hz.hw,q2,q1,q0,j7,q4]
      ·rcases alignedPay with q6|q6
       ·linarith only[t1,t2,t6,o9,t4,w0,t9,o3,un,ezr,hz.hw,q2,q1,j7,q4,q6]
       ·linarith only[t1,t2,t6,o7,o9,t4,w0,t9,t8,ut,ez,hz.hw,q2,q1,q0,q6]
      ·rcases alignedPay with q6|q6
       ·linarith only[t1,t2,t6,o9,t4,w0,t9,o3,un,ezr,hz.hw,q2,q1,j7,q4,q6]
       ·linarith only[t1,t2,t6,o7,o9,t4,w0,t9,t8,ut,ez,hz.hw,q2,q1,q0,q6]
   ·rcases h.cash67 with q3|⟨q3,q9⟩
    ·exfalso;linarith only[q0,q3]
    ·linarith only[t1,t2,t6,o7,o9,h.q.hv.2,t4,w0,t9,o5,av,ezr,erz,q2,q1,q9]
  ·linarith only[t1,t2,t6,o7,o9,w0,o5,un,rb,ez,ezr,az,hz.hw,q2,q1,j6]
  ·rcases h.fix with q0|⟨q0,q8,j2⟩
   ·rcases h.noGPay with q3|⟨q3,q9⟩|q3
    ·exfalso;linarith only[o7,o9,h.q.hv.2,h.b0,w3,az,hz.hw,q2,q3]
    ·exfalso;linarith only[q0,q3]
    ·rcases h.zeros60 with ⟨q5,j1⟩|⟨q5,j1⟩|⟨q5,j1,f1,j7⟩|⟨q5,j1,f1,j7⟩|⟨q5,j1,f1,j7⟩|⟨q5,j1,f1,j7⟩|⟨q5,j1,f1,j7⟩
     ·exfalso;linarith only[q0,q5]
     ·linarith only[t1,t2,t6,o9,t4,w0,t9,t8,re,ut,ez,q2,q1,q0,q3,j1]
     ·linarith only[t1,t2,t6,o7,o9,w0,t9,t8,ut,ez,erz,q2,q1,q0,q3,j7]
     ·linarith only[t1,t2,t6,o9,w0,t9,t8,o3,un,ez,ezr,erz,hz.hw,q2,q1,j7]
     ·linarith only[t1,t2,t6,o9,t4,w0,t9,ut,ez,erz,hz.hw,q2,q1,q0,f1,j7]
     ·linarith only[t1,t2,t6,o9,w0,t9,t8,ut,ue,ez,ezr,q2,q1,q0,q3,j7]
     ·linarith only[t1,t2,t6,o9,w0,t9,t8,o3,ut,ue,ez,ezr,erz,q2,q1,j7]
   ·rcases h.cash67 with q3|⟨q3,q9⟩
    ·exfalso;linarith only[q0,q3]
    ·linarith only[t1,t2,t6,o7,o9,h.q.hv.2,t4,w0,t9,o5,av,ezr,erz,q2,q1,q9]
  ·linarith only[t1,t2,o8,o9,w0,w3,t9,o6,o3,uk,ez,kwz,q2,q1,j6]
  ·linarith only[t1,t2,t6,o8,o9,w0,w3,o6,o3,uk,ez,kwz,q2,q1,j6]
  ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
   ·exfalso;linarith only[o9,ez,kwz,q2,q0]
   ·rcases h.uCases with q3|⟨q3,q9,f2,j4,g5⟩
    ·rcases splitMultiple53 hb0 (by decide) (-3) with q5|q5
     ·linarith only[t1,t2,t6,o8,o9,h.q.hK,w0,t9,o6,o3,ez,kwz,q1,q3,q5]
     ·rcases h.zeros60 with ⟨q4,j5⟩|⟨q4,j5⟩|⟨q4,j5,f5,f9⟩|⟨q4,j5,f5,f9⟩|⟨q4,j5,f5,f9⟩|⟨q4,j5,f5,f9⟩|⟨q4,j5,f5,f9⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
       ·exfalso;linarith only[q3,q4,q6]
       ·rcases step53 w (0) with j0|j0
        ·linarith only[t1,t2,t6,t3,w0,w3,t9,o6,ez,q1,q0,q3,q5,q6,j0]
        ·linarith only[t1,t2,t6,o8,o9,w0,w3,t9,o6,ez,q2,q1,q3,q6,j0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
       ·rcases step53 w (0) with j0|j0
        ·rcases h.vCases with j3|⟨j3,y3,y6,y8,y9,o0⟩
         ·linarith only[t1,t2,t6,t3,w0,t9,o6,o3,kwz,q1,q0,q3,q5,j0,j3]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j3
          linarith only[t1,t2,t6,t3,w0,t9,o6,o3,kz,q2,q1,q0,q3,j3,ve]
        ·linarith only[t1,t2,t6,o7,o9,w3,t9,o6,o3,ay,ez,q1,q0,q3,j5,q6,j0]
       ·rcases step53 w (0) with j0|j0
        ·rcases h.vCases with j3|⟨j3,y3,y6,y8,y9,o0⟩
         ·linarith only[t1,t2,t6,t3,w0,t9,o6,o3,kwz,q1,q0,q3,q5,j0,j3]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j3
          exfalso;linarith only[ya,q6,y3]
        ·rcases step53 k (0) with j3|j3
         ·linarith only[t1,t2,t6,o9,h.b0,w3,t9,o6,o3,ez,q2,q1,q3,j0,j3]
         ·linarith only[t1,t2,t6,o8,t3,w0,t9,o6,o3,ez,q2,q1,q3,j0,j3]
      ·linarith only[t1,t2,t6,o8,o9,w0,w3,t9,o3,o5,ez,q2,q1,q3,j5,f5]
      ·linarith only[t1,t2,t6,o8,o9,w0,w3,t9,o3,ez,q2,q1,q3,j5,f5,f9]
      ·linarith only[t1,t2,t6,o8,o9,w0,w3,t9,o3,o5,ez,q2,q1,q3,j5,f5]
      ·linarith only[t1,t2,t6,o8,o9,w0,w3,t9,o3,ez,q2,q1,q3,j5,f5,f9]
      ·linarith only[t1,t2,t6,o8,o9,w0,w3,t9,o3,ez,q2,q1,q3,j5,f5,f9]
    ·rcases h.fix with q5|⟨q5,j1,f1⟩
     ·exfalso;linarith only[q9,q5]
     ·rcases h.cash67 with q4|⟨q4,j5⟩
      ·exfalso;linarith only[q9,q4]
      ·rcases step53 T (10) with q6|q6
       ·linarith only[t1,t2,t6,o8,w0,t9,o6,uk,ez,q2,q1,q3,f2,j1,j5,q6]
       ·rcases splitGap53 h.modT (by decide) (2) with j0|j0
        ·exfalso;linarith only[um,q6,j0]
        ·linarith only[t1,t2,t6,o8,t3,w0,t9,o6,uk,q2,q1,q0,q3,j1,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pole.1;have o6:=h.pay.pos;have o8:=h.q.he.2;have o9:=h.q.hv.1;have t2:=h.q.hL;have t6:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q1⟩|⟨q2,q1,j6⟩|⟨q2,q1,j6⟩|⟨q2,q1⟩
  ·rcases hf with q0|q0
   ·linarith only[t2,t6,o8,o9,h.bi,h.so,h.cz,o6,um,ut,uk,cm,hg,ie,q1,q0]
   ·linarith only[t2,t6,o8,h.q.hi,o9,h.q.ha,h.bi,h.so,h.cz,o6,o3,av,cm,hg,q2,q1,q0]
  ·rcases hf with q0|q0
   ·linarith only[t2,t6,o8,o9,h.bi,h.so,h.cz,o6,um,ut,cm,hg,ie,q1,j6,q0]
   ·linarith only[t2,t6,o8,h.q.hi,o9,h.q.ha,h.bi,h.so,h.cz,o6,o3,av,cm,hg,q1,j6,q0]
  ·rcases hf with q0|q0
   ·linarith only[t6,o8,o9,h.bi,h.so,h.cz,o6,um,ut,cm,hg,ie,q2,q1,j6,q0]
   ·linarith only[t6,h.q.hi,o9,h.q.ha,h.bi,h.so,h.cz,o6,o3,av,cm,hg,her,q2,q1,j6,q0]
  ·linarith only[t2,t6,o8,h.q.hi,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,gr,her,hw,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pole.1;have o6:=h.pay.pos;have o8:=h.q.he.2;have o9:=h.q.hv.1;have t1:=h.q.hc;have t9:=h.cz;have w0:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t1,o8,o9,h.q.ha,h.b0,w0,h.so,t9,o6,o3,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[t1,o8,o9,h.q.hv.2,w0,h.so,t9,o6,um,ut,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t1,o8,o9,h.q.ha,h.b0,w0,h.so,t9,o6,o3,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t1,o8,o9,h.q.hv.2,w0,h.so,t9,o6,um,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t1,o8,o9,h.q.ha,h.b0,w0,h.so,t9,o6,o3,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t1,o8,o9,h.q.hv.2,w0,h.so,t9,o6,um,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith only[t1,h.q.hi,o9,h.q.hr,h.q.hs,w0,t9,o6,o3,re,ur,hs,q7,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o8,o9,h.q.ha,h.b0,w0,h.so,t9,o6,o3,av,cm,hs,hX,lmu,xmu,q7,y,q0]
   ·linarith only[o9,w0,t9,o6,re,ut,uk,ur,ue,cm,hk,hs,lmu,xmu,q7,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pole.1;have o5:=h.pay.floor;have o6:=h.pay.pos;have o8:=h.q.he.2;have o9:=h.q.hv.1;have t0:=h.q.hv.2;have t1:=h.q.hc;have t2:=h.q.hL;have t3:=h.q.hi;have t5:=h.q.ha;have t6:=h.q.hX;have t9:=h.cz;have w0:=h.bi;have w3:=h.so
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
   ·exfalso;linarith only[o9,t0,t5,h.b0,w3,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o9,t0,t5,h.b0,w3,hg,hw,high.eq,wax0]
   ·linarith only[t1,t6,o8,o9,w3,t9,o6,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t1,t2,t6,o8,t3,o9,w0,w3,t9,o6,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[t1,o8,t3,o9,w0,w3,t9,o6,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases h.uCases with q0|⟨q0,q8,j2,j8,f7⟩
    ·linarith only[t1,t2,o9,t5,h.b0,w0,w3,t9,o6,o3,hg,la,high.eq,wax0,wax1,wax2,q0]
    ·linarith only[t1,t2,o8,t3,o9,w0,w3,t9,o6,um,hg,high.eq,wax0,wax1,wax2,q8,j2]
   ·linarith only[t1,t6,o9,t0,t5,w0,t9,o3,o5,av,ie,lm,high.eq,q7,wax0,wax1,wax2]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j2,j8⟩|⟨q0,q8,j2,j8⟩|⟨q0,q8,j2,j8,f7⟩|⟨q0,q8,j2,j8,f7⟩
     ·rcases h.cash67 with q3|⟨q3,q9⟩
      ·exfalso;linarith only[q0,q3]
      ·linarith only[t1,t2,t6,o8,o9,t5,w0,t9,o5,av,ie,lm,high.eq,q7,wax0,wax1,q9]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q3|q3
      ·exfalso;linarith only[o8,o9,t0,t5,hg,lm,q3]
      ·linarith only[t1,t2,t6,w0,t9,ut,lm,high.eq,high.w2,q7,wax0,wax1,q0,q8,j2,j8,q3]
     ·rcases h.vCases with q3|⟨q3,q9,f2,j4,g5,g1⟩
      ·linarith only[t1,t2,t6,o8,w0,t9,ut,lm,high.eq,high.w5,q7,wax0,wax1,q0,q8,j8,q3]
      ·exfalso;linarith only[o8,t3,high.w2,j2,q3,q9]
     ·linarith only[t1,t2,t6,o9,t0,w0,t9,ut,ie,lm,high.eq,q7,wax0,wax1,q0,q8,j8]
     ·linarith only[t1,t2,t6,o8,o9,w0,t9,ut,ie,lm,high.eq,q7,wax0,wax1,q0,q8,j8]
    ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j2,j8⟩|⟨q0,q8,j2,j8⟩|⟨q0,q8,j2,j8,f7⟩|⟨q0,q8,j2,j8,f7⟩
     ·linarith only[t1,t2,t6,o9,t0,t5,w0,t9,o5,av,ie,lm,high.eq,q7,wax1,ge8,q8]
     ·linarith only[t1,t2,t6,o8,t0,t5,w0,t9,ut,high.eq,q7,wax1,ge8,q0,q8,j2,j8]
     ·linarith only[t1,t2,t6,o8,t0,w0,t9,ut,lm,high.eq,high.w5,q7,wax1,ge8,q0,q8,j8]
     ·linarith only[t1,t2,t6,o9,t0,w0,t9,ut,ie,lm,high.eq,q7,wax1,ge8,q0,q8,j8]
     ·linarith only[t1,t2,t6,o9,t0,w0,t9,ut,ie,lm,high.eq,q7,wax1,ge8,q0,q8,j8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q7 with q0|⟨q0,q8⟩|q0
   ·linarith only[t2,t6,o8,t3,o9,w0,w3,t9,o6,ut,av,la,high.eq,q7,j9,y,q0]
   ·linarith only[t6,o8,t3,o9,w0,w3,t9,o6,ut,av,la,high.eq,q7,j9,y,q0,q8]
   ·linarith only[t2,t6,o8,o9,t5,w0,t9,o6,o3,o5,av,lm,high.eq,q7,j9,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q7 with q0|⟨q0,q8,j2⟩|q0
   ·linarith only[t2,t6,o8,t3,o9,w0,w3,t9,o6,ut,av,la,high.eq,q7,j9,y,q0]
   ·rcases h.uCases with q3|⟨q3,q9,f2,j4,g5⟩
    ·linarith only[o9,t5,h.b0,w0,t9,o6,o3,lm,la,high.eq,q7,j9,y,q0,q8,j2,q3]
    ·linarith only[o8,t3,o9,w0,w3,t9,o6,um,high.eq,q7,j9,y,q0,q8,j2,q9,f2]
   ·linarith only[t2,t6,o8,o9,t5,w0,t9,o3,o5,av,ie,lm,high.eq,q7,j9,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t2,t6,o8,t3,o9,t5,w0,t9,o6,o3,av,cm,lm,la,high.eq,j9,y]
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
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

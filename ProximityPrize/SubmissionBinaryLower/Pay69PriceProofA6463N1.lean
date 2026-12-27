import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsPay69PriceProofA6463N1
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashA256x68pb8f338b50f:Rules53 .a 256 ⟨331860259,259658113,-357899620,102561443,191191208,-293736650,0,0,88673316,512590971,5960751,8877868,-175504765,44216482,11076231,6888295,7369397⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w7:=h.q.hr;have w9:=h.q.hX;have m1:=h.limit;have m2:=h.cz;have m3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q4,q5,j0,f7⟩|⟨q4,q5,j0,f7,g5⟩|⟨q4,q5⟩|⟨q4,q5,j0⟩|⟨q4,q5⟩|⟨q4,q5,j0⟩|⟨q4,q5,j0⟩|⟨q4,q5⟩
  ·linarith only[w3,w6,m3,h.so,m2,t7,t4,un,ue,ezr,erz,q4,q5,j0,f7]
  ·linarith only[w3,w6,m3,h.so,t7,t4,un,ue,ezr,erz,q4,q5,j0,f7,g5]
  ·rcases h.noGPay with q0|⟨q0,j1⟩|q0
   ·exfalso;linarith only[t8,w0,w1,h.b0,h.so,az,hz.hw,q4,q0]
   ·rcases h.cash67 with q1|⟨q1,j3⟩
    ·exfalso;linarith only[q0,q1]
    ·linarith only[w3,w4,w9,w0,w7,m3,m2,t6,ez,ezr,erz,az,hz.hw,q4,q5,j3]
   ·rcases h.zeros60 with ⟨q1,j3⟩|⟨q1,j3⟩|⟨q1,j3,f4,f0⟩|⟨q1,j3,f4,f0⟩|⟨q1,j3,f4,f0⟩|⟨q1,j3,f4,f0⟩|⟨q1,j3,f4,f0⟩
    ·rcases h.cash67 with q2|⟨q2,j4⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[w3,w4,w9,w0,w7,m3,m2,ez,ezr,erz,az,hz.hw,q4,q5,q0,j4]
    ·linarith only[w3,w4,w9,t9,w0,m3,m2,m1,t4,un,ez,ezr,q4,q5,q0,j3]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j4⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[j3,q2]
     ·linarith only[w3,w4,w9,w0,w7,m3,m2,ut,ez,erz,q4,q5,q1,f4,f0,q2]
     ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,m1,ut,erz,q4,q5,q1,q2]
     ·linarith only[w3,w4,w9,t8,w0,w1,m3,m2,m1,t4,un,ezr,erz,q4,q5,j4]
     ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,ut,erz,q4,q5,q1,f4,q2]
     ·linarith only[w3,w4,w9,t8,w0,w1,m3,m2,m1,t4,un,ezr,erz,q4,q5,q2]
     ·linarith only[w3,w4,w9,t8,w0,w1,m3,m2,m1,t4,un,ezr,erz,q4,q5,q2]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[j3,q2]
     ·rcases h.alignedZero73 q1 j3 with ⟨q3,alignedPay⟩|⟨⟨q3,j5⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
      ·rcases alignedPay with q7|q7
       ·linarith only[w3,w4,w9,t8,w7,m3,m2,ut,erz,hz.hw,q4,q5,q1,f0,q3,q7]
       ·linarith only[w3,w4,w9,t8,w1,w7,m3,m2,m1,ut,erz,hz.hw,q4,q5,q1,q7]
      ·rcases alignedPay with q7|⟨q7,g6⟩
       ·linarith only[w3,w4,w9,w7,m3,m2,ut,ezr,erz,q4,q5,q1,f0,q2,j5,q7]
       ·linarith only[w3,w4,w9,w1,w7,m3,m2,m1,ut,erz,q4,q5,q1,q2,q7,g6]
      ·linarith only[w3,w4,w9,w1,w7,m3,m2,ut,ezr,erz,q4,q5,q1,f0,q2,q3]
      ·rcases alignedPay with q7|q7
       ·linarith only[w3,w4,w9,w7,m3,m2,ut,ezr,erz,q4,q5,q1,f0,q2,q3,q7]
       ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,ut,erz,q4,q5,q1,q2,q7]
      ·rcases alignedPay with q7|q7
       ·linarith only[w3,w4,w9,w7,m3,m2,ut,ezr,erz,q4,q5,q1,f0,q2,q3,q7]
       ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,ut,erz,q4,q5,q1,q2,q7]
     ·linarith only[w3,w4,w9,t9,w6,w0,m3,m2,t4,un,ezr,erz,q4,q5,f0,q2]
    ·linarith only[w3,w4,w9,w0,m3,m2,t4,ut,ez,ezr,erz,hz.hw,q4,q5,f4,f0]
    ·rcases h.alignedZero73 q1 j3 with ⟨q2,alignedPay⟩|⟨⟨q2,j4⟩,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩
     ·rcases alignedPay with q3|q3
      ·linarith only[w3,w4,w9,t8,w0,w7,m3,m2,ut,erz,q4,q5,q1,f0,q2,q3]
      ·linarith only[w3,w4,w9,t8,w0,w7,m3,m2,m1,ut,ez,erz,q4,q5,q1,q3]
     ·rcases alignedPay with q3|⟨q3,j5⟩
      ·linarith only[w3,w4,w9,w0,w7,m3,m2,ut,ezr,erz,q4,q5,q1,q2,j4,q3]
      ·linarith only[w3,w4,w9,t8,w7,m3,m2,m1,ut,ez,erz,q4,q5,q1,q3,j5]
     ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,ut,erz,hz.hw,q4,q5,q1,f0,q2]
     ·rcases alignedPay with q3|q3
      ·linarith only[w3,w4,w9,w7,m3,m2,re,ut,ezr,erz,q4,q5,q1,f0,q2,q3]
      ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,ut,ez,erz,q4,q5,q1,q3]
     ·rcases alignedPay with q3|q3
      ·linarith only[w3,w4,w9,w7,m3,m2,re,ut,ezr,erz,q4,q5,q1,f0,q2,q3]
      ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,ut,ez,erz,q4,q5,q1,q3]
    ·rcases h.alignedZero73 q1 j3 with ⟨q2,alignedPay⟩|⟨⟨q2,j4⟩,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩
     ·rcases alignedPay with q3|q3
      ·linarith only[w3,w4,w9,t8,w0,w7,m3,m2,ut,erz,q4,q5,q1,f0,q2,q3]
      ·linarith only[w3,w4,w9,t8,w0,w7,m3,m2,m1,ut,ez,erz,q4,q5,q1,q3]
     ·rcases alignedPay with q3|⟨q3,j5⟩
      ·linarith only[w3,w4,w9,w0,w7,m3,m2,ut,ezr,erz,q4,q5,q1,f0,j4,q3]
      ·linarith only[w3,w4,w9,t8,w7,m3,m2,m1,ut,ez,erz,q4,q5,q1,q3,j5]
     ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,ut,erz,hz.hw,q4,q5,q1,f0,q2]
     ·rcases alignedPay with q3|q3
      ·linarith only[w3,w4,w9,w7,m3,m2,re,ut,ezr,erz,q4,q5,q1,f0,q2,q3]
      ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,ut,ez,erz,q4,q5,q1,q3]
     ·rcases alignedPay with q3|q3
      ·linarith only[w3,w4,w9,w7,m3,m2,re,ut,ezr,erz,q4,q5,q1,f0,q2,q3]
      ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,ut,ez,erz,q4,q5,q1,q3]
  ·linarith only[w3,w4,w9,w7,m3,t6,re,rb,ez,ezr,erz,az,hz.hw,q4,q5,j0]
  ·linarith only[w3,w4,w9,w7,m3,m2,t6,re,rb,ez,ezr,erz,az,hz.hw,q4,q5]
  ·rcases h.fix with q0|⟨q0,j1,j6⟩
   ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
    ·exfalso;linarith only[w0,ez,kwz,q4,q1]
    ·rcases h.neg hz with q2|⟨q2,j4⟩
     ·rcases h.vCases with q3|⟨q3,j5,j8,f2,y1,y2⟩
      ·linarith only[w3,w4,t9,w6,m3,h.so,m2,t7,ut,q4,q5,j0,q0,q1,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[w3,w4,w6,m3,m2,t7,t4,q4,q5,j0,q2,q3,f2,y2,ve]
     ·linarith only[w3,w4,w6,m3,m2,t7,ut,ez,q4,q5,j0,q0,q1,q2,j4]
   ·rcases h.cash67 with q1|⟨q1,j3⟩
    ·exfalso;linarith only[q0,q1]
    ·rcases h.uCases with q2|⟨q2,j4,f5,g0,g2⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with q3|q3
      ·exfalso;linarith only[w0,ez,kwz,q4,q3]
      ·linarith only[w3,w4,t9,w6,m3,h.so,m2,t7,q4,q5,j0,q0,j1,q2,q3]
     ·rcases splitGap53 h.q.hp (by decide) (31) with q3|q3
      ·exfalso;linarith only[w0,ez,kwz,q4,q3]
      ·rcases step53 T (10) with q7|q7
       ·linarith only[w3,w4,t9,w6,m3,m2,uk,q4,q5,j0,j1,j3,q2,f5,q3,q7]
       ·rcases splitGap53 h.modT (by decide) (2) with q8|q8
        ·exfalso;linarith only[um,q7,q8]
        ·linarith only[w3,w4,t9,w6,m3,m2,t7,um,uk,q5,j0,j1,q3,q8]
  ·linarith only[w3,w4,w9,w6,m3,t7,um,ut,uv,uk,ez,kwz,q4,q5,j0]
  ·linarith only[w3,w4,w9,w6,m3,m2,t7,um,ut,uv,uk,ez,kwz,q4,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have w4:=h.q.hL;have w6:=h.q.hi;have w9:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q4,q5⟩|⟨q4,q5,j0⟩|⟨q4,q5,j0⟩|⟨q4,q5⟩
  ·rcases hf with q0|q0
   ·linarith only[w4,w9,w6,h.q.hv.2,h.bi,h.cz,t7,t4,uv,uk,cm,hg,ie,q5,q0]
   ·linarith only[w4,w9,h.q.he.1,w6,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t7,t4,av,cm,hg,q4,q5,q0]
  ·rcases hf with q0|q0
   ·linarith only[w4,w9,w6,h.bi,h.so,h.cz,t7,um,ut,uv,cm,hg,ie,q4,j0,q0]
   ·linarith only[w4,w9,h.q.he.1,w6,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t7,t4,av,cm,hg,q5,j0,q0]
  ·linarith only[w9,w6,h.bi,h.so,h.cz,t7,um,ut,cm,hg,ie,gr,her,q4,q5,j0]
  ·linarith only[w4,w9,w6,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,ie,gr,her,hw,q4,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t8:=h.q.he.1;have w3:=h.q.hc;have w6:=h.q.hi;have m2:=h.cz;have m3:=h.bi;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[w3,t8,w6,h.q.hv.1,h.q.ha,h.b0,m5,m2,t7,t4,av,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[w3,w6,m3,m5,m2,t7,um,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[w3,t8,w6,h.q.hv.1,h.q.ha,h.b0,m5,m2,t7,t4,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[w3,w6,m3,m5,m2,t7,um,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[w3,t8,w6,h.q.hv.1,h.q.ha,h.b0,m5,m2,t7,t4,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[w3,w6,m3,m5,m2,t7,um,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith only[w3,w6,m3,m5,m2,t7,t4,un,ur,ie,hk,rv,q6,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t8,w6,h.q.ha,m5,m2,t7,t4,av,uk,ur,cm,hk,hs,lmu,xmu,q6,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,j3⟩
    ·linarith only[w6,m3,m5,m2,t7,um,ut,uv,cm,ie,hk,lmu,xmu,q6,y,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,j4⟩|⟨q2,j4⟩|⟨q2,j4⟩
     ·exfalso;linarith only[q6,q2]
     ·linarith only[w6,m3,m5,m2,t7,t4,un,ur,ie,hk,rv,xmu,q6,y,q1,j3,j4]
     ·linarith only[w6,m3,m5,m2,t7,t4,un,ur,ie,hk,rv,xmu,y,q1,j3,q2,j4]
     ·linarith only[t8,w6,m3,m5,m2,t7,t4,ut,ue,cm,ie,hk,xmu,y,q0,q1,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w8:=h.q.ha;have w9:=h.q.hX;have m2:=h.cz;have m3:=h.bi;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,f6⟩|⟨q6,f6⟩|⟨q6,f6⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[w0,w1,w8,m4,m5,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[w0,w1,w8,m4,m5,hg,hw,high.eq,wax0]
   ·linarith only[w3,w9,w0,m4,m5,m2,t7,t4,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[w3,w4,w9,t8,w6,w0,m4,m5,m2,t7,t4,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[w3,t8,w6,w0,m4,m5,m2,t7,t4,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
    ·linarith only[w3,w4,w0,m4,m5,m2,t7,t4,un,av,hg,ie,high.eq,wax0,wax1,wax2,q0]
    ·rcases h.uCases with q1|⟨q1,j3,f4,f0,g1⟩
     ·rcases h.highCash64 high with ⟨q2,j4⟩|q2|⟨q2,j4,f5,g0⟩|⟨q2,j4,f5,g0⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
       ·exfalso;linarith only[q1,q2,q3]
       ·linarith only[w3,w4,t8,w6,m3,m5,m2,t7,ie,q6,wax0,wax1,wax2,q0,q1,q3]
      ·linarith only[w3,w4,t8,w6,m3,m2,t7,t4,ie,high.eq,q6,wax0,wax1,wax2,q0,q1,q2]
      ·linarith only[w3,w4,t8,w6,m4,m5,m2,t7,t4,hg,ie,high.eq,wax0,wax1,wax2,q1,j4]
      ·linarith only[w3,w4,t9,w0,w1,m4,m5,m2,t4,t6,hg,high.eq,wax0,wax1,wax2,q1,f5]
     ·linarith only[w3,w4,t8,w6,m4,m5,m2,t7,um,uv,hg,high.eq,wax0,wax1,wax2,j3,f4]
   ·rcases h.mains60 high with ⟨q0,j1⟩|⟨q0,j1,j6,q9⟩|⟨q0,j1,j6,q9⟩|⟨q0,j1,j6,q9,g3⟩|⟨q0,j1,j6,q9,g3⟩
    ·rcases h.cash67 with q1|⟨q1,j3⟩
     ·exfalso;linarith only[q0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (85) with q2|q2
      ·rcases splitGap53 h.modT (by decide) (87) with q3|q3
       ·rcases step53 r (170) with q7|q7
        ·exfalso;linarith only[w0,w1,w8,hg,ie,lm,q7]
        ·rcases h.vCases with q8|⟨q8,g7,g8,y3,g9,o4⟩
         ·rcases h.uCases with j2|⟨j2,y5,y0,o0,o1⟩
          ·rcases step53 a (0) with j7|j7
           ·linarith only[w3,w9,w6,m3,m2,high.eq,q6,wax0,wax1,wax2,j3,q2,q3,q7,q8,j2,j7]
           ·linarith only[w3,w9,m3,m2,lm,high.eq,q6,wax0,wax1,wax2,j3,q2,q3,q7,q8,j2,j7]
          ·exfalso;linarith only[t9,w0,w1,hg,lm,q2,y0]
         ·exfalso;linarith only[q0,g9]
       ·rcases step53 r (170) with q7|q7
        ·exfalso;linarith only[w0,w1,w8,hg,ie,lm,q7]
        ·rcases h.vCases with q8|⟨q8,g7,g8,y3,g9,o4⟩
         ·rcases h.uCases with j2|⟨j2,y5,y0,o0,o1⟩
          ·rcases step53 T (355) with j7|j7
           ·rcases splitGap53 h.modT (by decide) (88) with f1|f1
            ·rcases step53 p (286) with j9|j9
             ·rcases step53 b (0) with f3|f3
              ·linarith only[w3,w9,m2,lm,high.eq,q6,wax0,wax1,wax2,j3,q2,q7,q8,j2,f1,j9,f3]
              ·linarith only[w3,w9,m3,m2,lm,high.eq,q6,wax0,wax1,wax2,j3,q2,q7,q8,j2,f1,f3]
             ·rcases step53 b (0) with f3|f3
              ·linarith only[w3,w9,m2,t6,lm,high.eq,q6,wax0,wax1,wax2,q2,q3,q7,q8,j2,j9,f3]
              ·linarith only[w3,w9,m3,m2,lm,high.eq,q6,wax0,wax1,wax2,q2,q3,q7,q8,j2,j9,f3]
            ·exfalso;linarith only[un,j7,f1]
           ·rcases step53 k (212) with f1|f1
            ·exfalso;linarith only[w0,w1,ie,lm,high.eq,q6,wax0,f1]
            ·linarith only[w3,w9,m3,m2,t6,lm,high.eq,q6,wax0,wax1,wax2,q2,q7,q8,j2,j7,f1]
          ·exfalso;linarith only[t9,w0,w1,hg,lm,q2,y0]
         ·exfalso;linarith only[un,q3,g9]
      ·rcases h.uCases with q3|⟨q3,j5,j8,f2,y1⟩
       ·rcases step53 p (304) with q7|q7
        ·rcases step53 T (340) with q8|q8
         ·rcases step53 k (213) with j2|j2
          ·exfalso;linarith only[w0,un,ie,lm,high.eq,high.w5,q6,wax0,j3,q7,q8,j2]
          ·linarith only[w3,w9,m3,m2,t6,ie,high.eq,high.w5,q6,wax0,wax1,wax2,j3,q3,q7,q8,j2]
         ·rcases step53 k (213) with j2|j2
          ·linarith only[w3,w9,w0,m3,m2,t6,ie,high.eq,high.w5,q6,wax0,wax1,wax2,j3,q2,q3,j2]
          ·linarith only[w3,w9,w0,m3,m2,t6,ie,high.eq,q6,wax0,wax1,wax2,j3,q2,q3,q7,j2]
        ·rcases step53 k (213) with q8|q8
         ·linarith only[w3,w9,w0,m3,m2,ie,high.eq,high.w5,q6,wax0,wax1,wax2,j3,q2,q3,q7,q8]
         ·linarith only[w3,w9,t8,w6,m3,m2,t6,ie,high.eq,q6,wax0,wax1,wax2,j3,q2,q3,q8]
       ·rcases step53 k (213) with q7|q7
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
         ·exfalso;linarith only[w0,ay,ie,lm,high.eq,q6,wax0,q2,q7,q8]
         ·rcases step53 r (172) with j2|j2
          ·exfalso;linarith only[w0,ya,hg,ie,lm,q2,q8,j2]
          ·linarith only[w3,w9,w0,m3,m2,t6,um,ie,high.eq,high.w5,q6,wax0,wax1,wax2,j3,q7,j2]
        ·rcases step53 r (172) with q8|q8
         ·exfalso;linarith only[hg,high.eq,wax0,j8,q7,q8]
         ·rcases splitGap53 h.q.hp (by decide) (86) with j2|j2
          ·linarith only[w3,w9,w6,m3,m2,t6,uv,high.eq,q6,wax0,wax1,wax2,j3,q3,q7,q8,j2]
          ·linarith only[w3,w9,t8,w6,m3,m2,t6,uv,high.eq,q6,wax0,wax1,wax2,j3,q3,q7,j2]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
     ·rcases step53 r (170) with q2|q2
      ·exfalso;linarith only[w0,w1,w8,hg,lm,high.eq,j1,q2]
      ·rcases h.vCases with q3|⟨q3,j5,j8,f2,y1,y2⟩
       ·linarith only[w3,w9,m3,m2,ut,high.eq,q6,wax0,wax1,wax2,q0,j1,j6,q9,q1,q2,q3]
       ·exfalso;linarith only[t9,w1,hg,high.eq,high.w2,q1,q3,j5]
     ·rcases h.vCases with q2|⟨q2,j4,f5,g0,g2,y6⟩
      ·rcases h.highCash64 high with ⟨q3,j5⟩|q3|⟨q3,j5,j8,f2⟩|⟨q3,j5,j8,f2⟩
       ·exfalso;linarith only[q0,q3]
       ·linarith only[w3,w9,t8,w6,m3,m2,ut,high.eq,q6,wax0,wax1,wax2,q0,q9,q1,q2,q3]
       ·linarith only[w3,w9,t8,w6,m3,m2,ut,high.eq,q6,wax0,wax1,wax2,q0,j1,q2,j5,f2]
       ·linarith only[w3,w9,w6,m3,m2,ut,high.eq,q6,wax0,wax1,wax2,q0,j1,q1,q2,j8,f2]
      ·linarith only[w3,w9,w6,m3,m2,t4,ie,high.eq,q6,wax0,wax1,wax2,q9,q1,q2,j4,y6]
    ·rcases h.vCases with q1|⟨q1,j3,f4,f0,g1,f9⟩
     ·rcases step53 k (213) with q2|q2
      ·exfalso;linarith only[t9,lm,high.eq,q6,wax0,j1,q1,q2]
      ·linarith only[w3,w9,w6,w8,m3,m2,ut,hg,high.eq,wax0,wax1,wax2,q0,j6,q9,q1,q2]
     ·exfalso;linarith only[t9,w6,high.w2,j6,q1,j3]
    ·linarith only[w3,w9,t8,w0,m3,m2,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,j1,q9]
    ·linarith only[w3,w9,t8,w0,m3,m2,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,j1,q9]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[w3,w4,w9,t8,w8,m3,m2,t4,t6,av,ie,lm,high.eq,high.w2,q6,wax0,wax1]
    ·linarith only[w3,w4,w9,t8,w8,m3,m2,t4,t6,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t8,w6,w8,m4,m2,t7,t4,av,ie,lm,la,high.eq,q6,f6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t8,w6,w8,m4,m2,t7,t4,av,ie,lm,la,high.eq,q6,f6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t8,w6,m4,m2,t7,t4,un,av,ie,lm,la,high.eq,q6,f6,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPay69PriceProofA6463N1
section ProofsFreshA6464
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem freshA64_0_64 {P:ℤ} (hp0:64≤P):Rules53 .a P ⟨150000450,148511328,-149999900,68406235,56042090,-124447726,-20755365,1500000,13373600,50,652645,3549490,-49375322,14958004,3488550,5381365,1285139⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w9:=h.q.hX;have m1:=h.limit;have m2:=h.cz;have m3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q4,q5,j0,f7⟩|⟨q4,q5,j0,f7,g5⟩|⟨q4,q5⟩|⟨q4,q5,j0⟩|⟨q4,q5⟩|⟨q4,q5,j0⟩|⟨q4,q5,j0⟩|⟨q4,q5⟩
  ·linarith only[w3,w6,w0,h.q.hs,m3,m2,t7,t4,un,yn,ezr,erz,q4,q5,j0,f7]
  ·linarith only[w3,w6,w0,h.q.hs,m3,t7,t4,un,yn,hmin,ezr,erz,q4,q5,j0,f7,g5]
  ·rcases h.zeros60 with ⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1,j6,q9⟩|⟨q0,j1,j6,q9⟩|⟨q0,j1,j6,q9⟩|⟨q0,j1,j6,q9⟩|⟨q0,j1,j6,q9⟩
   ·linarith only[w3,w4,w9,h.q.he.1,w6,w0,h.q.hr,h.q.ha,m3,m2,h.pay.floor,yn,hmin,ezr,erz,q4,q5,j1]
   ·linarith only[w3,w4,w9,w6,m3,m2,m1,t4,un,uv,ay,rb,hmin,ez,ezr,q4,q5,j1]
   ·linarith only[w3,w4,w9,w6,w0,m3,m2,m1,t4,un,yn,hmin,ezr,erz,hz.hw,q4,q5,q9]
   ·linarith only[w3,w4,w9,t9,w6,w0,m3,m2,m1,t4,un,ay,hmin,ezr,erz,q4,q5,q9]
   ·linarith only[w3,w4,w9,w6,w0,h.q.ha,m3,m2,t4,un,yn,hmin,ezr,erz,q4,q5,j6,q9]
   ·rcases step53 p (219) with q1|q1
    ·linarith only[w3,w4,w9,w6,m3,m2,m1,t4,ut,ay,hmin,ez,ezr,erz,q4,q5,q9,q1]
    ·rcases splitMultiple53 h.hd (by decide) (4) with q2|q2
     ·rcases step53 e (0) with q3|q3
      ·linarith only[w3,w4,w9,w6,h.q.hr,m3,m2,m1,ut,yn,hmin,ezr,erz,q4,q5,q0,q9,q3]
      ·rcases step53 a (2) with q7|q7
       ·linarith only[w3,w4,w9,w6,m3,m2,re,ut,ay,hmin,ez,erz,q4,q5,q0,q9,q3,q7]
       ·linarith only[w3,w4,w9,w6,w0,m3,m2,re,ut,ay,erz,q4,q5,q0,q1,q2,q3,q7]
     ·linarith only[w3,w4,w9,t9,w6,w0,m3,m2,m1,t4,un,ay,ezr,erz,q4,q5,q9,q2]
   ·linarith only[w3,w4,w9,t9,w6,w0,m3,m2,m1,t4,un,ay,hmin,ezr,erz,q4,q5,q9]
  ·linarith only[w3,w4,w9,w6,w0,h.q.hr,m3,t4,un,yn,rb,hmin,ezr,erz,q4,q5,j0]
  ·linarith only[w3,w4,w9,w6,w0,h.q.hr,m3,m2,t4,un,yn,rb,hmin,ezr,erz,q4,q5]
  ·rcases splitMultiple53 hwke (by decide) (-1) with q0|q0
   ·exfalso;linarith only[w0,ez,kwz,q0]
   ·rcases h.vCases with q1|⟨q1,j3,f4,f0,g1,f9⟩
    ·rcases h.uCases with q2|⟨q2,j4,f5,g0,g2⟩
     ·rcases h.zeros60 with ⟨q3,j5⟩|⟨q3,j5⟩|⟨q3,j5,j8,f2⟩|⟨q3,j5,j8,f2⟩|⟨q3,j5,j8,f2⟩|⟨q3,j5,j8,f2⟩|⟨q3,j5,j8,f2⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
       ·exfalso;linarith only[q2,q3,q7]
       ·rcases step53 w (0) with q8|q8
        ·linarith only[w3,w4,w6,m3,m2,t7,yn,hmin,kwz,q4,q5,j0,q0,q1,q2,q7,q8]
        ·linarith only[w3,w4,t9,w0,h.b0,h.so,m2,t7,ay,hmin,ez,az,q4,q5,j0,q2,q7,q8]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
       ·rcases step53 e (0) with q8|q8
        ·linarith only[w3,w4,w6,h.q.hK,m3,m2,t7,t4,yn,hmin,kwz,q4,q5,j0,q1,q2,q8]
        ·linarith only[w3,w4,w6,m3,m2,t7,t4,ay,hmin,q4,q5,j0,q0,q1,q2,j5,q7,q8]
       ·rcases step53 w (0) with q8|q8
        ·linarith only[w3,w4,w6,m3,m2,t7,t4,hmin,kwz,q4,q5,j0,q0,q1,q2,q7,q8]
        ·rcases step53 k (0) with j2|j2
         ·linarith only[w3,w4,w0,h.b0,h.so,m2,t7,t4,hmin,ez,q4,q5,j0,q2,q7,q8,j2]
         ·linarith only[w3,w4,t9,w6,m3,m2,t7,t4,hmin,q4,q5,j0,q1,q2,q7,q8,j2]
      ·linarith only[w3,w4,t9,w6,h.b0,h.so,m2,t7,t4,ay,hmin,q4,q5,j0,q1,q2,j5,j8]
      ·linarith only[w3,w4,t9,w6,h.b0,h.so,m2,t4,ay,hmin,q4,q5,j0,q1,q2,j5,j8,f2]
      ·linarith only[w3,w4,t9,w6,h.b0,h.so,m2,t7,t4,ay,hmin,q4,q5,j0,q1,q2,j5,j8]
      ·linarith only[w3,w4,t9,w6,h.b0,h.so,m2,t4,ay,hmin,q4,q5,j0,q1,q2,j5,j8,f2]
      ·linarith only[w3,w4,t9,w6,h.b0,h.so,m2,t4,ay,hmin,q4,q5,j0,q1,q2,j5,j8,f2]
     ·rcases h.fix with q3|⟨q3,j5,j8⟩
      ·exfalso;linarith only[j4,q3]
      ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
       ·linarith only[w3,w4,t9,w6,m3,m2,uk,ay,hmin,q4,q5,j0,q0,q1,q2,f5,j8,q7]
       ·linarith only[w3,w4,t9,w6,m3,m2,t7,uk,ay,hmin,q4,q5,j0,q0,q1,q2,f5,q7]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     linarith only[w3,w4,w6,m3,m2,t7,t4,yn,hmin,kz,kwz,q4,q5,j0,q1,f9,ve]
  ·linarith only[w3,w4,w9,t9,w6,m3,t7,ut,uk,yn,hmin,ez,kz,kwz,q4,q5,j0]
  ·linarith only[w3,w4,w9,t9,w6,m3,m2,t7,ut,uk,yn,hmin,ez,kz,kwz,q4,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t9:=h.q.he.2;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w9:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q4,q5⟩|⟨q4,q5,j0⟩|⟨q4,q5,j0⟩|⟨q4,q5⟩
  ·rcases hf with q0|q0
   ·linarith only[w3,w4,w9,t9,w6,w1,h.b0,h.so,h.cz,t7,t4,ut,uk,yn,hmin,hg,q5,q0]
   ·linarith only[w3,w4,w9,t9,w6,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t7,t4,av,yn,hmin,hg,q4,q5,q0]
  ·rcases hf with q0|q0
   ·linarith only[w3,w4,w9,t9,w6,w1,h.b0,h.so,h.cz,t7,ut,uv,yn,hmin,hg,q4,j0,q0]
   ·linarith only[w3,w4,w9,t9,w6,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t7,t4,av,yn,hmin,hg,q5,j0,q0]
  ·rcases hf with q0|q0
   ·linarith only[w3,w9,t9,w6,w1,h.b0,h.so,h.cz,t7,ut,uv,yn,hmin,hg,q4,q5,j0,q0]
   ·linarith only[w9,t9,w6,h.b0,h.so,h.cz,t7,t4,un,av,yn,cm,hmin,ef,her,q4,q5,j0,q0]
  ·linarith only[w4,w9,t9,w6,w1,h.bi,h.cz,t7,ut,uv,yn,cm,hmin,ef,gr,hw,q4,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w6:=h.q.hi;have m2:=h.cz;have m3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[w3,t9,w6,w0,h.q.ha,m3,m2,t7,t4,av,yn,hmin,hg,hk,hs,lmu,xmu,wax0,wax1,q0]
    ·linarith only[w3,t9,w6,w1,m3,m2,t7,ut,uv,yn,hmin,hg,hk,hs,lmu,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[w3,t9,w6,w0,h.q.ha,m3,m2,t7,t4,av,yn,hmin,hg,hk,hs,xmu,wax0,wax1,wax3,q0]
    ·linarith only[w3,t9,w6,w1,m3,m2,t7,ut,uv,yn,hmin,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[w3,t9,w6,w0,h.q.ha,m3,m2,t7,t4,av,yn,hmin,hg,hk,hs,lmu,xmu,wax0,wax3,q0]
    ·linarith only[w3,t9,w6,w1,m3,m2,t7,ut,uv,yn,hmin,hg,hk,hs,lmu,xmu,wax0,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,j1,j6,q9,g3,o5⟩
    ·rcases step53 k (0) with q1|q1
     ·rcases h.uCases with q2|⟨q2,j4,f5,g0,g2⟩
      ·rcases step53 i (0) with q3|q3
       ·linarith only[w3,w0,h.b0,h.so,m2,t7,t4,un,ue,yn,hmin,hk,q6,wax0,wax1,wax2,q1,q3]
       ·linarith only[w3,t9,h.b0,h.so,m2,t7,t4,re,yn,hmin,hk,q6,wax0,wax1,wax2,q0,q2,q3]
      ·linarith only[w3,t9,m3,m2,t7,uk,ay,hmin,hk,q6,wax0,wax1,wax2,q0,q1,q2,j4,f5,g0]
     ·linarith only[w3,t9,w6,m3,m2,t7,re,ut,ue,yn,hmin,hk,q6,wax0,wax1,wax2,q0,q1]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exfalso;linarith only[t9,vr,q1]
     ·linarith only[w3,t9,w6,h.b0,h.so,m2,t7,t4,yn,hmin,hk,q6,wax0,wax1,wax2,q0,o5,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t9,w6,w0,h.q.ha,m3,m2,t7,t4,av,yn,cm,hmin,hk,hs,hX,lmu,xmu,q6,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,j3⟩
    ·linarith only[t9,w6,w1,m3,m2,t7,ut,uv,yn,cm,hmin,hk,hs,lmu,xmu,q6,y,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,j4⟩|⟨q2,j4⟩|⟨q2,j4⟩
     ·exfalso;linarith only[hmin,q6,q2]
     ·linarith only[t9,w6,m3,m2,t7,t4,re,ue,yn,hmin,hk,hs,rv,xmu,q6,y,q1,j3,j4]
     ·rcases h.vCases with q3|⟨q3,j5,j8,f2,y1,y2⟩
      ·rcases step53 k (0) with q7|q7
       ·rcases h.uCases with q8|⟨q8,g7,g8,y3,g9⟩
        ·rcases step53 i (0) with j2|j2
         ·linarith only[w0,h.b0,h.so,m2,t7,t4,un,ue,yn,cm,hmin,hk,xmu,y,q0,q1,q2,q7,j2]
         ·linarith only[t9,h.b0,h.so,m2,t7,t4,re,yn,cm,hmin,hk,xmu,y,q1,j3,q2,q3,q8,j2]
        ·linarith only[t9,m3,m2,t7,uk,ay,cm,hmin,hk,xmu,y,q1,j3,q2,q3,q7,q8,g7,g8,y3]
       ·linarith only[t9,w6,m3,m2,t7,t4,ut,ue,yn,cm,hmin,hk,xmu,y,q1,j3,q2,q3,q7]
      ·have vr:=hv q3
       rcases splitGap53 h.q.hp (by decide) (0) with q7|q7
       ·exfalso;linarith only[t9,vr,q7]
       ·linarith only[t9,w6,h.b0,h.so,m2,t7,t4,yn,cm,hmin,hk,xmu,y,q1,j3,q2,q3,y2,q7]
     ·linarith only[t9,w6,m3,m2,t7,t4,un,ue,yn,cm,hmin,hk,hs,rv,xmu,y,q1,j3,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t6:=h.pay.floor;have t7:=h.pay.pos;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w8:=h.q.ha;have w9:=h.q.hX;have m2:=h.cz;have m3:=h.bi;have m4:=h.b0;have m5:=h.so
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
  rcases h.bucket hg with q6|⟨q6,f6⟩|⟨q6,f6⟩|⟨q6,f6⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[w0,w1,w8,m4,m5,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[w0,w1,w8,m4,m5,hmin,hg,hw,high.eq,wax0]
   ·linarith only[w3,w9,t9,w0,w1,m4,m5,m2,t7,ut,av,yn,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·linarith only[w3,w4,w9,t9,w0,w1,m4,m5,m2,t7,ut,av,yn,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith only[w3,t9,w0,w1,m4,m5,m2,t7,ut,av,yn,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitMultiple53 hkpe (by decide) (10) with q0|q0
    ·exfalso;linarith only[h.q.he.1,w0,w8,m4,m5,hmin,hg,ie,high.eq,wax0,q0]
    ·rcases splitGap53 h.q.hp (by decide) (22) with q1|q1
     ·rcases h.uCases with q2|⟨q2,j4,f5,g0,g2⟩
      ·rcases step53 i (0) with q3|q3
       ·linarith only[w3,w4,t9,w0,m4,m2,t7,t4,yn,hmin,hg,la,high.eq,wax0,wax1,wax2,q1,q2,q3]
       ·linarith only[w3,w4,t9,w1,m4,m5,m2,t7,t4,ay,hg,high.eq,wax0,wax1,wax2,q0,q1,q2,q3]
      ·exfalso;linarith only[t9,w0,w1,m4,m5,hmin,hg,high.eq,wax0,q1,f5]
     ·rcases splitMultiple53 hwke (by decide) (65) with q2|q2
      ·rcases h.uCases with q3|⟨q3,j5,j8,f2,y1⟩
       ·rcases step53 i (0) with q7|q7
        ·rcases splitMultiple53 hkpe (by decide) (11) with q8|q8
         ·linarith only[w3,w4,w0,w8,m4,m2,t7,t4,yn,hg,la,high.eq,wax0,wax1,wax2,q1,q3,q7,q8]
         ·linarith only[w3,w4,t9,w6,m4,m5,m2,t7,t4,yn,hg,la,high.eq,wax0,wax1,wax2,q2,q3,q8]
        ·linarith only[w3,w4,t9,w1,m4,m5,m2,t7,t4,yn,q6,wax0,wax1,wax2,q1,q2,q3,q7]
       ·linarith only[w3,w4,t9,w6,w0,m4,m5,m2,t7,um,ay,hg,high.eq,wax0,wax1,wax2,q1,j5,j8]
      ·rcases splitMultiple53 hkpe (by decide) (11) with q3|q3
       ·linarith only[w3,w4,w0,m4,m2,t7,un,ut,av,yn,hg,ie,la,high.eq,wax0,wax1,wax2,q2,q3]
       ·rcases splitMultiple53 hrp (by decide) (-12) with q7|q7
        ·rcases splitMultiple53 htri (by decide) (2) with q8|q8
         ·exfalso;linarith only[t9,w0,w1,w8,m4,m5,hg,high.eq,wax0,q7,q8]
         ·rcases h.uCases with j2|⟨j2,y5,y0,o0,o1⟩
          ·linarith only[w3,w4,t9,w0,m4,m5,m2,t7,t4,yn,hg,la,high.eq,wax0,wax1,wax2,q7,q8,j2]
          ·linarith only[w3,w4,t9,w6,w0,m4,m5,m2,t7,um,ay,hg,high.eq,wax0,wax1,wax2,q7,y5,y0]
        ·rcases h.uCases with q8|⟨q8,g7,g8,y3,g9⟩
         ·rcases step53 i (0) with j2|j2
          ·linarith only[w3,w4,t9,w0,m4,m5,m2,t7,t4,yn,hg,la,high.eq,wax0,wax1,wax2,q3,q8,j2]
          ·linarith only[w3,w4,t9,w1,m4,m5,m2,t7,t4,ay,hg,high.eq,wax0,wax1,wax2,q3,q7,q8,j2]
         ·linarith only[w3,w4,t9,w6,w0,m4,m5,m2,t7,um,ay,hg,high.eq,wax0,wax1,wax2,q2,g7,g8]
   ·rcases h.mains60 high with ⟨q0,j1⟩|⟨q0,j1,j6,q9⟩|⟨q0,j1,j6,q9⟩|⟨q0,j1,j6,q9,g3⟩|⟨q0,j1,j6,q9,g3⟩
    ·rcases h.vCases with q1|⟨q1,j3,f4,f0,g1,f9⟩
     ·linarith only[w3,w9,t9,w6,w8,m3,m2,t6,av,yn,hmin,lm,high.eq,q6,wax0,wax1,wax2,j1,q1]
     ·exfalso;linarith only[q0,g1]
    ·rcases splitMultiple53 hrp (by decide) (-12) with q1|q1
     ·rcases splitMultiple53 hkpe (by decide) (14) with q2|q2
      ·exfalso;linarith only[t9,w0,w1,w8,lm,q6,wax0,j1,q1,q2]
      ·rcases splitMultiple53 hgap (by decide) (12) with q3|q3
       ·rcases h.vCases with q7|⟨q7,g6,o6,o7,o8,o2⟩
        ·rcases step53 e (0) with q8|q8
         ·linarith only[w3,w9,w6,m3,m2,ut,yn,high.eq,q6,wax0,wax1,wax2,q0,j1,q9,q2,q3,q7,q8]
         ·rcases step53 b (0) with j2|j2
          ·linarith only[w3,w9,w8,m2,ut,yn,high.eq,q6,wax0,wax1,wax2,q0,j6,q9,q2,q3,q7,q8,j2]
          ·linarith only[w3,w9,t9,m3,m2,ut,yn,high.eq,q6,wax0,wax1,wax2,q0,j1,q9,q2,q3,q7,j2]
        ·linarith only[w3,w9,t9,w6,m3,m2,t4,yn,high.eq,high.w2,q6,wax0,wax1,wax2,q9,q1,q7,g6,o2]
       ·rcases splitMultiple53 hwke (by decide) (79) with q7|q7
        ·exfalso;linarith only[t9,w8,high.eq,q6,wax0,j1,q3,q7]
        ·rcases splitMultiple53 h.hd (by decide) (4) with q8|q8
         ·exfalso;linarith only[q6,wax0,q1,q7,q8]
         ·rcases step53 p (213) with j2|j2
          ·linarith only[w3,w9,w0,w1,m3,m2,ut,yn,high.eq,q6,wax0,wax1,wax2,q0,j1,j6,q9,q8,j2]
          ·rcases h.vCases with j7|⟨j7,o9,t1,t2,t3,t0⟩
           ·rcases splitMultiple53 hgre (by decide) (1) with f1|f1
            ·linarith only[w3,w9,w8,m3,m2,ut,yn,lm,high.eq,q6,wax0,wax1,wax2,q0,j6,q9,q8,j7,f1]
            ·rcases splitMultiple53 h.hd (by decide) (5) with j9|j9
             ·linarith only[w3,w9,t9,w8,m3,m2,ut,yn,lm,high.eq,q6,wax0,wax1,wax2,q0,j2,j7,f1,j9]
             ·linarith only[w3,w9,t9,w8,m3,m2,ut,yn,high.eq,high.w2,q6,wax0,wax1,wax2,q0,j6,q9,j7,j9]
           ·linarith only[w3,w9,t9,w6,m3,m2,t4,ay,high.eq,high.w2,q6,wax0,wax1,wax2,q9,q3,j7,o9,t0]
     ·rcases h.vCases with q2|⟨q2,j4,f5,g0,g2,y6⟩
      ·rcases step53 e (0) with q3|q3
       ·linarith only[w3,w9,w6,w8,m3,m2,ut,yn,hmin,high.eq,q6,wax0,wax1,wax2,q0,j1,q9,q2,q3]
       ·rcases step53 p (194) with q7|q7
        ·linarith only[w3,w9,m3,m2,ut,yn,hmin,high.eq,q6,wax0,wax1,wax2,q0,j6,q9,q1,q2,q3,q7]
        ·linarith only[w3,w9,w6,m3,m2,ut,yn,hmin,high.eq,q6,wax0,wax1,wax2,q0,j6,q1,q2,q3,q7]
      ·linarith only[w3,w9,t9,w6,m3,m2,t4,ay,hmin,high.eq,high.w2,q6,wax0,wax1,wax2,q9,q2,j4,y6]
    ·rcases h.vCases with q1|⟨q1,j3,f4,f0,g1,f9⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with q2|q2
      ·rcases step53 k (53) with q3|q3
       ·exfalso;linarith only[t9,hmin,lm,high.eq,q6,wax0,j1,q1,q3]
       ·rcases splitMultiple53 hwke (by decide) (69) with q7|q7
        ·rcases step53 p (194) with q8|q8
         ·exfalso;linarith only[t9,hmin,hg,high.eq,wax0,j6,q9,q1,q3,q7,q8]
         ·linarith only[w3,w9,t9,w6,w8,m3,m2,ut,yn,hg,high.eq,wax0,wax1,wax2,q0,q1,q3,q7,q8]
        ·rcases splitMultiple53 h.hd (by decide) (4) with q8|q8
         ·linarith only[w3,w9,t9,w6,m3,m2,ut,ay,high.eq,q6,wax0,wax1,wax2,q0,q9,q1,q3,q7,q8]
         ·rcases splitMultiple53 hkpe (by decide) (17) with j2|j2
          ·exfalso;linarith only[w6,w8,lm,high.eq,q6,wax0,j1,q1,q8,j2]
          ·rcases splitGap53 h.q.hp (by decide) (27) with j7|j7
           ·linarith only[w3,w9,t9,w6,m3,m2,ut,ay,lm,high.w5,q6,wax0,wax1,wax2,q0,q9,q1,j2,j7]
           ·rcases splitMultiple53 hgap (by decide) (14) with f1|f1
            ·rcases h.highCash64 high with ⟨j9,y4⟩|j9|⟨j9,y4,o3,y8⟩|⟨j9,y4,o3,y8⟩
             ·exfalso;linarith only[q0,j9]
             ·linarith only[w3,w9,w6,m3,m2,ut,yn,high.eq,q6,wax0,wax1,wax2,q0,j1,q9,q1,j7,f1,j9]
             ·linarith only[w3,w9,w6,m3,m2,ut,ay,high.eq,q6,wax0,wax1,wax2,q0,j1,q1,j7,y4,o3,y8]
             ·linarith only[w3,w9,t9,w6,m3,m2,ut,ay,lm,high.eq,q6,wax0,wax1,wax2,q0,q1,j7,y4,y8]
            ·rcases splitMultiple53 h.hd (by decide) (5) with j9|j9
             ·exfalso;linarith only[high.eq,q6,j7,f1,j9]
             ·rcases splitMultiple53 hgap (by decide) (16) with f3|f3
              ·linarith only[w3,w9,t9,w6,m3,m2,ut,ay,lm,high.eq,q6,wax0,wax1,wax2,q0,q9,q1,j9,f3]
              ·rcases splitMultiple53 hkpe (by decide) (21) with f8|f8
               ·exfalso;linarith only[w8,lm,high.eq,q6,wax0,j1,q1,q2,f3,f8]
               ·linarith only[w3,w9,t9,w6,m3,m2,ut,yn,lm,high.eq,q6,wax0,wax1,wax2,q0,q9,q1,q2,f8]
      ·exfalso;linarith only[t9,w8,lm,high.eq,high.w2,j1,q2]
     ·exfalso;linarith only[t9,w6,high.w2,j6,q1,j3]
    ·linarith only[w3,w9,w1,m3,m2,ut,ay,hmin,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,j1,j6,q9]
    ·linarith only[w3,w9,t9,m3,m2,ut,ay,hmin,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,j1,j6,q9]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[w3,w4,w9,t9,w6,m3,m2,t6,ut,uv,av,ay,hmin,lm,high.eq,high.w2,q6,wax0,wax1]
    ·linarith only[w3,w4,w9,t9,w6,m3,m2,t6,ut,uv,av,ay,hmin,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t9,m4,m5,m2,t7,ut,av,yn,ay,hmin,lm,la,high.eq,high.w2,q6,f6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t9,m4,m5,m2,t7,ut,av,yn,ay,cm,hmin,lm,la,high.eq,high.w2,q6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t9,m4,m5,m2,t7,ut,av,yn,ay,hmin,lm,la,high.eq,high.w2,q6,f6,y]
theorem freshA64_1_64 {P:ℤ} (hp0:64≤P):Rules53 .a P ⟨18533909,17519734,-16454536,5119912,8476445,-13595756,0,0,5459152,9861370,247361,3472599,-8027680,2623074,359132,11189,437176⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w9:=h.q.hX;have m1:=h.limit;have m2:=h.cz;have m3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q4,q5,j0,f7⟩|⟨q4,q5,j0,f7,g5⟩|⟨q4,q5⟩|⟨q4,q5,j0⟩|⟨q4,q5⟩|⟨q4,q5,j0⟩|⟨q4,q5,j0⟩|⟨q4,q5⟩
  ·linarith only[w3,w6,m3,m2,t7,t4,un,ue,ezr,erz,kz,q4,q5,j0,f7]
  ·linarith only[w3,w6,m3,t7,t4,un,ue,hmin,ezr,erz,kz,q4,q5,j0,f7,g5]
  ·rcases h.zeros60 with ⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1,j6,q9⟩|⟨q0,j1,j6,q9⟩|⟨q0,j1,j6,q9⟩|⟨q0,j1,j6,q9⟩|⟨q0,j1,j6,q9⟩
   ·linarith only[w3,w4,w9,w0,m3,m2,h.pay.floor,re,av,hmin,ez,ezr,erz,hz.hw,q4,q5,j1]
   ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,t4,ut,rb,hmin,ez,ezr,q4,q5,j1]
   ·linarith only[w3,w4,w9,w6,w0,h.q.hr,m3,m2,m1,re,ut,hmin,erz,q4,q5,q0,q9]
   ·linarith only[w3,w4,w9,t9,w6,w0,m3,m2,m1,t4,un,hmin,ezr,erz,q4,q5,q9]
   ·linarith only[w3,w4,w9,w0,h.q.ha,m3,m2,t4,re,ut,ue,hmin,erz,q4,q5,j6,q9]
   ·rcases h.noGPay with q1|⟨q1,j3⟩|q1
    ·linarith only[w3,w4,w9,w0,h.q.hv.2,m3,m2,t7,ut,hmin,erz,hz.hw,q4,q5,q0,q9,q1]
    ·exfalso;linarith only[q0,q1]
    ·rcases h.neg hz with q2|⟨q2,j4⟩
     ·rcases step53 p (219) with q3|q3
      ·rcases h.vCases with q7|⟨q7,g6,o6,o7,o8,o2⟩
       ·rcases step53 a (3) with q8|q8
        ·linarith only[w3,w4,w9,m3,m2,m1,ut,hmin,ez,q4,q5,q0,q9,q2,q3,q7,q8]
        ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,ut,hmin,q4,q5,q0,q9,q1,q7,q8]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
        exfalso;linarith only[h.q.he.1,h.q.hv.2,hmin,q4,q9,q2,q3,q7,g6,vr]
      ·rcases splitMultiple53 h.hd (by decide) (4) with q7|q7
       ·linarith only[w3,w4,w9,w6,w0,m3,m2,m1,ut,erz,q4,q5,q0,q9,q2,q3,q7]
       ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,ut,ez,erz,q4,q5,q0,q9,q2,q7]
     ·linarith only[w3,w4,w9,w6,m3,m2,m1,t4,un,ue,hmin,ezr,q4,q5,q9,q1,q2]
   ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,t4,un,hmin,ez,ezr,erz,q4,q5,q9]
  ·linarith only[w3,w4,w9,h.q.he.1,w0,h.q.hr,m3,ut,rb,hmin,ez,ezr,erz,q4,q5,j0]
  ·linarith only[w3,w4,w9,h.q.he.1,w0,m3,m2,t4,ut,rb,hmin,ez,ezr,erz,q4,q5]
  ·rcases splitMultiple53 hwke (by decide) (-1) with q0|q0
   ·exfalso;linarith only[w0,ez,kwz,q0]
   ·rcases h.vCases with q1|⟨q1,j3,f4,f0,g1,f9⟩
    ·rcases h.uCases with q2|⟨q2,j4,f5,g0,g2⟩
     ·rcases h.zeros60 with ⟨q3,j5⟩|⟨q3,j5⟩|⟨q3,j5,j8,f2⟩|⟨q3,j5,j8,f2⟩|⟨q3,j5,j8,f2⟩|⟨q3,j5,j8,f2⟩|⟨q3,j5,j8,f2⟩
      ·linarith only[w3,w4,t9,w6,h.b0,h.so,m2,t7,hmin,q4,q5,j0,q0,q1,q2,q3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
       ·rcases step53 e (0) with q8|q8
        ·linarith only[w3,w4,w6,h.q.hK,m3,m2,t7,t4,hmin,kwz,q4,q5,j0,q1,q2,q8]
        ·linarith only[w3,w4,w6,m3,m2,t7,t4,ay,hmin,q4,q5,j0,q0,q1,q2,j5,q7,q8]
       ·rcases step53 w (0) with q8|q8
        ·linarith only[w3,w4,w6,m3,m2,t7,t4,hmin,kwz,q4,q5,j0,q0,q1,q2,q8]
        ·linarith only[w3,w4,t9,w0,h.b0,h.so,m2,t7,t4,hmin,ez,q4,q5,j0,q2,q8]
      ·linarith only[w3,w4,t9,w6,h.b0,h.so,m2,t7,t4,hmin,q4,q5,j0,q1,q2,j5,j8]
      ·linarith only[w3,w4,t9,w6,h.b0,h.so,m2,t4,hmin,q4,q5,j0,q1,q2,j5,j8,f2]
      ·linarith only[w3,w4,t9,w6,h.b0,h.so,m2,t7,t4,hmin,q4,q5,j0,q1,q2,j5,j8]
      ·linarith only[w3,w4,t9,w6,h.b0,h.so,m2,t4,hmin,q4,q5,j0,q1,q2,j5,j8,f2]
      ·linarith only[w3,w4,t9,w6,h.b0,h.so,m2,t4,hmin,q4,q5,j0,q1,q2,j5,j8,f2]
     ·rcases h.fix with q3|⟨q3,j5,j8⟩
      ·exfalso;linarith only[j4,q3]
      ·linarith only[w3,w4,t9,w6,m3,m2,t7,uk,hmin,q4,q5,j0,q0,q1,q2,f5,j8]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     rcases h.neg hz with q2|⟨q2,j4⟩
     ·linarith only[w3,w4,w6,m3,m2,t7,t4,hmin,q4,q5,j0,q1,f0,f9,ve,q2]
     ·linarith only[w3,w4,w6,m3,m2,t7,t4,hmin,q4,q5,j0,q1,f9,ve,q2,j4]
  ·linarith only[w3,w4,w9,t9,w6,m3,t7,ut,uk,hmin,ez,kz,kwz,q4,q5,j0]
  ·linarith only[w3,w4,w9,t9,w6,m3,m2,t7,ut,uk,hmin,ez,kz,kwz,q4,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t9:=h.q.he.2;have w1:=h.q.hv.2;have w4:=h.q.hL;have w6:=h.q.hi;have w9:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q4,q5⟩|⟨q4,q5,j0⟩|⟨q4,q5,j0⟩|⟨q4,q5⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,w4,w9,t9,w6,w1,h.bi,h.cz,t7,t4,ut,uk,hmin,hg,q5,q0]
   ·linarith only[h.q.hc,w4,w9,t9,w6,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t7,t4,av,hmin,hg,q4,q5,q0]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,w4,w9,t9,w6,w1,h.b0,h.so,h.cz,t7,ut,uv,hmin,hg,q4,j0,q0]
   ·linarith only[h.q.hc,w4,w9,t9,w6,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t7,t4,av,hmin,hg,q5,j0,q0]
  ·linarith only[w9,w6,w1,h.b0,h.so,h.cz,t7,ut,uv,cm,hmin,ie,gr,her,q4,q5,j0]
  ·linarith only[w4,w9,w6,w1,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hmin,ie,gr,her,hw,q4,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t9:=h.q.he.2;have w3:=h.q.hc;have w6:=h.q.hi;have m2:=h.cz;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[w3,t9,w6,h.q.hv.1,h.q.ha,m4,m5,m2,t7,t4,av,hmin,hg,hk,lmu,xmu,wax0,wax1,q0]
    ·linarith only[w3,t9,w6,m4,m5,m2,t7,un,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[w3,t9,w6,h.q.ha,m4,m5,m2,t7,t4,ut,av,hmin,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[w3,t9,w6,m4,m5,m2,t7,un,ut,uv,hmin,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[w3,t9,w6,h.q.hv.1,h.q.ha,m4,m5,m2,t7,t4,av,hmin,hg,hk,lmu,xmu,wax0,wax3,q0]
    ·linarith only[w3,t9,w6,m4,m5,m2,t7,un,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax3,q0]
   ·linarith only[w3,w6,m4,m5,m2,t7,t4,re,ut,ur,hmin,hk,rv,q6,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t9,w6,h.q.ha,m4,m5,m2,t7,t4,un,av,ue,cm,hmin,hk,lmu,xmu,q6,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,j3⟩
    ·linarith only[t9,w6,m4,m5,m2,t7,t4,un,uv,cm,hmin,hk,lmu,xmu,q6,y,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,j4⟩|⟨q2,j4⟩|⟨q2,j4⟩
     ·exfalso;linarith only[hmin,q6,q2]
     ·linarith only[w6,m4,m5,m2,t7,t4,ut,ue,hmin,hk,rv,xmu,q6,y,q0,q1,j3,j4]
     ·linarith only[w6,m4,m5,m2,t7,t4,ut,ue,cm,hmin,hk,rv,xmu,y,q0,q1,j3,q2]
     ·linarith only[w6,m4,m5,m2,t7,re,ut,ue,cm,hmin,hk,rv,xmu,y,q0,q1,j3,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w8:=h.q.ha;have w9:=h.q.hX;have m2:=h.cz;have m3:=h.bi;have m4:=h.b0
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
  rcases h.bucket hg with q6|⟨q6,f6⟩|⟨q6,f6⟩|⟨q6,f6⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[w0,w1,w8,m4,h.so,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[w0,w1,w8,m4,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[w3,w9,w0,m4,m2,t7,t4,ut,av,hmin,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[w3,w4,w9,t8,w6,w0,m4,m2,t7,t4,ut,av,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith only[w3,t8,w6,w0,m4,m2,t7,t4,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[w3,w4,t8,w6,w0,m4,m2,t7,t4,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q0,j1⟩|⟨q0,j1,j6,q9⟩|⟨q0,j1,j6,q9⟩|⟨q0,j1,j6,q9,g3⟩|⟨q0,j1,j6,q9,g3⟩
    ·linarith only[w3,w9,w6,m3,m2,t6,uv,av,hmin,ie,lm,high.eq,high.w2,q6,wax0,wax1,wax2,j1]
    ·rcases h.vCases with q1|⟨q1,j3,f4,f0,g1,f9⟩
     ·rcases splitMultiple53 hkpe (by decide) (13) with q2|q2
      ·exfalso;linarith only[t8,w8,hmin,high.eq,q6,wax0,j1,q2]
      ·rcases splitGap53 h.q.hp (by decide) (22) with q3|q3
       ·rcases splitMultiple53 hgre (by decide) (0) with q7|q7
        ·rcases splitMultiple53 hwke (by decide) (71) with q8|q8
         ·linarith only[w3,w9,w6,m3,m2,ut,lm,high.eq,q6,wax0,wax1,wax2,q0,q9,q1,q2,q7,q8]
         ·exfalso;linarith only[hg,high.eq,wax0,q3,q7,q8]
        ·rcases splitMultiple53 hwke (by decide) (70) with q8|q8
         ·rcases splitMultiple53 h.hd (by decide) (4) with j2|j2
          ·linarith only[w3,w9,t9,w6,m3,m2,ut,high.eq,q6,wax0,wax1,wax2,q0,j6,q9,q1,q2,j2]
          ·exfalso;linarith only[t9,w0,w1,w8,hg,lm,wax0,q8,j2]
         ·rcases step53 e (0) with j2|j2
          ·exfalso;linarith only[w8,j1,q7,j2]
          ·rcases splitMultiple53 hgap (by decide) (11) with j7|j7
           ·exfalso;linarith only[hg,high.eq,wax0,q7,q8,j7]
           ·rcases splitMultiple53 hkpe (by decide) (14) with f1|f1
            ·exfalso;linarith only[t9,w8,high.eq,q6,wax0,j1,j7,f1]
            ·exfalso;linarith only[t9,hg,high.eq,wax0,q3,j7,f1]
       ·rcases splitMultiple53 hgap (by decide) (11) with q7|q7
        ·linarith only[w3,w9,t8,w6,m3,m2,ut,high.eq,q6,wax0,wax1,wax2,q0,j1,q9,q1,q3,q7]
        ·rcases splitMultiple53 h.hd (by decide) (4) with q8|q8
         ·exfalso;linarith only[high.eq,q6,q3,q7,q8]
         ·rcases splitMultiple53 hkpe (by decide) (16) with j2|j2
          ·exfalso;linarith only[t8,w8,high.eq,q6,wax0,j1,q8,j2]
          ·rcases splitMultiple53 hgap (by decide) (13) with j7|j7
           ·linarith only[w3,w9,t8,w6,m3,m2,ut,high.eq,q6,wax0,wax1,wax2,q0,j1,q9,q1,q8,j7]
           ·rcases splitMultiple53 hkpe (by decide) (17) with f1|f1
            ·rcases step53 p (213) with j9|j9
             ·exfalso;linarith only[t9,w0,w1,high.eq,q6,wax0,j1,q9,q8,f1,j9]
             ·linarith only[w3,w9,w8,m3,m2,ut,lm,high.eq,q6,wax0,wax1,wax2,q0,j1,q1,j7,f1,j9]
            ·rcases splitMultiple53 hrp (by decide) (-15) with j9|j9
             ·rcases splitMultiple53 hwke (by decide) (97) with f3|f3
              ·rcases splitMultiple53 h4 (by decide) (33) with f8|f8
               ·rcases step53 e (0) with y9|y9
                ·exfalso;linarith only[w8,high.eq,q6,wax0,j1,j9,f8,y9]
                ·linarith only[w3,w9,w1,w8,m3,m2,ut,high.eq,q6,wax0,wax1,wax2,q0,j6,q9,q1,j9,y9]
               ·exfalso;linarith only[t9,w0,w1,w8,hg,lm,wax0,f3,f8]
              ·rcases splitMultiple53 h.hd (by decide) (5) with f8|f8
               ·exfalso;linarith only[q6,wax0,j9,f3,f8]
               ·linarith only[w3,w9,w6,w8,m3,m2,ut,lm,high.eq,q6,wax0,wax1,wax2,q0,j1,q9,q1,f8]
             ·linarith only[w3,w9,w6,m3,m2,ut,lm,high.eq,q6,wax0,wax1,wax2,q0,j6,q9,q1,f1,j9]
     ·linarith only[w3,w9,t9,w6,m3,m2,t4,hmin,high.eq,high.w2,q6,wax0,wax1,wax2,q9,q1,j3,f9]
    ·rcases h.vCases with q1|⟨q1,j3,f4,f0,g1,f9⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with q2|q2
      ·rcases step53 k (53) with q3|q3
       ·exfalso;linarith only[t9,hmin,lm,high.eq,q6,wax0,j1,q1,q3]
       ·rcases splitMultiple53 hwke (by decide) (69) with q7|q7
        ·linarith only[w3,w9,t9,w6,w8,m3,m2,ut,hg,high.eq,wax0,wax1,wax2,q0,q9,q1,q3,q7]
        ·rcases splitMultiple53 h.hd (by decide) (4) with q8|q8
         ·linarith only[w3,w9,t9,w6,m3,m2,ut,high.eq,q6,wax0,wax1,wax2,q0,q9,q1,q3,q7,q8]
         ·rcases splitMultiple53 hkpe (by decide) (17) with j2|j2
          ·exfalso;linarith only[w6,w8,lm,high.eq,q6,wax0,j1,q1,q8,j2]
          ·rcases splitGap53 h.q.hp (by decide) (27) with j7|j7
           ·linarith only[w3,w9,t9,w6,m3,m2,ut,lm,high.w5,q6,wax0,wax1,wax2,q0,q9,q1,j2,j7]
           ·rcases splitMultiple53 hgap (by decide) (14) with f1|f1
            ·linarith only[w3,w9,t9,w6,m3,m2,ut,lm,high.eq,q6,wax0,wax1,wax2,q0,q9,q1,j7,f1]
            ·rcases splitMultiple53 h.hd (by decide) (5) with j9|j9
             ·exfalso;linarith only[high.eq,q6,j7,f1,j9]
             ·rcases splitMultiple53 hgap (by decide) (16) with f3|f3
              ·linarith only[w3,w9,t9,w6,m3,m2,ut,lm,high.eq,q6,wax0,wax1,wax2,q0,q9,q1,j9,f3]
              ·linarith only[w3,w9,t9,w6,m3,m2,ut,lm,high.eq,q6,wax0,wax1,wax2,q0,q9,q1,q2,f3]
      ·exfalso;linarith only[t9,w8,lm,high.eq,high.w2,j1,q2]
     ·exfalso;linarith only[t9,w6,high.w2,j6,q1,j3]
    ·linarith only[w3,w9,t8,w0,m3,m2,ut,hmin,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,j1,q9]
    ·linarith only[w3,w9,t8,w0,m3,m2,ut,hmin,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,j1,q9]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[w3,w4,w9,t9,w0,m3,m2,t4,t6,ut,av,hmin,lm,high.eq,high.w2,q6,wax0,wax1]
    ·linarith only[w3,w4,w9,t9,w0,m3,m2,t4,t6,ut,av,hmin,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t9,w6,m4,m2,t7,t4,ut,av,hmin,lm,la,high.eq,high.w2,q6,f6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t9,w6,m4,m2,t7,t4,ut,av,cm,hmin,lm,la,high.eq,high.w2,q6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w4,w9,t9,w6,m4,m2,t7,t4,ut,av,hmin,lm,la,high.eq,high.w2,q6,f6,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsFreshA6464

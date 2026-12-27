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
theorem cost70A1024x142q3:Rules53 .a 1024 ⟨1482289952,1461990943,-1628392799,458434939,870105245,-1328524184,0,0,349534699,2198626429,29599750,44318579,-794729173,178383529,54047985,44194888,29730571⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w3:=h.q.hr;have w6:=h.q.hX;have w8:=h.limit;have w9:=h.cz;have m0:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q5,q6,j8,g6⟩|⟨q5,q6,j8,g6,y6⟩|⟨q5,q6⟩|⟨q5,q6,j8⟩|⟨q5,q6⟩|⟨q5,q6,j8⟩|⟨q5,q6,j8⟩|⟨q5,q6⟩
  ·linarith only[t9,w1,m0,h.so,w9,t4,t1,un,ue,ezr,erz,q5,q6,j8,g6]
  ·linarith only[t9,w1,m0,h.so,t4,t1,un,ue,ezr,erz,q5,q6,j8,g6,y6]
  ·rcases h.noGPay with q1|⟨q1,f7⟩|q1
   ·exfalso;linarith only[t5,t7,t8,h.b0,h.so,az,hz.hw,q5,q1]
   ·rcases h.cash67 with q2|⟨q2,q7⟩
    ·exfalso;linarith only[q1,q2]
    ·linarith only[t9,w0,w6,t7,w3,m0,w9,t3,ue,ezr,erz,az,hz.hw,q5,q6,q7]
   ·rcases h.zeros60 with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,j9,f0⟩|⟨q2,q7,j9,f0⟩|⟨q2,q7,j9,f0⟩|⟨q2,q7,j9,f0⟩|⟨q2,q7,j9,f0⟩
    ·rcases h.cash67 with q0|⟨q0,j7⟩
     ·exfalso;linarith only[q2,q0]
     ·linarith only[t9,w0,w6,t7,w3,m0,w9,ez,ezr,erz,az,hz.hw,q5,q6,q1,j7]
    ·linarith only[t9,w0,w6,t6,w1,m0,w9,w8,t1,un,ez,ezr,q5,q6,q1,q7]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j7⟩|q0|q0|q0
     ·exfalso;linarith only[q2,q0]
     ·exfalso;linarith only[q7,q0]
     ·linarith only[t9,w0,w6,t5,w1,t7,w3,m0,w9,ut,erz,q5,q6,q2,f0,q0]
     ·linarith only[t9,w0,w6,t5,t7,t8,w3,m0,w9,w8,ut,erz,q5,q6,q2,q0]
     ·linarith only[t9,w0,w6,t5,t7,m0,w9,w8,t1,un,ezr,erz,q5,q6,q0,j7]
     ·linarith only[t9,w0,w6,t5,t7,t8,m0,w9,ut,ezr,erz,q5,q6,q2,j9,q0]
     ·linarith only[t9,w0,w6,t5,t7,t8,m0,w9,w8,t1,un,ezr,erz,q5,q6,q0]
     ·linarith only[t9,w0,w6,t5,t7,t8,m0,w9,w8,t1,un,ezr,erz,q5,q6,q0]
    ·rcases h.zero66 with q0|q0|q0|q0
     ·exfalso;linarith only[q2,q0]
     ·exfalso;linarith only[q7,q0]
     ·rcases h.alignedZero73 q2 q7 with ⟨q3,alignedPay⟩|⟨⟨q3,j5⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
      ·rcases alignedPay with q4|q4
       ·linarith only[t9,w0,w6,t5,w1,w3,m0,w9,ut,erz,hz.hw,q5,q6,q2,q3,q4]
       ·linarith only[t9,w0,w6,t5,t8,w3,m0,w9,w8,ut,erz,hz.hw,q5,q6,q2,q4]
      ·rcases alignedPay with q4|⟨q4,q8⟩
       ·linarith only[t9,w0,w6,w1,w3,m0,w9,ut,ezr,erz,q5,q6,q2,q0,j5,q4]
       ·linarith only[t9,w0,w6,w3,m0,w9,w8,ut,ezr,erz,q5,q6,q2,q0,q4,q8]
      ·linarith only[t9,w0,w6,w1,w3,m0,w9,ut,ezr,erz,q5,q6,q2,f0,q0,q3]
      ·rcases alignedPay with q4|q4
       ·linarith only[t9,w0,w6,w1,w3,m0,w9,ut,ezr,erz,q5,q6,q2,q0,q3,q4]
       ·linarith only[t9,w0,w6,t8,w3,m0,w9,w8,ut,ezr,erz,q5,q6,q2,q0,q4]
      ·linarith only[t9,w0,w6,t5,t7,t8,w3,m0,w9,w8,ut,erz,q5,q6,q2,q3]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j5⟩|q3|q3|q3
      ·exfalso;linarith only[q2,q3]
      ·exfalso;linarith only[q7,q3]
      ·linarith only[t9,w0,w6,w1,t7,m0,w9,t1,un,ezr,erz,q5,q6,f0,q0,q3]
      ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,ut,ezr,erz,q5,q6,q2,q0,j5]
      ·linarith only[t9,w0,w6,t7,w3,h.q.ha,m0,w9,re,ut,erz,q5,q6,q2,f0,q3]
      ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,ut,ezr,erz,q5,q6,q2,q0,q3]
      ·linarith only[t9,w0,w6,t5,t7,w3,m0,w9,ut,erz,q5,q6,q2,j9,q0,q3]
    ·linarith only[t9,w0,w6,t7,w3,m0,w9,re,ut,ez,erz,q5,q6,q2,j9,f0]
    ·rcases h.alignedZero73 q2 q7 with ⟨q0,alignedPay⟩|⟨⟨q0,j7⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
     ·rcases alignedPay with q3|q3
      ·linarith only[t9,w0,w6,t5,w1,t7,w3,m0,w9,ut,erz,q5,q6,q2,q0,q3]
      ·linarith only[t9,w0,w6,t5,t7,w3,m0,w9,w8,ut,ez,erz,q5,q6,q2,q3]
     ·rcases alignedPay with q3|⟨q3,j5⟩
      ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,ut,ezr,erz,q5,q6,q2,j7,q3]
      ·linarith only[t9,w0,w6,t7,w3,m0,w9,w8,ut,ez,ezr,erz,q5,q6,q2,j5]
     ·linarith only[t9,w0,w6,t5,t7,w3,m0,w9,ut,ez,erz,q5,q6,q2,f0,q0]
     ·rcases alignedPay with q3|q3
      ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,ut,ezr,erz,q5,q6,q2,q0,q3]
      ·linarith only[t9,w0,w6,t5,w3,m0,w9,w8,ut,ez,ezr,erz,q5,q6,q2,q3]
     ·linarith only[t9,w0,w6,t5,t7,w3,m0,w9,w8,ut,ez,erz,q5,q6,q2,q0]
    ·rcases h.alignedZero73 q2 q7 with ⟨q0,alignedPay⟩|⟨⟨q0,j7⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
     ·rcases alignedPay with q3|q3
      ·linarith only[t9,w0,w6,t5,w1,t7,w3,m0,w9,ut,erz,q5,q6,q2,q0,q3]
      ·linarith only[t9,w0,w6,t5,t7,w3,m0,w9,w8,ut,ez,erz,q5,q6,q2,q3]
     ·rcases alignedPay with q3|⟨q3,j5⟩
      ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,ut,ezr,erz,q5,q6,q2,j7,q3]
      ·linarith only[t9,w0,w6,t7,w3,m0,w9,w8,ut,ez,ezr,erz,q5,q6,q2,j5]
     ·linarith only[t9,w0,w6,t5,t7,w3,m0,w9,ut,ez,erz,q5,q6,q2,f0,q0]
     ·rcases alignedPay with q3|q3
      ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,ut,ezr,erz,q5,q6,q2,q0,q3]
      ·linarith only[t9,w0,w6,t5,w3,m0,w9,w8,ut,ez,ezr,erz,q5,q6,q2,q3]
     ·linarith only[t9,w0,w6,t5,t7,w3,m0,w9,w8,ut,ez,erz,q5,q6,q2,q0]
  ·linarith only[t9,w0,w6,t7,m0,t3,re,rb,ez,ezr,erz,az,hz.hw,q5,q6,j8]
  ·linarith only[t9,w0,w6,t7,m0,w9,t3,re,rb,ez,ezr,erz,az,hz.hw,q5,q6]
  ·rcases h.fix with q1|⟨q1,f7,g0⟩
   ·rcases splitGap53 h.q.hp (by decide) (127) with q2|q2
    ·exfalso;linarith only[t7,ez,kwz,q5,q2]
    ·rcases h.neg hz with q0|⟨q0,j7⟩
     ·rcases h.vCases with q3|⟨q3,j5,f3,f1,g7,o2⟩
      ·linarith only[t9,w0,t6,w1,h.b0,h.so,w9,t4,ut,q5,q6,j8,q1,q2,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[t9,w0,w1,m0,w9,t4,t1,q5,q6,j8,q0,q3,f1,o2,ve]
     ·linarith only[t9,w0,w1,m0,w9,t4,ut,ez,q5,q6,j8,q1,q2,q0,j7]
   ·rcases h.cash67 with q2|⟨q2,q7⟩
    ·exfalso;linarith only[q1,q2]
    ·rcases h.uCases with q0|⟨q0,j7,g2,g5,g8⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with q3|q3
      ·exfalso;linarith only[t7,ez,kwz,q5,q3]
      ·linarith only[t9,w0,t6,w1,h.b0,h.so,w9,t4,q5,q6,j8,q1,f7,q0,q3]
     ·rcases splitGap53 h.q.hp (by decide) (127) with q3|q3
      ·exfalso;linarith only[t7,ez,kwz,q5,q3]
      ·rcases step53 T (10) with q4|q4
       ·linarith only[t9,w0,t6,w1,m0,w9,uk,q5,q6,j8,f7,q7,q0,g2,q3,q4]
       ·rcases splitGap53 h.modT (by decide) (2) with q9|q9
        ·exfalso;linarith only[um,q4,q9]
        ·linarith only[t9,w0,t6,w1,m0,w9,t4,um,uk,q6,j8,f7,q3,q9]
  ·linarith only[t9,w0,w6,w1,m0,t4,um,ut,uv,uk,ez,kwz,q5,q6,j8]
  ·linarith only[t9,w0,w6,w1,m0,w9,t4,um,ut,uv,uk,ez,kwz,q5,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pos;have t5:=h.q.he.1;have w0:=h.q.hL;have w1:=h.q.hi;have w6:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q5,q6⟩|⟨q5,q6,j8⟩|⟨q5,q6,j8⟩|⟨q5,q6⟩
  ·rcases hf with q1|q1
   ·linarith only[w0,w6,w1,h.q.hK,h.bi,h.cz,t4,ut,uv,uk,cm,hg,ie,q6,q1]
   ·linarith only[w0,w6,t5,w1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t4,h.pay.pole.1,av,cm,hg,q5,q6,q1]
  ·rcases hf with q1|q1
   ·linarith only[w0,w6,t5,w1,h.b0,h.so,h.cz,t4,ut,uv,cm,hg,ie,q5,j8,q1]
   ·linarith only[w0,w6,t5,w1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t4,h.pay.pole.1,av,cm,hg,q6,j8,q1]
  ·linarith only[w6,t5,w1,h.b0,h.so,h.cz,t4,ut,uv,cm,hg,ie,gr,q5,q6,j8]
  ·linarith only[w0,w6,w1,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,gr,her,hw,q5,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t5:=h.q.he.1;have t7:=h.q.hv.1;have t9:=h.q.hc;have w1:=h.q.hi;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with j3|j3
  ·specialize eqn j3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[t9,t5,w1,t7,h.q.ha,m1,m2,w9,t4,t1,av,hg,hk,hL,hX,wax0,wax1,q1]
    ·linarith only[t9,t5,w1,m1,m2,w9,t4,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[t9,t5,w1,t7,h.q.ha,m1,m2,w9,t4,t1,av,hg,hk,wax0,wax1,wax2,wax3,q1]
    ·linarith only[t9,t5,w1,m1,m2,w9,t4,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[t9,t5,w1,t7,h.q.ha,m1,m2,w9,t4,t1,av,hg,hk,wax0,wax1,wax2,wax3,q1]
    ·linarith only[t9,t5,w1,m1,m2,w9,t4,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q1]
   ·linarith only[t9,t5,w1,m1,m2,w9,t4,t1,un,ur,hk,rv,j3,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[t5,w1,t7,h.q.ha,m1,m2,w9,t4,t1,av,cm,hs,hX,lmu,xmu,j3,y,q1]
   ·rcases nearDiv53 nuq with q2|⟨q2,q7⟩
    ·linarith only[t5,w1,m1,m2,w9,t4,ut,uv,cm,ie,hk,lmu,xmu,j3,y,q1,q2]
    ·rcases h.bucket hg with q0|⟨q0,j7⟩|⟨q0,j7⟩|⟨q0,j7⟩
     ·exfalso;linarith only[j3,q0]
     ·linarith only[t5,w1,m1,m2,w9,t4,t1,un,ur,hk,rv,xmu,j3,y,q2,q7,j7]
     ·linarith only[t5,w1,m1,m2,w9,t4,t1,un,ur,hk,rv,xmu,y,q2,q7,q0,j7]
     ·linarith only[t5,w1,m1,m2,w9,t4,ut,ur,cm,ie,hk,rv,xmu,y,q1,q2,j7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w4:=h.q.ha;have w6:=h.q.hX;have w9:=h.cz;have m0:=h.bi;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j3|⟨j3,g3⟩|⟨j3,g3⟩|⟨j3,g3⟩
  ·specialize one j3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·linarith only[t9,w6,t7,m1,m2,w9,t4,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t9,w0,w6,t5,w1,t7,m1,m2,w9,t4,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[t9,t5,w1,t7,m1,m2,w9,t4,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (358) with q1|q1
    ·rcases step53 r (716) with q2|q2
     ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,high.eq,wax0,q2]
     ·linarith only[t9,w0,t7,w4,m1,w9,t4,ut,av,hg,la,high.eq,wax0,wax1,wax2,q1,q2]
    ·rcases h.uCases with q2|⟨q2,q7,j9,f0,y2⟩
     ·linarith only[t9,w0,t5,w1,m1,m2,w9,t4,t1,ie,j3,wax0,wax1,wax2,q1,q2]
     ·rcases step53 r (718) with q0|q0
      ·exfalso;linarith only[t7,m1,m2,hg,ie,high.eq,wax0,q1,j9,q0]
      ·linarith only[t9,w0,t5,w1,m1,m2,w9,t4,uv,j3,wax0,wax1,wax2,q2,q7,q0]
   ·rcases h.mains60 high with ⟨q1,f7⟩|⟨q1,f7,g0,f9⟩|⟨q1,f7,g0,f9⟩|⟨q1,f7,g0,f9,y5⟩|⟨q1,f7,g0,f9,y5⟩
    ·rcases h.cash67 with q2|⟨q2,q7⟩
     ·exfalso;linarith only[q1,q2]
     ·rcases splitGap53 h.q.hp (by decide) (341) with q0|q0
      ·rcases splitGap53 h.modT (by decide) (343) with q3|q3
       ·rcases step53 r (682) with q4|q4
        ·exfalso;linarith only[t7,t8,w4,hg,ie,lm,q4]
        ·rcases h.vCases with q9|⟨q9,g1,y8,y9,g9,o0⟩
         ·rcases h.uCases with j0|⟨j0,o4,o1,o5,o6⟩
          ·rcases splitGap53 h.modT (by decide) (342) with j6|j6
           ·linarith only[t9,w6,w1,m0,w9,lm,high.eq,j3,wax0,wax1,wax2,q7,q0,q4,q9,j0,j6]
           ·rcases step53 k (853) with j1|j1
            ·linarith only[t9,w6,m0,w9,lm,high.eq,j3,wax0,wax1,wax2,q7,q0,q3,q4,q9,j0,j1]
            ·linarith only[t9,w6,w1,w4,m0,w9,j3,wax0,wax1,wax2,q7,q0,q3,q4,q9,j0,j1]
          ·exfalso;linarith only[t6,t7,t8,hg,lm,q0,o1]
         ·exfalso;linarith only[q1,g9]
       ·rcases step53 r (682) with q4|q4
        ·exfalso;linarith only[t7,t8,w4,hg,ie,lm,q4]
        ·rcases h.vCases with q9|⟨q9,g1,y8,y9,g9,o0⟩
         ·rcases h.uCases with j0|⟨j0,o4,o1,o5,o6⟩
          ·rcases step53 p (1310) with j6|j6
           ·rcases step53 b (0) with j1|j1
            ·rcases step53 i (0) with j2|j2
             ·exfalso;linarith only[t3,high.eq,high.w5,j3,wax0,q0,q4,j6,j2]
             ·rcases step53 T (1379) with j4|j4
              ·linarith only[t9,w6,t7,w9,ie,lm,high.eq,j3,wax0,wax1,wax2,q7,q4,j0,j1,j2,j4]
              ·rcases step53 k (852) with f2|f2
               ·exfalso;linarith only[t7,t8,ie,lm,high.eq,j3,wax0,f2]
               ·linarith only[t9,w6,w9,t3,ie,high.eq,j3,wax0,wax1,wax2,q7,q4,q9,j0,j1,j2,f2]
            ·rcases step53 T (1379) with j2|j2
             ·rcases step53 p (1295) with j4|j4
              ·exfalso;linarith only[t7,un,ie,lm,high.eq,j3,wax0,q7,q0,q4,j2,j4]
              ·linarith only[t9,w6,m0,w9,lm,high.eq,j3,wax0,wax1,wax2,q7,q0,q4,q9,j0,j1,j4]
             ·rcases step53 k (852) with j4|j4
              ·exfalso;linarith only[t7,t8,ie,lm,high.eq,j3,wax0,j4]
              ·linarith only[t9,w6,m0,w9,t3,high.eq,j3,wax0,wax1,wax2,q7,q0,q4,q9,j0,j1,j4]
           ·rcases step53 b (0) with j1|j1
            ·rcases step53 i (0) with j2|j2
             ·linarith only[t9,w6,w9,t3,lm,high.eq,j3,wax0,wax1,wax2,q0,q3,q4,q9,j0,j1,j2]
             ·linarith only[t9,w6,w9,ie,lm,high.eq,j3,wax0,wax1,wax2,q3,q4,q9,j0,j6,j1,j2]
            ·linarith only[t9,w6,m0,w9,lm,high.eq,j3,wax0,wax1,wax2,q0,q3,q4,q9,j0,j6,j1]
          ·exfalso;linarith only[t6,t7,t8,hg,lm,q0,o1]
         ·exfalso;linarith only[un,q3,g9]
      ·rcases h.uCases with q3|⟨q3,j5,f3,f1,g7⟩
       ·rcases step53 p (1328) with q4|q4
        ·rcases step53 T (1364) with q9|q9
         ·rcases step53 k (853) with j0|j0
          ·exfalso;linarith only[t7,un,ie,lm,high.eq,high.w5,j3,wax0,q7,q4,q9,j0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,j3,wax0,wax1,wax2,q7,q3,q4,q9,j0]
         ·rcases step53 k (853) with j0|j0
          ·linarith only[t9,w6,t7,m0,w9,t3,ie,high.eq,high.w5,j3,wax0,wax1,wax2,q7,q0,q3,j0]
          ·linarith only[t9,w6,t8,m0,w9,t3,ie,high.eq,j3,wax0,wax1,wax2,q7,q0,q3,q4,j0]
        ·rcases step53 k (853) with q9|q9
         ·linarith only[t9,w6,t7,m0,w9,ie,high.eq,high.w5,j3,wax0,wax1,wax2,q7,q0,q3,q4,q9]
         ·linarith only[t9,w6,t5,w1,m0,w9,t3,ie,high.eq,j3,wax0,wax1,wax2,q7,q0,q3,q9]
       ·rcases step53 k (853) with q4|q4
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q9|q9
         ·exfalso;linarith only[t7,ay,ie,lm,high.eq,j3,wax0,q0,q4,q9]
         ·rcases step53 r (684) with j0|j0
          ·exfalso;linarith only[t7,ya,hg,ie,lm,q0,q9,j0]
          ·linarith only[t9,w6,t7,m0,w9,t3,um,ie,high.eq,high.w5,j3,wax0,wax1,wax2,q7,q4,j0]
        ·rcases step53 r (684) with q9|q9
         ·exfalso;linarith only[hg,high.eq,wax0,f3,q4,q9]
         ·rcases splitGap53 h.q.hp (by decide) (342) with j0|j0
          ·linarith only[t9,w6,w1,m0,w9,t3,uv,high.eq,j3,wax0,wax1,wax2,q7,q3,q4,q9,j0]
          ·linarith only[t9,w6,t5,w1,m0,w9,t3,uv,high.eq,j3,wax0,wax1,wax2,q7,q3,q4,j0]
    ·rcases splitGap53 h.q.hp (by decide) (341) with q2|q2
     ·rcases step53 r (682) with q0|q0
      ·exfalso;linarith only[t7,t8,w4,hg,lm,high.eq,f7,q0]
      ·rcases h.vCases with q3|⟨q3,j5,f3,f1,g7,o2⟩
       ·linarith only[t9,w6,m0,w9,ut,high.eq,j3,wax0,wax1,wax2,q1,f7,g0,f9,q2,q0,q3]
       ·exfalso;linarith only[t6,t8,hg,high.eq,high.w2,q2,q3,j5]
     ·rcases h.vCases with q0|⟨q0,j7,g2,g5,g8,y3⟩
      ·rcases h.highCash64 high with ⟨q3,j5⟩|q3|⟨q3,j5,f3,f1⟩|⟨q3,j5,f3,f1⟩
       ·exfalso;linarith only[q1,q3]
       ·linarith only[t9,w6,t5,w1,m0,w9,ut,high.eq,j3,wax0,wax1,wax2,q1,f9,q2,q0,q3]
       ·linarith only[t9,w6,t5,w1,m0,w9,ut,high.eq,j3,wax0,wax1,wax2,q1,f7,q0,j5,f1]
       ·linarith only[t9,w6,w1,m0,w9,ut,high.eq,j3,wax0,wax1,wax2,q1,f7,q2,q0,f3,f1]
      ·linarith only[t9,w6,w1,m0,w9,t1,ie,high.eq,j3,wax0,wax1,wax2,f9,q2,q0,j7,y3]
    ·rcases h.vCases with q2|⟨q2,q7,j9,f0,y2,y4⟩
     ·rcases step53 k (853) with q0|q0
      ·exfalso;linarith only[t6,lm,high.eq,j3,wax0,f7,q2,q0]
      ·linarith only[t9,w6,w1,w4,m0,w9,ut,high.eq,j3,wax0,wax1,wax2,q1,g0,f9,q2,q0]
     ·exfalso;linarith only[t6,w1,high.w2,g0,q2,q7]
    ·linarith only[t9,w6,t5,t7,m0,w9,ut,ie,lm,high.eq,j3,wax0,wax1,wax2,q1,f7,f9]
    ·linarith only[t9,w6,t5,t7,m0,w9,ut,ie,lm,high.eq,j3,wax0,wax1,wax2,q1,f7,f9]
   ·rcases se j3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t9,w0,w6,t5,w4,m0,w9,t1,t3,av,ie,lm,high.eq,high.w2,j3,wax0,wax1]
    ·linarith only[t9,w0,w6,t5,w4,m0,w9,t1,t3,av,ie,lm,high.eq,high.w2,j3,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t5,w1,t7,m1,w9,t4,ut,av,lm,la,high.eq,high.w2,j3,g3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t5,w1,t7,m1,w9,t4,ut,av,lm,la,high.eq,high.w2,j3,g3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t5,w1,m1,w9,t4,t1,ut,av,lm,la,high.eq,high.w2,j3,g3,y]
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
theorem cost70A128x108q3:Rules53 .a 128 ⟨1531285918,1445650281,-1612933931,461783318,854035897,-1315803215,0,0,358992334,1018674500,29368459,79535198,-784835224,181655025,53492838,38910853,30275821⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w3:=h.q.hr;have w6:=h.q.hX;have w8:=h.limit;have w9:=h.cz;have m0:=h.bi;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q5,q6,j8,g6⟩|⟨q5,q6,j8,g6,y6⟩|⟨q5,q6⟩|⟨q5,q6,j8⟩|⟨q5,q6⟩|⟨q5,q6,j8⟩|⟨q5,q6,j8⟩|⟨q5,q6⟩
  ·linarith only[t9,w1,m0,w9,t4,t1,re,ur,ue,ezr,erz,q5,q6,j8,g6]
  ·linarith only[t9,w1,m0,t4,t1,re,ur,ue,ezr,erz,q5,q6,j8,g6,y6]
  ·rcases h.fix with q1|⟨q1,f7,g0⟩
   ·rcases h.zeros60 with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,j9,f0⟩|⟨q2,q7,j9,f0⟩|⟨q2,q7,j9,f0⟩|⟨q2,q7,j9,f0⟩|⟨q2,q7,j9,f0⟩
    ·exfalso;linarith only[q1,q2]
    ·linarith only[t9,w0,w6,t7,t8,m0,w9,w8,ut,rb,ez,ezr,q5,q6,q1,q7]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j7⟩|q0|q0|q0
     ·exfalso;linarith only[q1,q0]
     ·exfalso;linarith only[q7,q0]
     ·linarith only[t9,w0,w6,t5,w1,t7,w3,m0,w9,ut,erz,q5,q6,q1,f0,q0]
     ·linarith only[t9,w0,w6,t5,t7,t8,w3,m0,w9,w8,ut,erz,q5,q6,q1,q0]
     ·linarith only[t9,w0,w6,t5,t7,m0,w9,w8,t1,un,ezr,erz,q5,q6,q0,j7]
     ·linarith only[t9,w0,w6,t5,t8,w3,m0,w9,ut,erz,hz.hw,q5,q6,q1,j9,q0]
     ·linarith only[t9,w0,w6,t5,t7,t8,m0,w9,w8,t1,un,ezr,erz,q5,q6,q0]
     ·linarith only[t9,w0,w6,t5,t7,t8,m0,w9,w8,t1,un,ezr,erz,q5,q6,q0]
    ·rcases h.zero66 with q0|q0|q0|q0
     ·exfalso;linarith only[q1,q0]
     ·exfalso;linarith only[q7,q0]
     ·rcases h.alignedZero73 q2 q7 with ⟨q3,alignedPay⟩|⟨⟨q3,j5⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
      ·rcases alignedPay with q4|q4
       ·linarith only[t9,w0,w6,t5,w1,w3,m0,w9,ut,erz,hz.hw,q5,q6,q1,q3,q4]
       ·linarith only[t9,w0,w6,t5,t8,w3,m0,w9,w8,ut,erz,hz.hw,q5,q6,q1,q4]
      ·rcases alignedPay with q4|⟨q4,q8⟩
       ·linarith only[t9,w0,w6,w1,w3,m0,w9,ut,ezr,erz,q5,q6,q1,q0,j5,q4]
       ·linarith only[t9,w0,w6,t8,w3,m0,w9,w8,ut,ezr,erz,q5,q6,q1,q0,q8]
      ·linarith only[t9,w0,w6,w1,w3,m0,w9,ut,av,erz,q5,q6,q1,f0,q0,q3]
      ·rcases alignedPay with q4|q4
       ·linarith only[t9,w0,w6,w1,w3,m0,w9,ut,ezr,erz,q5,q6,q1,q0,q3,q4]
       ·linarith only[t9,w0,w6,t8,w3,m0,w9,w8,ut,ezr,erz,q5,q6,q1,q0,q4]
      ·linarith only[t9,w0,w6,t5,t7,t8,w3,m0,w9,w8,ut,erz,q5,q6,q1,q3]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j5⟩|q3|q3|q3
      ·exfalso;linarith only[q1,q3]
      ·exfalso;linarith only[q7,q3]
      ·linarith only[t9,w0,w6,w1,t7,m0,w9,t1,un,ezr,erz,q5,q6,f0,q0,q3]
      ·linarith only[t9,w0,w6,t5,w1,t7,m0,w9,t1,un,ezr,erz,q5,q6,q0,q3]
      ·linarith only[t9,w0,w6,t5,w1,t7,m0,w9,t1,un,ezr,erz,q5,q6,f0,q3]
      ·linarith only[t9,w0,w6,t5,w1,t7,m0,w9,t1,un,ezr,erz,q5,q6,q0,q3]
      ·linarith only[t9,w0,w6,t5,t7,w3,m0,w9,ut,erz,q5,q6,q1,j9,q0,q3]
    ·linarith only[t9,w0,w6,t7,w3,m0,w9,re,ut,ez,erz,q5,q6,q1,j9,f0]
    ·rcases h.noGPay with q0|⟨q0,j7⟩|q0
     ·exfalso;linarith only[t5,t7,t8,m1,m2,az,hz.hw,q5,q0]
     ·exfalso;linarith only[q1,q0]
     ·rcases h.alignedZero73 q2 q7 with ⟨q3,alignedPay⟩|⟨⟨q3,j5⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
      ·rcases alignedPay with q4|q4
       ·linarith only[t9,w0,w6,t5,w1,t7,w3,m0,w9,ut,erz,q5,q6,q1,q3,q4]
       ·linarith only[t9,w0,w6,t5,t7,t8,w3,m0,w9,w8,ut,erz,q5,q6,q1,q4]
      ·rcases alignedPay with q4|⟨q4,q8⟩
       ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,ut,ezr,erz,q5,q6,q1,j5,q4]
       ·linarith only[t9,w0,w6,t7,w3,m0,w9,w8,ut,ez,ezr,erz,q5,q6,q1,q8]
      ·linarith only[t9,w0,w6,t5,t8,w3,m0,w9,ut,erz,hz.hw,q5,q6,q1,f0,q3]
      ·rcases alignedPay with q4|q4
       ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,ut,ezr,erz,q5,q6,q1,q3,q4]
       ·linarith only[t9,w0,w6,t7,t8,w3,m0,w9,w8,ut,ezr,erz,q5,q6,q1,q4]
      ·linarith only[t9,w0,w6,t5,t7,t8,w3,m0,w9,w8,ut,erz,q5,q6,q1,q3]
    ·rcases h.noGPay with q0|⟨q0,j7⟩|q0
     ·exfalso;linarith only[t5,t7,t8,m1,m2,az,hz.hw,q5,q0]
     ·exfalso;linarith only[q1,q0]
     ·rcases h.alignedZero73 q2 q7 with ⟨q3,alignedPay⟩|⟨⟨q3,j5⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
      ·rcases alignedPay with q4|q4
       ·linarith only[t9,w0,w6,t5,w1,t7,w3,m0,w9,ut,erz,q5,q6,q1,q3,q4]
       ·linarith only[t9,w0,w6,t5,t7,t8,w3,m0,w9,w8,ut,erz,q5,q6,q1,q4]
      ·rcases alignedPay with q4|⟨q4,q8⟩
       ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,ut,ezr,erz,q5,q6,q1,j5,q4]
       ·linarith only[t9,w0,w6,t7,w3,m0,w9,w8,ut,ez,ezr,erz,q5,q6,q1,q8]
      ·linarith only[t9,w0,w6,t5,t7,t8,w3,m0,w9,ut,erz,q5,q6,q1,f0,q3]
      ·rcases alignedPay with q4|q4
       ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,ut,ezr,erz,q5,q6,q1,q3,q4]
       ·linarith only[t9,w0,w6,t7,t8,w3,m0,w9,w8,ut,ezr,erz,q5,q6,q1,q4]
      ·linarith only[t9,w0,w6,t5,t7,t8,w3,m0,w9,w8,ut,erz,q5,q6,q1,q3]
   ·rcases h.cash67 with q2|⟨q2,q7⟩
    ·exfalso;linarith only[q1,q2]
    ·linarith only[t9,w0,w6,t5,w1,t7,w3,h.q.ha,m0,w9,t3,ur,erz,q5,q6,q7]
  ·linarith only[t9,w0,w6,t5,t7,w3,h.q.ha,m0,t3,rb,ez,ezr,erz,q5,q6,j8]
  ·linarith only[t9,w0,w6,t5,t7,w3,m0,w9,t3,av,rb,ez,ezr,erz,q5,q6]
  ·rcases h.vCases with q1|⟨q1,f7,g0,f9,y5,o3⟩
   ·rcases h.fix with q2|⟨q2,q7,j9⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
     ·exfalso;linarith only[t7,ez,kwz,q5,q0]
     ·rcases h.zeros60 with ⟨q3,j5⟩|⟨q3,j5⟩|⟨q3,j5,f3,f1⟩|⟨q3,j5,f3,f1⟩|⟨q3,j5,f3,f1⟩|⟨q3,j5,f3,f1⟩|⟨q3,j5,f3,f1⟩
      ·exfalso;linarith only[q2,q3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
       ·rcases step53 w (0) with q9|q9
        ·linarith only[t9,w0,w1,m0,w9,t4,ut,kwz,q5,q6,j8,q1,q2,q0,q9]
        ·linarith only[t9,w0,h.q.hK,m2,w9,t4,ut,ay,ez,q6,j8,q1,q2,q0,j5,q4,q9]
       ·rcases step53 w (0) with q9|q9
        ·linarith only[t9,w0,w1,m0,w9,t4,ut,kwz,q5,q6,j8,q1,q2,q0,q9]
        ·linarith only[t9,w0,t6,t7,m1,m2,w9,t4,ut,ez,q5,q6,j8,q2,q9]
      ·linarith only[t9,w0,t6,m1,m2,w9,t3,ut,ez,q5,q6,j8,q1,q2,j5,f3]
      ·linarith only[t9,w0,t6,w1,m1,m2,w9,ut,q5,q6,j8,q1,q2,j5,f3,f1]
      ·linarith only[t9,w0,t6,m1,m2,w9,t3,ut,ez,q5,q6,j8,q1,q2,j5,f3]
      ·linarith only[t9,w0,t6,w1,m1,m2,w9,ut,q5,q6,j8,q1,q2,j5,f3,f1]
      ·linarith only[t9,w0,t6,w1,m1,m2,w9,ut,q5,q6,j8,q1,q2,j5,f3,f1]
    ·rcases h.cash67 with q0|⟨q0,j7⟩
     ·exfalso;linarith only[q2,q0]
     ·rcases h.uCases with q3|⟨q3,j5,f3,f1,g7⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with q4|q4
       ·exfalso;linarith only[t7,ez,kwz,q5,q4]
       ·rcases splitGap53 h.modT (by decide) (0) with q9|q9
        ·exfalso;linarith only[q2,q3,q9]
        ·linarith only[t9,w0,t6,w1,m1,m2,w9,t4,q5,q6,j8,q1,q3,q4,q9]
      ·rcases splitGap53 h.q.hp (by decide) (15) with q4|q4
       ·exfalso;linarith only[t7,ez,kwz,q5,q4]
       ·rcases step53 T (10) with q9|q9
        ·linarith only[t9,w0,t6,w1,m0,w9,uk,q5,q6,j8,q1,j7,q3,f3,q4,q9]
        ·linarith only[t9,w0,t6,w1,m0,w9,t4,um,uk,q6,j8,q1,q4,q9]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
    rcases h.neg hz with q2|⟨q2,q7⟩
    ·linarith only[t9,w0,w1,m0,w9,t4,t1,q5,q6,j8,q1,f9,o3,ve,q2]
    ·linarith only[t9,w0,w1,m0,w9,t4,t1,kz,q5,q6,j8,q1,o3,ve,q7]
  ·linarith only[t9,w0,w6,w1,m0,t4,ut,uv,uk,ez,kz,kwz,q5,q6,j8]
  ·linarith only[t9,w0,w6,w1,m0,w9,t4,ut,uv,uk,ez,kz,kwz,q5,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t6:=h.q.he.2;have w0:=h.q.hL;have w1:=h.q.hi;have w6:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q5,q6⟩|⟨q5,q6,j8⟩|⟨q5,q6,j8⟩|⟨q5,q6⟩
  ·rcases hf with q1|q1
   ·linarith only[w0,w6,t6,w1,h.q.hK,h.bi,h.cz,t4,t1,un,uv,cm,hg,q6,q1]
   ·linarith only[w0,w6,t6,w1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t4,t1,av,cm,hg,q5,q6,q1]
  ·rcases hf with q1|q1
   ·linarith only[w0,w6,t6,w1,h.b0,h.so,h.cz,t4,t1,un,uv,cm,hg,q5,j8,q1]
   ·linarith only[w0,w6,t6,w1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t4,t1,av,cm,hg,q6,j8,q1]
  ·linarith only[w6,w1,h.b0,h.so,h.cz,t4,t1,ut,uv,cm,ie,gr,her,q5,q6,j8]
  ·linarith only[w0,w6,w1,h.q.hv.2,h.bi,h.cz,t1,h.pay.floor,uv,av,cm,ie,gr,her,hw,q5,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t9:=h.q.hc;have w1:=h.q.hi;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with j3|j3
  ·specialize eqn j3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[t9,t6,w1,t7,h.q.ha,m1,m2,w9,t4,t1,av,hg,hk,hL,hX,wax0,wax1,q1]
    ·linarith only[t9,t6,w1,m1,m2,w9,t4,t1,un,uv,hg,hk,hL,hX,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[t9,t6,w1,t7,h.q.ha,m1,m2,w9,t4,t1,av,hg,hk,wax0,wax1,wax2,wax3,q1]
    ·linarith only[t9,t6,w1,m1,m2,w9,t4,t1,un,uv,hg,hk,wax0,wax1,wax2,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[t9,t6,w1,t7,h.q.ha,m1,m2,w9,t4,t1,av,hg,hk,wax0,wax1,wax2,wax3,q1]
    ·linarith only[t9,t6,w1,m1,m2,w9,t4,t1,un,uv,hg,hk,wax0,wax1,wax2,wax3,q1]
   ·linarith only[t9,w1,m1,m2,w9,t4,t1,ut,ur,ue,hk,rv,j3,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[t6,w1,t7,h.q.ha,m1,m2,w9,t4,t1,av,cm,hk,hX,lmu,xmu,j3,y,q1]
   ·rcases nearDiv53 nuq with q2|⟨q2,q7⟩
    ·linarith only[t6,w1,m1,m2,w9,t4,t1,un,uv,cm,hk,lmu,xmu,j3,y,q1,q2]
    ·rcases h.bucket hg with q0|⟨q0,j7⟩|⟨q0,j7⟩|⟨q0,j7⟩
     ·exfalso;linarith only[j3,q0]
     ·linarith only[w1,m1,m2,w9,t4,t1,ut,ur,ue,hk,rv,xmu,j3,y,q2,q7,j7]
     ·linarith only[w1,m1,m2,w9,t4,t1,ut,ur,ue,hk,rv,xmu,y,q2,q7,q0,j7]
     ·linarith only[w1,m1,m2,w9,t4,t1,ut,ur,ue,cm,hk,rv,xmu,y,q2,q7,j7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w4:=h.q.ha;have w6:=h.q.hX;have w9:=h.cz;have m0:=h.bi;have m1:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j3|⟨j3,g3⟩|⟨j3,g3⟩|⟨j3,g3⟩
  ·specialize one j3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t7,t8,w4,m1,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t7,t8,w4,m1,h.so,hg,hw,high.eq,wax0]
   ·linarith only[t9,w6,t7,m1,h.so,w9,t4,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[t9,w0,w6,t5,w1,t7,m1,w9,t4,t1,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[t9,t5,w1,t7,m1,w9,t4,t1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with q1|q1
    ·linarith only[t9,w0,t7,m1,w9,t4,t1,un,av,hg,ie,la,high.eq,wax0,wax1,wax2,q1]
    ·rcases h.vCases with q2|⟨q2,q7,j9,f0,y2,y4⟩
     ·rcases h.uCases with q0|⟨q0,j7,g2,g5,g8⟩
      ·linarith only[t9,w0,t6,w1,m1,w9,t4,t1,la,high.eq,j3,wax1,wax2,q1,q2,q0]
      ·linarith only[t9,w0,t6,w1,m1,h.so,w9,t4,um,hg,high.eq,wax0,wax1,wax2,q2,j7,g2]
     ·linarith only[t9,w0,t6,w1,m1,h.so,w9,t4,t1,hg,high.eq,wax0,wax1,wax2,q2,q7,y4]
   ·rcases h.mains60 high with ⟨q1,f7⟩|⟨q1,f7,g0,f9⟩|⟨q1,f7,g0,f9⟩|⟨q1,f7,g0,f9,y5⟩|⟨q1,f7,g0,f9,y5⟩
    ·rcases h.cash67 with q2|⟨q2,q7⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[t9,w6,w1,m0,w9,t3,uv,av,ie,lm,high.eq,high.w2,j3,wax0,wax1,wax2,q7]
    ·rcases step53 p (373) with q2|q2
     ·linarith only[t9,w6,t7,t8,m0,w9,ut,ie,high.eq,j3,wax0,wax1,wax2,q1,g0,f9,q2]
     ·rcases h.vCases with q0|⟨q0,j7,g2,g5,g8,y3⟩
      ·rcases step53 b (0) with q3|q3
       ·linarith only[t9,w6,w4,w9,ut,lm,high.eq,high.w2,j3,wax0,wax1,wax2,q1,f9,q2,q0,q3]
       ·linarith only[t9,w6,t6,w4,m0,w9,ut,lm,high.eq,j3,wax0,wax1,wax2,q1,q2,q0,q3]
      ·linarith only[t9,w6,t6,w1,m0,w9,t1,high.eq,high.w2,j3,wax0,wax1,wax2,f9,q0,j7,y3]
    ·rcases h.vCases with q2|⟨q2,q7,j9,f0,y2,y4⟩
     ·linarith only[t9,w6,t6,w4,m0,w9,ut,lm,high.eq,j3,wax0,wax1,wax2,q1,f7,f9,q2]
     ·exfalso;linarith only[t6,w1,high.w2,g0,q2,q7]
    ·linarith only[t9,w6,t5,t7,m0,w9,ut,ie,lm,high.eq,j3,wax0,wax1,wax2,q1,f7,f9]
    ·linarith only[t9,w6,t5,t7,m0,w9,ut,ie,lm,high.eq,j3,wax0,wax1,wax2,q1,f7,f9]
   ·rcases se j3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t9,w0,w6,t6,t7,t8,m0,w9,t3,ut,av,lm,high.eq,high.w2,j3,wax0,wax1]
    ·linarith only[t9,w0,w6,t6,t7,t8,m0,w9,t3,ut,av,lm,high.eq,high.w2,j3,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t6,w1,m1,w9,t4,t1,ut,av,lm,la,high.eq,high.w2,j3,g3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t6,w1,m1,w9,t4,t1,ut,av,lm,la,high.eq,high.w2,j3,g3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t6,w1,m1,w9,t4,t1,ut,av,lm,la,high.eq,high.w2,j3,g3,y]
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
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem cost703x74q4:EvenRules53 32 ⟨2017870472,1236265091,-2322243505,640883560,697261361,-1163415306,-809773289,12581560,281417656,1972824275,27213467,23962430,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t9:=h.q.hc;have m0:=h.bi;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q1|q1|q1
  ·rcases h.zeros60 with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,j9,f0⟩|⟨q2,q7,j9,f0⟩|⟨q2,q7,j9,f0⟩|⟨q2,q7,j9,f0⟩|⟨q2,q7,j9,f0⟩
   ·linarith only[t9,t7,m0,m2,t4,un,yn,ez,ezr,erz,q1,q2]
   ·rcases step53 r (0) with q0|q0
    ·linarith only[t9,h.q.hi,m0,m2,t4,t1,re,un,yn,ezr,q1,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·linarith only[t9,h.q.hi,t7,m0,t4,t1,un,ay,erz,q1,q7,q0,q3]
     ·rcases step53 e (0) with q4|q4
      ·linarith only[t9,h.b0,m0,m2,t4,t1,un,ezr,q1,q0,q3,q4]
      ·linarith only[t9,t7,m0,m2,t4,t1,un,ay,ez,erz,q1,q7,q4]
   ·rcases step53 k (0) with q0|q0
    ·linarith only[t9,t7,h.b0,m2,t4,t1,un,ay,ez,q1,q7,j9,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·linarith only[t9,m0,m2,t4,t1,un,ay,ez,erz,az,q1,q0,q3]
     ·linarith only[t9,t6,h.q.hi,m0,m2,t4,t1,un,ya,ez,q1,q7,q3]
   ·rcases step53 w (1) with q0|q0
    ·linarith only[t9,t7,m0,t4,t1,un,ay,erz,az,q1,q7,j9,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·linarith only[t9,t7,h.b0,m2,t4,t1,un,ay,ez,q1,j9,q0,q3]
     ·linarith only[t9,t6,t7,m0,m2,t4,t1,un,ez,erz,q0,q3]
   ·rcases step53 w (1) with q0|q0
    ·linarith only[t9,t7,m0,t4,t1,un,ay,erz,az,q1,q7,j9,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·linarith only[t9,t7,h.b0,m2,t4,t1,un,ay,ez,q1,j9,q0,q3]
     ·linarith only[t9,t6,t7,m0,m2,t4,t1,un,ez,erz,q0,q3]
   ·rcases step53 k (0) with q0|q0
    ·linarith only[t9,t7,h.b0,m2,t4,t1,un,ay,ez,q1,q7,j9,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·linarith only[t9,m0,m2,t1,un,ay,ez,erz,q1,q7,f0,q0,q3]
     ·linarith only[t9,t6,h.q.hi,m0,m2,t4,t1,un,erz,q1,q0,q3]
   ·rcases step53 k (0) with q0|q0
    ·linarith only[t9,t7,h.b0,m2,t4,t1,un,ay,ez,q1,q7,j9,q0]
    ·linarith only[t9,t6,m0,m2,t1,un,ay,ez,erz,q1,q7,f0,q0]
  ·linarith only[t9,h.q.he.1,t7,h.q.hv.2,m0,m2,t4,t1,un,ay,erz,az,q1]
  ·linarith only[t9,t6,t7,m0,m2,t4,t1,un,yn,ez,kz,q1]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q1|q1
  ·rcases h.vCases with q2|⟨q2,q7,j9,f0,y2,y4⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,hw,q2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,q1,q2,j9,f0]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uv,yn,hg,ie,hw,q1]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w1:=h.q.hi;have w4:=h.q.ha;have m0:=h.bi;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
  ·rcases step53 w (38) with q2|q2
   ·rcases splitMultiple53 hb0 (by decide) (1) with q0|q0
    ·linarith only[t7,w4,m1,m2,t4,t1,un,yn,cm,hg,ie,hw,high.eq,q0]
    ·linarith only[w1,m0,m2,t4,t1,un,av,yn,cm,hg,ie,high.eq,q2,q0]
   ·rcases h.highCash64 high.toHigh53 with ⟨q0,j7⟩|q0|⟨q0,j7,g2,g5⟩|⟨q0,j7,g2,g5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
     ·rcases step53 r (27) with q4|q4
      ·linarith only[t7,m1,m2,t4,av,ay,cm,hg,ie,high.eq,q1,q0,q3,q4]
      ·linarith only[t5,w1,m0,m2,t4,uv,ay,cm,hg,high.eq,q1,q0,q3,q4]
     ·rcases step53 k (19) with q4|q4
      ·rcases step53 e (0) with q9|q9
       ·exfalso;linarith only[t7,m1,m2,ie,q2,q4,q9]
       ·linarith only[t7,m0,m2,t4,un,yn,cm,hg,la,high.eq,q1,q2,q3,q9]
      ·rcases h.vCases with q9|⟨q9,g1,y8,y9,g9,o0⟩
       ·linarith only[t5,w1,m0,m2,t4,un,ay,cm,hg,high.eq,q1,q3,q4,q9]
       ·exfalso;linarith only[q0,g9]
    ·rcases h.bucket hg with q3|⟨q3,j5⟩|⟨q3,j5⟩|⟨q3,j5⟩
     ·rcases step53 e (0) with q4|q4
      ·exfalso;linarith only[t7,m1,m2,ie,high.eq,q1,q2,q0,q3,q4]
      ·linarith only[t9,t7,m0,m2,t4,t1,un,yn,hg,la,high.eq,q1,q2,q4]
     ·linarith only[t7,w4,m1,m2,t4,t1,un,yn,ie,hw,high.eq,q1,q3,j5]
     ·exfalso;linarith only[t7,t8,w4,m1,m2,hw,high.eq,q1,q3]
     ·exfalso;linarith only[t7,t8,w4,m1,m2,hw,high.eq,q1,q3]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·exfalso;linarith only[ay,j7,q3]
     ·rcases splitGap53 h.q.hp (by decide) (13) with q4|q4
      ·linarith only[t7,m0,m2,t4,t1,un,cm,hg,ie,high.eq,q1,j7,q3,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q9|q9
       ·linarith only[t5,m1,m0,m2,t4,t1,un,ay,cm,ie,high.eq,q1,q4,q9]
       ·linarith only[t5,m1,m0,m2,t4,t1,un,cm,hg,ie,q1,q4,q9]
    ·linarith only[t6,t7,m1,m2,t4,t1,t3,un,ay,cm,hg,high.eq,q1,g2]
  ·rcases h.bucket hg with q2|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩
   ·rcases h.vCases with q0|⟨q0,j7,g2,g5,g8,y3⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q3,j5⟩|q3|⟨q3,j5,f3,f1⟩|⟨q3,j5,f3,f1⟩
     ·rcases h.cash67 with q4|⟨q4,q8⟩
      ·exfalso;linarith only[q3,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q9|q9
       ·rcases splitGap53 h.q.hp (by decide) (11) with j0|j0
        ·rcases splitGap53 h.modT (by decide) (10) with j6|j6
         ·rcases step53 p (18) with j1|j1
          ·exfalso;linarith only[t5,t7,un,ie,lm,high.eq,q1,q2,q8,j0,j6,j1]
          ·rcases step53 k (26) with j2|j2
           ·linarith only[t9,t7,m0,un,ay,ie,lm,high.eq,q1,q2,q8,q9,j6,j2]
           ·linarith only[t9,t5,w1,m0,un,ay,lm,high.eq,q2,q0,q8,j0,j6,j2]
         ·rcases step53 w (43) with j1|j1
          ·rcases step53 k (26) with j2|j2
           ·linarith only[t9,t7,w4,m0,t4,un,yn,hg,ie,high.w2,q1,q8,j1,j2]
           ·linarith only[t9,t5,w1,m0,t3,un,yn,lm,high.eq,q2,q0,q8,j1,j2]
          ·rcases step53 a (2) with j2|j2
           ·linarith only[t9,m0,t4,un,ay,ie,lm,high.eq,q1,q2,q0,q8,j1,j2]
           ·linarith only[t9,m0,t4,un,ay,ie,lm,high.eq,q1,q2,q0,q8,j0,j2]
        ·linarith only[t9,t5,w1,m0,t3,un,ay,high.eq,q1,q2,q0,q8,q9,j0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with j0|j0
        ·linarith only[t9,m0,t4,un,ya,ie,lm,high.w5,q1,q2,q0,q8,q9,j0]
        ·rcases step53 T (40) with j6|j6
         ·rcases step53 k (26) with j1|j1
          ·exfalso;linarith only[t7,t8,ie,high.w5,q1,q2,j0,j1]
          ·rcases splitGap53 h.q.hp (by decide) (12) with j2|j2
           ·rcases step53 w (45) with j4|j4
            ·linarith only[t9,t5,w1,m0,un,high.eq,q2,q0,q8,q9,j0,j6,j1,j4]
            ·linarith only[t9,m0,un,ay,ie,high.eq,high.w5,q2,q0,q8,j6,j1,j2,j4]
           ·rcases step53 k (27) with j4|j4
            ·linarith only[t9,t7,m0,un,ay,ie,high.eq,high.w5,q1,q2,q8,j6,j2,j4]
            ·linarith only[t9,t5,w1,m0,un,ay,high.eq,high.w5,q1,q2,q0,q8,j6,j4]
         ·rcases splitGap53 h.modT (by decide) (10) with j1|j1
          ·rcases h.uCases with j2|⟨j2,o7,o8,o9,t0⟩
           ·exfalso;linarith only[j6,j1,j2]
           ·rcases step53 k (26) with j4|j4
            ·exfalso;linarith only[t7,t8,ie,high.w5,q1,q2,j0,j4]
            ·rcases splitGap53 h.q.hp (by decide) (12) with f2|f2
             ·linarith only[t9,t5,w1,m0,ay,high.eq,high.w5,q2,q0,q8,j1,j2,j4,f2]
             ·linarith only[t9,t5,m0,ay,ie,high.eq,high.w5,q1,q2,q0,q8,j1,j2,f2]
          ·rcases step53 p (4) with j2|j2
           ·rcases step53 a (5) with j4|j4
            ·linarith only[t9,t7,m0,t3,un,ie,high.eq,q1,q2,q8,q9,j0,j2,j4]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with f2|f2
             ·exfalso;linarith only[ay,j4,f2]
             ·rcases step53 r (24) with f5|f5
              ·exfalso;linarith only[t7,hg,ie,high.eq,high.w5,j0,j4,f5]
              ·rcases splitGap53 h.q.hp (by decide) (12) with f6|f6
               ·linarith only[t9,m0,t4,un,ay,ie,high.eq,high.w5,q1,q2,q0,q8,f5,f6]
               ·linarith only[t9,m0,t3,un,ay,ie,high.eq,high.w5,q1,q2,q0,j1,j2,f6]
           ·rcases step53 k (26) with j4|j4
            ·exfalso;linarith only[t7,t8,ie,high.w5,q1,q2,j0,j4]
            ·rcases step53 p (6) with f2|f2
             ·rcases step53 a (5) with f5|f5
              ·linarith only[t9,t7,m0,t3,un,ie,high.eq,q1,q2,q8,q9,j0,f2,f5]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with f6|f6
               ·exfalso;linarith only[ay,f5,f6]
               ·rcases step53 r (24) with y0|y0
                ·exfalso;linarith only[t7,hg,ie,high.eq,high.w5,j0,f5,y0]
                ·rcases splitGap53 h.q.hp (by decide) (12) with y1|y1
                 ·linarith only[t9,m0,un,high.eq,high.w5,q1,q2,q0,q8,j2,j4,f6,y0,y1]
                 ·linarith only[t9,t5,m0,t3,un,ay,ie,high.eq,high.w5,q1,q2,q0,j1,y1]
             ·rcases step53 w (45) with f5|f5
              ·linarith only[t9,t5,w1,m0,un,hg,q0,q9,j0,j1,j4,f2,f5]
              ·rcases splitGap53 h.q.hp (by decide) (12) with f6|f6
               ·linarith only[t9,m0,un,ay,ie,high.eq,high.w5,q2,q0,q8,j4,f2,f5,f6]
               ·linarith only[t9,t5,m0,un,ay,ie,high.eq,high.w5,q1,q2,q0,j1,f2,f6]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q8⟩|⟨q4,q8,f8,f4⟩|⟨q4,q8,f8,f4⟩|⟨q4,q8,f8,f4,g4⟩|⟨q4,q8,f8,f4,g4⟩
      ·rcases h.cash67 with q9|⟨q9,g1⟩
       ·exfalso;linarith only[q4,q9]
       ·rcases step53 p (7) with j0|j0
        ·rcases step53 T (43) with j6|j6
         ·exfalso;linarith only[t7,t3,un,ie,lm,high.eq,q1,q2,q3,g1,j0,j6]
         ·rcases step53 k (26) with j1|j1
          ·linarith only[t9,m0,t4,un,yn,ie,lm,high.eq,q1,q2,q0,q3,g1,j1]
          ·linarith only[t9,m0,t3,un,yn,ie,lm,high.eq,q2,q0,q3,g1,j0,j1]
        ·rcases step53 k (26) with j6|j6
         ·linarith only[t9,m0,un,yn,ie,lm,high.eq,q1,q2,q0,q3,g1,j0,j6]
         ·linarith only[t9,t5,w1,m0,t3,un,yn,lm,high.eq,q2,q0,q3,g1,j6]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q9|q9
       ·rcases step53 p (53) with j0|j0
        ·exfalso;linarith only[t6,t7,t8,high.eq,q1,q2,q8,f4,q9,j0]
        ·linarith only[t9,t6,t7,t8,m0,t1,un,yn,hg,high.w2,q1,q9,j0]
       ·rcases step53 p (79) with j0|j0
        ·linarith only[t9,t7,m0,t1,un,yn,ie,high.eq,q1,q2,q3,f4,q9,j0]
        ·linarith only[t9,t5,w1,m0,t1,un,yn,high.eq,q1,q2,q0,q8,q9,j0]
      ·linarith only[t9,t6,m0,t1,un,yn,lm,high.eq,q1,q2,q0,q3,q8,f4]
      ·exfalso;linarith only[t7,ie,lm,high.eq,q3,q8]
      ·exfalso;linarith only[t7,ie,lm,high.eq,q3,q8]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q8⟩|⟨q4,q8,f8,f4⟩|⟨q4,q8,f8,f4⟩|⟨q4,q8,f8,f4,g4⟩|⟨q4,q8,f8,f4,g4⟩
      ·exfalso;linarith only[q3,q4]
      ·linarith only[t9,w1,m0,t1,un,ay,high.eq,q1,q2,q0,j5,f3,f1,q8]
      ·linarith only[t9,w1,m0,t1,un,ay,high.eq,q1,q2,q0,j5,f3,f1,q8]
      ·linarith only[t9,t5,t7,m0,t1,un,ay,ie,high.eq,q1,q2,j5,f3,f4]
      ·linarith only[t9,t5,t7,m0,t1,un,ay,ie,high.eq,q1,q2,j5,f3,f4]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q8⟩|⟨q4,q8,f8,f4⟩|⟨q4,q8,f8,f4⟩|⟨q4,q8,f8,f4,g4⟩|⟨q4,q8,f8,f4,g4⟩
      ·exfalso;linarith only[q3,q4]
      ·linarith only[t9,w1,m0,t1,un,ay,high.eq,q1,q2,q0,j5,f1,q8,f8]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with q9|q9
       ·rcases splitGap53 h.q.hp (by decide) (12) with j0|j0
        ·rcases step53 b (0) with j6|j6
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j1|j1
          ·rcases splitGap53 h.q.hp (by decide) (11) with j2|j2
           ·rcases step53 k (26) with j4|j4
            ·exfalso;linarith only[t6,lm,high.eq,q1,q2,q0,q8,j4]
            ·linarith only[t9,w1,t1,un,ay,lm,high.eq,q2,q0,f1,q8,j6,j2,j4]
           ·linarith only[t9,w1,t1,un,ay,high.eq,q1,q2,q0,f1,q8,j6,j1,j2]
          ·rcases step53 w (45) with j2|j2
           ·linarith only[t9,w1,t1,un,ya,hg,high.eq,q1,q0,f1,j0,j6,j1,j2]
           ·rcases step53 i (0) with j4|j4
            ·exfalso;linarith only[t6,high.w5,q2,j0,j2,j4]
            ·exfalso;linarith only[t6,q0,q8,j4]
         ·exfalso;linarith only[t6,m0,q0,q8,j6]
        ·linarith only[t9,w1,m0,t1,un,ay,high.eq,q1,q2,q0,f1,q8,q9,j0]
       ·rcases step53 k (27) with j0|j0
        ·exfalso;linarith only[t6,ya,high.eq,high.w5,q1,q2,q0,q8,q9,j0]
        ·rcases step53 e (0) with j6|j6
         ·exfalso;linarith only[w1,q0,q8,j6]
         ·rcases step53 w (47) with j1|j1
          ·linarith only[t9,w1,m0,t1,t3,un,ya,hg,high.eq,q0,q9,j0,j6,j1]
          ·rcases step53 r (27) with j2|j2
           ·exfalso;linarith only[t6,high.w5,q2,q0,q8,j1,j2]
           ·rcases splitGap53 h.q.hp (by decide) (13) with j4|j4
            ·exfalso;linarith only[t6,j2,j4]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with f2|f2
             ·linarith only[t9,w1,m0,t1,t3,un,ay,high.eq,q1,q2,q0,j6,j4,f2]
             ·rcases step53 b (0) with f5|f5
              ·rcases step53 i (0) with f6|f6
               ·linarith only[t9,t1,t3,un,ya,high.eq,high.w5,q1,q2,q0,j6,f2,f5,f6]
               ·exfalso;linarith only[t6,q0,q8,f6]
              ·exfalso;linarith only[t6,m0,q0,q8,f5]
      ·linarith only[t9,t5,m0,t1,un,ay,ie,lm,high.eq,high.w5,q1,q2,q0,f4]
      ·linarith only[t9,t5,m0,t1,un,ay,ie,lm,high.eq,high.w5,q1,q2,q0,f4]
    ·rcases h.mains60 high.toHigh53 with ⟨q3,j5⟩|⟨q3,j5,f3,f1⟩|⟨q3,j5,f3,f1⟩|⟨q3,j5,f3,f1,g7⟩|⟨q3,j5,f3,f1,g7⟩
     ·exfalso;linarith only[g8,q3]
     ·linarith only[t9,w1,m0,t1,un,yn,ie,high.eq,high.w2,q1,q2,q0,j7,f1]
     ·exfalso;linarith only[t6,w1,high.w2,q0,j7,f3]
     ·exfalso;linarith only[ie,high.w2,q0,j7,j5]
     ·exfalso;linarith only[ie,high.w2,q0,j7,j5]
   ·linarith only[t5,m1,m0,m2,t4,t1,un,yn,ie,lm,high.eq,high.w2,q2,q7]
   ·linarith only[t5,m1,m0,m2,t4,t1,un,yn,ie,lm,high.eq,high.w2,q2,q7]
   ·linarith only[w1,t7,m0,m2,t4,t1,un,yn,cm,ie,lm,high.eq,high.w2,q7]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem cost703x74q3:EvenRules53 32 ⟨1580845962,1094411252,-2315073130,595407597,670854951,-1101237013,-768026398,7337340,269806248,1985062060,27384414,34513939,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t9:=h.q.hc;have m0:=h.bi;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q1|q1|q1
  ·rcases h.zeros60 with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,j9,f0⟩|⟨q2,q7,j9,f0⟩|⟨q2,q7,j9,f0⟩|⟨q2,q7,j9,f0⟩|⟨q2,q7,j9,f0⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[t9,t6,t7,h.b0,m0,m2,t4,ay,ezr,az,q1,q2,q0]
    ·linarith only[t9,t7,m0,m2,t4,un,yn,ez,ezr,erz,q1,q0]
   ·rcases step53 r (0) with q0|q0
    ·linarith only[t9,h.q.hi,m0,m2,t4,t1,re,un,yn,ezr,q1,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·linarith only[t9,m0,m2,t4,t1,un,ay,ezr,erz,q1,q7,q0,q3]
     ·rcases step53 e (0) with q4|q4
      ·linarith only[t9,h.b0,m0,m2,t4,t1,un,ezr,q1,q0,q3,q4]
      ·linarith only[t9,t7,m0,m2,t4,t1,un,ay,ez,erz,q1,q7,q4]
   ·rcases step53 k (0) with q0|q0
    ·linarith only[t9,t7,h.b0,m2,t4,t1,un,ay,ez,q1,q7,j9,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·linarith only[t9,m0,m2,t4,t1,un,ay,ez,erz,az,q1,q0,q3]
     ·linarith only[t9,t6,m0,m2,t4,t1,un,ez,erz,q1,q0,q3]
   ·rcases step53 k (0) with q0|q0
    ·linarith only[t9,t7,h.b0,m2,t4,t1,un,ay,ez,q1,q7,j9,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·linarith only[t9,m0,m2,t4,t1,un,ay,ez,erz,az,q1,q0,q3]
     ·linarith only[t9,t6,m0,m2,t4,t1,un,ez,erz,q1,q0,q3]
   ·rcases step53 k (0) with q0|q0
    ·linarith only[t9,t7,h.b0,m2,t4,t1,un,ay,ez,q1,q7,j9,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·linarith only[t9,m0,m2,t4,t1,un,ay,ez,erz,az,q1,q0,q3]
     ·linarith only[t9,t6,m0,m2,t4,t1,un,ez,erz,q1,q0,q3]
   ·rcases step53 k (0) with q0|q0
    ·linarith only[t9,t7,h.b0,m2,t4,t1,un,ay,ez,q1,q7,j9,q0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·linarith only[t9,m0,m2,t1,un,ay,ez,erz,q1,q7,f0,q0,q3]
     ·linarith only[t9,t6,h.q.hi,m2,t4,t1,un,ya,ez,erz,q1,q7,q3]
   ·rcases step53 k (0) with q0|q0
    ·linarith only[t9,t7,h.b0,m2,t4,t1,un,ay,ez,q1,q7,j9,q0]
    ·linarith only[t9,t6,m0,m2,t1,un,ay,ez,erz,q1,q7,f0,q0]
  ·linarith only[t9,h.q.he.1,t7,h.q.hv.2,m0,m2,t4,t1,un,ay,erz,az,q1]
  ·linarith only[t9,t6,h.q.hi,m0,m2,t4,t1,un,yn,ez,kwz,q1]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q1|q1
  ·rcases h.vCases with q2|⟨q2,q7,j9,f0,y2,y4⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,hg,hw,q2]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,yn,hg,ie,q1,q2,j9,f0]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uv,yn,hg,ie,hw,q1]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w1:=h.q.hi;have w4:=h.q.ha;have m0:=h.bi;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with q1|q1
  ·rcases step53 w (38) with q2|q2
   ·rcases splitMultiple53 hb0 (by decide) (1) with q0|q0
    ·linarith only[t7,w4,m1,m2,t4,t1,un,yn,cm,hg,ie,hw,high.eq,q0]
    ·linarith only[m1,m0,m2,t4,t1,un,av,yn,cm,hg,ie,high.eq,q2,q0]
   ·rcases h.highCash64 high.toHigh53 with ⟨q0,j7⟩|q0|⟨q0,j7,g2,g5⟩|⟨q0,j7,g2,g5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
     ·rcases step53 r (27) with q4|q4
      ·linarith only[t7,m1,m2,t4,av,ay,cm,hg,ie,high.eq,q1,q0,q3,q4]
      ·linarith only[t5,w1,m0,m2,t4,uv,ay,cm,hg,high.eq,q1,q0,q3,q4]
     ·rcases step53 k (19) with q4|q4
      ·rcases step53 e (0) with q9|q9
       ·exfalso;linarith only[t7,m1,m2,ie,q2,q4,q9]
       ·linarith only[t7,t8,m1,m2,t4,un,yn,cm,hg,la,high.eq,q1,q3,q9]
      ·rcases h.vCases with q9|⟨q9,g1,y8,y9,g9,o0⟩
       ·linarith only[t5,w1,m0,m2,t4,un,ay,cm,hg,high.eq,q1,q3,q4,q9]
       ·exfalso;linarith only[q0,g9]
    ·rcases h.bucket hg with q3|⟨q3,j5⟩|⟨q3,j5⟩|⟨q3,j5⟩
     ·rcases step53 e (0) with q4|q4
      ·exfalso;linarith only[t7,m1,m2,ie,high.eq,q1,q2,q0,q3,q4]
      ·linarith only[t9,t8,w4,m1,m2,t4,t1,un,yn,hg,high.eq,q1,q2,q4]
     ·linarith only[t7,w4,m1,m2,t4,t1,un,yn,ie,hw,high.eq,q1,q3,j5]
     ·exfalso;linarith only[t7,t8,w4,m1,m2,hw,high.eq,q1,q3]
     ·exfalso;linarith only[t7,t8,w4,m1,m2,hw,high.eq,q1,q3]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·exfalso;linarith only[ay,j7,q3]
     ·rcases splitGap53 h.q.hp (by decide) (13) with q4|q4
      ·linarith only[t7,m1,m2,t4,t1,un,cm,hg,ie,high.eq,q1,j7,q3,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q9|q9
       ·linarith only[t5,m1,m0,m2,t4,t1,un,ay,cm,ie,high.eq,q1,q4,q9]
       ·linarith only[t5,m1,m0,m2,t4,t1,un,cm,hg,ie,q1,q4,q9]
    ·linarith only[t6,t7,m1,m2,t4,t1,t3,un,ay,cm,hg,high.eq,q1,g2]
  ·rcases h.bucket hg with q2|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩
   ·rcases h.vCases with q0|⟨q0,j7,g2,g5,g8,y3⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q3,j5⟩|q3|⟨q3,j5,f3,f1⟩|⟨q3,j5,f3,f1⟩
     ·rcases h.cash67 with q4|⟨q4,q8⟩
      ·exfalso;linarith only[q3,q4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q9|q9
       ·rcases splitGap53 h.q.hp (by decide) (11) with j0|j0
        ·rcases splitGap53 h.modT (by decide) (10) with j6|j6
         ·rcases step53 p (18) with j1|j1
          ·exfalso;linarith only[t5,t7,un,ie,lm,high.eq,q1,q2,q8,j0,j6,j1]
          ·rcases step53 k (26) with j2|j2
           ·linarith only[t9,t7,m0,un,ay,ie,lm,high.eq,q1,q2,q8,q9,j6,j2]
           ·linarith only[t9,t5,w1,m0,un,ay,lm,high.eq,q2,q0,q8,j0,j6,j2]
         ·rcases step53 w (43) with j1|j1
          ·rcases step53 k (26) with j2|j2
           ·linarith only[t9,t7,w4,m0,t4,un,yn,hg,ie,high.w2,q1,q8,j1,j2]
           ·linarith only[t9,t5,w1,m0,t3,un,yn,lm,high.eq,q2,q0,q8,j1,j2]
          ·rcases step53 a (2) with j2|j2
           ·linarith only[t9,m0,t4,un,ay,ie,lm,high.eq,q1,q2,q0,q8,j1,j2]
           ·linarith only[t9,m0,t4,un,ay,ie,lm,high.eq,q1,q2,q0,q8,j0,j2]
        ·linarith only[t9,t5,w1,m0,t3,un,ay,high.eq,q1,q2,q0,q8,q9,j0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with j0|j0
        ·linarith only[t9,m0,t4,un,ya,ie,high.eq,high.w5,q1,q2,q0,q8,q9,j0]
        ·rcases step53 T (40) with j6|j6
         ·rcases step53 k (26) with j1|j1
          ·exfalso;linarith only[t7,t8,ie,high.w5,q1,q2,j0,j1]
          ·rcases splitGap53 h.q.hp (by decide) (12) with j2|j2
           ·rcases step53 w (45) with j4|j4
            ·linarith only[t9,t5,w1,m0,un,high.eq,q2,q0,q8,q9,j0,j6,j1,j4]
            ·linarith only[t9,m0,un,ay,ie,high.eq,high.w5,q2,q0,q8,j6,j1,j2,j4]
           ·rcases step53 k (27) with j4|j4
            ·linarith only[t9,t7,m0,un,ay,ie,high.eq,high.w5,q1,q2,q8,j6,j2,j4]
            ·linarith only[t9,t5,w1,m0,un,ay,high.eq,high.w5,q1,q2,q0,q8,j6,j4]
         ·rcases splitGap53 h.modT (by decide) (10) with j1|j1
          ·rcases h.uCases with j2|⟨j2,o7,o8,o9,t0⟩
           ·exfalso;linarith only[j6,j1,j2]
           ·rcases step53 k (26) with j4|j4
            ·exfalso;linarith only[t7,t8,ie,high.w5,q1,q2,j0,j4]
            ·rcases splitGap53 h.q.hp (by decide) (12) with f2|f2
             ·linarith only[t9,t5,w1,m0,ay,high.eq,high.w5,q2,q0,q8,j1,j2,j4,f2]
             ·linarith only[t9,t5,m0,ay,ie,high.eq,high.w5,q1,q2,q0,q8,j1,j2,f2]
          ·rcases step53 p (4) with j2|j2
           ·rcases step53 a (5) with j4|j4
            ·linarith only[t9,t7,m0,t3,un,ie,high.eq,q1,q2,q8,q9,j0,j2,j4]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with f2|f2
             ·exfalso;linarith only[ay,j4,f2]
             ·rcases step53 r (24) with f5|f5
              ·exfalso;linarith only[t7,hg,ie,high.eq,high.w5,j0,j4,f5]
              ·rcases splitGap53 h.q.hp (by decide) (12) with f6|f6
               ·linarith only[t9,m0,t4,un,ay,ie,high.eq,high.w5,q1,q2,q0,q8,f5,f6]
               ·linarith only[t9,m0,t3,un,ay,ie,high.eq,high.w5,q1,q2,q0,j1,j2,f6]
           ·rcases step53 k (26) with j4|j4
            ·exfalso;linarith only[t7,t8,ie,high.w5,q1,q2,j0,j4]
            ·rcases step53 p (6) with f2|f2
             ·rcases step53 a (5) with f5|f5
              ·linarith only[t9,t7,m0,t3,un,ie,high.eq,q1,q2,q8,q9,j0,f2,f5]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with f6|f6
               ·exfalso;linarith only[ay,f5,f6]
               ·rcases step53 r (24) with y0|y0
                ·exfalso;linarith only[t7,hg,ie,high.eq,high.w5,j0,f5,y0]
                ·rcases splitGap53 h.q.hp (by decide) (12) with y1|y1
                 ·linarith only[t9,m0,un,high.eq,high.w5,q1,q2,q0,q8,j2,j4,f6,y0,y1]
                 ·linarith only[t9,t5,m0,t3,un,ay,ie,high.eq,high.w5,q1,q2,q0,j1,y1]
             ·rcases step53 w (45) with f5|f5
              ·linarith only[t9,t5,w1,m0,un,hg,q0,q9,j0,j1,j4,f2,f5]
              ·rcases splitGap53 h.q.hp (by decide) (12) with f6|f6
               ·linarith only[t9,m0,un,ay,ie,high.eq,high.w5,q2,q0,q8,j4,f2,f5,f6]
               ·linarith only[t9,t5,m0,un,ay,ie,high.eq,high.w5,q1,q2,q0,j1,f2,f6]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q8⟩|⟨q4,q8,f8,f4⟩|⟨q4,q8,f8,f4⟩|⟨q4,q8,f8,f4,g4⟩|⟨q4,q8,f8,f4,g4⟩
      ·rcases h.cash67 with q9|⟨q9,g1⟩
       ·exfalso;linarith only[q4,q9]
       ·rcases step53 p (7) with j0|j0
        ·rcases step53 T (43) with j6|j6
         ·exfalso;linarith only[t7,t3,un,ie,lm,high.eq,q1,q2,q3,g1,j0,j6]
         ·rcases step53 k (26) with j1|j1
          ·linarith only[t9,m0,t4,un,yn,ie,lm,high.eq,q1,q2,q0,q3,g1,j1]
          ·linarith only[t9,m0,t3,un,yn,ie,lm,high.eq,q2,q0,q3,g1,j0,j1]
        ·rcases step53 k (26) with j6|j6
         ·linarith only[t9,m0,un,yn,ie,lm,high.eq,q1,q2,q0,q3,g1,j0,j6]
         ·linarith only[t9,t5,w1,m0,t3,un,yn,lm,high.eq,q2,q0,q3,g1,j6]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q9|q9
       ·rcases step53 p (53) with j0|j0
        ·exfalso;linarith only[t6,t7,t8,high.eq,q1,q2,q8,f4,q9,j0]
        ·linarith only[t9,t6,t7,t8,m0,t1,un,yn,hg,high.w2,q1,q9,j0]
       ·rcases step53 p (79) with j0|j0
        ·linarith only[t9,t7,m0,t1,un,yn,ie,high.eq,q1,q2,q3,f4,q9,j0]
        ·linarith only[t9,t5,w1,m0,t1,un,yn,high.eq,q1,q2,q0,q8,q9,j0]
      ·linarith only[t9,t6,m0,t1,un,yn,lm,high.eq,q1,q2,q0,q3,q8,f4]
      ·exfalso;linarith only[t7,ie,lm,high.eq,q3,q8]
      ·exfalso;linarith only[t7,ie,lm,high.eq,q3,q8]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q8⟩|⟨q4,q8,f8,f4⟩|⟨q4,q8,f8,f4⟩|⟨q4,q8,f8,f4,g4⟩|⟨q4,q8,f8,f4,g4⟩
      ·exfalso;linarith only[q3,q4]
      ·linarith only[t9,w1,m0,t1,un,ay,high.eq,q1,q2,q0,j5,f3,f1,q8]
      ·linarith only[t9,w1,m0,t1,un,ay,high.eq,q1,q2,q0,j5,f3,f1,q8]
      ·linarith only[t9,t5,t7,m0,t1,un,ay,ie,high.eq,q1,q2,j5,f3,f4]
      ·linarith only[t9,t5,t7,m0,t1,un,ay,ie,high.eq,q1,q2,j5,f3,f4]
     ·rcases h.mains60 high.toHigh53 with ⟨q4,q8⟩|⟨q4,q8,f8,f4⟩|⟨q4,q8,f8,f4⟩|⟨q4,q8,f8,f4,g4⟩|⟨q4,q8,f8,f4,g4⟩
      ·exfalso;linarith only[q3,q4]
      ·linarith only[t9,w1,m0,t1,un,ay,high.eq,q1,q2,q0,j5,f1,q8,f8]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with q9|q9
       ·rcases splitGap53 h.q.hp (by decide) (12) with j0|j0
        ·rcases step53 b (0) with j6|j6
         ·rcases step53 i (0) with j1|j1
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j2|j2
           ·rcases splitGap53 h.q.hp (by decide) (11) with j4|j4
            ·rcases step53 a (2) with f2|f2
             ·linarith only[t9,w1,t1,un,ay,lm,high.eq,q1,q2,q0,f1,q8,j6,f2]
             ·linarith only[t9,t1,un,ay,lm,high.w5,q1,q2,q0,f1,j6,j1,j4,f2]
            ·linarith only[t9,w1,t1,un,ay,high.eq,q1,q2,q0,f1,q8,j6,j2,j4]
           ·rcases step53 w (45) with j4|j4
            ·linarith only[t9,w1,t1,un,ya,hg,high.eq,q1,q0,f1,j0,j6,j2,j4]
            ·exfalso;linarith only[t6,high.w5,q2,j0,j1,j4]
          ·exfalso;linarith only[t6,q0,q8,j1]
         ·exfalso;linarith only[t6,m0,q0,q8,j6]
        ·linarith only[t9,w1,m0,t1,un,ay,high.eq,q1,q2,q0,f1,q8,q9,j0]
       ·rcases step53 k (27) with j0|j0
        ·exfalso;linarith only[t6,ya,high.eq,high.w5,q1,q2,q0,q8,q9,j0]
        ·rcases step53 e (0) with j6|j6
         ·exfalso;linarith only[w1,q0,q8,j6]
         ·rcases step53 w (47) with j1|j1
          ·linarith only[t9,w1,m0,t1,t3,un,ya,hg,high.eq,q0,q9,j0,j6,j1]
          ·rcases step53 r (27) with j2|j2
           ·exfalso;linarith only[t6,high.w5,q2,q0,q8,j1,j2]
           ·rcases splitGap53 h.q.hp (by decide) (13) with j4|j4
            ·exfalso;linarith only[t6,j2,j4]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with f2|f2
             ·linarith only[t9,w1,m0,t1,t3,un,ay,high.eq,q1,q2,q0,j6,j4,f2]
             ·rcases step53 b (0) with f5|f5
              ·rcases step53 i (0) with f6|f6
               ·linarith only[t9,t1,t3,un,ya,high.eq,high.w5,q1,q2,q0,j6,f2,f5,f6]
               ·exfalso;linarith only[t6,q0,q8,f6]
              ·exfalso;linarith only[t6,m0,q0,q8,f5]
      ·linarith only[t9,t5,t7,m0,t1,un,ay,ie,lm,high.eq,high.w5,q1,q2,f4]
      ·linarith only[t9,t5,t7,m0,t1,un,ay,ie,lm,high.eq,high.w5,q1,q2,f4]
    ·rcases h.mains60 high.toHigh53 with ⟨q3,j5⟩|⟨q3,j5,f3,f1⟩|⟨q3,j5,f3,f1⟩|⟨q3,j5,f3,f1,g7⟩|⟨q3,j5,f3,f1,g7⟩
     ·exfalso;linarith only[g8,q3]
     ·linarith only[t9,w1,m0,t1,un,yn,ie,high.eq,high.w2,q1,q2,q0,j7,f1]
     ·exfalso;linarith only[t6,w1,high.w2,q0,j7,f3]
     ·exfalso;linarith only[ie,high.w2,q0,j7,j5]
     ·exfalso;linarith only[ie,high.w2,q0,j7,j5]
   ·linarith only[t5,m1,m0,m2,t4,t1,un,yn,ie,lm,high.eq,high.w2,q2,q7]
   ·linarith only[t5,m1,m0,m2,t4,t1,un,yn,ie,lm,high.eq,high.w2,q2,q7]
   ·linarith only[w1,t7,m0,m2,t4,t1,un,yn,cm,ie,lm,high.eq,high.w2,q7]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

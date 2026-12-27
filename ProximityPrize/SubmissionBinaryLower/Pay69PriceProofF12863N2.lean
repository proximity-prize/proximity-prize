import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashF512x68p04c170f886:Rules53 .f 512 ⟨330308591,260175610,-358389192,76160308,217995206,-294139514,-23957575,0,51482554,588284029,5968076,8931342,-151110234,45598077,11685848,4843979,2994697⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y1:=h.pay.pos;have y2:=h.q.he.1;have y3:=h.q.he.2;have y4:=h.q.hv.1;have y5:=h.q.hv.2;have y6:=h.q.hc;have y8:=h.q.hL;have y9:=h.q.hi;have o0:=h.q.hr;have o2:=h.q.hX;have o4:=h.limit;have o5:=h.cz;have o6:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[y6,y9,o6,h.so,o5,y1,g7,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with q3|⟨q3,q9⟩|q3
   ·exfalso;linarith only[y2,y4,y5,h.b0,h.so,az,hz.hw,t0,q3]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[y6,y8,o2,y2,y4,o0,h.q.ha,o6,o5,h.pay.floor,ez,ezr,erz,t0,y0,q5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,q8⟩|⟨q1,q5,j2,q8⟩|⟨q1,q5,j2,q8⟩|⟨q1,q5,j2,q8⟩|⟨q1,q5,j2,q8⟩
    ·rcases h.cash67 with q0|⟨q0,j1⟩
     ·exfalso;linarith only[q1,q0]
     ·linarith only[y6,y8,o2,y4,o0,o6,o5,ez,ezr,erz,az,hz.hw,t0,y0,q3,j1]
    ·linarith only[y6,y8,o2,y3,y4,o6,o5,o4,g7,un,ez,ezr,t0,y0,q3,q5]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
     ·exfalso;linarith only[q1,q0]
     ·exfalso;linarith only[q5,q0]
     ·linarith only[y6,y8,o2,y4,o0,o6,o5,ut,ez,erz,t0,y0,q1,j2,q8,q0]
     ·linarith only[y6,y8,o2,y2,o6,o5,o4,ut,ez,ezr,erz,hz.hw,t0,y0,q1,q0]
     ·linarith only[y6,y8,o2,y4,o0,o6,o5,o4,g7,un,ezr,erz,t0,y0,q0,j1]
     ·linarith only[y6,y8,o2,y2,y4,y5,o0,o6,o5,ut,erz,t0,y0,q1,j2,q0]
     ·linarith only[y6,y8,o2,y2,y4,y5,o6,o5,o4,g7,un,ezr,erz,t0,y0,q0]
     ·linarith only[y6,y8,o2,y2,y4,y5,o6,o5,o4,g7,un,ezr,erz,t0,y0,q0]
    ·rcases h.zero66 with q0|q0|q0|q0
     ·exfalso;linarith only[q1,q0]
     ·exfalso;linarith only[q5,q0]
     ·rcases h.alignedZero73 q1 q5 with ⟨q2,alignedPay⟩|⟨⟨q2,j3⟩,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩
      ·rcases alignedPay with q4|q4
       ·linarith only[y6,y8,o2,y2,o0,o6,o5,ut,erz,hz.hw,t0,y0,q1,q8,q2,q4]
       ·linarith only[y6,y8,o2,y2,y5,o0,o6,o5,o4,ut,erz,hz.hw,t0,y0,q1,q4]
      ·rcases alignedPay with q4|⟨q4,f0⟩
       ·linarith only[y6,y8,o2,o0,o6,o5,ut,ezr,erz,t0,y0,q1,q8,q0,j3,q4]
       ·linarith only[y6,y8,o2,y5,o0,o6,o5,o4,ut,erz,t0,y0,q1,q0,q4,f0]
      ·linarith only[y6,y8,o2,y5,o0,o6,o5,ut,ezr,erz,t0,y0,q1,q8,q0,q2]
      ·rcases alignedPay with q4|q4
       ·linarith only[y6,y8,o2,o0,o6,o5,ut,ezr,erz,t0,y0,q1,q8,q0,q2,q4]
       ·linarith only[y6,y8,o2,y4,y5,o0,o6,o5,o4,ut,erz,t0,y0,q1,q0,q4]
      ·rcases alignedPay with q4|q4
       ·linarith only[y6,y8,o2,o0,o6,o5,ut,ezr,erz,t0,y0,q1,q8,q0,q2,q4]
       ·linarith only[y6,y8,o2,y4,y5,o0,o6,o5,o4,ut,erz,t0,y0,q1,q0,q4]
     ·linarith only[y6,y8,o2,y3,y9,o6,o5,g7,un,ue,ezr,erz,t0,y0,q8,q0]
    ·linarith only[y6,y8,o2,y4,o0,o6,o5,re,ut,ez,erz,t0,y0,q1,j2,q8]
    ·rcases h.alignedZero73 q1 q5 with ⟨q0,alignedPay⟩|⟨⟨q0,j1⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
     ·rcases alignedPay with q2|q2
      ·linarith only[y6,y8,o2,y2,y4,o0,o6,o5,ut,erz,t0,y0,q1,q8,q0,q2]
      ·linarith only[y6,y8,o2,y2,y4,o0,o6,o5,o4,ut,ez,erz,t0,y0,q1,q2]
     ·rcases alignedPay with q2|⟨q2,j3⟩
      ·linarith only[y6,y8,o2,y4,o0,o6,o5,ut,ezr,erz,t0,y0,q1,q0,j1,q2]
      ·linarith only[y6,y8,o2,y2,o0,o6,o5,o4,ut,ez,erz,t0,y0,q1,q2,j3]
     ·linarith only[y6,y8,o2,y4,y5,o0,o6,o5,ut,ez,erz,t0,y0,q1,q8,q0]
     ·rcases alignedPay with q2|q2
      ·linarith only[y6,y8,o2,y4,o0,o6,o5,ut,ezr,erz,t0,y0,q1,q8,q0,q2]
      ·linarith only[y6,y8,o2,y4,y5,o0,o6,o5,o4,ut,ez,erz,t0,y0,q1,q2]
     ·rcases alignedPay with q2|q2
      ·linarith only[y6,y8,o2,o0,o6,o5,re,ut,ezr,erz,t0,y0,q1,q8,q0,q2]
      ·linarith only[y6,y8,o2,y4,y5,o0,o6,o5,o4,ut,ez,erz,t0,y0,q1,q2]
    ·rcases h.alignedZero73 q1 q5 with ⟨q0,alignedPay⟩|⟨⟨q0,j1⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
     ·rcases alignedPay with q2|q2
      ·linarith only[y6,y8,o2,y2,y4,o0,o6,o5,ut,erz,t0,y0,q1,q8,q0,q2]
      ·linarith only[y6,y8,o2,y2,o6,o5,o4,ut,ez,ezr,erz,hz.hw,t0,y0,q1,q2]
     ·rcases alignedPay with q2|⟨q2,j3⟩
      ·linarith only[y6,y8,o2,y4,o0,o6,o5,ut,ezr,erz,t0,y0,q1,q8,j1,q2]
      ·linarith only[y6,y8,o2,y2,o0,o6,o5,o4,ut,ez,erz,t0,y0,q1,q2,j3]
     ·linarith only[y6,y8,o2,y2,y4,y5,o0,o6,o5,ut,erz,t0,y0,q1,q8,q0]
     ·rcases alignedPay with q2|q2
      ·linarith only[y6,y8,o2,y4,o0,o6,o5,ut,ezr,erz,t0,y0,q1,q8,q0,q2]
      ·linarith only[y6,y8,o2,y4,y5,o0,o6,o5,o4,ut,ez,erz,t0,y0,q1,q2]
     ·rcases alignedPay with q2|q2
      ·linarith only[y6,y8,o2,o0,o6,o5,re,ut,ezr,erz,t0,y0,q1,q8,q0,q2]
      ·linarith only[y6,y8,o2,y4,y5,o0,o6,o5,o4,ut,ez,erz,t0,y0,q1,q2]
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases h.fix with q3|⟨q3,q9,j8⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with q1|q1
    ·exfalso;linarith only[y4,ez,kwz,tf,q1]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q0|q0
     ·linarith only[y6,y8,o2,y3,y9,o6,o5,y1,ut,ez,kz,kwz,y0,q3,q0]
     ·rcases h.neg hz with q2|⟨q2,j3⟩
      ·rcases h.vCases with q4|⟨q4,f0,g0,f5,g1,f6⟩
       ·linarith only[y6,y8,o2,y3,y9,o6,h.so,o5,y1,ut,y0,q3,q1,q0,q4]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
        linarith only[y6,y8,o2,y9,o6,o5,y1,g7,tf,y0,q2,q4,f5,f6,ve]
      ·linarith only[y6,y8,o2,y9,o6,o5,y1,ut,ez,y0,q3,q1,q0,q2,j3]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q3,q1]
    ·rcases h.uCases with q0|⟨q0,j1,f1,g2,g3⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with q2|q2
      ·exfalso;linarith only[y4,ez,kwz,tf,q2]
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·exfalso;linarith only[q3,q0,q4]
       ·rcases splitMultiple53 hb0 (by decide) (-2) with q7|q7
        ·linarith only[y6,y8,o2,y3,h.q.hK,o6,o5,y1,ez,kwz,y0,q9,q0,q4,q7]
        ·linarith only[y6,y8,o2,y3,y9,o6,h.so,o5,y1,y0,q9,q0,q2,q4,q7]
     ·rcases splitGap53 h.q.hp (by decide) (63) with q2|q2
      ·exfalso;linarith only[y4,ez,kwz,tf,q2]
      ·rcases step53 T (15) with q4|q4
       ·rcases h.neg hz with q7|⟨q7,g4⟩
        ·rcases step53 T (10) with j0|j0
         ·linarith only[y6,y8,o2,y3,y9,o6,o5,uk,tf,y0,q9,q5,q0,f1,q7,j0]
         ·rcases splitGap53 h.modT (by decide) (2) with j4|j4
          ·exfalso;linarith only[um,j0,j4]
          ·linarith only[y6,y8,o2,y3,o6,o5,y1,uk,ez,tf,y0,q9,q0,q7,j4]
        ·rcases splitGap53 h.modT (by decide) (3) with j0|j0
         ·rcases splitMultiple53 hb0 (by decide) (-2) with j4|j4
          ·linarith only[y6,y8,o2,y3,y9,o6,o5,um,kwz,y0,q9,q5,f1,q7,j0,j4]
          ·linarith only[y6,y8,o2,y9,o6,o5,um,kwz,y0,q9,q5,f1,q2,q7,j0,j4]
         ·exfalso;linarith only[q0,q4,j0]
       ·rcases splitGap53 h.modT (by decide) (3) with q7|q7
        ·exfalso;linarith only[um,q4,q7]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with j0|j0
         ·linarith only[y6,y8,o2,y3,o6,o5,y1,um,uk,ez,kwz,y0,q9,q7,j0]
         ·linarith only[y6,y8,o2,y3,y9,o6,o5,y1,um,uk,y0,q9,q2,q7,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pos;have y2:=h.q.he.1;have y8:=h.q.hL;have y9:=h.q.hi;have o2:=h.q.hX;have o5:=h.cz;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j6,j5⟩|⟨j6,j5⟩
  ·rcases h.fix with q3|⟨q3,q9,j8⟩
   ·rcases hf with q1|q1
    ·rcases more (by omega) with q0|q0
     ·linarith only[y8,o2,y2,y9,h.q.ha,h.bi,o8,o5,y1,ut,cm,hg,ie,j5,q3,q1,q0]
     ·linarith only[y8,o2,y2,y9,h.bi,o8,o5,y1,ut,cm,hg,ie,j6,j5,q3,q0]
    ·rcases more (by omega) with q0|q0
     ·linarith only[y8,o2,y2,y9,h.q.ha,h.b0,o8,o5,y1,ut,cm,hg,ie,j6,j5,q3,q0]
     ·linarith only[y8,o2,y2,y9,h.bi,o8,o5,y1,ut,cm,hg,ie,j6,j5,q3,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q3,q1]
    ·rcases hf with q0|q0
     ·rcases more (by omega) with q2|q2
      ·linarith only[y8,o2,y2,y9,h.q.ha,h.bi,o8,o5,y1,av,cm,hg,j5,q3,q9,q0,q2]
      ·linarith only[y8,o2,y2,h.bi,o8,o5,y1,um,cm,hg,ie,j6,j5,q3,q9,q2]
     ·rcases more (by omega) with q2|q2
      ·linarith only[y8,o2,y2,y9,h.q.hv.1,h.q.ha,h.b0,o8,o5,y1,av,cm,hg,j6,j5,q3,q2]
      ·linarith only[y8,o2,y2,h.bi,o8,o5,y1,um,cm,hg,ie,j6,j5,q3,q9,q2]
  ·linarith only[y8,o2,y2,y9,h.bi,o8,o5,y1,um,ut,cm,hg,ie,gr,j6,j5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y1:=h.pay.pos;have y2:=h.q.he.1;have y6:=h.q.hc;have y9:=h.q.hi;have o5:=h.cz;have o6:=h.bi;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[y6,y2,y9,h.q.hv.1,h.q.ha,h.b0,o8,o5,y1,g7,av,hg,hk,hL,hX,wax0,wax1,q3]
    ·linarith only[y6,y2,y9,o6,o8,o5,y1,um,ut,hg,ie,hk,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[y6,y2,y9,h.q.hv.1,h.q.ha,h.b0,o8,o5,y1,g7,av,hg,hk,wax0,wax1,wax2,wax3,q3]
    ·linarith only[y6,y2,y9,o6,o8,o5,y1,um,ut,hg,ie,hk,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[y6,y2,y9,h.q.hv.1,h.q.ha,h.b0,o8,o5,y1,g7,av,hg,hk,wax0,wax1,wax2,wax3,q3]
    ·linarith only[y6,y2,y9,o6,o8,o5,y1,um,ut,hg,ie,hk,wax0,wax1,wax2,wax3,q3]
   ·linarith only[y6,y2,y9,o6,o8,o5,y1,g7,un,ur,ie,hk,q6,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[y2,y9,h.q.ha,o6,o8,o5,y1,g7,av,ur,cm,ie,hs,lmu,xmu,q6,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[y2,y9,o6,o8,o5,y1,um,ut,cm,ie,hk,lmu,xmu,q6,y,q3,q1]
    ·rcases h.bucket hg with q0|⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1⟩
     ·exfalso;linarith only[q6,q0]
     ·linarith only[y2,y9,o6,o8,o5,y1,g7,un,ur,ie,hk,xmu,q6,y,q1,q5,j1]
     ·linarith only[y2,y9,o6,o8,o5,y1,g7,un,ur,ie,hk,xmu,y,q1,q5,q0,j1]
     ·linarith only[y2,y9,o6,o8,o5,y1,g7,un,ur,cm,ie,hk,xmu,y,q3,q1,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have g9:=h.pay.floor;have y1:=h.pay.pos;have y2:=h.q.he.1;have y4:=h.q.hv.1;have y6:=h.q.hc;have y8:=h.q.hL;have y9:=h.q.hi;have o1:=h.q.ha;have o2:=h.q.hX;have o5:=h.cz;have o6:=h.bi;have o7:=h.b0;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,j9⟩|⟨q6,j9⟩|⟨q6,j9⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[y4,h.q.hv.2,o1,o7,o8,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[y4,h.q.hv.2,o1,o7,o8,hg,hw,high.eq,wax0]
   ·linarith only[y6,o2,y4,o7,o8,o5,y1,g7,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[y6,y8,o2,y2,y9,y4,o7,o8,o5,y1,g7,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[y6,y2,y9,y4,o7,o8,o5,y1,g7,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (358) with q3|q3
    ·rcases splitGap53 h.q.hp (by decide) (178) with q1|q1
     ·exfalso;linarith only[h.q.he.2,y4,h.q.hv.2,o1,o7,o8,hg,high.eq,wax0,q1]
     ·exfalso;linarith only[y4,o1,o7,o8,hg,ie,high.eq,wax0,q3,q1]
    ·rcases h.uCases with q1|⟨q1,q5,j2,q8,f7⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with q0|q0
      ·rcases h.vCases with q2|⟨q2,j3,f2,f4,f8,g5⟩
       ·linarith only[y6,y8,y9,o7,o5,y1,g7,la,high.eq,q6,wax0,wax1,wax2,q3,q1,q0,q2]
       ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,q0,j3,f4]
      ·rcases step53 w (666) with q2|q2
       ·linarith only[y6,y8,y2,y9,o6,o5,y1,g7,ie,q6,wax0,wax1,wax2,q1,q0,q2]
       ·linarith only[y6,y8,y2,y4,o7,o8,o5,y1,g7,ie,q6,wax0,wax1,wax2,q1,q2]
     ·rcases step53 k (333) with q0|q0
      ·rcases step53 e (0) with q2|q2
       ·exfalso;linarith only[y4,o7,o8,hg,ie,high.eq,wax0,j2,q0,q2]
       ·linarith only[y6,y8,y4,o7,o8,o5,y1,um,hg,high.eq,wax0,wax1,wax2,q5,j2,q0,q2]
      ·rcases h.fix with q2|⟨q2,j3,f2⟩
       ·exfalso;linarith only[q5,q2]
       ·rcases h.cash67 with q4|⟨q4,f0⟩
        ·exfalso;linarith only[q5,q4]
        ·rcases step53 r (360) with q7|q7
         ·exfalso;linarith only[hg,high.eq,wax0,j2,q0,q7]
         ·linarith only[y6,y8,y2,y9,o6,o5,y1,um,high.eq,q6,wax0,wax1,wax2,q0,j3,f0,q7]
   ·rcases h.mains60 high with ⟨q3,q9⟩|⟨q3,q9,j8,j7⟩|⟨q3,q9,j8,j7⟩|⟨q3,q9,j8,j7,f9⟩|⟨q3,q9,j8,j7,f9⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·exfalso;linarith only[q3,q1]
     ·rcases splitGap53 h.q.hp (by decide) (170) with q0|q0
      ·linarith only[y6,o2,y4,o1,o6,o5,g9,av,ie,lm,high.w2,q6,wax0,wax1,wax2,q5,q0]
      ·rcases h.uCases with q2|⟨q2,j3,f2,f4,f8⟩
       ·rcases splitGap53 h.modT (by decide) (170) with q4|q4
        ·rcases step53 p (658) with q7|q7
         ·rcases step53 a (1) with j0|j0
          ·exfalso;linarith only[y2,y9,un,high.eq,q6,wax0,q5,q0,q4,q7,j0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j4|j4
           ·exfalso;linarith only[ay,j0,j4]
           ·rcases step53 k (426) with f3|f3
            ·exfalso;linarith only[y4,un,ie,lm,high.eq,high.w5,q6,wax0,q5,q4,q7,f3]
            ·linarith only[y6,o2,y2,y9,o6,o5,ie,high.eq,q6,wax0,wax1,wax2,q5,q2,q4,q7,f3]
         ·rcases step53 k (426) with j0|j0
          ·linarith only[y6,o2,y4,o6,o5,ie,high.eq,high.w5,q6,wax0,wax1,wax2,q5,q0,q2,q4,j0]
          ·linarith only[y6,o2,y2,y9,o6,o5,ie,high.eq,q6,wax0,wax1,wax2,q5,q0,q2,q4,j0]
        ·rcases step53 k (426) with q7|q7
         ·linarith only[y6,o2,y4,o6,o5,g9,ie,lm,high.eq,q6,wax0,wax1,wax2,q5,q0,q2,q7]
         ·linarith only[y6,o2,y2,y9,o6,o5,g9,ie,high.eq,q6,wax0,wax1,wax2,q5,q0,q2,q7]
       ·rcases splitGap53 h.q.hp (by decide) (171) with q4|q4
        ·linarith only[y6,o2,o6,o5,g9,um,uv,ie,lm,high.eq,q6,wax0,wax1,wax2,q5,f2,q4]
        ·linarith only[y6,o2,y2,o6,o5,g9,uv,ie,high.eq,high.w5,q6,wax0,wax1,wax2,q5,q2,q4]
    ·rcases splitGap53 h.q.hp (by decide) (170) with q1|q1
     ·linarith only[y6,o2,y4,o1,o6,o5,ut,ie,high.eq,high.w2,q6,wax0,wax1,wax2,q3,j7,q1]
     ·linarith only[y6,o2,y2,y9,o6,o5,ut,ie,high.eq,q6,wax0,wax1,wax2,q3,q9,j7,q1]
    ·rcases h.vCases with q1|⟨q1,q5,j2,q8,f7,g6⟩
     ·linarith only[y6,o2,y9,o1,o6,o5,ut,lm,high.eq,q6,wax0,wax1,wax2,q3,q9,j7,q1]
     ·exfalso;linarith only[h.q.he.2,y9,high.w2,j8,q1,q5]
    ·linarith only[y6,o2,y2,y4,o6,o5,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q9,j7]
    ·linarith only[y6,o2,y2,y4,o6,o5,ut,ie,lm,high.eq,q6,wax0,wax1,wax2,q3,q9,j7]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[y6,y8,o2,y2,o1,o6,o5,g7,g9,av,ie,lm,high.eq,high.w2,q6,wax0,y7]
    ·linarith only[y6,y8,o2,y2,o1,o6,o5,g7,g9,av,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,o2,y2,y9,o7,o5,y1,g7,un,av,ie,lm,la,high.eq,q6,j9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,o2,y2,y9,o7,o5,y1,g7,un,av,ie,lm,la,high.eq,q6,j9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,o2,y2,y9,o7,o5,y1,g7,un,av,ie,lm,la,high.eq,q6,j9,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

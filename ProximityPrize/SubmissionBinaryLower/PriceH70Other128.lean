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
theorem exPayG128Skip:MixRules62 .skip 128 ⟨10000003000,3000,-9999997000,1196261098,7112256204,-8308501302,-2186744297,0,731049730,3280605709,246275695,599480154,-2827338280,100,70067017,238762956,203509702⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u1:=h.pay.floor;have u2:=h.pay.pos;have u3:=h.q.he.1;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have u8:=h.q.hL;have b1:=h.q.hr;have b3:=h.q.hX;have b5:=h.limit;have b6:=h.cz;have b7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q8,f4,g0⟩|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
  ·rcases h.zeros60 with ⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·linarith only[u7,u5,u6,b7,b6,u2,uk,ez,ezr,q2,q8,f4,g0,q0,q1]
    ·linarith only[u7,u5,u6,b7,h.so,b6,u2,un,ez,ezr,q2,q8,f4,g0,q1]
   ·rcases step53 k (-1) with q1|q1
    ·linarith only[u7,u5,u6,b1,h.so,b6,u2,ut,ez,q2,q8,f4,g0,q0,q1]
    ·rcases step53 r (0) with q3|q3
     ·linarith only[u7,h.q.hi,b7,b6,u2,x9,re,un,ezr,q2,q8,f4,g0,q1,q3]
     ·linarith only[u7,u4,u5,b7,b6,u2,ut,ez,erz,q2,q8,f4,g0,q0,q3]
   ·linarith only[u7,u4,u5,b7,b6,u2,ut,ez,erz,q2,q8,f4,g0,q0,q9,j3]
   ·linarith only[u7,u4,u5,b7,b6,u2,ut,ez,erz,q2,q8,f4,g0,q0,q9,j3]
   ·linarith only[u7,u4,u5,b7,b6,u2,ut,ez,erz,q2,q8,f4,g0,q0,q9,j3]
   ·linarith only[u7,u5,b7,b6,u2,ut,ez,erz,q2,q8,f4,g0,q0,q9,j3,j6]
   ·linarith only[u7,u5,b7,h.so,b6,u2,ut,ez,q2,q8,f4,g0,q0,q9,j3,j6]
  ·rcases h.fix with q0|⟨q0,q9,j3⟩
   ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
    ·exfalso;linarith only[u3,u5,u6,h.b0,h.so,az,hz.hw,q2,q1]
    ·exfalso;linarith only[q0,q1]
    ·rcases h.zeros60 with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,j5,f1⟩|⟨q3,q6,j5,f1⟩|⟨q3,q6,j5,f1⟩|⟨q3,q6,j5,f1⟩|⟨q3,q6,j5,f1⟩
     ·exfalso;linarith only[q0,q3]
     ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,ut,ez,q2,q8,q0,q1,q6]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j4⟩|q4|q4|q4
      ·exfalso;linarith only[q0,q4]
      ·exfalso;linarith only[q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,ut,erz,q2,q8,q0,f1,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b7,b6,b5,u1,ut,erz,q2,q8,q0,q4]
      ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,re,ut,erz,q2,q8,q0,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,ut,erz,q2,q8,q0,j5,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q4]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j4⟩|q4|q4|q4
      ·exfalso;linarith only[q0,q4]
      ·exfalso;linarith only[q6,q4]
      ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,x9,un,ezr,erz,q2,q8,f1,q4]
      ·linarith only[u7,u8,b3,u3,u5,b7,b6,b5,ut,ez,erz,q2,q8,q0,f1,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,j4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,ut,erz,q2,q8,q0,f1,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q4]
     ·linarith only[u7,u8,b3,u5,u6,b7,b6,ut,ez,ezr,hz.hw,q2,q8,q0,j5,f1]
     ·rcases h.alignedZero73 q3 q6 with ⟨q4,alignedPay⟩|⟨⟨q4,j4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,x9,un,ezr,q2,q8,f1,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,b7,b6,b5,ut,ez,erz,q2,q8,q0,f1,j0]
      ·rcases alignedPay with j0|⟨j0,f5⟩
       ·linarith only[u7,u8,b3,u6,b1,b7,b6,x9,ut,ez,ezr,q2,q8,f1,q4,j0]
       ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,ut,ez,erz,q2,q8,q0,j0]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,ut,erz,q2,q8,q0,f1,q4]
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,u6,b1,b7,b6,x9,ut,ez,ezr,q2,q8,f1,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,j0]
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,u6,b1,b7,b6,x9,ut,ez,ezr,q2,q8,f1,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,j0]
     ·rcases h.alignedZero73 q3 q6 with ⟨q4,alignedPay⟩|⟨⟨q4,j4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,u3,b1,b7,b6,x9,un,ez,ezr,q2,q8,f1,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,b7,b6,b5,ut,ez,erz,q2,q8,q0,f1,j0]
      ·rcases alignedPay with j0|⟨j0,f5⟩
       ·linarith only[u7,u8,b3,u6,b1,b7,b6,x9,ut,ez,ezr,q2,q8,f1,j4,j0]
       ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,f5]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,ut,erz,q2,q8,q0,f1,q4]
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,u6,b1,b7,b6,x9,ut,ez,ezr,q2,q8,f1,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,j0]
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,u6,b1,b7,b6,x9,ut,ez,ezr,q2,q8,f1,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,j0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,u1,av,ezr,erz,q2,q8,q5]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[u3,u5,u6,h.b0,h.so,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,u1,av,ez,ezr,hz.hw,q2,q8,q5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩
    ·linarith only[u7,u8,b3,u5,u6,b7,b6,un,ez,ezr,az,hz.hw,q2,q8,q0,q5]
    ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,ut,ez,q2,q8,q0,q1,q5]
    ·linarith only[u7,u8,b3,u3,u5,u6,b7,b6,b5,ut,erz,q2,q8,q0,q1,j1]
    ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,ut,ez,erz,q2,q8,q1,j1]
    ·linarith only[u7,u8,b3,u5,u6,b7,b6,ut,ez,ezr,hz.hw,q2,q8,q1,j2,j1]
    ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,ut,ez,q2,q8,q0,q1,j1]
    ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,ut,ez,q2,q8,q0,q1,j1]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[u3,u5,u6,h.b0,h.so,az,hz.hw,q2,q0]
   ·linarith only[u7,u8,b3,u5,u6,b7,b6,u1,un,ez,ezr,az,hz.hw,q2,q8,q9]
   ·linarith only[u7,u8,b3,u5,u6,b7,b6,x9,ut,ez,ezr,az,hz.hw,q2,q8,q0]
  ·linarith only[u7,u8,b3,u6,b7,b6,u2,ut,uv,uk,ez,kz,kwz,q2,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u1:=h.pay.floor;have u2:=h.pay.pos;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u8:=h.q.hL;have b3:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8,f4⟩|⟨q2,q8,f4⟩|⟨q2,q8⟩
  ·rcases hf with q0|q0
   ·linarith only[u8,b3,u4,u5,h.bi,h.cz,u2,x9,u1,ut,av,uk,cm,hg,ie,q8,q0]
   ·linarith only[u8,b3,u4,u5,h.q.ha,h.bi,h.so,h.cz,u2,x9,av,cm,hg,ie,q2,q8,q0]
  ·rcases hf with q0|q0
   ·linarith only[u8,b3,u4,u5,h.bi,h.so,h.cz,u2,um,ut,cm,hg,ie,q2,q8,q0]
   ·linarith only[u8,b3,u4,u5,h.q.ha,h.bi,h.so,h.cz,u2,x9,av,cm,hg,ie,q2,q8,q0]
  ·linarith only[u8,b3,u4,h.q.hv.2,h.bi,h.so,h.cz,u2,ut,uv,cm,ef,gr,her,q2,f4]
  ·linarith only[u8,b3,u4,h.bi,h.cz,u1,um,ut,uv,av,cm,ie,gr,her,hw,q2,f4]
  ·linarith only[u8,b3,u4,h.bi,h.cz,u1,um,ut,uv,av,cm,ie,gr,her,hw,q2,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u2:=h.pay.pos;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have b6:=h.cz;have b7:=h.bi;have b9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[u7,u4,u5,h.q.ha,b7,b9,b6,u2,x9,av,hg,ie,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[u7,u4,u5,b7,b9,b6,u2,um,ut,hg,ie,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[u7,u4,u5,h.q.ha,b7,b9,b6,u2,x9,av,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[u7,u4,u5,b7,b9,b6,u2,um,ut,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[u7,u4,u5,h.q.ha,b7,b9,b6,u2,x9,av,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[u7,u4,u5,b7,b9,b6,u2,um,ut,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q9,j3,j6,f8,w8⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·rcases step53 w (1) with q3|q3
      ·rcases step53 k (-1) with q4|q4
       ·exfalso;linarith only[u5,h.q.hs,re,ie,hk,q3,q4]
       ·linarith only[u7,b7,b9,b6,u2,re,ut,hk,q7,wax0,wax1,wax2,q0,q1,q3,q4]
      ·linarith only[u7,u4,u5,u6,b7,b9,b6,u2,ut,hk,q7,wax0,wax1,wax2,q1,q3]
     ·rcases h.uCases with q3|⟨q3,q6,j5,f1,g9⟩
      ·linarith only[u7,u6,b7,b9,b6,u2,re,ie,hk,q7,wax0,wax1,wax2,q0,q1,q3]
      ·rcases step53 T (7) with q4|q4
       ·rcases splitGap53 h.modT (by decide) (1) with j0|j0
        ·linarith only[u7,u4,u6,b7,b6,u2,uk,hk,q7,wax0,wax1,wax2,q0,q5,q3,j5,j0]
        ·exfalso;linarith only[q3,q4,j0]
       ·rcases splitGap53 h.modT (by decide) (1) with j0|j0
        ·exfalso;linarith only[um,q4,j0]
        ·linarith only[u7,u4,u6,b7,b6,u2,uk,ue,hk,q7,wax0,wax1,wax2,q0,q3,j0]
    ·have vr:=hv q0
     linarith only[u7,u4,u6,b7,b9,b6,u2,x9,hs,q7,wax0,wax1,wax2,q0,w8,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[u4,u5,u6,h.q.ha,b7,b9,b6,u2,x9,av,cm,hk,hL,lmu,xmu,q7,y,q0]
   ·linarith only[u4,u6,b7,b9,b6,u2,re,ut,uv,uk,cm,hk,lmu,xmu,q7,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u1:=h.pay.floor;have u2:=h.pay.pos;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have u8:=h.q.hL;have b2:=h.q.ha;have b3:=h.q.hX;have b6:=h.cz;have b7:=h.bi;have b9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,f0⟩|⟨q7,f0⟩|⟨q7,f0⟩
  ·have extra:=mainY q7
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[u5,u6,b2,h.b0,b9,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[u5,u6,b2,h.b0,b9,hg,hw,high.eq,wax0]
   ·linarith only[u7,b3,u4,u5,b9,b6,u2,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[u7,u8,b3,u4,u5,b7,b6,u2,x9,ut,av,hg,ie,la,high.eq,wax0,wax1]
   ·linarith only[u7,u4,u5,b7,b6,u2,x9,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with q0|q0
    ·linarith only[u7,u8,u4,u5,b6,u2,x9,un,av,hg,ie,la,high.eq,wax0,wax1,wax2,q0]
    ·rcases h.uCases with q1|⟨q1,q5,j2,j1,g7⟩
     ·rcases h.vCases with q3|⟨q3,q6,j5,f1,g9,o3⟩
      ·rcases h.highCash64 high with ⟨q4,j4⟩|q4|⟨q4,j4,j9,f2⟩|⟨q4,j4,j9,f2⟩
       ·rcases splitGap53 h.q.hp (by decide) (44) with j0|j0
        ·exfalso;linarith only[u4,q0,j0]
        ·linarith only[u7,u8,u6,b7,b9,b6,u2,ie,q7,wax0,wax1,wax2,q1,q3,q4,j0]
       ·rcases splitGap53 h.q.hp (by decide) (44) with j0|j0
        ·exfalso;linarith only[u4,q0,j0]
        ·linarith only[u7,u8,b7,b9,b6,u2,x9,ie,high.eq,q7,wax0,wax1,wax2,q1,q3,q4,j0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
        ·exfalso;linarith only[ay,j4,j0]
        ·rcases step53 r (90) with j7|j7
         ·exfalso;linarith only[u5,u6,h.b0,b9,hg,high.eq,wax0,j4,j7]
         ·linarith only[u7,u8,u4,u6,b7,b9,b6,u2,x9,q7,wax0,wax1,wax2,q1,q3,j7]
       ·linarith only[u7,u8,u4,u5,h.b0,b9,b6,u2,x9,u1,hg,high.eq,wax0,wax1,wax2,q1,j9]
      ·linarith only[u7,u8,u4,u6,b7,b9,b6,u2,x9,hg,high.eq,wax0,wax1,wax2,q1,q3,q6]
     ·rcases h.cash67 with q3|⟨q3,q6⟩
      ·exfalso;linarith only[q5,q3]
      ·rcases step53 T (2) with q4|q4
       ·linarith only[u7,u8,u4,u5,u6,b7,b9,b6,um,hg,high.eq,wax0,wax1,wax2,j2,q6,q4]
       ·linarith only[u7,u8,u4,u5,u6,b7,b9,b6,u2,um,hg,high.eq,wax0,wax1,wax2,j2,q4]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩|⟨q0,q9,j3,j6,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q5⟩
      ·exfalso;linarith only[q0,q1]
      ·linarith only[u7,u8,b3,u4,u5,b7,b6,u1,av,ie,lm,high.eq,high.w2,q7,wax0,y7,q5]
     ·rcases step53 p (1013) with q1|q1
      ·linarith only[u7,u8,b3,u5,u6,b7,b6,ut,high.eq,q7,wax0,y7,q0,q9,j3,j6,q1]
      ·linarith only[u7,u8,b3,u4,u5,u6,b2,b7,b6,ut,lm,high.w2,q7,wax0,y7,q0,q1]
     ·rcases h.vCases with q1|⟨q1,q5,j2,j1,g7,o6⟩
      ·linarith only[u7,u8,b3,u4,b7,b6,ut,lm,high.eq,high.w5,q7,wax0,y7,q0,q9,j6,q1]
      ·exfalso;linarith only[u4,h.q.hi,high.w2,j3,q1,q5]
     ·linarith only[u7,u8,b3,u5,u6,b7,b6,ut,ie,lm,high.eq,q7,wax0,y7,q0,q9,j6]
     ·linarith only[u7,u8,b3,u5,u6,b7,b6,ut,ie,lm,high.eq,q7,wax0,y7,q0,q9,j6]
    ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩|⟨q0,q9,j3,j6,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q5⟩
      ·exfalso;linarith only[q0,q1]
      ·linarith only[u7,u8,b3,u4,u5,b7,b6,u1,av,ie,lm,high.eq,high.w2,q7,wax1,ge8,q5]
     ·linarith only[u7,u8,b3,u5,u6,b2,b7,b6,ut,high.eq,q7,wax1,ge8,q0,q9,j3,j6]
     ·linarith only[u7,u8,b3,u4,b7,b6,ut,ie,lm,high.eq,high.w2,high.w5,q7,wax1,ge8,q0,j6]
     ·linarith only[u7,u8,b3,u5,u6,b7,b6,ut,ie,lm,high.eq,q7,wax1,ge8,q0,q9,j6]
     ·linarith only[u7,u8,b3,u5,u6,b7,b6,ut,ie,lm,high.eq,q7,wax1,ge8,q0,q9,j6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q7 with q0|⟨q0,q9⟩|q0
   ·linarith only[u8,b3,u4,u5,b7,b6,u2,x9,ut,av,ie,la,high.eq,q7,f0,y,q0]
   ·linarith only[b3,u4,u5,b7,b6,u2,x9,ut,av,ie,la,high.eq,q7,f0,y,q0,q9]
   ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1,g7⟩|⟨q1,q5,j2,j1,g7⟩
    ·linarith only[u8,b3,u4,u5,b7,b6,u1,av,ie,lm,high.eq,high.w2,q7,f0,y,q0,q5]
    ·linarith only[u8,b3,u5,u6,b2,b7,b6,ut,high.eq,q7,f0,y,q0,q1,q5,j2,j1]
    ·linarith only[u8,b3,u4,b7,b6,ut,ie,lm,high.eq,high.w2,high.w5,q7,f0,y,q0,q1,j1]
    ·linarith only[u8,b3,u5,u6,b7,b6,ut,ie,lm,high.eq,q7,f0,y,q0,q1,q5,j1]
    ·linarith only[u8,b3,u5,u6,b7,b6,ut,ie,lm,high.eq,q7,f0,y,q0,q1,q5,j1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q7 with q0|⟨q0,q9,j3⟩|q0
   ·linarith only[u8,b3,u4,u5,b7,b6,u2,x9,ut,av,ie,la,high.eq,q7,f0,y,q0]
   ·rcases splitGap53 h.q.hp (by decide) (127) with q1|q1
    ·exfalso;linarith only[u4,u5,u6,b2,lm,q7,q1]
    ·rcases h.uCases with q3|⟨q3,q6,j5,f1,g9⟩
     ·rcases h.vCases with q4|⟨q4,j4,j9,f2,t2,o0⟩
      ·rcases h.mains60 high with ⟨j0,f5⟩|⟨j0,f5,g2,g6⟩|⟨j0,f5,g2,g6⟩|⟨j0,f5,g2,g6,o7⟩|⟨j0,f5,g2,g6,o7⟩
       ·linarith only[u6,b7,b9,b6,u2,ie,q7,f0,y,q0,q9,j3,q1,q3,q4,j0]
       ·linarith only[u6,b7,b6,u2,x9,high.eq,q7,f0,y,q0,q9,j3,q1,q3,q4,f5,g2]
       ·linarith only[u4,b7,b9,b6,u2,x9,q7,f0,y,q0,q9,j3,q1,q3,q4,f5]
       ·linarith only[u5,u6,b9,b6,u2,x9,ie,high.eq,q7,f0,y,q0,q9,j3,q1,q3,f5]
       ·linarith only[u5,u6,b9,b6,u2,x9,ie,high.eq,q7,f0,y,q0,q9,j3,q1,q3,f5]
      ·linarith only[u4,u6,b7,b6,u2,x9,high.eq,high.w2,q7,f0,y,q0,q9,j3,q3,q4,j4]
     ·rcases h.cash67 with q4|⟨q4,j4⟩
      ·exfalso;linarith only[q6,q4]
      ·rcases step53 T (2) with j0|j0
       ·rcases step53 r (257) with j7|j7
        ·exfalso;linarith only[u5,u6,ie,lm,q7,j5,j7]
        ·linarith only[u4,u5,b7,b9,b6,u2,um,high.eq,q7,f0,y,q0,q9,j3,j4,j0,j7]
       ·rcases step53 r (257) with j7|j7
        ·exfalso;linarith only[u5,u6,ie,lm,q7,j5,j7]
        ·linarith only[u4,u5,u6,b7,b9,b6,u2,um,high.eq,q7,f0,y,q0,q9,j3,j4,j7]
   ·linarith only[u8,b3,u4,u5,b7,b6,x9,u1,av,ie,lm,high.eq,high.w2,q7,f0,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[u8,b3,u4,b2,b7,b6,u2,x9,av,cm,ie,lm,la,high.eq,high.w2,f0,y]
theorem exPayG128at118:MixRules62 .psi 128 ⟨1547043801,1011242464,-1607962113,298077543,1013650407,-1311711949,-233512471,0,36738612,1607970113,29294073,56496521,-550744685,711601379,54738284,0,25679665⟩ 16780094:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u1:=h.pay.floor;have u2:=h.pay.pos;have u3:=h.q.he.1;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have u8:=h.q.hL;have u9:=h.q.hi;have b1:=h.q.hr;have b5:=h.limit;have b6:=h.cz;have b7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q8,f4,g0⟩|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
  ·rcases compatibleZero67x0 (mix) q2 (by decide) with ⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩
   ·linarith only[u7,u5,b7,b6,u2,x9,un,ue,ezr,erz,kwz,q2,q8,g0,j6]
   ·linarith only[u7,u5,b7,u2,x9,un,ue,ezr,erz,kwz,q2,q8,g0,j6,f8]
  ·rcases h.fix with q0|⟨q0,q9,j3⟩
   ·rcases compatibleZero67x1 (mix) q2 (by decide) with ⟨q1,q5⟩|⟨q1,q5,j2⟩
    ·rcases h.zeros60 with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,j5,f1⟩|⟨q3,q6,j5,f1⟩|⟨q3,q6,j5,f1⟩|⟨q3,q6,j5,f1⟩|⟨q3,q6,j5,f1⟩
     ·exfalso;linarith only[q0,q3]
     ·linarith only[u7,u8,u5,u6,b1,b7,b6,b5,ut,rb,ez,q2,q8,q0,q5,q6]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j4⟩|q4|q4|q4
      ·exfalso;linarith only[q0,q4]
      ·exfalso;linarith only[q6,q4]
      ·linarith only[u7,u8,u5,b1,b7,b6,ut,ez,erz,q2,q8,q0,q5,j5,f1,q4]
      ·linarith only[u7,u8,u3,u5,b1,b7,b6,b5,ut,ez,erz,q2,q8,q0,q5,q4]
      ·linarith only[u7,u8,u5,u6,b1,b7,b6,b5,re,ut,erz,q2,q8,q0,q5,j4]
      ·linarith only[u7,u8,u3,u5,u6,b1,b7,b6,ut,erz,q2,q8,q0,q5,j5,q4]
      ·linarith only[u7,u8,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q5,q4]
      ·linarith only[u7,u8,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q5,q4]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j4⟩|q4|q4|q4
      ·exfalso;linarith only[q0,q4]
      ·exfalso;linarith only[q6,q4]
      ·linarith only[u7,u8,u9,u5,b1,b7,b6,x9,un,ezr,erz,q2,q8,q5,f1,q4]
      ·linarith only[u7,u8,u3,u5,b1,b7,b6,b5,ut,ez,erz,q2,q8,q0,q5,q4]
      ·linarith only[u7,u8,u5,u6,b1,b7,b6,b5,ut,ez,erz,q2,q8,q0,q5,j4]
      ·linarith only[u7,u8,u5,u6,b1,b7,b6,ut,ez,erz,q2,q8,q0,q5,f1,q4]
      ·linarith only[u7,u8,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q5,q4]
      ·linarith only[u7,u8,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q5,q4]
     ·linarith only[u7,u8,u5,u6,b1,b7,b6,ut,ez,erz,q2,q8,q0,q5,j5,f1]
     ·rcases h.noGPay with q4|⟨q4,j4⟩|q4
      ·exfalso;linarith only[u3,u5,u6,h.b0,h.so,az,hz.hw,q2,q4]
      ·exfalso;linarith only[q0,q4]
      ·rcases h.alignedZero73 q3 q6 with ⟨j0,alignedPay⟩|⟨⟨j0,f5⟩,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩
       ·rcases alignedPay with j7|j7
        ·linarith only[u7,u8,u3,b1,b7,b6,ut,ezr,erz,q2,q8,q0,q5,f1,j0,j7]
        ·linarith only[u7,u8,u3,u5,b1,b7,b6,b5,ut,ez,erz,q2,q8,q0,q5,j7]
       ·rcases alignedPay with j7|⟨j7,g3⟩
        ·linarith only[u7,u8,b1,b7,b6,x9,re,un,ezr,erz,q2,q8,q5,j0,f5,j7]
        ·linarith only[u7,u8,u5,u6,b1,b7,b6,b5,ut,ez,erz,q2,q8,q0,q5,g3]
       ·linarith only[u7,u8,u5,u6,b1,b7,b6,ut,erz,hz.hw,q2,q8,q0,q5,f1,j0]
       ·rcases alignedPay with j7|j7
        ·linarith only[u7,u8,b1,b7,b6,x9,re,un,ezr,erz,q2,q8,q5,f1,j0,j7]
        ·linarith only[u7,u8,u5,u6,b1,b7,b6,b5,ut,erz,hz.hw,q2,q8,q0,q5,j7]
       ·rcases alignedPay with j7|j7
        ·linarith only[u7,u8,b1,b7,b6,x9,re,un,ezr,erz,q2,q8,q5,f1,j0,j7]
        ·linarith only[u7,u8,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q5,j7]
     ·rcases h.noGPay with q4|⟨q4,j4⟩|q4
      ·exfalso;linarith only[u3,u5,u6,h.b0,h.so,az,hz.hw,q2,q4]
      ·exfalso;linarith only[q0,q4]
      ·rcases h.alignedZero73 q3 q6 with ⟨j0,alignedPay⟩|⟨⟨j0,f5⟩,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩
       ·rcases alignedPay with j7|j7
        ·linarith only[u7,u8,b1,b7,b6,re,ut,ezr,erz,q2,q8,q0,q5,f1,j0,j7]
        ·linarith only[u7,u8,u3,u5,b1,b7,b6,b5,ut,ez,erz,q2,q8,q0,q5,j7]
       ·rcases alignedPay with j7|⟨j7,g3⟩
        ·linarith only[u7,u8,b1,b7,b6,x9,re,un,ezr,erz,q2,q8,q5,f1,f5,j7]
        ·linarith only[u7,u8,u5,u6,b1,b7,b6,b5,ut,ez,erz,q2,q8,q0,q5,g3]
       ·linarith only[u7,u8,u3,u5,u6,b1,b7,b6,ut,erz,q2,q8,q0,q5,f1,j0]
       ·rcases alignedPay with j7|j7
        ·linarith only[u7,u8,b1,b7,b6,x9,re,un,ezr,erz,q2,q8,q5,f1,j0,j7]
        ·linarith only[u7,u8,u5,u6,b1,b7,b6,b5,ut,erz,hz.hw,q2,q8,q0,q5,j7]
       ·rcases alignedPay with j7|j7
        ·linarith only[u7,u8,b1,b7,b6,x9,re,un,ezr,erz,q2,q8,q5,f1,j0,j7]
        ·linarith only[u7,u8,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q5,j7]
    ·linarith only[u7,u8,u5,u6,b1,b7,ut,rb,ez,erz,q2,q8,q0,q5,j2]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·rcases compatibleZero67x1 (mix) q2 (by decide) with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·linarith only[u7,u8,u3,u5,u6,b1,h.q.ha,b7,b6,u1,ezr,erz,q2,q8,q5,q6]
     ·linarith only[u7,u8,u3,u5,u6,b1,h.q.ha,b7,u1,ezr,erz,q2,q8,q5,q6,j5]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[u3,u5,u6,h.b0,h.so,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,u3,u5,b1,h.q.ha,b7,b6,u1,ez,ezr,erz,q2,q8,q5,q6]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q4,j4⟩:=compatibleZero67x2 (mix) q2 (by decide)
      linarith only[u7,u8,u3,u5,b1,b7,b6,av,ez,ezr,erz,q2,q8,q0,q6,j4]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,u5,u6,b7,b6,b5,x9,un,ez,ezr,q2,q8,q0,q5,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q1,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,u5,u6,b7,b6,b5,x9,un,ez,ezr,erz,q2,q8,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,u5,u6,b1,b7,b6,ut,ez,erz,q2,q8,q1,j2,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,u4,u9,b7,b6,b5,x9,un,ez,ezr,q2,q8,q0,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,u4,u9,b7,b6,b5,x9,un,ez,ezr,q2,q8,q0,j1,q6]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[u3,u5,u6,h.b0,h.so,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,u3,u5,b1,h.q.ha,b7,b6,u1,ez,ezr,erz,q2,q8,q5,q6]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q4,j4⟩:=compatibleZero67x3 (mix) q2 (by decide)
      linarith only[u7,u8,u3,u5,b1,b7,b6,av,ez,ezr,erz,q2,q8,q0,q6,j4]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,u5,u6,b7,b6,b5,x9,un,ez,ezr,q2,q8,q0,q5,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q1,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,u5,u6,b7,b6,b5,x9,un,ez,ezr,erz,q2,q8,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,u5,u6,b1,b7,b6,ut,ez,erz,q2,q8,q1,j2,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,u4,u9,b7,b6,b5,x9,un,ez,ezr,q2,q8,q0,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,u4,u9,b7,b6,b5,x9,un,ez,ezr,q2,q8,q0,j1,q6]
  ·rcases compatibleZero67x4 (mix) q2 (by decide) with ⟨q0,q9,j3⟩|⟨q0,q9,j3⟩|⟨q0,q9⟩
   ·linarith only[u7,u8,u9,b7,b6,u2,ut,uv,uk,ez,kz,kwz,q2,q8,j3]
   ·linarith only[u7,u8,u9,b7,u2,ut,uv,uk,ez,kz,kwz,q2,q8,q9,j3]
   ·linarith only[u7,u8,u9,b7,b6,u2,ut,uv,uk,ez,kz,kwz,q8,q0,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u1:=h.pay.floor;have u2:=h.pay.pos;have u3:=h.q.he.1;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u8:=h.q.hL;have u9:=h.q.hi;have b2:=h.q.ha;have b6:=h.cz;have b7:=h.bi;have b9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8,f4⟩|⟨q2,q8,f4⟩|⟨q2,q8⟩
  ·rcases hf with q0|q0
   ·rcases compatibleFar67x0 (costs53 mix hp) q2 (by decide) with ⟨q1,q5⟩|⟨q1,q5,j2⟩
    ·rcases h.fix with q3|⟨q3,q6,j5⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with q4|q4
      ·rcases step53 p (5069) with j0|j0
       ·rcases step53 w (-1286) with j7|j7
        ·exfalso;linarith only[u5,u6,b2,h.q.hK,u1,ie,j0,j7]
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j8|j8
         ·exfalso;linarith only[u4,u5,u6,h.q.hK,q4,j7,j8]
         ·linarith only[u8,u4,h.q.hK,b7,b6,u1,ut,av,cm,hg,ie,q8,q0,q5,q3,q4,j8]
       ·rcases step53 w (-1286) with j7|j7
        ·rcases step53 p (5073) with j8|j8
         ·exfalso;linarith only[u4,u5,u6,h.q.hK,uk,lf,q3,q4,j7,j8]
         ·rcases splitMultiple53 hb0 (by decide) (-49) with f3|f3
          ·linarith only[u8,u5,u6,h.q.hK,b7,b6,ut,cm,ie,lf,q8,q0,q5,q3,q4,f3]
          ·linarith only[u8,u4,u5,b7,b6,ut,cm,hg,ie,lf,q8,q0,q5,q3,j7,f3]
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j8|j8
         ·exfalso;linarith only[u4,u5,u6,h.q.hK,q4,j7,j8]
         ·linarith only[u8,u4,h.q.hK,b7,b6,ut,cm,hg,ie,q8,q0,q5,q3,q4,j0,j8]
      ·linarith only[u8,u6,h.q.hK,b7,b6,u1,ut,uv,av,cm,ie,lf,q8,q0,q5,q3,q4]
     ·linarith only[u8,u6,b2,h.q.hK,b7,b6,u2,u1,uk,cm,hg,ie,q8,q0,q5,q6,j5]
    ·linarith only[u8,u4,b7,b9,b6,u2,um,ut,uv,cm,hg,ie,q8,q0,q1,j2]
   ·rcases compatibleFar67x0 (costs53 mix hp) q2 (by decide) with ⟨q1,q5⟩|⟨q1,q5,j2⟩
    ·linarith only[u8,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,cm,hg,q2,q8,q0,q5]
    ·linarith only[u8,u9,u5,b2,b7,b9,b6,u2,x9,av,cm,hg,ie,q2,q8,q0,j2]
  ·rcases hf with q0|q0
   ·rcases h.far1 hg more q2 with q1|q1
    ·obtain ⟨q3,q6,j5⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
     linarith only[u8,u4,b7,b9,b6,u2,um,ut,uv,cm,hg,ie,q2,q8,q0,j5]
    ·rcases h.bucket hg with q3|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      linarith only[u8,u6,b7,b9,b6,u2,um,ut,uv,ie,q2,q8,q0,q1,q6,j9]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      linarith only[u8,u6,b7,b9,b6,u2,um,ut,uv,ie,q2,q8,q0,q3,q6,j9]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      linarith only[u8,u4,b7,b9,b6,u2,um,ut,uv,ie,q2,q8,q0,q3,q6,j9]
   ·rcases h.far1 hg more q2 with q1|q1
    ·obtain ⟨q3,q6,j5⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
     linarith only[u8,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,cm,hg,q2,q8,q0,j5]
    ·rcases h.bucket hg with q3|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      linarith only[u8,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,q2,q8,q0,q1,q6,j9]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      linarith only[u8,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,q2,q8,q0,q3,q6,j9]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      linarith only[u8,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,q2,q8,q0,q3,q6,j9]
  ·rcases id hp with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[q2,q0]
   ·rcases compatibleFar67x2 (costs53 mix hp) q2 (by decide) with ⟨q1,q5,j2⟩|⟨q1,q5⟩
    ·linarith only[u3,u9,b7,b6,u2,ut,uv,cm,hg,ie,ef,gr,q2,f4,q9,j2]
    ·exfalso;linarith only[q0,q1]
   ·rcases compatibleFar67x2 (costs53 mix hp) q2 (by decide) with ⟨q1,q5,j2⟩|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·linarith only[u8,u9,u6,b7,b6,u1,ut,uv,av,cm,ie,gr,her,hw,f4,q0,q5]
  ·obtain ⟨q0,q9⟩:=compatibleFar67x3 (costs53 mix hp) q2 (by decide)
   linarith only[u8,u9,u6,b7,b6,u1,ut,uv,av,cm,ie,gr,her,hw,q2,f4,q9]
  ·obtain ⟨q0,q9⟩:=compatibleFar67x4 (costs53 mix hp) q2 (by decide)
   linarith only[u8,u9,u6,b7,b6,u1,ut,uv,av,cm,ie,gr,her,hw,q2,q8,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u2:=h.pay.pos;have u3:=h.q.he.1;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have u9:=h.q.hi;have b2:=h.q.ha;have b6:=h.cz;have b7:=h.bi;have b9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn2 q7
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6⟩:=eqn2
      linarith only[u7,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,hg,hs,hL,wax1,q0,q3,q6]
     ·obtain ⟨q3,q6⟩:=eqn2
      linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,hg,ie,hk,hL,wax0,wax1,q1,q6]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4⟩:=eqn2
       linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,hg,ie,hk,hL,wax1,q0,q4,j4]
      ·obtain ⟨q4,j4⟩:=eqn2
       linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,hg,ie,hk,hL,wax1,q0,q4,j4]
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4⟩:=eqn2
       exfalso;linarith only[hg,q5,q4]
      ·obtain ⟨q4,j4⟩:=eqn2
       exfalso;linarith only[hg,q5,q4]
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6,j5,f1⟩:=eqn2
      linarith only[u7,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,hg,hs,wax1,wax3,q0,q3,f1]
     ·obtain ⟨q3,q6,j5,f1⟩:=eqn2
      linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,hg,ie,hk,wax0,wax1,wax3,q1,f1]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,hg,ie,hk,wax1,wax3,q0,q4,f2]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,hg,ie,hk,wax1,wax3,q0,q4,f2]
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hg,q5,q4]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hg,q5,q4]
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6,j5,f1⟩:=eqn2
      linarith only[u7,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,hg,hs,wax1,wax3,q0,q3,f1]
     ·obtain ⟨q3,q6,j5,f1⟩:=eqn2
      linarith only[u7,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,hg,hs,wax1,wax3,q0,q3,f1]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,hg,hs,wax0,wax1,wax3,q3,f2]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,ie,hk,q7,wax1,wax3,q0,q1,f2]
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hg,q5,q4]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hg,q5,q4]
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6,j5⟩:=eqn2
      linarith only[u7,u3,u9,b7,b9,b6,u2,x9,un,av,ur,hs,rv,lmu2,q7,wax2,q0,j5]
     ·obtain ⟨q3,q6,j5⟩:=eqn2
      linarith only[u7,u3,u9,b7,b9,b6,u2,x9,un,av,ur,hs,rv,lmu2,q7,wax2,q0,j5]
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6,j5⟩:=eqn2
      linarith only[u7,u3,u9,b7,b9,b6,u2,x9,un,av,ur,hs,rv,lmu,q7,wax2,q1,j5]
     ·obtain ⟨q3,q6,j5⟩:=eqn2
      linarith only[u7,u3,u9,b7,b9,b6,u2,x9,un,ur,hs,rv,q7,wax0,wax2,j5]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·rcases nu with q1|q1
    ·linarith only[u3,u9,u5,b2,b7,b9,b6,u2,x9,av,cm,hs,hL,lmu2,q7,y2,y,q0,q1]
    ·linarith only[u9,b2,b7,b9,b6,u2,ut,av,ur,ue,cm,ie,hs,lmu2,q7,y2,y,q0,q1]
   ·rcases nearDiv53 nuq2 with q1|⟨q1,q5⟩
    ·rcases nu with q3|q3
     ·linarith only[u3,u9,u5,b2,b7,b9,b6,u2,x9,av,cm,hs,lmu,q7,y2,y,q0,q1,q3]
     ·linarith only[u6,b7,b9,b6,u2,um,ut,uv,cm,ie,hk,lmu2,q7,y2,y,q0,q1,q3]
    ·rcases nu with q3|q3
     ·linarith only[u3,u9,b2,b7,b9,b6,u2,x9,av,uk,ur,cm,hs,lmu,q7,y2,y,q5,q3]
     ·linarith only[u3,u9,b7,b9,b6,u2,x9,ur,cm,ie,hs,rv,q7,y2,y,q0,q1,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u1:=h.pay.floor;have u2:=h.pay.pos;have u3:=h.q.he.1;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have u8:=h.q.hL;have u9:=h.q.hi;have b2:=h.q.ha;have b6:=h.cz;have b7:=h.bi;have b8:=h.b0;have b9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,f0⟩|⟨q7,f0⟩|⟨q7,f0⟩
  ·have extra:=mainY q7
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[u5,u6,b2,b8,b9,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[u5,u6,b2,b8,b9,hg,hw,high.eq,wax0]
   ·obtain ⟨q0,q9,j3⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    linarith only[u7,u5,b2,b8,b9,b6,u2,x9,av,hg,ie,hw,high.eq,wax0,wax1,wax2,j3]
   ·obtain ⟨q0,q9⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (57) with q1|q1
    ·rcases step53 k (69) with q3|q3
     ·exfalso;linarith only[u5,u6,b2,b8,b9,hg,high.eq,wax0,q3]
     ·rcases step53 i (0) with q4|q4
      ·exfalso;linarith only[u4,u5,b2,b8,hg,la,high.eq,wax0,q1,q4]
      ·linarith only[u7,u8,u6,b2,b7,b6,u2,ut,av,hg,ie,high.eq,wax0,wax1,q9,q3,q4]
    ·rcases h.uCases with q3|⟨q3,q6,j5,f1,g9⟩
     ·rcases h.highCash64 high with ⟨q4,j4⟩|q4|⟨q4,j4,j9,f2⟩|⟨q4,j4,j9,f2⟩
      ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
       ·exfalso;linarith only[q3,q4,j0]
       ·linarith only[u7,u8,u3,u9,b7,b9,b6,u2,ie,q7,wax0,wax1,q9,q1,q3,j0]
      ·linarith only[u7,u8,u3,u9,b7,b6,u2,x9,ie,high.eq,q7,wax0,wax1,q9,q1,q3,q4]
      ·linarith only[u7,u8,u3,u9,b7,b9,b6,u2,x9,hg,ie,high.eq,wax0,wax1,q9,q3,j4]
      ·exfalso;linarith only[u4,u5,u6,b8,b9,hg,hw,high.eq,wax0,j9]
     ·linarith only[u7,u8,u3,u9,b7,b9,b6,u2,um,uv,hg,high.eq,wax0,wax1,q9,q6,j5]
   ·obtain ⟨q0,q9,j3,j6⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith only[u7,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,hg,high.eq,wax0,wax1,wax3,j6]
   ·obtain ⟨q0,q9,j3⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (89) with q1|q1
    ·linarith only[u7,u8,u5,b2,b8,b9,b6,u2,x9,av,hg,ie,high.eq,wax0,wax2,j3,q1]
    ·rcases h.vCases with q3|⟨q3,q6,j5,f1,g9,o3⟩
     ·rcases h.uCases with q4|⟨q4,j4,j9,f2,t2⟩
      ·rcases step53 a (0) with j0|j0
       ·linarith only[u7,u8,u3,u9,b7,b6,u2,x9,high.eq,q7,wax0,wax2,j3,q1,q3,q4,j0]
       ·rcases step53 k (83) with j7|j7
        ·linarith only[u7,u8,u5,b8,b9,b6,u2,x9,ie,q7,wax0,wax2,j3,q1,q4,j7]
        ·linarith only[u7,u8,u3,u9,b7,b6,u2,x9,hg,high.eq,wax0,wax2,j3,q3,q4,j0,j7]
      ·linarith only[u7,u8,u3,u9,b7,b9,b6,u2,um,hg,high.eq,wax0,wax2,j3,q3,j4,j9]
     ·linarith only[u7,u8,u9,b7,b9,b6,u2,x9,hg,ie,high.eq,wax0,wax2,j3,q3,q6,o3]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩|⟨q0,q9,j3,j6,f8⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·exfalso;linarith only[q0,q1]
     ·obtain ⟨q3,q6,j5,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      linarith only[u7,u3,u9,b7,b6,u1,av,ie,lm,high.eq,high.w2,q7,wax0,wax1,wax2,q5,j5]
    ·obtain ⟨q1,q5,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (373) with q3|q3
     ·linarith only[u7,u4,u5,u6,b7,b6,ut,high.eq,q7,wax0,wax1,wax2,q0,q9,j6,j2,q3]
     ·rcases step53 e (0) with q4|q4
      ·linarith only[u7,u9,b2,b7,b6,ut,ie,high.eq,q7,wax0,wax1,wax2,q0,q9,j6,j2,q4]
      ·linarith only[u7,b2,b7,b6,x9,un,av,high.eq,high.w2,q7,wax0,wax1,wax2,j3,j2,q3,q4]
    ·obtain ⟨q1,q5,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with q3|⟨q3,q6,j5,f1,g9,o3⟩
     ·linarith only[u7,u4,b2,b7,b6,ut,lm,high.eq,q7,wax0,wax1,wax2,q0,q9,j6,j2,q3]
     ·exfalso;linarith only[u4,u9,high.w2,j3,q3,q6]
    ·obtain ⟨q1,q5,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     linarith only[u7,u3,u5,b7,b6,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q0,q9,j6,j2]
    ·obtain ⟨q1,q5,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     linarith only[u7,u3,u5,b7,b6,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q0,q9,j6,j2]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩|⟨q0,q9,j3,j6,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q5⟩
      ·exfalso;linarith only[q0,q1]
      ·obtain ⟨q3,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[u7,u8,u3,u9,b7,b6,u1,av,ie,lm,high.eq,high.w2,q7,wax0,y7,q5,q6]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,u5,b7,b6,ut,ie,high.eq,high.w2,q7,wax0,y7,q0,q9,j3,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,u4,b7,b6,ut,ie,lm,high.eq,high.w2,high.w5,q7,wax0,y7,q0,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,u3,u5,b7,b6,ut,ie,lm,high.eq,q7,wax0,y7,q0,q9,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,u3,u5,b7,b6,ut,ie,lm,high.eq,q7,wax0,y7,q0,q9,j6,q5]
    ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩|⟨q0,q9,j3,j6,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q5⟩
      ·exfalso;linarith only[q0,q1]
      ·obtain ⟨q3,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[u7,u8,u3,u9,b7,b6,u1,av,ie,lm,high.eq,high.w2,q7,wax1,ge8,q5,q6]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,u5,b7,b6,ut,ie,high.eq,high.w2,q7,wax1,ge8,q0,q9,j3,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,u6,b7,b6,ut,ie,lm,high.eq,high.w2,high.w5,q7,wax1,ge8,q0,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,u3,u5,b7,b6,ut,ie,lm,high.eq,q7,wax1,ge8,q0,q9,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,u3,u5,b7,b6,ut,ie,lm,high.eq,q7,wax1,ge8,q0,q9,j6,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q7 with q0|⟨q0,q9⟩|q0
   ·linarith only[u8,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,high.eq,q7,f0,y,y2,q0]
   ·linarith only[u3,u9,u5,b2,b7,b9,b6,u2,x9,av,high.eq,q7,f0,y,y2,q0,q9]
   ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1,g7⟩|⟨q1,q5,j2,j1,g7⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·linarith only[u8,u3,u9,b7,b6,u1,av,ie,lm,high.eq,high.w2,q7,f0,y,y2,q0,q6]
    ·rcases splitGap53 h.q.hp (by decide) (84) with q3|q3
     ·exfalso;linarith only[u4,u5,u6,b2,lm,q7,q3]
     ·linarith only[u8,u5,b7,b6,ut,ie,high.eq,high.w2,q7,f0,y,y2,q0,q1,q5,j1,q3]
    ·rcases h.vCases with q3|⟨q3,q6,j5,f1,g9,o3⟩
     ·linarith only[u8,u4,b2,b7,b6,ut,lm,high.eq,q7,f0,y,y2,q0,q1,q5,j1,q3]
     ·exfalso;linarith only[u4,u9,high.w2,j2,q3,q6]
    ·linarith only[u8,u3,u5,b7,b6,ut,ie,lm,high.eq,q7,f0,y,y2,q0,q1,q5,j1]
    ·linarith only[u8,u3,u5,b7,b6,ut,ie,lm,high.eq,q7,f0,y,y2,q0,q1,q5,j1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q7 with q0|⟨q0,q9,j3⟩|q0
   ·linarith only[u8,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,high.eq,q7,f0,y,y2,q0]
   ·linarith only[u3,u9,b2,b7,b9,b6,u2,x9,av,lm,high.eq,high.w2,q7,f0,y,y2,q9]
   ·linarith only[u8,u6,b2,b7,b6,x9,u1,av,ie,lm,high.eq,high.w2,q7,f0,y,y2,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[u8,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,high.eq,high.w2,q7,f0,y,y2]
theorem exPayG128at219:MixRules62 .aux 128 ⟨1597285302,994486403,-1592110262,514538408,784145191,-1298667599,-75606255,0,152005347,5000,29056903,65047813,-691298932,95941143,55231517,57940522,6300521⟩ 15990174:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u1:=h.pay.floor;have u2:=h.pay.pos;have u3:=h.q.he.1;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have u8:=h.q.hL;have u9:=h.q.hi;have b1:=h.q.hr;have b3:=h.q.hX;have b5:=h.limit;have b6:=h.cz;have b7:=h.bi;have b9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q8,f4,g0⟩|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
  ·rcases compatibleZero67x0 (mix) q2 (by decide) with ⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩
   ·linarith only[u7,u5,b7,b9,b6,u2,x9,un,ue,ezr,erz,q2,q8,f4,g0,j6]
   ·linarith only[u7,u5,b7,b9,u2,x9,un,ue,ezr,erz,q2,q8,f4,g0,j6,f8]
  ·rcases h.fix with q0|⟨q0,q9,j3⟩
   ·rcases compatibleZero67x1 (mix) q2 (by decide) with ⟨q1,q5⟩|⟨q1,q5,j2⟩
    ·rcases h.zeros60 with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,j5,f1⟩|⟨q3,q6,j5,f1⟩|⟨q3,q6,j5,f1⟩|⟨q3,q6,j5,f1⟩|⟨q3,q6,j5,f1⟩
     ·exfalso;linarith only[q0,q3]
     ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,ut,rb,ez,q2,q8,q0,q5,q6]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j4⟩|q4|q4|q4
      ·exfalso;linarith only[q0,q4]
      ·exfalso;linarith only[q6,q4]
      ·linarith only[u7,u8,b3,u5,b7,b6,x9,un,ezr,erz,hz.hw,q2,q8,q5,j5,f1,q4]
      ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,ut,ez,erz,q2,q8,q0,q5,q4]
      ·linarith only[u7,u8,b3,u5,u6,b7,b6,b5,x9,un,ezr,erz,hz.hw,q2,q8,q5,j4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,ut,erz,q2,q8,q0,q5,j5,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q5,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q5,q4]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j4⟩|q4|q4|q4
      ·exfalso;linarith only[q0,q4]
      ·exfalso;linarith only[q6,q4]
      ·linarith only[u7,u8,b3,u9,u5,b1,b7,b6,x9,un,ezr,erz,q2,q8,q5,f1,q4]
      ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,ut,ez,erz,q2,q8,q0,q5,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q5,j4]
      ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,ut,ez,erz,q2,q8,q0,q5,f1,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q5,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q5,q4]
     ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,ut,ez,erz,q2,q8,q0,q5,j5,f1]
     ·rcases h.noGPay with q4|⟨q4,j4⟩|q4
      ·exfalso;linarith only[u3,u5,u6,h.b0,b9,az,hz.hw,q2,q4]
      ·exfalso;linarith only[q0,q4]
      ·rcases h.alignedZero73 q3 q6 with ⟨j0,alignedPay⟩|⟨⟨j0,f5⟩,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩
       ·rcases alignedPay with j7|j7
        ·linarith only[u7,u8,b3,u3,b1,b7,b6,ut,ezr,erz,q2,q8,q0,q5,f1,j0,j7]
        ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,ut,ez,erz,q2,q8,q0,q5,j7]
       ·rcases alignedPay with j7|⟨j7,g3⟩
        ·linarith only[u7,u8,b3,b1,b7,b6,x9,re,un,ezr,erz,q2,q8,q5,f1,f5,j7]
        ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q5,g3]
       ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,ut,erz,q2,q8,q0,q5,f1,j0]
       ·rcases alignedPay with j7|j7
        ·linarith only[u7,u8,b3,b1,b7,b6,x9,re,un,ezr,erz,q2,q8,q5,f1,j0,j7]
        ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q5,j7]
       ·rcases alignedPay with j7|j7
        ·linarith only[u7,u8,b3,b1,b7,b6,x9,re,un,ezr,erz,q2,q8,q5,f1,j0,j7]
        ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q5,j7]
     ·rcases h.alignedZero73 q3 q6 with ⟨q4,alignedPay⟩|⟨⟨q4,j4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,b1,b7,b6,re,ut,ezr,erz,q2,q8,q0,q5,f1,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,ut,ez,erz,q2,q8,q0,q5,j0]
      ·rcases alignedPay with j0|⟨j0,f5⟩
       ·linarith only[u7,u8,b3,b1,b7,b6,x9,re,un,ezr,erz,q2,q8,q5,f1,j4,j0]
       ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q5,f5]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,ut,erz,q2,q8,q0,q5,f1,q4]
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,b1,b7,b6,x9,re,un,ezr,erz,q2,q8,q5,f1,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q5,j0]
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,b1,b7,b6,x9,re,un,ezr,erz,q2,q8,q5,f1,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q0,q5,j0]
    ·linarith only[u7,u8,b3,u5,u6,b1,b7,ut,rb,ez,erz,q2,q8,q0,q5,j2]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·rcases compatibleZero67x1 (mix) q2 (by decide) with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,u1,av,ezr,erz,q2,q8,q5,q6]
     ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,u1,av,ezr,erz,q2,q8,q5,q6,j5]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[u3,u5,u6,h.b0,b9,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u3,u5,b1,h.q.ha,b7,b6,u1,ez,ezr,erz,q2,q8,q5,q6]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q4,j4⟩:=compatibleZero67x2 (mix) q2 (by decide)
      linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,av,ezr,erz,q2,q8,q0,q6,j4]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u5,u6,b7,b6,b5,x9,un,ez,ezr,q2,q8,q0,q5,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q1,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u5,u6,b7,b6,b5,x9,un,ez,ezr,erz,q2,q8,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u5,u6,b1,b7,b6,ut,ez,erz,q2,q8,q1,j2,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u4,u9,b7,b6,b5,x9,un,ez,ezr,q2,q8,q0,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u4,u9,b7,b6,b5,x9,un,ez,ezr,erz,q2,q8,j1,q6]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[u3,u5,u6,h.b0,b9,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u3,u5,b1,h.q.ha,b7,b6,u1,ez,ezr,erz,q2,q8,q5,q6]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q4,j4⟩:=compatibleZero67x3 (mix) q2 (by decide)
      linarith only[u7,u8,b3,u3,u5,b1,b7,b6,av,ez,ezr,erz,q2,q8,q0,q6,j4]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u5,u6,b7,b6,b5,x9,un,ez,ezr,q2,q8,q0,q5,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q8,q1,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u5,u6,b7,b6,b5,x9,un,ez,ezr,erz,q2,q8,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u5,u6,b1,b7,b6,ut,ez,erz,q2,q8,q1,j2,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u4,u9,b7,b6,b5,x9,un,ez,ezr,q2,q8,q0,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u4,u9,b7,b6,b5,x9,un,ez,ezr,erz,q2,q8,j1,q6]
  ·rcases compatibleZero67x4 (mix) q2 (by decide) with ⟨q0,q9,j3⟩|⟨q0,q9,j3⟩|⟨q0,q9⟩
   ·rcases h.vCases with q1|⟨q1,q5,j2,j1,g7,o6⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q3|q3
     ·exfalso;linarith only[u5,ez,kwz,q2,q3]
     ·rcases h.uCases with q4|⟨q4,j4,j9,f2,t2⟩
      ·rcases h.zeros60 with ⟨j0,f5⟩|⟨j0,f5⟩|⟨j0,f5,g2,g6⟩|⟨j0,f5,g2,g6⟩|⟨j0,f5,g2,g6⟩|⟨j0,f5,g2,g6⟩|⟨j0,f5,g2,g6⟩
       ·rcases splitGap53 h.modT (by decide) (0) with j7|j7
        ·exfalso;linarith only[q4,j0,j7]
        ·rcases step53 w (0) with j8|j8
         ·linarith only[u7,u8,u9,h.q.hK,b7,b6,u2,q8,q0,q9,j3,q1,q3,q4,j7,j8]
         ·linarith only[u7,u8,u4,u5,h.b0,b9,b6,u2,ez,q2,q8,q9,j3,q4,j7,j8]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j7|j7
        ·rcases step53 w (0) with j8|j8
         ·linarith only[u7,u8,u9,h.q.hK,b7,b6,u2,x9,q8,q0,q9,j3,q1,q3,q4,j8]
         ·linarith only[u7,u8,u5,h.b0,b9,b6,u2,x9,ay,ez,q8,q9,j3,q3,q4,f5,j7,j8]
        ·rcases step53 w (0) with j8|j8
         ·linarith only[u7,u8,u9,h.q.hK,b7,b6,u2,x9,q8,q0,q9,j3,q1,q3,q4,j8]
         ·linarith only[u7,u8,u4,u5,h.b0,b9,b6,u2,x9,ez,q2,q8,q9,j3,q4,j8]
       ·linarith only[u7,u8,u4,u5,b7,b9,b6,x9,u1,ez,q2,q8,q9,j3,q4,f5,g2]
       ·linarith only[u7,u8,u4,b7,b9,b6,x9,ez,q2,q8,q9,j3,q1,q4,f5,g2,g6]
       ·linarith only[u7,u8,u4,u5,b7,b9,b6,x9,u1,ez,q2,q8,q9,j3,q4,f5,g2]
       ·linarith only[u7,u8,u4,b7,b9,b6,x9,ez,q2,q8,q9,j3,q1,q4,f5,g2,g6]
       ·linarith only[u7,u8,u4,u5,b7,b9,b6,x9,ez,q2,q8,q9,j3,q4,f5,g2,g6]
      ·rcases h.fix with j0|⟨j0,f5,g2⟩
       ·exfalso;linarith only[j4,j0]
       ·rcases h.cash67 with j7|⟨j7,g3⟩
        ·exfalso;linarith only[j4,j7]
        ·rcases step53 T (10) with j8|j8
         ·linarith only[u7,u8,u4,u9,b7,b6,uk,q2,q8,q9,j3,q1,q3,q4,j9,g3,j8]
         ·linarith only[u7,u8,u4,u9,b7,b6,u2,um,uk,q2,q8,q9,j3,q1,q3,j8]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     rcases h.neg hz with q3|⟨q3,q6⟩
     ·linarith only[u7,u8,u9,b7,b6,u2,x9,q2,q8,q9,j3,q1,j1,o6,ve,q3]
     ·linarith only[u7,u8,u9,b7,b6,u2,x9,kz,q2,q8,q9,j3,q1,o6,ve,q6]
   ·rcases h.vCases with q1|⟨q1,q5,j2,j1,g7,o6⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q3|q3
     ·exfalso;linarith only[u5,ez,kwz,q2,q3]
     ·linarith only[u7,u8,b3,u4,u9,b7,b9,u2,ut,uk,q8,q0,q9,j3,q1,q3]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     linarith only[u7,u8,b3,u6,b7,u2,x9,kz,kwz,q2,q8,q9,j3,q1,o6,ve]
   ·linarith only[u7,u8,b3,u9,b7,b6,u2,ut,uv,uk,ez,kz,kwz,q8,q0,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u1:=h.pay.floor;have u2:=h.pay.pos;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u8:=h.q.hL;have u9:=h.q.hi;have b3:=h.q.hX;have b6:=h.cz;have b7:=h.bi;have b9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8,f4⟩|⟨q2,q8,f4⟩|⟨q2,q8⟩
  ·rcases hf with q0|q0
   ·rcases compatibleFar67x0 (costs53 mix hp) q2 (by decide) with ⟨q1,q5⟩|⟨q1,q5,j2⟩
    ·linarith only[u8,b3,u4,u9,u6,b7,b9,b6,u2,x9,uv,uk,cm,hg,q8,q0,q5]
    ·linarith only[u8,b3,u4,u6,b7,b9,b6,u2,um,ut,uv,cm,hg,q8,q0,q1,j2]
   ·rcases compatibleFar67x0 (costs53 mix hp) q2 (by decide) with ⟨q1,q5⟩|⟨q1,q5,j2⟩
    ·linarith only[u8,b3,u4,u9,u5,b7,b9,b6,u2,x9,un,av,cm,hg,q2,q8,q0,q5]
    ·linarith only[u8,b3,u4,u9,u5,b7,b9,b6,u2,x9,un,av,cm,hg,q2,q8,q0,j2]
  ·rcases hf with q0|q0
   ·rcases h.far1 hg more q2 with q1|q1
    ·obtain ⟨q3,q6,j5⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
     linarith only[u8,u4,u6,b7,b9,b6,u2,um,ut,uv,cm,hg,q2,q8,q0,q1,j5]
    ·rcases h.bucket hg with q3|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      linarith only[u8,b3,u4,u6,b7,b9,b6,u2,um,ut,uv,q2,q8,q0,q1,q6,j9]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      linarith only[u8,b3,u4,u6,b7,b9,b6,u2,um,ut,uv,q2,q8,q0,q3,q6,j9]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      linarith only[u8,b3,u4,u6,b7,b9,b6,u2,um,ut,uv,q2,q8,q0,q3,q6,j9]
   ·rcases h.far1 hg more q2 with q1|q1
    ·obtain ⟨q3,q6,j5⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
     linarith only[u8,u4,u9,u5,h.q.ha,b7,b9,b6,u2,x9,av,cm,hg,q2,q8,q0,q1,j5]
    ·rcases h.bucket hg with q3|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      linarith only[u8,b3,u4,u9,u5,h.q.ha,b7,b9,b6,u2,x9,av,q2,q8,q0,q1,q6,j9]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      linarith only[u8,b3,u4,u9,u5,h.q.ha,b7,b9,b6,u2,x9,av,q2,q8,q0,q3,q6,j9]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      linarith only[u8,b3,u4,u9,u5,h.q.ha,b7,b9,b6,u2,x9,av,q2,q8,q0,q3,q6,j9]
  ·rcases id hp with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[q2,q0]
   ·rcases compatibleFar67x2 (costs53 mix hp) q2 (by decide) with ⟨q1,q5,j2⟩|⟨q1,q5⟩
    ·rcases hf with q3|q3
     ·linarith only[b3,u4,u5,u6,b7,b9,b6,u2,ut,uv,cm,hg,q2,f4,q9,j2,q3]
     ·rcases h.vCases with q4|⟨q4,j4,j9,f2,t2,o0⟩
      ·linarith only[b3,u4,u9,b7,b6,u2,un,ut,av,cm,ef,her,q2,f4,q9,j2,q3,q4]
      ·rcases step53 r (129) with j0|j0
       ·exfalso;linarith only[hg,q0,q3,j4,f2,j0]
       ·linarith only[b3,u4,u9,b7,b9,b6,u2,x9,cm,q2,f4,q9,j2,q3,q4,j4,o0,j0]
    ·exfalso;linarith only[q0,q1]
   ·rcases compatibleFar67x2 (costs53 mix hp) q2 (by decide) with ⟨q1,q5,j2⟩|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·linarith only[u8,b3,u4,u9,u6,b7,b6,u1,ut,uv,av,cm,gr,her,hw,f4,q0,q5]
  ·obtain ⟨q0,q9⟩:=compatibleFar67x3 (costs53 mix hp) q2 (by decide)
   linarith only[u8,b3,u4,u9,u6,b7,b6,u1,ut,uv,av,cm,gr,her,hw,q2,f4,q9]
  ·obtain ⟨q0,q9⟩:=compatibleFar67x4 (costs53 mix hp) q2 (by decide)
   linarith only[u8,b3,u4,u9,u6,b7,b6,u1,ut,uv,av,cm,gr,her,hw,q2,q8,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u2:=h.pay.pos;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have u9:=h.q.hi;have b2:=h.q.ha;have b6:=h.cz;have b7:=h.bi;have b9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn2 q7
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6⟩:=eqn2
      linarith only[u7,u4,u9,u5,b2,b7,b9,b6,u2,x9,av,hg,hk,hL,hX,wax1,q0,q3,q6]
     ·obtain ⟨q3,q6⟩:=eqn2
      linarith only[u7,u4,b7,b9,b6,u2,um,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q1,q6]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4⟩:=eqn2
       linarith only[u7,u4,b7,b9,b6,u2,um,ut,uv,hg,ie,hk,hL,hX,wax1,q0,q4,j4]
      ·obtain ⟨q4,j4⟩:=eqn2
       linarith only[u7,u4,b7,b9,b6,u2,um,ut,uv,hg,ie,hk,hL,hX,wax1,q0,q4,j4]
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4⟩:=eqn2
       exfalso;linarith only[hg,q5,q4]
      ·obtain ⟨q4,j4⟩:=eqn2
       exfalso;linarith only[hg,q5,q4]
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6,j5,f1⟩:=eqn2
      linarith only[u7,u4,u9,u5,b2,b7,b9,b6,u2,x9,av,hg,hk,wax1,wax2,wax3,q0,q3,f1]
     ·obtain ⟨q3,q6,j5,f1⟩:=eqn2
      linarith only[u7,u4,b7,b9,b6,u2,um,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q1,f1]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u4,b7,b9,b6,u2,um,ut,uv,hg,ie,hk,wax1,wax2,wax3,q0,q4,f2]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u4,b7,b9,b6,u2,um,ut,uv,hg,ie,hk,wax1,wax2,wax3,q0,q4,f2]
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hg,q5,q4]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hg,q5,q4]
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6,j5,f1⟩:=eqn2
      linarith only[u7,u4,u9,u5,b2,b7,b9,b6,u2,x9,av,hg,hk,wax1,wax2,wax3,q0,q3,f1]
     ·rcases nearDiv53 nuq2 with q3|⟨q3,q6⟩
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u4,u9,u5,b2,b7,b9,b6,u2,x9,av,hk,q7,wax1,wax2,wax3,q0,q3,f2]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hg,q6,q4]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u4,u9,u5,b2,b7,b9,b6,u2,x9,av,hg,hk,wax0,wax1,wax2,wax3,q3,f2]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u4,b7,b9,b6,u2,um,ut,uv,ie,hk,q7,wax1,wax2,wax3,q0,q1,f2]
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hg,q5,q4]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hg,q5,q4]
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6,j5⟩:=eqn2
      linarith only[u7,u4,u9,b2,b7,b9,b6,u2,x9,un,av,ue,hg,hk,lmu2,xmu2,wax2,q0,j5]
     ·obtain ⟨q3,q6,j5⟩:=eqn2
      linarith only[u7,u4,u9,b2,b7,b9,b6,u2,x9,un,av,ue,hg,hk,lmu2,xmu2,wax2,q0,j5]
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6,j5⟩:=eqn2
      linarith only[u7,u4,u9,b2,b7,b9,b6,u2,x9,un,av,ue,hg,hk,lmu,xmu,wax2,q1,j5]
     ·obtain ⟨q3,q6,j5⟩:=eqn2
      rcases h.vCases with q4|⟨q4,j4,j9,f2,t2,o0⟩
      ·rcases nearDiv53 nuq2 with j0|⟨j0,f5⟩
       ·linarith only[u7,u4,u6,b7,b9,b6,u2,um,ut,hk,q7,wax0,wax1,wax2,q0,j5,q4,j0]
       ·rcases nearDiv53 nuq with j7|⟨j7,g3⟩
        ·linarith only[u7,u4,u6,b7,b9,b6,u2,um,ut,hk,q7,wax0,wax1,wax2,q1,j5,q4,j7]
        ·rcases step53 w (0) with j8|j8
         ·linarith only[u7,u9,b7,b9,b6,u2,x9,re,ue,hk,q7,wax0,wax1,wax2,j5,q4,j8]
         ·rcases h.uCases with f3|⟨f3,o1,o8,w6,t3⟩
          ·rcases step53 b (0) with f6|f6
           ·rcases step53 i (0) with f7|f7
            ·linarith only[u7,u4,u5,b9,b6,u2,x9,hs,q7,wax0,wax1,wax2,j5,j8,f3,f6,f7]
            ·linarith only[u7,u4,b9,b6,u2,x9,re,hk,q7,wax0,wax1,wax2,j5,q4,f3,f6,f7]
           ·linarith only[u7,u4,b7,b9,b6,u2,x9,re,hk,q7,wax0,wax1,wax2,j5,q4,f3,f6]
          ·rcases h.cash67 with f6|⟨f6,w7⟩
           ·exfalso;linarith only[o1,f6]
           ·linarith only[u7,u4,u6,b7,b6,u2,uk,ur,hk,q7,wax0,wax1,wax2,j5,q4,f3,o8,w7]
      ·have vr:=hv q4
       rcases nearDiv53 nuq2 with j0|⟨j0,f5⟩
       ·linarith only[u7,u4,u6,b7,b9,b6,u2,x9,hk,q7,wax0,wax1,wax2,q0,j5,q4,o0,j0]
       ·rcases nearDiv53 nuq with j7|⟨j7,g3⟩
        ·linarith only[u7,u4,u6,b7,b9,b6,u2,x9,hk,q7,wax0,wax1,wax2,q1,j5,q4,o0,j7]
        ·rcases splitGap53 h.q.hp (by decide) (0) with j8|j8
         ·exfalso;linarith only[u4,vr,j8]
         ·linarith only[u7,u4,u9,b7,b9,b6,u2,x9,hk,q7,wax0,wax1,wax2,j5,q4,o0,j8]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·rcases nu with q1|q1
    ·linarith only[u4,u9,u5,b2,b7,b9,b6,u2,x9,av,cm,hs,hX,lmu2,xmu2,q7,y2,y,q0,q1]
    ·linarith only[u4,u9,u5,b2,b7,b9,b6,u2,x9,av,cm,hk,lmu2,xmu2,lmu,q7,y2,y,q0,q1]
   ·rcases nearDiv53 nuq2 with q1|⟨q1,q5⟩
    ·rcases nu with q3|q3
     ·linarith only[u4,u9,u5,b2,b7,b9,b6,u2,x9,av,cm,hs,xmu2,lmu,xmu,q7,y2,y,q0,q3]
     ·linarith only[u4,u6,b7,b9,b6,u2,um,ut,uv,cm,hk,lmu2,xmu2,q7,y2,y,q0,q1,q3]
    ·rcases nu with q3|q3
     ·linarith only[u4,u9,u5,b2,b7,b9,b6,u2,x9,av,ue,cm,hk,lmu,xmu,q7,y2,y,q5,q3]
     ·rcases h.bucket hg with q4|⟨q4,j4⟩|⟨q4,j4⟩|⟨q4,j4⟩
      ·exfalso;linarith only[q7,q4]
      ·linarith only[u4,u9,b7,b9,b6,u2,ut,uv,ue,hk,rv,xmu2,q7,y2,y,q1,q5,q3,j4]
      ·rcases h.vCases with j0|⟨j0,f5,g2,g6,o7,w3⟩
       ·rcases h.uCases with j7|⟨j7,g3,m5,x0,x1⟩
        ·rcases nearDiv53 nuq with j8|⟨j8,y3⟩
         ·linarith only[u4,u6,b7,b9,b6,u2,x9,hk,xmu2,y2,y,q1,q5,q3,q4,j4,j0,j7,j8]
         ·rcases step53 w (0) with f3|f3
          ·linarith only[u9,b7,b9,b6,u2,x9,re,hk,xmu,y2,y,q5,q4,j4,j0,j7,j8,y3,f3]
          ·rcases step53 b (0) with f6|f6
           ·rcases step53 i (0) with f7|f7
            ·linarith only[u4,u5,b9,b6,u2,x9,hs,xmu,y2,y,q5,q4,j4,j7,j8,y3,f3,f6,f7]
            ·linarith only[u4,b9,b6,u2,x9,re,hk,xmu,y2,y,q5,q4,j4,j0,j7,j8,y3,f6,f7]
           ·linarith only[u4,b7,b9,b6,u2,x9,re,hk,xmu,y2,y,q5,q4,j4,j0,j7,j8,y3,f6]
        ·rcases nearDiv53 nuq with j8|⟨j8,y3⟩
         ·linarith only[u4,u6,b7,b9,b6,u2,um,hk,xmu2,y2,y,q1,q5,q3,q4,j4,j0,g3,j8]
         ·rcases h.cash67 with f3|⟨f3,o1⟩
          ·exfalso;linarith only[g3,f3]
          ·linarith only[u4,u6,b7,b6,u2,uk,ue,hk,xmu,y2,y,q5,q4,j4,j0,j7,m5,j8,y3,o1]
       ·have vr:=hv j0
        rcases nearDiv53 nuq with j7|⟨j7,g3⟩
        ·linarith only[u4,u6,b7,b9,b6,u2,x9,hk,xmu2,y2,y,q1,q5,q3,q4,j4,j0,w3,j7]
        ·rcases splitGap53 h.q.hp (by decide) (0) with j8|j8
         ·exfalso;linarith only[u4,vr,j8]
         ·linarith only[u4,u9,b7,b9,b6,u2,x9,hk,xmu,y2,y,q5,q4,j4,j0,w3,j7,g3,j8]
      ·linarith only[u4,u9,b7,b9,b6,u2,ut,uv,ue,cm,hk,rv,xmu2,y2,y,q1,q5,q3,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u1:=h.pay.floor;have u2:=h.pay.pos;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have u8:=h.q.hL;have u9:=h.q.hi;have b2:=h.q.ha;have b3:=h.q.hX;have b6:=h.cz;have b7:=h.bi;have b8:=h.b0;have b9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,f0⟩|⟨q7,f0⟩|⟨q7,f0⟩
  ·have extra:=mainY q7
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[u5,u6,b2,b8,b9,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[u5,u6,b2,b8,b9,hg,hw,high.eq,wax0]
   ·obtain ⟨q0,q9,j3⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    rcases h.uCases with q1|⟨q1,q5,j2,j1,g7⟩
    ·rcases step53 r (127) with q3|q3
     ·exfalso;linarith only[u5,u6,b2,b8,b9,hg,high.eq,wax0,q3]
     ·linarith only[u7,b3,u4,u5,u6,b9,b6,u2,x9,hw,q7,wax0,wax1,wax2,j3,q1,q3]
    ·exfalso;linarith only[u5,u6,b8,b9,hg,hw,high.eq,wax0,j2]
   ·obtain ⟨q0,q9⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases h.uCases with q1|⟨q1,q5,j2,j1,g7⟩
    ·rcases step53 r (115) with q3|q3
     ·rcases step53 i (0) with q4|q4
      ·exfalso;linarith only[u5,b2,b8,b9,hg,high.eq,wax0,q3,q4]
      ·rcases step53 r (114) with j0|j0
       ·exfalso;linarith only[u5,u6,b2,b8,b9,hg,high.eq,wax0,j0]
       ·linarith only[u7,u8,b3,u4,u6,b7,b6,u2,x9,la,high.eq,q7,wax0,wax1,q9,q1,q4,j0]
     ·rcases h.vCases with q4|⟨q4,j4,j9,f2,t2,o0⟩
      ·linarith only[u7,u8,b3,u4,u9,b7,b9,b6,u2,x9,q7,wax0,wax1,q9,q1,q3,q4]
      ·rcases step53 r (116) with j0|j0
       ·exfalso;linarith only[hg,high.eq,wax0,j4,f2,j0]
       ·linarith only[u7,u8,b3,u4,u9,b7,b6,u2,x9,high.eq,q7,wax0,wax1,q9,q1,q4,j4,j0]
    ·linarith only[u7,u8,b3,u4,u9,b7,b9,b6,u2,um,uv,hg,high.eq,wax0,wax1,q9,q5,j2]
   ·obtain ⟨q0,q9,j3,j6⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith only[u7,u4,u9,u5,b8,b9,b6,u2,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3,j6]
   ·obtain ⟨q0,q9,j3⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with q1|⟨q1,q5,j2,j1,g7⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with q3|q3
     ·linarith only[u7,u8,u4,u5,b2,b8,b6,u2,x9,hg,la,high.eq,wax0,wax1,wax2,j3,q1,q3]
     ·linarith only[u7,u8,u4,u9,b7,b9,b6,u2,x9,un,av,high.eq,q7,wax0,wax1,wax2,j3,q3]
    ·linarith only[u7,u8,u4,u9,b7,b9,b6,u2,um,uv,hg,high.eq,wax0,wax1,wax2,j3,q5,j2]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩|⟨q0,q9,j3,j6,f8⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·exfalso;linarith only[q0,q1]
     ·obtain ⟨q3,q6,j5,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      linarith only[u7,b3,u4,u6,b7,b6,u1,uv,av,lm,high.eq,high.w2,q7,wax0,wax1,wax2,q5,j5]
    ·obtain ⟨q1,q5,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (373) with q3|q3
     ·linarith only[u7,b3,u5,u6,b7,b6,ut,high.eq,q7,wax0,wax1,wax2,q0,q9,j3,j6,j2,q3]
     ·linarith only[u7,b3,u4,b2,b7,b6,ut,av,high.eq,high.w2,q7,wax0,wax1,wax2,q0,j3,j2,q3]
    ·obtain ⟨q1,q5,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with q3|⟨q3,q6,j5,f1,g9,o3⟩
     ·linarith only[u7,b3,u4,b2,b7,b6,ut,lm,high.eq,q7,wax0,wax1,wax2,q0,q9,j6,j2,q3]
     ·exfalso;linarith only[u4,u9,high.w2,j3,q3,q6]
    ·obtain ⟨q1,q5,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     linarith only[u7,b3,u4,u5,b7,b6,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q0,q9,j6,j2]
    ·obtain ⟨q1,q5,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     linarith only[u7,b3,u4,u5,b7,b6,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q0,q9,j6,j2]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩|⟨q0,q9,j3,j6,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q5⟩
      ·exfalso;linarith only[q0,q1]
      ·obtain ⟨q3,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[u7,u8,b3,u4,u6,b7,b6,u1,uv,av,lm,high.eq,high.w2,q7,wax0,y7,q5,q6]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,b3,u4,u5,u6,b7,b6,ut,high.eq,high.w2,q7,wax0,y7,q0,j3,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,b3,u4,b7,b6,ut,ie,lm,high.eq,high.w2,high.w5,q7,wax0,y7,q0,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,b3,u4,u5,b7,b6,ut,ie,lm,high.eq,q7,wax0,y7,q0,q9,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,b3,u4,u5,b7,b6,ut,ie,lm,high.eq,q7,wax0,y7,q0,q9,j6,q5]
    ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩|⟨q0,q9,j3,j6,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q5⟩
      ·exfalso;linarith only[q0,q1]
      ·obtain ⟨q3,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[u7,u8,b3,u4,u6,b7,b6,u1,uv,av,lm,high.eq,high.w2,q7,wax1,ge8,q5,q6]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,b3,u4,u5,u6,b7,b6,ut,high.eq,high.w2,q7,wax1,ge8,q0,j3,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,b3,u4,b7,b6,ut,ie,lm,high.eq,high.w2,high.w5,q7,wax1,ge8,q0,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,b3,u4,u5,b7,b6,ut,ie,lm,high.eq,q7,wax1,ge8,q0,q9,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,b3,u4,u5,b7,b6,ut,ie,lm,high.eq,q7,wax1,ge8,q0,q9,j6,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[u8,b3,u4,u9,b7,b9,b6,u2,ut,av,lm,la,high.eq,high.w2,q7,f0,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[u8,b3,u4,u9,b7,b9,b6,u2,ut,av,lm,la,high.eq,high.w2,q7,f0,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[u8,b3,u4,u9,b7,b9,b6,u2,ut,av,lm,la,high.eq,high.w2,q7,f0,y,y2]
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
theorem anyG70s4h512 {P:ℤ} (hp0:512≤P):MixRules62 .psi P ⟨5731513148,1026978682,-7119572322,862510029,4776679977,-5639174006,-777581898,0,170722704,6068054911,181754055,270170683,-2622126360,388978478,271307876,114336864,0⟩ 198981711:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  have hmin:512≤H:=by unfold Level53 at lev;split at lev<;>omega
  have pos70:0<H:=lt_of_lt_of_le (by decide) hmin
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u1:=h.pay.floor;have u2:=h.pay.pos;have u3:=h.q.he.1;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have u8:=h.q.hL;have u9:=h.q.hi;have b1:=h.q.hr;have b3:=h.q.hX;have b5:=h.limit;have b6:=h.cz;have b7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q8,f4,g0⟩|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
  ·rcases compatibleZero67x0 (mix) q2 pos70 with ⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩
    ·linarith only[u7,u5,b7,h.so,b6,u2,un,ez,ezr,erz,q2,q8,f4,j6,q1]
    ·rcases step53 e (0) with q3|q3
     ·rcases step53 k (-1) with q4|q4
      ·linarith only[u7,u5,u6,b1,h.so,b6,u2,ut,q2,q8,f4,j6,q1,q3,q4]
      ·linarith only[u7,b1,b7,b6,u2,x9,un,ezr,erz,kz,q8,f4,j6,q3,q4]
     ·linarith only[u7,u9,b7,b6,u2,re,ut,ez,erz,q2,q8,f4,j6,q1,q3]
    ·linarith only[u7,u4,u9,b7,b6,u2,ut,ez,erz,q2,q8,f4,j6,q1,q5,j2]
    ·linarith only[u7,u4,u9,b7,b6,u2,ut,ez,erz,q2,q8,f4,j6,q1,q5,j2]
    ·linarith only[u7,u4,u9,b7,b6,u2,ut,ez,erz,q2,q8,f4,j6,q1,q5,j2]
    ·linarith only[u7,u5,b7,b6,u2,ut,ez,erz,q2,q8,f4,j6,q1,q5,j2,j1]
    ·linarith only[u7,u5,b7,h.so,b6,u2,ut,ez,q2,q8,f4,j6,q1,q5,j2,j1]
   ·linarith only[u7,u5,b7,h.so,u2,x9,re,hmin,ez,ezr,erz,q2,q8,f4,j6,f8]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[u3,u5,u6,h.b0,h.so,hmin,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·rcases compatibleZero67x1 (mix) q2 pos70 with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·rcases splitGap53 h.modT (by decide) (258) with q4|q4
      ·linarith only[u7,u8,b3,u6,b1,b7,b6,hmin,ez,ezr,erz,az,hz.hw,q2,q5,q6,q4]
      ·rcases splitMultiple53 h.hd (by decide) (32) with j0|j0
       ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,u1,un,ezr,erz,az,q2,q6,q4,j0]
       ·rcases splitGap53 h.modT (by decide) (266) with j7|j7
        ·linarith only[u7,u8,b3,u6,b1,b7,b6,ez,ezr,erz,az,hz.hw,q2,q5,q6,j0,j7]
        ·rcases splitMultiple53 h.hd (by decide) (33) with j8|j8
         ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,u1,un,ezr,erz,az,q2,q6,j7,j8]
         ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,u1,ez,ezr,az,hz.hw,q2,q5,q6,j8]
     ·linarith only[u7,u8,b3,u5,u6,b1,b7,u1,hmin,ez,ezr,az,hz.hw,q2,q5,q6,j5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·rcases compatibleZero67x1 (mix) q2 pos70 with ⟨q4,j4⟩|⟨q4,j4,j9⟩
      ·linarith only[u7,u8,b3,u5,u6,b7,b6,un,hmin,ez,ezr,az,hz.hw,q2,q0,q6,j4]
      ·linarith only[u7,u8,b3,u5,u6,b7,un,hmin,ez,ezr,az,hz.hw,q2,q0,q6,j4,j9]
    ·rcases compatibleZero67x1 (mix) q2 pos70 with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,ut,hmin,ez,q2,q0,q1,q5,q6]
     ·linarith only[u7,u8,b3,u5,u6,b1,b7,b5,ut,hmin,ez,q2,q0,q1,q5,q6,j5]
    ·rcases compatibleZero67x1 (mix) q2 pos70 with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j4⟩|q4|q4|q4
      ·exfalso;linarith only[q1,q4]
      ·exfalso;linarith only[q5,q4]
      ·linarith only[u7,u8,b3,u5,b1,b7,b6,x9,un,hmin,ezr,hz.hw,q2,j2,j1,q6,q4]
      ·linarith only[u7,u8,b3,u3,b7,b6,b5,ut,hmin,ez,ezr,erz,hz.hw,q2,q1,q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,hmin,erz,q2,q1,q6,j4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,ut,hmin,erz,q2,q1,j2,q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,hmin,erz,q2,q1,q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b7,b6,b5,x9,un,hmin,ezr,erz,q2,q6,q4]
     ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b5,ut,hmin,erz,q2,q1,j1,q6,j5]
    ·rcases compatibleZero67x1 (mix) q2 pos70 with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·rcases h.alignedZero73 q1 q5 with ⟨q4,alignedPay⟩|⟨⟨q4,j4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,x9,un,hmin,ezr,q2,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,ut,hmin,ez,erz,q2,q1,q6,j0]
      ·rcases alignedPay with j0|⟨j0,f5⟩
       ·linarith only[u7,u8,b3,b1,b7,b6,x9,un,hmin,ez,ezr,q2,j1,q6,q4,j4,j0]
       ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,hmin,erz,q2,q1,q6,f5]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,ut,hmin,erz,q2,q1,j1,q6,q4]
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,b1,b7,b6,x9,re,un,hmin,ez,ezr,q2,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,hmin,erz,q2,q1,q6,j0]
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,b1,b7,b6,x9,re,un,hmin,ez,ezr,q2,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,hmin,erz,q2,q1,q6,j0]
     ·linarith only[u7,u8,b3,u5,u6,b7,b5,x9,un,hmin,ez,ezr,q2,q0,j1,q6,j5]
    ·rcases compatibleZero67x1 (mix) q2 pos70 with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,ut,hmin,ez,erz,q2,q1,j2,j1,q6]
     ·linarith only[u7,u8,b3,u5,u6,b1,b7,ut,hmin,ez,erz,q2,q1,j2,j1,q6,j5]
    ·rcases compatibleZero67x1 (mix) q2 pos70 with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·rcases h.alignedZero73 q1 q5 with ⟨q4,alignedPay⟩|⟨⟨q4,j4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,u3,b1,b7,b6,x9,un,hmin,ez,ezr,q2,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,hmin,erz,q2,q1,q6,j0]
      ·rcases alignedPay with j0|⟨j0,f5⟩
       ·linarith only[u7,u8,b3,u6,b1,b7,b6,x9,un,hmin,ez,ezr,q2,q6,q4,j4,j0]
       ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,ut,hmin,erz,q2,q1,q6,j0,f5]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,ut,hmin,erz,q2,q1,j1,q6,q4]
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,u6,b1,b7,b6,x9,un,hmin,ez,ezr,q2,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,hmin,erz,q2,q1,q6,j0]
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,u6,b1,b7,b6,x9,un,hmin,ez,ezr,q2,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,hmin,erz,q2,q1,q6,j0]
     ·linarith only[u7,u8,b3,u5,u6,b1,b7,b5,ut,hmin,ez,q2,q0,q1,j1,q6,j5]
    ·rcases compatibleZero67x1 (mix) q2 pos70 with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·rcases h.alignedZero73 q1 q5 with ⟨q4,alignedPay⟩|⟨⟨q4,j4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,u3,b1,b7,b6,x9,un,hmin,ez,ezr,q2,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,hmin,erz,q2,q1,q6,j0]
      ·rcases alignedPay with j0|⟨j0,f5⟩
       ·linarith only[u7,u8,b3,u6,b1,b7,b6,x9,un,hmin,ez,ezr,q2,j1,q6,j4,j0]
       ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,hmin,erz,q2,q1,q6,f5]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,ut,hmin,erz,q2,q1,j1,q6,q4]
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,u6,b1,b7,b6,x9,un,hmin,ez,ezr,q2,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,hmin,erz,q2,q1,q6,j0]
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,u6,b1,b7,b6,x9,un,hmin,ez,ezr,q2,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,hmin,erz,q2,q1,q6,j0]
     ·linarith only[u7,u8,b3,u5,u6,b1,b7,b5,ut,hmin,ez,q2,q0,q1,j1,q6,j5]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[u3,u5,u6,h.b0,h.so,hmin,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 pos70
     linarith only[u7,u8,b3,u5,u6,b1,b7,b6,u1,hmin,ez,ezr,az,hz.hw,q2,q5,q6]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q4,j4⟩:=compatibleZero67x2 (mix) q2 pos70
      linarith only[u7,u8,b3,u5,u6,b7,b6,un,hmin,ez,ezr,az,hz.hw,q2,q0,q6,j4]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 pos70
     linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,ut,hmin,ez,q2,q0,q1,q5,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 pos70
     linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,hmin,erz,q2,q1,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 pos70
     linarith only[u7,u8,b3,u5,u6,b7,b6,b5,x9,un,hmin,ez,ezr,q2,q0,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 pos70
     linarith only[u7,u8,b3,u5,u6,b1,b7,b6,ut,hmin,ez,erz,q2,q1,j2,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 pos70
     linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,ut,hmin,ez,q2,q0,q1,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 pos70
     linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,ut,hmin,ez,q2,q0,q1,j1,q6]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[u3,u5,u6,h.b0,h.so,hmin,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 pos70
     linarith only[u7,u8,b3,u5,u6,b1,b7,b6,u1,hmin,ez,ezr,az,hz.hw,q2,q5,q6]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q4,j4⟩:=compatibleZero67x3 (mix) q2 pos70
      linarith only[u7,u8,b3,u5,u6,b7,b6,un,hmin,ez,ezr,az,hz.hw,q2,q0,q6,j4]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 pos70
     linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,ut,hmin,ez,q2,q0,q1,q5,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 pos70
     linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,hmin,erz,q2,q1,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 pos70
     linarith only[u7,u8,b3,u5,u6,b7,b6,b5,x9,un,hmin,ez,ezr,q2,q0,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 pos70
     linarith only[u7,u8,b3,u5,u6,b1,b7,b6,ut,hmin,ez,erz,q2,q1,j2,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 pos70
     linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,ut,hmin,ez,q2,q0,q1,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 pos70
     linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,ut,hmin,ez,q2,q0,q1,j1,q6]
  ·rcases compatibleZero67x4 (mix) q2 pos70 with ⟨q0,q9,j3⟩|⟨q0,q9,j3⟩|⟨q0,q9⟩
   ·linarith only[u7,u8,u4,u9,b7,b6,u2,ut,uv,uk,hmin,ez,kwz,q2,q9,j3]
   ·linarith only[u7,u8,b3,u9,b7,u2,um,ut,uv,uk,hmin,ez,kwz,q2,q9,j3]
   ·linarith only[u7,u8,b3,u9,b7,b6,u2,um,ut,uv,uk,hmin,ez,kwz,q0,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  have hmin:512≤H:=by unfold Level53 at lev;split at lev<;>omega
  have pos70:0<H:=lt_of_lt_of_le (by decide) hmin
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u1:=h.pay.floor;have u2:=h.pay.pos;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have u8:=h.q.hL;have b2:=h.q.ha;have b3:=h.q.hX;have b6:=h.cz;have b7:=h.bi;have b9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8,f4⟩|⟨q2,q8,f4⟩|⟨q2,q8⟩
  ·rcases hf with q0|q0
   ·rcases compatibleFar67x0 (costs53 mix hp) q2 pos70 with ⟨q1,q5⟩|⟨q1,q5,j2⟩
    ·linarith only[u7,u8,b3,u6,h.q.hK,b7,b6,u2,x9,u1,uv,av,uk,hmin,hg,ie,q0,q5]
    ·linarith only[u7,u8,b3,u6,b7,b9,b6,u2,um,ut,uv,hmin,hg,ie,q2,q0,j2]
   ·rcases compatibleFar67x0 (costs53 mix hp) q2 pos70 with ⟨q1,q5⟩|⟨q1,q5,j2⟩
    ·linarith only[u7,u8,b3,u5,u6,b2,b7,b9,b6,u2,x9,av,hmin,hg,ie,q2,q0,q5]
    ·linarith only[u7,u8,b3,u5,u6,b2,b7,b9,b6,u2,x9,av,hmin,hg,ie,q2,q0,j2]
  ·rcases hf with q0|q0
   ·rcases h.far1 hg more q2 with q1|q1
    ·obtain ⟨q3,q6,j5⟩:=compatibleFar67x1 (costs53 mix hp) q2 pos70
     linarith only[u7,u8,u6,b7,b9,b6,u2,um,ut,uv,hmin,hg,ie,q2,q0,q1,j5]
    ·rcases h.bucket hg with q3|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
     ·exfalso;linarith only[hmin,q1,q3]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 pos70
      linarith only[u8,b3,u6,b7,b9,b6,u2,um,ut,uv,hmin,ie,q2,q0,q1,q6,j9]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 pos70
      linarith only[u8,b3,u6,b7,b9,b6,u2,um,ut,uv,cm,hmin,ie,q2,q0,q3,j9]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 pos70
      linarith only[u8,b3,u6,b7,b9,b6,u2,um,ut,uv,hmin,ie,q2,q0,q3,q6,j9]
   ·rcases h.far1 hg more q2 with q1|q1
    ·obtain ⟨q3,q6,j5⟩:=compatibleFar67x1 (costs53 mix hp) q2 pos70
     linarith only[u7,u8,u5,u6,b2,b7,b9,b6,u2,x9,av,hmin,hg,ie,q2,q0,q1,j5]
    ·rcases h.bucket hg with q3|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
     ·exfalso;linarith only[hmin,q1,q3]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 pos70
      linarith only[u8,b3,u5,u6,b2,b7,b9,b6,u2,x9,av,hmin,ie,q2,q0,q1,q6,j9]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 pos70
      linarith only[u8,b3,u5,u6,b2,b7,b9,b6,u2,x9,av,cm,hmin,ie,q2,q0,q3,j9]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 pos70
      linarith only[u8,b3,u5,u6,b2,b7,b9,b6,u2,x9,av,hmin,ie,q2,q0,q3,q6,j9]
  ·rcases id hp with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[hmin,q2,q0]
   ·rcases compatibleFar67x2 (costs53 mix hp) q2 pos70 with ⟨q1,q5,j2⟩|⟨q1,q5⟩
    ·linarith only[u7,b3,h.q.he.1,h.q.hi,b7,b6,u2,ut,uv,hmin,ie,ef,gr,her,q2,q9,j2]
    ·exfalso;linarith only[hmin,q0,q1]
   ·rcases compatibleFar67x2 (costs53 mix hp) q2 pos70 with ⟨q1,q5,j2⟩|⟨q1,q5⟩
    ·exfalso;linarith only[hmin,q0,q1]
    ·linarith only[u8,b3,u6,b7,b6,u1,um,ut,uv,av,cm,hmin,ie,gr,her,hw,q0,q5]
  ·obtain ⟨q0,q9⟩:=compatibleFar67x3 (costs53 mix hp) q2 pos70
   linarith only[u8,b3,u6,b7,b6,u1,um,ut,uv,av,cm,hmin,ie,gr,her,hw,q2,q9]
  ·obtain ⟨q0,q9⟩:=compatibleFar67x4 (costs53 mix hp) q2 pos70
   linarith only[u8,b3,u6,b7,b6,u1,um,ut,uv,av,cm,hmin,ie,gr,her,hw,q2,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  have hmin:512≤H:=by unfold Level53 at lev;split at lev<;>omega
  have pos70:0<H:=lt_of_lt_of_le (by decide) hmin
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u2:=h.pay.pos;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have b2:=h.q.ha;have b6:=h.cz;have b7:=h.bi;have b9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn2 q7
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 pos70 with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6⟩:=eqn2
      linarith only[u7,u4,u5,b2,b7,b9,b6,u2,x9,av,hmin,hg,ie,hk,hX,lmu2,wax0,q0,q6]
     ·obtain ⟨q3,q6⟩:=eqn2
      linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,hmin,hg,ie,hk,hL,xmu,wax0,q1,q6]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4⟩:=eqn2
       linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,hmin,hg,ie,hk,lmu2,xmu2,q0,q4,j4]
      ·obtain ⟨q4,j4⟩:=eqn2
       linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,hmin,hg,ie,hk,hL,xmu2,wax0,q0,j4]
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4⟩:=eqn2
       exfalso;linarith only[hmin,hg,q5,q4]
      ·obtain ⟨q4,j4⟩:=eqn2
       exfalso;linarith only[hmin,hg,q5,q4]
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6,j5,f1⟩:=eqn2
      linarith only[u7,u4,u5,b2,b7,b9,b6,u2,x9,av,hmin,hg,ie,hk,xmu2,wax0,wax1,q0,f1]
     ·obtain ⟨q3,q6,j5,f1⟩:=eqn2
      linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,hmin,hg,ie,hk,wax0,wax1,wax2,q1,f1]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,hmin,hg,ie,hk,wax1,wax2,q0,q4,f2]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,hmin,hg,ie,hk,wax0,wax1,wax2,q3,f2]
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hmin,hg,q5,q4]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hmin,hg,q5,q4]
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6,j5,f1⟩:=eqn2
      linarith only[u7,u4,u5,b2,b7,b9,b6,u2,x9,av,hmin,hg,ie,hk,wax0,wax1,wax2,q1,f1]
     ·rcases nearDiv53 nuq2 with q3|⟨q3,q6⟩
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u5,u6,b2,b7,b9,b6,u2,x9,av,hmin,hg,ie,hk,lmu2,wax2,q0,q3,f2]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hmin,hg,q6,q4]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u5,u6,b2,b7,b9,b6,u2,x9,av,hmin,hg,ie,hk,wax0,wax1,wax2,q3,f2]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,hmin,hg,ie,hk,lmu2,xmu2,wax0,q0,f2]
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hmin,hg,q5,q4]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hmin,hg,q5,q4]
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6,j5⟩:=eqn2
      linarith only[u7,u5,b2,b7,b9,b6,u2,x9,re,av,ur,hmin,hg,ie,hs,lmu2,xmu2,q0,j5]
     ·obtain ⟨q3,q6,j5⟩:=eqn2
      linarith only[u7,u5,h.q.hr,b2,b7,b9,b6,u2,x9,re,av,hmin,hg,ie,hs,lmu2,xmu2,q0,j5]
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6,j5⟩:=eqn2
      linarith only[u7,u5,h.q.hr,b2,b7,b9,b6,u2,x9,re,av,hmin,hg,ie,hs,lmu,xmu,q1,j5]
     ·obtain ⟨q3,q6,j5⟩:=eqn2
      linarith only[u7,b7,b9,b6,u2,re,ut,ur,ue,hmin,ie,hs,rv,q7,wax0,wax1,j5]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·linarith only[u4,u5,b2,b7,b9,b6,u2,x9,av,cm,hmin,ie,hk,hX,lmu2,xmu2,q7,y2,q0]
   ·linarith only[u6,b7,b9,b6,u2,ut,uv,uk,ue,cm,hmin,ie,hk,lmu2,xmu2,q7,y2,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  have hmin:512≤H:=by unfold Level53 at lev;split at lev<;>omega
  have pos70:0<H:=lt_of_lt_of_le (by decide) hmin
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u1:=h.pay.floor;have u2:=h.pay.pos;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have u8:=h.q.hL;have b2:=h.q.ha;have b3:=h.q.hX;have b6:=h.cz;have b7:=h.bi;have b9:=h.so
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
  rcases h.bucket hg with q7|⟨q7,f0⟩|⟨q7,f0⟩|⟨q7,f0⟩
  ·have extra:=mainY q7
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[u5,u6,b2,h.b0,b9,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[u5,u6,b2,h.b0,b9,hmin,hg,hw,high.eq,wax0]
   ·obtain ⟨q0,q9,j3⟩:=compatibleMain67x2 (extra) wax0 pos70
    linarith only[u7,b3,u5,u6,b9,b6,u2,ut,av,hmin,hg,ie,la,hw,high.eq,wax0,wax1,j3]
   ·obtain ⟨q0,q9⟩:=compatibleMain67x3 (extra) wax0 pos70
    linarith only[u7,u8,b3,u5,b7,b9,b6,u2,x9,ut,av,hmin,hg,ie,la,high.eq,wax0,q9]
   ·obtain ⟨q0,q9,j3,j6⟩:=compatibleMain67x4 (extra) wax0 pos70
    linarith only[u7,u5,b7,b9,b6,u2,x9,ut,av,hmin,hg,ie,la,high.eq,wax0,wax1,wax2,j6]
   ·obtain ⟨q0,q9,j3⟩:=compatibleMain67x5 (extra) wax0 pos70
    linarith only[u7,u8,u5,b7,b9,b6,u2,x9,ut,av,hmin,hg,ie,la,high.eq,wax0,wax1,j3]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩|⟨q0,q9,j3,j6,f8⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·exfalso;linarith only[q0,q1]
     ·obtain ⟨q3,q6,j5,_⟩:=compatibleMain67x6 (extra) wax0 pos70
      linarith only[u7,b3,u5,u6,b7,b6,u1,av,hmin,ie,lm,high.eq,high.w2,q7,wax0,wax1,q5,j5]
    ·obtain ⟨q1,q5,j2,_⟩:=compatibleMain67x6 (extra) wax0 pos70
     linarith only[u7,b3,u5,u6,b7,b6,ut,hmin,ie,high.eq,high.w2,q7,wax0,wax1,q0,j3,j6,j2]
    ·obtain ⟨q1,q5,j2,_⟩:=compatibleMain67x6 (extra) wax0 pos70
     linarith only[u7,b3,u4,b7,b6,ut,hmin,ie,lm,high.eq,high.w2,high.w5,q7,wax0,wax1,q0,j6,j2]
    ·obtain ⟨q1,q5,j2,_⟩:=compatibleMain67x6 (extra) wax0 pos70
     linarith only[u7,b3,u5,u6,b7,b6,ut,hmin,ie,lm,high.eq,q7,wax0,wax1,q0,q9,j6,j2]
    ·obtain ⟨q1,q5,j2,_⟩:=compatibleMain67x6 (extra) wax0 pos70
     linarith only[u7,b3,u5,u6,b7,b6,ut,hmin,ie,lm,high.eq,q7,wax0,wax1,q0,q9,j6,j2]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩|⟨q0,q9,j3,j6,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q5⟩
      ·exfalso;linarith only[q0,q1]
      ·obtain ⟨q3,q6⟩:=compatibleMain67x7 (extra) wax0 pos70
       linarith only[u7,u8,b3,u5,u6,b7,b6,u1,av,hmin,ie,lm,high.eq,high.w2,q7,wax0,q5,q6]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 pos70
      linarith only[u7,u8,b3,u5,u6,b7,b6,ut,hmin,ie,high.eq,high.w2,q7,wax0,q0,j3,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 pos70
      linarith only[u7,u8,b3,u4,b7,b6,ut,hmin,ie,lm,high.eq,high.w2,high.w5,q7,wax0,q0,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 pos70
      linarith only[u7,u8,b3,u5,u6,b7,b6,ut,hmin,ie,lm,high.eq,q7,wax0,q0,q9,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 pos70
      linarith only[u7,u8,b3,u5,u6,b7,b6,ut,hmin,ie,lm,high.eq,q7,wax0,q0,q9,j6,q5]
    ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩|⟨q0,q9,j3,j6,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q5⟩
      ·exfalso;linarith only[q0,q1]
      ·obtain ⟨q3,q6⟩:=compatibleMain67x7 (extra) wax0 pos70
       linarith only[u7,u8,b3,u5,u6,b7,b6,u1,av,hmin,ie,lm,high.eq,high.w2,q7,ge8,q5,q6]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 pos70
      linarith only[u7,u8,b3,u5,u6,b7,b6,ut,hmin,ie,high.eq,high.w2,q7,ge8,q0,j3,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 pos70
      linarith only[u7,u8,b3,u4,u6,b7,b6,ut,hmin,lm,high.eq,high.w2,high.w5,q7,ge8,q0,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 pos70
      linarith only[u7,u8,b3,u5,u6,b7,b6,ut,hmin,ie,lm,high.eq,q7,ge8,q0,q9,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 pos70
      linarith only[u7,u8,b3,u4,u5,b7,b6,ut,hmin,ie,lm,high.eq,q7,ge8,q0,q9,j6,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q7 with q0|⟨q0,q9⟩|q0
   ·linarith only[u8,b3,u5,b7,b9,b6,u2,x9,ut,av,hmin,ie,la,high.eq,q7,f0,y2,q0]
   ·linarith only[b3,u5,b7,b9,b6,u2,x9,ut,av,hmin,ie,la,high.eq,q7,f0,y2,q0,q9]
   ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1,g7⟩|⟨q1,q5,j2,j1,g7⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·rcases splitMultiple53 hkpe (by decide) (181) with q4|q4
      ·exfalso;linarith only[h.q.he.1,u5,b2,hmin,ie,lm,high.eq,q7,q0,q4]
      ·rcases splitMultiple53 hgap (by decide) (171) with j0|j0
       ·linarith only[u8,b3,u5,u6,b7,b6,u1,av,ie,lm,high.eq,q7,f0,y2,q0,q6,q4,j0]
       ·rcases splitMultiple53 hkpe (by decide) (182) with j7|j7
        ·exfalso;linarith only[u5,u6,b2,ie,lm,high.eq,q7,q0,j0,j7]
        ·rcases splitMultiple53 hgap (by decide) (172) with j8|j8
         ·linarith only[u8,b3,u5,u6,b7,b6,u1,av,ie,lm,high.eq,q7,f0,y2,q0,q6,j7,j8]
         ·rcases splitMultiple53 hkpe (by decide) (183) with f3|f3
          ·exfalso;linarith only[u5,u6,b2,ie,lm,high.eq,q7,q0,j8,f3]
          ·rcases splitMultiple53 hgap (by decide) (173) with f6|f6
           ·linarith only[u8,b3,u5,u6,b7,b6,u1,av,ie,lm,high.eq,q7,f0,y2,q0,q6,f3,f6]
           ·rcases splitMultiple53 hkpe (by decide) (184) with f7|f7
            ·exfalso;linarith only[u5,u6,b2,ie,lm,high.eq,q7,q0,f6,f7]
            ·rcases splitMultiple53 hrp (by decide) (-175) with f9|f9
             ·rcases splitMultiple53 hkpe (by decide) (185) with g1|g1
              ·exfalso;linarith only[u5,u6,b2,ie,lm,high.eq,q7,q0,f9,g1]
              ·rcases splitMultiple53 hrp (by decide) (-176) with g5|g5
               ·rcases splitMultiple53 hkpe (by decide) (186) with y0|y0
                ·exfalso;linarith only[u5,u6,b2,ie,lm,high.eq,q7,q0,g5,y0]
                ·rcases splitMultiple53 hrp (by decide) (-177) with g8|g8
                 ·rcases splitMultiple53 hkpe (by decide) (187) with y4|y4
                  ·exfalso;linarith only[u5,u6,b2,ie,lm,high.eq,q7,q0,g8,y4]
                  ·rcases splitGap53 h.q.hp (by decide) (352) with y5|y5
                   ·linarith only[u8,b3,u4,u5,u6,b7,b6,u1,av,high.eq,high.w2,q7,f0,y2,q6,g8,y4,y5]
                   ·rcases splitMultiple53 hgap (by decide) (177) with y1|y1
                    ·linarith only[u8,b3,u5,u6,b7,b6,u1,av,ie,lm,high.eq,q7,f0,y2,q0,q6,y5,y1]
                    ·rcases splitMultiple53 hwke (by decide) (1085) with o4|o4
                     ·exfalso;linarith only[u4,u5,u6,b2,lm,high.eq,q7,q0,y1,o4]
                     ·rcases splitGap53 h.modT (by decide) (92) with y6|y6
                      ·linarith only[u8,b3,u5,b7,b6,u1,av,ie,lm,high.eq,high.w2,q7,f0,y2,q0,q6,y1,y6]
                      ·rcases splitMultiple53 h4 (by decide) (367) with o2|o2
                       ·linarith only[u8,b3,u5,u6,b7,b6,u1,av,ie,lm,high.eq,high.w2,q7,f0,y2,q0,y6,o2]
                       ·rcases splitMultiple53 h.hd (by decide) (33) with y8|y8
                        ·exfalso;linarith only[high.eq,q7,y5,y1,y8]
                        ·linarith only[u8,b3,u5,u6,b7,b6,u1,av,ie,lm,high.eq,high.w2,q7,f0,y2,q0,q6,y8]
                 ·linarith only[u8,b3,u5,u6,b7,b6,u1,av,ie,lm,high.eq,q7,f0,y2,q0,q6,y0,g8]
               ·linarith only[u8,b3,u5,u6,b7,b6,u1,av,ie,lm,high.eq,q7,f0,y2,q0,q6,g1,g5]
             ·linarith only[u8,b3,u5,u6,b7,b6,u1,av,ie,lm,high.eq,q7,f0,y2,q0,q6,f7,f9]
    ·rcases splitMultiple53 hrp (by decide) (-172) with q3|q3
     ·rcases splitMultiple53 hkpe (by decide) (182) with q4|q4
      ·exfalso;linarith only[u4,u5,u6,b2,lm,q7,q0,q5,q3,q4]
      ·rcases splitMultiple53 hrp (by decide) (-173) with j0|j0
       ·rcases splitMultiple53 hkpe (by decide) (183) with j7|j7
        ·exfalso;linarith only[u4,u5,u6,b2,lm,q7,q0,q5,j0,j7]
        ·rcases splitMultiple53 hgap (by decide) (173) with j8|j8
         ·linarith only[u8,b3,u6,b7,b6,ut,ie,high.eq,q7,f0,y2,q0,q1,q5,j2,j1,j7,j8]
         ·rcases splitMultiple53 hkpe (by decide) (184) with f3|f3
          ·exfalso;linarith only[u4,b2,high.eq,q7,q0,q5,j8,f3]
          ·rcases splitMultiple53 hgap (by decide) (174) with f6|f6
           ·linarith only[u8,b3,u6,b7,b6,ut,ie,high.eq,q7,f0,y2,q0,q1,q5,j2,j1,f3,f6]
           ·rcases splitMultiple53 hkpe (by decide) (185) with f7|f7
            ·exfalso;linarith only[u4,b2,high.eq,q7,q0,q5,f6,f7]
            ·rcases splitMultiple53 hrp (by decide) (-176) with f9|f9
             ·rcases splitMultiple53 hkpe (by decide) (186) with g1|g1
              ·exfalso;linarith only[u4,u5,u6,b2,lm,q7,q0,q5,f9,g1]
              ·rcases splitMultiple53 hrp (by decide) (-177) with g5|g5
               ·rcases splitMultiple53 hkpe (by decide) (187) with y0|y0
                ·exfalso;linarith only[u4,u5,u6,b2,lm,q7,q0,q5,g5,y0]
                ·rcases splitGap53 h.q.hp (by decide) (352) with g8|g8
                 ·linarith only[u8,b3,u4,u5,u6,b7,b6,ut,lm,high.eq,q7,f0,y2,q1,j2,j1,y0,g8]
                 ·rcases splitMultiple53 hgap (by decide) (177) with y4|y4
                  ·linarith only[u8,b3,b7,b6,ut,ie,high.eq,high.w2,q7,f0,y2,q0,q1,q5,j2,j1,g8,y4]
                  ·rcases splitMultiple53 hwke (by decide) (1085) with y5|y5
                   ·exfalso;linarith only[u4,b2,high.eq,q7,q0,q5,y4,y5]
                   ·rcases step53 G (1064) with y1|y1
                    ·linarith only[u8,b3,u4,u5,u6,b7,b6,ut,high.eq,high.w2,q7,f0,y2,q1,j1,y4,y5,y1]
                    ·rcases splitMultiple53 hwke (by decide) (1086) with o4|o4
                     ·exfalso;linarith only[u4,u5,u6,b2,lm,q7,q0,y1,o4]
                     ·rcases splitGap53 h.q.hp (by decide) (354) with y6|y6
                      ·exfalso;linarith only[u4,u5,u6,b2,lm,y1,y6]
                      ·rcases splitMultiple53 hgap (by decide) (178) with o2|o2
                       ·linarith only[u8,b3,b7,b6,ut,ie,high.eq,high.w2,q7,f0,y2,q0,q1,q5,j2,j1,y6,o2]
                       ·rcases splitMultiple53 hwke (by decide) (1091) with y8|y8
                        ·exfalso;linarith only[u4,b2,high.eq,q7,q0,q5,o2,y8]
                        ·rcases step53 k (757) with t4|t4
                         ·exfalso;linarith only[u4,b2,high.eq,q7,q0,q5,y8,t4]
                         ·rcases splitGap53 h.q.hp (by decide) (356) with t5|t5
                          ·linarith only[u8,b3,u4,u5,u6,b2,b7,b6,ut,lm,high.w2,q7,f0,y2,q1,j1,t4,t5]
                          ·rcases splitMultiple53 hgap (by decide) (179) with o9|o9
                           ·linarith only[u8,b3,b7,b6,ut,ie,high.eq,high.w2,q7,f0,y2,q0,q1,q5,j2,j1,t5,o9]
                           ·rcases step53 k (761) with t6|t6
                            ·exfalso;linarith only[u4,b2,high.eq,q7,q0,q5,o9,t6]
                            ·rcases splitMultiple53 hwke (by decide) (1098) with t7|t7
                             ·linarith only[u8,b3,u4,u6,b7,b6,x9,un,av,high.eq,high.w2,q7,f0,y2,j1,o9,t6,t7]
                             ·rcases splitGap53 h.q.hp (by decide) (358) with t0|t0
                              ·linarith only[u8,b3,u4,u5,u6,b2,b7,b6,ut,lm,high.w2,q7,f0,y2,q1,j1,t7,t0]
                              ·rcases splitMultiple53 hgap (by decide) (180) with t1|t1
                               ·linarith only[u8,b3,b7,b6,ut,ie,high.eq,high.w2,q7,f0,y2,q0,q1,q5,j2,j1,t0,t1]
                               ·rcases step53 p (848) with w4|w4
                                ·exfalso;linarith only[u4,u5,u6,high.eq,q7,q0,q5,j1,t1,w4]
                                ·rcases splitMultiple53 hwke (by decide) (1104) with t8|t8
                                 ·rcases splitMultiple53 h.hd (by decide) (33) with y9|y9
                                  ·exfalso;linarith only[high.eq,q7,t0,t1,y9]
                                  ·exfalso;linarith only[u4,u5,u6,b2,lm,q7,q0,t8,y9]
                                 ·rcases splitGap53 h.q.hp (by decide) (360) with y9|y9
                                  ·linarith only[u8,b3,u4,u5,u6,b2,b7,b6,ut,lm,high.w2,q7,f0,y2,q1,j1,t8,y9]
                                  ·rcases splitMultiple53 hgap (by decide) (181) with o5|o5
                                   ·linarith only[u8,b3,b7,b6,ut,ie,high.eq,high.w2,q7,f0,y2,q0,q1,q5,j2,j1,y9,o5]
                                   ·rcases step53 p (853) with t9|t9
                                    ·exfalso;linarith only[u4,u5,u6,high.eq,q7,q0,q5,j1,o5,t9]
                                    ·rcases splitMultiple53 hwke (by decide) (1110) with w0|w0
                                     ·linarith only[u8,b3,u5,u6,b2,b7,b6,ut,lm,high.w2,q7,f0,y2,q0,q1,o5,t9,w0]
                                     ·rcases splitMultiple53 h.hd (by decide) (34) with w9|w9
                                      ·linarith only[u8,b3,u5,u6,b7,b6,ut,high.eq,high.w2,q7,f0,y2,q1,q5,j1,o5,w0,w9]
                                      ·linarith only[u8,b3,u5,u6,b7,b6,ut,ie,high.eq,high.w2,q7,f0,y2,q0,q1,j2,j1,w9]
               ·linarith only[u8,b3,u6,b7,b6,ut,ie,high.eq,q7,f0,y2,q0,q1,q5,j2,j1,g1,g5]
             ·linarith only[u8,b3,u6,b7,b6,ut,ie,high.eq,q7,f0,y2,q0,q1,q5,j2,j1,f7,f9]
       ·linarith only[u8,b3,u6,b7,b6,ut,ie,high.eq,q7,f0,y2,q0,q1,q5,j2,j1,q4,j0]
     ·linarith only[u8,b3,b7,b6,ut,hmin,ie,high.eq,high.w2,q7,f0,y2,q0,q1,q5,j2,j1,q3]
    ·rcases h.vCases with q3|⟨q3,q6,j5,f1,g9,o3⟩
     ·linarith only[u8,b3,u4,b2,b7,b6,ut,hmin,lm,high.eq,q7,f0,y2,q0,q1,q5,j1,q3]
     ·exfalso;linarith only[u4,h.q.hi,high.w2,j2,q3,q6]
    ·linarith only[u8,b3,u5,u6,b7,b6,ut,hmin,ie,lm,high.eq,q7,f0,y2,q0,q1,q5,j1]
    ·linarith only[u8,b3,u4,u5,b7,b6,ut,hmin,ie,lm,high.eq,q7,f0,y2,q0,q1,q5,j1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q7 with q0|⟨q0,q9,j3⟩|q0
   ·linarith only[u8,b3,u5,b7,b9,b6,u2,x9,ut,av,cm,hmin,ie,la,high.eq,q7,y2,q0]
   ·linarith only[u5,b2,b7,b6,u2,ut,av,cm,hmin,ie,la,high.eq,high.w2,q7,y2,q0,q9,j3]
   ·linarith only[u8,b3,u5,u6,b7,b6,u1,ut,av,cm,hmin,ie,lm,high.eq,high.w2,q7,y2,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[u8,b3,u6,b7,b6,u2,x9,un,av,hmin,ie,lm,la,high.eq,high.w2,q7,f0,y2]
theorem fixG70s4h256:MixRules62 .psi 256 ⟨9153956739,4536978542,-9533685365,1651143669,6617360102,-8268487771,-1365600621,0,218298595,12000005000,219334404,323101713,-3594033823,100,359546225,29033959,0⟩ 344792175:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u1:=h.pay.floor;have u2:=h.pay.pos;have u3:=h.q.he.1;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have u8:=h.q.hL;have b1:=h.q.hr;have b2:=h.q.ha;have b3:=h.q.hX;have b5:=h.limit;have b6:=h.cz;have b7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q8,f4,g0⟩|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
  ·rcases compatibleZero67x0 (mix) q2 (by decide) with ⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩
   ·linarith only[u7,u5,b7,b6,u2,x9,re,uk,ue,ezr,erz,q2,q8,f4,j6]
   ·linarith only[u7,u5,b7,u2,x9,re,uk,ue,ezr,erz,q2,q8,f4,j6,f8]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[u3,u5,u6,h.b0,h.so,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·rcases compatibleZero67x1 (mix) q2 (by decide) with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·rcases splitGap53 h.modT (by decide) (130) with q4|q4
      ·linarith only[u7,u8,b3,u3,u5,u6,b2,b7,b6,ezr,erz,az,q2,q5,q6,q4]
      ·linarith only[u7,u8,b3,u5,u6,b1,b2,b7,b6,u1,un,ezr,erz,q2,q6,q4]
     ·linarith only[u7,u8,b3,u3,u5,u6,b1,b2,b7,u1,ezr,erz,q2,q5,q6,j5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·rcases compatibleZero67x1 (mix) q2 (by decide) with ⟨q4,j4⟩|⟨q4,j4,j9⟩
      ·linarith only[u7,u8,b3,u3,u5,u6,b2,b7,b6,av,ezr,erz,q2,q0,q6,j4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b2,b7,av,ezr,erz,q2,q0,q6,j4,j9]
    ·rcases compatibleZero67x1 (mix) q2 (by decide) with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·linarith only[u7,u8,b3,u5,u6,b7,b6,b5,x9,un,ez,ezr,q2,q0,q5,q6]
     ·linarith only[u7,u8,b3,u5,u6,b7,b5,x9,un,ez,ezr,q2,q0,q5,q6,j5]
    ·rcases compatibleZero67x1 (mix) q2 (by decide) with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j4⟩|q4|q4|q4
      ·exfalso;linarith only[q1,q4]
      ·exfalso;linarith only[q5,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,ut,erz,q2,q1,j1,q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,ut,ez,erz,q2,q1,q6,q4]
      ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,x9,un,ezr,hz.hw,q2,q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,ut,erz,q2,q1,j2,q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b7,b6,b5,x9,un,ezr,erz,q2,q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q1,q6,q4]
     ·linarith only[u7,u8,b3,u3,u5,u6,b7,b5,ut,ezr,erz,q2,q1,j1,q6,j5]
    ·rcases compatibleZero67x1 (mix) q2 (by decide) with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j4⟩|q4|q4|q4
      ·exfalso;linarith only[q1,q4]
      ·exfalso;linarith only[q5,q4]
      ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,x9,un,ezr,q2,j2,j1,q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,ut,ez,erz,q2,q1,q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b7,b6,b5,x9,un,ezr,erz,q2,q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b7,b6,x9,un,ezr,erz,q2,j1,q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b7,b6,b5,x9,un,ezr,erz,q2,q6,q4]
      ·linarith only[u7,u8,b3,u5,u6,b7,b6,b5,x9,un,ez,ezr,hz.hw,q2,q6,q4]
     ·linarith only[u7,u8,b3,u5,u6,b7,b5,x9,un,ez,ezr,erz,q2,j1,q6,j5]
    ·rcases compatibleZero67x1 (mix) q2 (by decide) with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,ut,ez,erz,q2,q1,j2,j1,q6]
     ·linarith only[u7,u8,b3,u5,u6,b1,b7,ut,ez,erz,q2,q1,j2,j1,q6,j5]
    ·rcases compatibleZero67x1 (mix) q2 (by decide) with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·rcases h.alignedZero73 q1 q5 with ⟨q4,alignedPay⟩|⟨⟨q4,j4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,b1,b7,b6,x9,re,un,ezr,erz,q2,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,ut,ez,erz,q2,q1,q6,j0]
      ·rcases alignedPay with j0|⟨j0,f5⟩
       ·linarith only[u7,u8,b3,b1,b7,b6,x9,re,un,ez,ezr,q2,j1,q6,j4,j0]
       ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,ut,erz,hz.hw,q2,q1,q6,f5]
      ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,ut,erz,hz.hw,q2,q1,j1,q6,q4]
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,b1,b7,b6,x9,re,un,ez,ezr,q2,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,ut,erz,hz.hw,q2,q1,q6,j0]
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,b1,b7,b6,x9,re,un,ez,ezr,q2,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,ut,erz,hz.hw,q2,q1,q6,j0]
     ·linarith only[u7,u8,b3,u5,u6,b7,b5,x9,un,ez,ezr,q2,q0,j1,q6,j5]
    ·rcases compatibleZero67x1 (mix) q2 (by decide) with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·rcases h.alignedZero73 q1 q5 with ⟨q4,alignedPay⟩|⟨⟨q4,j4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,b1,b7,b6,x9,re,un,ezr,erz,q2,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,ut,ez,erz,q2,q1,q6,j0]
      ·rcases alignedPay with j0|⟨j0,f5⟩
       ·linarith only[u7,u8,b3,b1,b7,b6,x9,re,un,ez,ezr,q2,j1,q6,j4,j0]
       ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,ut,erz,hz.hw,q2,q1,q6,f5]
      ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,ut,erz,hz.hw,q2,q1,j1,q6,q4]
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,b1,b7,b6,x9,re,un,ez,ezr,q2,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,ut,erz,hz.hw,q2,q1,q6,j0]
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,b1,b7,b6,x9,re,un,ez,ezr,q2,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,ut,erz,q2,q1,q6,j0]
     ·linarith only[u7,u8,b3,u5,u6,b7,b5,x9,un,ez,ezr,q2,q0,j1,q6,j5]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[u3,u5,u6,h.b0,h.so,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u3,u5,u6,b1,b2,b7,b6,u1,ezr,erz,q2,q5,q6]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q4,j4⟩:=compatibleZero67x2 (mix) q2 (by decide)
      linarith only[u7,u8,b3,u3,u5,u6,b2,b7,b6,av,ezr,erz,q2,q0,q6,j4]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u5,u6,b7,b6,b5,x9,un,ez,ezr,q2,q0,q5,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u3,u5,u6,b7,b6,b5,ut,ezr,erz,q2,q1,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u5,u6,b7,b6,b5,x9,un,ez,ezr,erz,q2,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u5,u6,b1,b7,b6,ut,ez,erz,q2,q1,j2,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u5,u6,b7,b6,b5,x9,un,ez,ezr,q2,q0,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u5,u6,b7,b6,b5,x9,un,ez,ezr,q2,q0,j1,q6]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[u3,u5,u6,h.b0,h.so,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u3,u5,u6,b1,b2,b7,b6,u1,ezr,erz,q2,q5,q6]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q4,j4⟩:=compatibleZero67x3 (mix) q2 (by decide)
      linarith only[u7,u8,b3,u3,u5,u6,b2,b7,b6,av,ezr,erz,q2,q0,q6,j4]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u5,u6,b7,b6,b5,x9,un,ez,ezr,q2,q0,q5,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u3,u5,u6,b7,b6,b5,ut,ezr,erz,q2,q1,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u5,u6,b7,b6,b5,x9,un,ez,ezr,erz,q2,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u5,u6,b1,b7,b6,ut,ez,erz,q2,q1,j2,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u5,u6,b7,b6,b5,x9,un,ez,ezr,q2,q0,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 (by decide)
     linarith only[u7,u8,b3,u5,u6,b7,b6,b5,x9,un,ez,ezr,q2,q0,j1,q6]
  ·rcases compatibleZero67x4 (mix) q2 (by decide) with ⟨q0,q9,j3⟩|⟨q0,q9,j3⟩|⟨q0,q9⟩
   ·linarith only[u7,u8,h.q.he.2,h.q.hi,b7,b6,u2,ut,uv,uk,ez,kwz,q2,q9,j3]
   ·linarith only[u7,u8,b3,h.q.he.2,h.q.hi,b7,u2,ut,uv,uk,ez,kwz,q2,q9,j3]
   ·linarith only[u7,u8,b3,h.q.he.2,h.q.hi,b7,b6,u2,ut,uv,uk,ez,kwz,q0,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u1:=h.pay.floor;have u2:=h.pay.pos;have u3:=h.q.he.1;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u8:=h.q.hL;have u9:=h.q.hi;have b2:=h.q.ha;have b3:=h.q.hX;have b6:=h.cz;have b7:=h.bi;have b9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8,f4⟩|⟨q2,q8,f4⟩|⟨q2,q8⟩
  ·rcases hf with q0|q0
   ·rcases compatibleFar67x0 (costs53 mix hp) q2 (by decide) with ⟨q1,q5⟩|⟨q1,q5,j2⟩
    ·linarith only[u8,b3,u9,u6,b7,b6,u2,x9,u1,uv,av,uk,cm,hg,ie,q0,q5]
    ·linarith only[u8,b3,u6,b7,b9,b6,u2,um,ut,uv,cm,hg,ie,q2,q0,j2]
   ·rcases compatibleFar67x0 (costs53 mix hp) q2 (by decide) with ⟨q1,q5⟩|⟨q1,q5,j2⟩
    ·linarith only[u8,b3,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,cm,hg,q2,q0,q5]
    ·linarith only[u8,b3,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,cm,hg,q2,q0,j2]
  ·rcases hf with q0|q0
   ·rcases h.far1 hg more q2 with q1|q1
    ·obtain ⟨q3,q6,j5⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
     linarith only[u8,u6,b7,b9,b6,u2,um,ut,uv,cm,hg,ie,q2,q0,q1,j5]
    ·rcases h.bucket hg with q3|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      linarith only[u8,b3,u6,b7,b9,b6,u2,um,ut,uv,ie,q2,q0,q1,q6,j9]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      linarith only[u8,b3,u6,b7,b9,b6,u2,um,ut,uv,ie,q2,q0,q3,q6,j9]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      linarith only[u8,b3,u6,b7,b9,b6,u2,um,ut,uv,ie,q2,q0,q3,q6,j9]
   ·rcases h.far1 hg more q2 with q1|q1
    ·obtain ⟨q3,q6,j5⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
     linarith only[u8,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,cm,hg,q2,q0,q1,j5]
    ·rcases h.bucket hg with q3|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      linarith only[u8,b3,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,q2,q0,q1,q6,j9]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      linarith only[u8,b3,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,q2,q0,q3,q6,j9]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by decide)
      linarith only[u8,b3,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,q2,q0,q3,q6,j9]
  ·rcases id hp with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[q2,q0]
   ·rcases compatibleFar67x2 (costs53 mix hp) q2 (by decide) with ⟨q1,q5,j2⟩|⟨q1,q5⟩
    ·linarith only[b3,u9,b7,b6,u2,um,ut,cm,hg,ie,ef,gr,her,q2,q9,j2]
    ·exfalso;linarith only[q0,q1]
   ·rcases compatibleFar67x2 (costs53 mix hp) q2 (by decide) with ⟨q1,q5,j2⟩|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·linarith only[u8,b3,h.q.he.2,u9,b7,b6,u1,ut,uv,av,cm,ie,gr,her,hw,q0,q5]
  ·obtain ⟨q0,q9⟩:=compatibleFar67x3 (costs53 mix hp) q2 (by decide)
   linarith only[u8,b3,h.q.he.2,u9,b7,b6,u1,ut,uv,av,cm,ie,gr,her,hw,q2,q9]
  ·obtain ⟨q0,q9⟩:=compatibleFar67x4 (costs53 mix hp) q2 (by decide)
   linarith only[u8,b3,h.q.he.2,u9,b7,b6,u1,ut,uv,av,cm,ie,gr,her,hw,q2,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u2:=h.pay.pos;have u3:=h.q.he.1;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have u9:=h.q.hi;have b2:=h.q.ha;have b6:=h.cz;have b7:=h.bi;have b9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn2 q7
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6⟩:=eqn2
      linarith only[u7,u3,u5,b2,b7,b9,b6,u2,x9,av,hg,ie,hs,hL,hX,q0,q3,q6]
     ·obtain ⟨q3,q6⟩:=eqn2
      linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,hg,ie,hk,hL,hX,wax0,q1,q6]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4⟩:=eqn2
       linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,hg,ie,hk,hL,hX,q0,q4,j4]
      ·obtain ⟨q4,j4⟩:=eqn2
       linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,hg,ie,hk,hL,hX,q0,q4,j4]
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4⟩:=eqn2
       exfalso;linarith only[hg,q5,q4]
      ·obtain ⟨q4,j4⟩:=eqn2
       exfalso;linarith only[hg,q5,q4]
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6,j5,f1⟩:=eqn2
      linarith only[u7,u3,u5,b2,b7,b9,b6,u2,x9,av,hg,ie,hs,wax1,wax2,q0,q3,f1]
     ·obtain ⟨q3,q6,j5,f1⟩:=eqn2
      linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,hg,ie,hk,wax0,wax1,wax2,q1,f1]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,hg,ie,hk,wax1,wax2,q0,q4,f2]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,hg,ie,hk,wax1,wax2,q0,q4,f2]
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hg,q5,q4]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hg,q5,q4]
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6,j5,f1⟩:=eqn2
      linarith only[u7,u3,u5,b2,b7,b9,b6,u2,x9,av,hg,ie,hs,wax1,wax2,q0,q3,f1]
     ·rcases nearDiv53 nuq2 with q3|⟨q3,q6⟩
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u3,u5,b2,b7,b9,b6,u2,x9,av,hg,ie,hs,wax1,wax2,q0,q3,f2]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hg,q6,q4]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u3,u5,b2,b7,b9,b6,u2,x9,av,hg,ie,hs,wax0,wax1,wax2,q3,f2]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u6,b7,b9,b6,u2,um,ut,uv,ie,hk,q7,wax1,wax2,q0,q1,f2]
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hg,q5,q4]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hg,q5,q4]
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6,j5⟩:=eqn2
      linarith only[u7,u3,u9,b2,b7,b9,b6,u2,x9,un,ur,ie,hs,lmu2,xmu2,q7,q0,j5]
     ·obtain ⟨q3,q6,j5⟩:=eqn2
      linarith only[u7,u3,u9,b2,b7,b9,b6,u2,x9,un,ur,ie,hs,lmu2,xmu2,q7,q0,j5]
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6,j5⟩:=eqn2
      linarith only[u7,u3,u9,b2,b7,b9,b6,u2,x9,un,ur,ie,hs,lmu,xmu,q7,q1,j5]
     ·obtain ⟨q3,q6,j5⟩:=eqn2
      linarith only[u7,u3,u9,h.q.hr,b7,b9,b6,u2,x9,ue,ie,hs,q7,wax0,wax1,j5]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·linarith only[u3,u5,b2,b7,b9,b6,u2,x9,av,cm,ie,hs,hL,hX,lmu2,q7,y2,q0]
   ·linarith only[u3,u9,b7,b9,b6,u2,x9,ur,cm,ie,hs,rv,lmu2,xmu2,q7,y2,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u1:=h.pay.floor;have u2:=h.pay.pos;have u3:=h.q.he.1;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have u8:=h.q.hL;have u9:=h.q.hi;have b2:=h.q.ha;have b3:=h.q.hX;have b6:=h.cz;have b7:=h.bi;have b8:=h.b0;have b9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,f0⟩|⟨q7,f0⟩|⟨q7,f0⟩
  ·have extra:=mainY q7
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[u5,u6,b2,b8,b9,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[u5,u6,b2,b8,b9,hg,hw,high.eq,wax0]
   ·obtain ⟨q0,q9,j3⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    linarith only[u7,b3,u5,b2,b9,b6,u2,x9,av,hg,ie,la,hw,high.eq,wax0,wax1,j3]
   ·obtain ⟨q0,q9⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 r (230) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (114) with q3|q3
     ·exfalso;linarith only[u4,u5,u6,b2,b8,b9,hg,high.eq,wax0,q3]
     ·exfalso;linarith only[u5,b2,b8,b9,hg,ie,high.eq,wax0,q1,q3]
    ·rcases h.uCases with q3|⟨q3,q6,j5,f1,g9⟩
     ·rcases h.vCases with q4|⟨q4,j4,j9,f2,t2,o0⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with j0|j0
       ·linarith only[u7,u8,b3,u9,b7,b6,u2,x9,la,high.eq,q7,wax0,q9,q1,q3,q4,j0]
       ·linarith only[u7,u8,b3,u3,u9,b7,b9,b6,u2,x9,q7,wax0,q9,q3,q4,j0]
      ·rcases splitGap53 h.q.hp (by decide) (115) with j0|j0
       ·exfalso;linarith only[u4,hg,high.eq,wax0,j4,f2,j0]
       ·linarith only[u7,u8,b3,u9,b7,b6,x9,u1,ie,high.eq,q7,wax0,q9,q3,q4,j4,j0]
     ·rcases step53 k (141) with q4|q4
      ·linarith only[u7,u8,b3,u5,b7,b9,b6,u2,um,hg,ie,high.eq,wax0,q9,q6,j5,q4]
      ·linarith only[u7,u8,b3,u3,u9,b7,b6,u2,uv,hg,high.eq,wax0,q9,q3,q6,j5,q4]
   ·obtain ⟨q0,q9,j3,j6⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith only[u7,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,hg,high.eq,wax0,wax1,wax2,j6]
   ·obtain ⟨q0,q9,j3⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (89) with q1|q1
    ·rcases step53 k (165) with q3|q3
     ·exfalso;linarith only[u5,u6,b2,b8,b9,hg,high.eq,wax0,q3]
     ·linarith only[u7,u8,u5,b2,b6,u2,x9,av,hg,ie,la,high.eq,wax0,wax1,j3,q1,q3]
    ·rcases h.uCases with q3|⟨q3,q6,j5,f1,g9⟩
     ·rcases h.highCash64 high with ⟨q4,j4⟩|q4|⟨q4,j4,j9,f2⟩|⟨q4,j4,j9,f2⟩
      ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
       ·exfalso;linarith only[q3,q4,j0]
       ·linarith only[u7,u8,u3,b8,b7,b9,b6,u2,ie,q7,wax0,wax1,j3,q1,q3,j0]
      ·linarith only[u7,u8,u3,b8,b7,b6,u2,x9,ie,high.eq,q7,wax0,wax1,j3,q1,q3,q4]
      ·linarith only[u7,u8,u3,b8,b7,b9,b6,u2,x9,hg,ie,high.eq,wax0,wax1,j3,q3,j4]
      ·linarith only[u7,u8,u4,u5,b8,b9,b6,x9,u1,hg,ie,high.eq,wax0,wax1,j3,q3,j9]
     ·linarith only[u7,u8,u3,u9,b7,b9,b6,u2,um,uv,hg,high.eq,wax0,wax1,j3,q6,j5]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩|⟨q0,q9,j3,j6,f8⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·exfalso;linarith only[q0,q1]
     ·obtain ⟨q3,q6,j5,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (85) with q4|q4
      ·rcases splitGap53 h.modT (by decide) (87) with j0|j0
       ·rcases step53 r (170) with j7|j7
        ·exfalso;linarith only[u5,u6,b2,hg,ie,lm,j7]
        ·rcases h.vCases with j8|⟨j8,y3,m0,m6,m1,x2⟩
         ·linarith only[u7,b3,u6,b7,b6,av,lm,high.eq,q7,wax0,wax1,q5,j5,q4,j0,j7,j8]
         ·exfalso;linarith only[q0,m1]
       ·rcases step53 p (283) with j7|j7
        ·rcases step53 r (170) with j8|j8
         ·exfalso;linarith only[u5,u6,b2,hg,ie,lm,j8]
         ·rcases h.vCases with f3|⟨f3,o1,o8,w6,t3,m2⟩
          ·rcases h.uCases with f6|⟨f6,w7,w1,m3,m4⟩
           ·rcases step53 T (355) with f7|f7
            ·rcases step53 p (271) with f9|f9
             ·exfalso;linarith only[u5,un,ie,lm,high.eq,q7,wax0,q5,q4,j8,f7,f9]
             ·rcases splitGap53 h.modT (by decide) (88) with g1|g1
              ·exfalso;linarith only[u5,un,ie,lm,high.eq,q7,wax0,q5,q4,j7,j8,g1]
              ·exfalso;linarith only[un,f7,g1]
            ·rcases step53 k (212) with f9|f9
             ·exfalso;linarith only[u5,u6,ie,lm,high.eq,q7,wax0,f9]
             ·linarith only[u7,b3,b7,b6,u1,high.eq,q7,wax0,wax1,q5,j5,q4,j8,f3,f6,f7,f9]
           ·exfalso;linarith only[u4,u5,u6,hg,lm,q4,w1]
          ·exfalso;linarith only[un,j0,t3]
        ·rcases step53 r (170) with j8|j8
         ·exfalso;linarith only[u5,u6,b2,hg,ie,lm,j8]
         ·rcases h.vCases with f3|⟨f3,o1,o8,w6,t3,m2⟩
          ·rcases h.uCases with f6|⟨f6,w7,w1,m3,m4⟩
           ·rcases step53 T (352) with f7|f7
            ·rcases step53 k (212) with f9|f9
             ·exfalso;linarith only[u5,u6,ie,lm,high.eq,q7,wax0,f9]
             ·rcases step53 b (0) with g1|g1
              ·linarith only[u7,b3,b6,u1,lm,high.eq,q7,wax0,wax1,q5,j5,q4,j8,f3,f6,f7,g1]
              ·linarith only[u7,b3,b7,b6,high.eq,q7,wax0,wax1,q5,j5,q4,j8,f3,f6,f7,f9,g1]
            ·rcases step53 b (0) with f9|f9
             ·linarith only[u7,b3,b6,u1,lm,high.eq,q7,wax0,wax1,j5,q4,j7,j8,f3,f6,f7,f9]
             ·linarith only[u7,b3,b7,b6,lm,high.eq,q7,wax0,wax1,j5,q4,j7,j8,f3,f6,f7,f9]
           ·exfalso;linarith only[u4,u5,u6,hg,lm,q4,w1]
          ·exfalso;linarith only[un,j0,t3]
      ·rcases h.uCases with j0|⟨j0,f5,g2,g6,o7⟩
       ·rcases step53 p (304) with j7|j7
        ·rcases step53 T (340) with j8|j8
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,q7,wax0,wax1,q5,j5,j0,j7,j8]
         ·rcases step53 k (213) with f3|f3
          ·linarith only[u7,b3,u5,b7,b6,u1,ie,high.eq,high.w5,q7,wax0,wax1,q5,j5,q4,j0,f3]
          ·linarith only[u7,b3,u6,b7,b6,u1,ie,high.eq,q7,wax0,wax1,q5,j5,q4,j0,j7,f3]
        ·rcases step53 k (213) with j8|j8
         ·linarith only[u7,b3,u5,b7,b6,ie,high.eq,high.w5,q7,wax0,wax1,q5,j5,q4,j0,j7,j8]
         ·linarith only[u7,b3,u9,b7,b6,u1,ie,high.eq,high.w2,q7,wax0,wax1,q5,j5,q4,j0,j8]
       ·rcases step53 k (213) with j7|j7
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j8|j8
         ·exfalso;linarith only[u5,ay,ie,lm,high.eq,q7,wax0,q4,j7,j8]
         ·rcases step53 r (172) with f3|f3
          ·exfalso;linarith only[u5,ya,hg,ie,lm,q4,j8,f3]
          ·linarith only[u7,b3,u5,b7,b6,u1,um,ie,high.eq,high.w5,q7,wax0,wax1,q5,j5,j7,f3]
        ·linarith only[u7,b3,u3,u9,b7,b6,u1,uv,high.eq,q7,wax0,wax1,q5,j5,j0,g2,j7]
    ·obtain ⟨q1,q5,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (84) with q3|q3
     ·exfalso;linarith only[u4,u5,u6,b2,hg,lm,q3]
     ·rcases step53 r (170) with q4|q4
      ·exfalso;linarith only[b2,hg,high.eq,q9,q3,q4]
      ·rcases h.vCases with j0|⟨j0,f5,g2,g6,o7,w3⟩
       ·rcases splitGap53 h.q.hp (by decide) (85) with j7|j7
        ·rcases step53 p (798) with j8|j8
         ·exfalso;linarith only[u4,u5,u6,high.eq,q7,wax0,q9,j6,j7,j8]
         ·rcases step53 k (213) with f3|f3
          ·linarith only[u7,b3,b7,b6,ut,high.eq,q7,wax0,wax1,q0,j3,j2,q4,j0,j7,j8,f3]
          ·linarith only[u7,b3,u6,b2,b7,b6,ut,q7,wax1,q0,j6,q1,j2,q4,j0,j7,f3]
        ·linarith only[u7,b3,u9,b7,b6,ut,ie,high.eq,q7,wax0,wax1,q0,q9,j6,j2,j0,j7]
       ·linarith only[u7,b3,u6,b7,b6,x9,ie,high.eq,high.w2,q7,wax0,wax1,j6,j2,j0,f5,w3]
    ·obtain ⟨q1,q5,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with q3|⟨q3,q6,j5,f1,g9,o3⟩
     ·rcases step53 b (0) with q4|q4
      ·linarith only[u7,b3,u4,b2,b6,ut,lm,high.eq,q7,wax0,wax1,q0,q9,j6,j2,q3,q4]
      ·exfalso;linarith only[u4,b7,q9,q3,q4]
     ·exfalso;linarith only[u4,u9,high.w2,j3,q3,q6]
    ·obtain ⟨q1,q5,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     linarith only[u7,b3,u3,u5,b7,b6,ut,ie,lm,high.eq,q7,wax0,wax1,q0,q9,j6,j2]
    ·obtain ⟨q1,q5,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     linarith only[u7,b3,u3,u5,b7,b6,ut,ie,lm,high.eq,q7,wax0,wax1,q0,q9,j6,j2]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩|⟨q0,q9,j3,j6,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q5⟩
      ·exfalso;linarith only[q0,q1]
      ·obtain ⟨q3,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[u7,u8,b3,u3,b2,b7,b6,u1,av,ie,lm,high.eq,high.w2,q7,wax0,q5,q6]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,b3,u6,b2,b7,b6,ut,ie,high.eq,high.w2,q7,wax0,q0,q9,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,b3,u4,b7,b6,ut,ie,lm,high.eq,high.w2,high.w5,q7,wax0,q0,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,b3,u3,u5,b7,b6,ut,ie,lm,high.eq,q7,wax0,q0,q9,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,b3,u3,u5,b7,b6,ut,ie,lm,high.eq,q7,wax0,q0,q9,j6,q5]
    ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩|⟨q0,q9,j3,j6,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q5⟩
      ·exfalso;linarith only[q0,q1]
      ·obtain ⟨q3,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[u7,u8,b3,u3,b2,b7,b6,u1,av,ie,lm,high.eq,high.w2,q7,ge8,q5,q6]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,b3,u6,b2,b7,b6,ut,ie,high.eq,high.w2,q7,ge8,q0,q9,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,b3,u6,b7,b6,ut,ie,lm,high.eq,high.w2,high.w5,q7,ge8,q0,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,b3,u3,u5,b7,b6,ut,ie,lm,high.eq,q7,ge8,q0,q9,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[u7,u8,b3,u3,u5,b7,b6,ut,ie,lm,high.eq,q7,ge8,q0,q9,j6,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q7 with q0|⟨q0,q9⟩|q0
   ·linarith only[u8,b3,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,high.eq,q7,f0,y2,q0]
   ·linarith only[b3,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,high.eq,q7,f0,y2,q0,q9]
   ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1,g7⟩|⟨q1,q5,j2,j1,g7⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·rcases splitGap53 h.q.hp (by decide) (170) with q4|q4
      ·linarith only[u8,b3,u4,u5,b7,b6,u1,av,ie,lm,high.w2,q7,f0,y2,q0,q6,q4]
      ·rcases h.uCases with j0|⟨j0,f5,g2,g6,o7⟩
       ·linarith only[u8,b3,u3,u9,b7,b6,u1,ie,lm,high.eq,q7,f0,y2,q0,q6,q4,j0]
       ·linarith only[u8,b3,u3,b7,b6,u1,um,uv,ie,lm,high.eq,q7,f0,y2,q0,q6,g2]
    ·rcases step53 p (373) with q3|q3
     ·linarith only[u8,b3,u4,u5,u6,b7,b6,ut,high.eq,q7,f0,y2,q0,q1,q5,j1,q3]
     ·rcases step53 e (0) with q4|q4
      ·linarith only[u8,b3,u9,b2,b7,b6,ut,ie,high.eq,q7,f0,y2,q0,q1,q5,j1,q4]
      ·linarith only[u8,b3,u5,b2,b7,b6,ut,lm,high.w2,q7,f0,y2,q0,q1,j2,q3,q4]
    ·rcases h.vCases with q3|⟨q3,q6,j5,f1,g9,o3⟩
     ·linarith only[u8,b3,u4,b2,b7,b6,ut,lm,high.eq,q7,f0,y2,q0,q1,q5,j1,q3]
     ·exfalso;linarith only[u4,u9,high.w2,j2,q3,q6]
    ·linarith only[u8,b3,u3,u5,b7,b6,ut,ie,lm,high.eq,q7,f0,y2,q0,q1,q5,j1]
    ·linarith only[u8,b3,u3,u5,b7,b6,ut,ie,lm,high.eq,q7,f0,y2,q0,q1,q5,j1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q7 with q0|⟨q0,q9,j3⟩|q0
   ·linarith only[u8,b3,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,high.eq,q7,f0,y2,q0]
   ·linarith only[u3,u5,b2,b7,b9,b6,u2,x9,av,lm,high.eq,high.w2,q7,f0,y2,q9,j3]
   ·linarith only[u8,b3,u5,u6,b2,b7,b6,x9,u1,av,ie,lm,high.eq,q7,f0,y2,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[u8,b3,u3,u9,u5,b2,b7,b9,b6,u2,x9,av,high.eq,high.w2,q7,f0,y2]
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
theorem anyG70s6h512 {P:ℤ} (hp0:512≤P):MixRules62 .skip P ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  have hmin:512≤H:=by unfold Level53 at lev;split at lev<;>omega
  have pos70:0<H:=lt_of_lt_of_le (by decide) hmin
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u1:=h.pay.floor;have u2:=h.pay.pos;have u3:=h.q.he.1;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have u8:=h.q.hL;have b1:=h.q.hr;have b3:=h.q.hX;have b5:=h.limit;have b6:=h.cz;have b7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q8,f4,g0⟩|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
  ·rcases h.zeros60 with ⟨q0,q9⟩|⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·linarith only[u7,u5,u6,b7,b6,u2,uk,ez,ezr,q2,q8,f4,g0,q0,q1]
    ·linarith only[u7,u5,u6,b7,h.so,b6,u2,un,ez,ezr,q2,q8,f4,g0,q1]
   ·rcases step53 k (-1) with q1|q1
    ·linarith only[u7,u5,u6,b1,h.so,b6,u2,ut,ez,q2,q8,f4,g0,q0,q1]
    ·rcases step53 e (0) with q3|q3
     ·linarith only[u7,b1,b7,b6,u2,x9,un,ezr,erz,q2,q8,f4,g0,q1,q3]
     ·linarith only[u7,h.q.hi,b7,b6,u2,re,ut,ez,erz,q2,q8,f4,g0,q0,q3]
   ·linarith only[u7,h.q.he.2,h.q.hi,b7,b6,u2,ut,ez,erz,q2,q8,f4,g0,q0,q9,j3]
   ·linarith only[u7,h.q.hi,u5,b7,b6,u2,ut,ez,erz,q2,q8,f4,g0,q0,q9,j3]
   ·linarith only[u7,h.q.he.2,h.q.hi,b7,b6,u2,ut,ez,erz,q2,q8,f4,g0,q0,q9,j3]
   ·linarith only[u7,u5,b7,b6,u2,ut,ez,erz,q2,q8,f4,g0,q0,q9,j3,j6]
   ·linarith only[u7,u5,b7,h.so,b6,u2,ut,ez,q2,q8,f4,g0,q0,q9,j3,j6]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[u3,u5,u6,h.b0,h.so,hmin,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·linarith only[u7,u8,b3,u5,u6,b7,b6,u1,un,av,hmin,ez,ezr,hz.hw,q2,q8,q5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·linarith only[u7,u8,b3,u5,u6,b7,b6,un,hmin,ezr,erz,az,hz.hw,q2,q8,q0,q6]
    ·linarith only[u7,u8,b3,u5,u6,b7,b6,b5,re,ut,hmin,ez,q2,q8,q0,q1,q5]
    ·linarith only[u7,u8,b3,u3,u5,u6,b7,b6,b5,ut,hmin,erz,q2,q8,q0,q1,j1]
    ·linarith only[u7,u8,b3,u5,u6,b7,b6,b5,re,ut,hmin,ez,q2,q8,q0,q1,j1]
    ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,ut,hmin,ez,hz.hw,q2,q8,q1,j2,j1]
    ·rcases h.zero67 with q3|q3|q3|⟨q3,q6⟩|q3|q3|q3
     ·exfalso;linarith only[q1,q3]
     ·exfalso;linarith only[q5,q3]
     ·linarith only[u7,u8,b3,u3,u5,b7,b6,b5,ut,hmin,ez,hz.hw,q2,q8,q1,j1,q3]
     ·linarith only[u7,u8,b3,u5,u6,b7,b6,b5,x9,ut,hmin,ez,ezr,hz.hw,q2,q8,q6]
     ·linarith only[u7,u8,b3,u3,u5,u6,b7,b6,re,ut,hmin,hz.hw,q2,q8,q1,j1,q3]
     ·linarith only[u7,u8,b3,u5,u6,b7,b6,b5,re,ut,hmin,ez,hz.hw,q2,q8,q1,q3]
     ·linarith only[u7,u8,b3,u5,u6,b7,b6,b5,re,ut,hmin,ez,hz.hw,q2,q8,q1,q3]
    ·rcases h.zero67 with q3|q3|q3|⟨q3,q6⟩|q3|q3|q3
     ·exfalso;linarith only[q1,q3]
     ·exfalso;linarith only[q5,q3]
     ·linarith only[u7,u8,b3,u3,u5,u6,b7,b6,b5,ut,hmin,erz,q2,q8,q1,j1,q3]
     ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,x9,un,hmin,ezr,q2,q8,q3,q6]
     ·linarith only[u7,u8,b3,u5,u6,b7,b6,re,ut,hmin,ez,hz.hw,q2,q8,q1,j1,q3]
     ·linarith only[u7,u8,b3,u5,u6,b7,b6,b5,re,ut,hmin,ez,hz.hw,q2,q8,q1,q3]
     ·linarith only[u7,u8,b3,u5,u6,b7,b6,b5,re,ut,hmin,ez,hz.hw,q2,q8,q1,q3]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[u3,u5,u6,h.b0,h.so,hmin,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·linarith only[u7,u8,b3,u5,u6,b7,b6,u1,un,av,hmin,ez,ezr,hz.hw,q2,q8,q5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩
    ·linarith only[u7,u8,b3,u5,u6,b7,b6,av,hmin,ez,ezr,az,hz.hw,q2,q8,q0,q5]
    ·linarith only[u7,u8,b3,u5,u6,b7,b6,b5,re,ut,hmin,ez,q2,q8,q0,q1,q5]
    ·linarith only[u7,u8,b3,u3,u5,u6,b7,b6,b5,ut,hmin,erz,q2,q8,q0,q1,j1]
    ·linarith only[u7,u8,b3,u5,u6,b7,b6,b5,re,ut,hmin,ez,q2,q8,q0,q1,j1]
    ·linarith only[u7,u8,b3,u5,u6,b1,b7,b6,ut,hmin,ez,hz.hw,q2,q8,q1,j2,j1]
    ·linarith only[u7,u8,b3,u5,u6,b7,b6,b5,re,ut,hmin,ez,q2,q8,q0,q1,j1]
    ·linarith only[u7,u8,b3,u5,u6,b7,b6,b5,re,ut,hmin,ez,q2,q8,q0,q1,j1]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[u3,u5,u6,h.b0,h.so,hmin,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·linarith only[u7,u8,b3,u5,u6,b7,b6,u1,un,av,hmin,ez,ezr,hz.hw,q2,q8,q5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩
    ·linarith only[u7,u8,b3,u5,u6,b7,b6,av,hmin,ez,ezr,az,hz.hw,q2,q8,q0,q5]
    ·linarith only[u7,u8,b3,u5,u6,b7,b6,b5,x9,ut,hmin,ez,ezr,q2,q8,q0,q5]
    ·linarith only[u7,u8,b3,u3,u5,u6,b7,b6,b5,ut,hmin,erz,q2,q8,q0,q1,j1]
    ·linarith only[u7,u8,b3,u5,u6,b7,b6,b5,re,ut,hmin,ez,q2,q8,q0,q1,j1]
    ·linarith only[u7,u8,b3,u5,u6,b7,b6,re,ut,hmin,ez,hz.hw,q2,q8,q1,j2,j1]
    ·linarith only[u7,u8,b3,u5,u6,b7,b6,b5,re,ut,hmin,ez,q2,q8,q0,q1,j1]
    ·linarith only[u7,u8,b3,u5,u6,b7,b6,b5,re,ut,hmin,ez,q2,q8,q0,q1,j1]
  ·linarith only[u7,u8,b3,u6,b7,b6,u2,um,ut,uv,uk,hmin,ez,kwz,q2,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  have hmin:512≤H:=by unfold Level53 at lev;split at lev<;>omega
  have pos70:0<H:=lt_of_lt_of_le (by decide) hmin
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u1:=h.pay.floor;have u2:=h.pay.pos;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u8:=h.q.hL;have b3:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8,f4⟩|⟨q2,q8,f4⟩|⟨q2,q8⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,u8,b3,u4,u5,u6,h.bi,h.cz,u2,x9,u1,ut,av,uk,hmin,hg,q8,q0]
   ·linarith only[h.q.hc,u8,b3,u4,u5,u6,h.q.ha,h.bi,h.so,h.cz,u2,x9,av,hmin,hg,q2,q8,q0]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,u8,b3,u4,u5,u6,h.bi,h.so,h.cz,u2,um,ut,hmin,hg,q2,q8,q0]
   ·linarith only[h.q.hc,u8,b3,u4,u5,u6,h.q.ha,h.bi,h.so,h.cz,u2,x9,av,hmin,hg,q2,q8,q0]
  ·linarith only[u8,b3,u4,u6,h.bi,h.cz,u2,ut,uv,cm,hmin,ef,gr,her,hw,q2,f4]
  ·linarith only[u8,b3,u4,u5,u6,h.bi,h.cz,u1,um,ut,av,cm,hmin,gr,her,hw,q2,f4]
  ·linarith only[u8,b3,u4,u5,u6,h.bi,h.cz,u1,um,ut,av,cm,hmin,gr,her,hw,q2,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  have hmin:512≤H:=by unfold Level53 at lev;split at lev<;>omega
  have pos70:0<H:=lt_of_lt_of_le (by decide) hmin
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u2:=h.pay.pos;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have b6:=h.cz;have b7:=h.bi;have b9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[u7,u4,u5,u6,h.q.ha,b7,b9,b6,u2,x9,av,hmin,hg,hk,hX,lmu,wax0,wax1,q0]
    ·linarith only[u7,u4,u5,b7,b9,b6,u2,um,ut,hmin,hg,ie,hk,hL,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[u7,u4,u5,u6,h.q.ha,b7,b9,b6,u2,x9,av,hmin,hg,hk,xmu,wax0,wax1,wax3,q0]
    ·linarith only[u7,u4,u5,u6,b7,b9,b6,u2,um,ut,hmin,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[u7,u4,u5,u6,h.q.ha,b7,b9,b6,u2,x9,av,hmin,hg,hk,lmu,xmu,wax0,wax3,q0]
    ·linarith only[u7,u4,u5,b7,b9,b6,u2,um,ut,hmin,hg,ie,hk,lmu,xmu,wax0,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q9,j3,j6,f8,w8⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·rcases step53 w (1) with q3|q3
      ·linarith only[u7,b7,b9,b6,u2,re,ut,hmin,ie,hk,q7,wax0,wax1,wax2,q0,q1,q3]
      ·linarith only[u7,u4,u5,u6,b7,b9,b6,u2,ut,hmin,hk,q7,wax0,wax1,wax2,q1,q3]
     ·rcases h.uCases with q3|⟨q3,q6,j5,f1,g9⟩
      ·linarith only[u7,u4,u6,b7,b9,b6,u2,re,hmin,hk,q7,wax0,wax1,wax2,q0,q1,q3]
      ·rcases splitGap53 h.modT (by decide) (1) with q4|q4
       ·rcases step53 r (1) with j0|j0
        ·linarith only[u7,u4,u6,b7,b6,um,hmin,hk,q7,wax0,wax1,wax2,q0,q5,j5,g9,q4,j0]
        ·linarith only[u7,u4,u5,u6,b7,b9,b6,u2,um,hmin,hk,q7,wax0,wax1,wax2,q5,j5,j0]
       ·linarith only[u7,u4,u6,b7,b6,u2,uk,ue,hmin,hk,q7,wax0,wax1,wax2,q0,q3,q4]
    ·have vr:=hv q0
     linarith only[u7,u4,u6,b7,b9,b6,u2,x9,hmin,hs,q7,wax0,wax1,wax2,q0,w8,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[u4,u5,u6,h.q.ha,b7,b9,b6,u2,x9,av,cm,hmin,hk,hX,lmu,xmu,q7,y,q0]
   ·linarith only[u4,b7,b9,b6,u2,re,ut,uk,ue,cm,hmin,ie,hk,lmu,xmu,q7,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  have hmin:512≤H:=by unfold Level53 at lev;split at lev<;>omega
  have pos70:0<H:=lt_of_lt_of_le (by decide) hmin
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u1:=h.pay.floor;have u2:=h.pay.pos;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have u8:=h.q.hL;have b2:=h.q.ha;have b3:=h.q.hX;have b6:=h.cz;have b7:=h.bi;have b9:=h.so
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
  rcases h.bucket hg with q7|⟨q7,f0⟩|⟨q7,f0⟩|⟨q7,f0⟩
  ·have extra:=mainY q7
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[u5,u6,b2,h.b0,b9,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[u5,u6,b2,h.b0,b9,hmin,hg,hw,high.eq,wax0]
   ·linarith only[u7,b3,u4,u5,u6,b9,b6,u2,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitMultiple53 htri (by decide) (178) with q0|q0
    ·linarith only[u7,u8,b3,u4,u5,u6,b6,u2,x9,un,av,hmin,hg,la,high.eq,wax0,wax1,q0]
    ·rcases splitGap53 h.q.hp (by decide) (230) with q1|q1
     ·linarith only[u7,u8,b3,u4,u5,u6,b7,b9,b6,u2,ut,av,hg,high.eq,wax0,wax1,q0,q1]
     ·rcases splitMultiple53 h4 (by decide) (96) with q3|q3
      ·linarith only[u7,u8,b3,u4,u6,b7,b9,b6,u2,um,ut,uv,q7,wax0,wax1,q1,q3]
      ·rcases splitMultiple53 hgap (by decide) (26) with q4|q4
       ·linarith only[u7,u8,b3,u4,u5,u6,b7,b9,b6,u2,ut,av,hg,high.eq,wax0,wax1,q3,q4]
       ·linarith only[u7,u8,b3,u4,u5,u6,b7,b6,u2,x9,ut,av,hg,la,high.eq,wax0,wax1,q4]
   ·linarith only[u7,u4,u5,u6,b7,b6,u2,x9,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitMultiple53 hgap (by decide) (77) with q0|q0
    ·linarith only[u7,u8,u4,u5,u6,b7,b9,b6,u2,ut,av,hmin,hg,high.eq,wax0,wax1,wax2,q0]
    ·rcases splitMultiple53 hwke (by decide) (502) with q1|q1
     ·linarith only[u7,u8,u4,u5,u6,b6,u2,x9,un,av,hg,la,high.eq,wax0,wax1,wax2,q0,q1]
     ·rcases splitMultiple53 hkpe (by decide) (84) with q3|q3
      ·exfalso;linarith only[u5,b2,h.b0,b9,hg,ie,high.eq,wax0,q0,q1,q3]
      ·rcases splitMultiple53 hgap (by decide) (78) with q4|q4
       ·linarith only[u7,u8,u4,u5,u6,b7,b9,b6,u2,ut,av,hg,high.eq,wax0,wax1,wax2,q3,q4]
       ·rcases splitMultiple53 hgre (by decide) (-25) with j0|j0
        ·rcases splitMultiple53 hkpe (by decide) (87) with j7|j7
         ·rcases h.uCases with j8|⟨j8,y3,m0,m6,m1⟩
          ·rcases h.vCases with f3|⟨f3,o1,o8,w6,t3,m2⟩
           ·rcases splitMultiple53 hgap (by decide) (80) with f6|f6
            ·linarith only[u7,u8,u4,u6,b7,b6,u2,x9,hg,la,high.eq,wax0,wax1,wax2,j0,j8,f3,f6]
            ·exfalso;linarith only[u5,b2,h.b0,b9,ie,j0,j7,f6]
           ·linarith only[u7,u8,u4,u6,b7,b9,b6,u2,x9,hg,high.eq,wax0,wax1,wax2,q4,j8,f3,o1]
          ·linarith only[u7,u8,u4,u5,u6,b7,b9,b6,u2,um,hg,high.eq,wax0,wax1,wax2,q4,y3,m0]
         ·rcases splitMultiple53 hgap (by decide) (81) with j8|j8
          ·rcases h.uCases with f3|⟨f3,o1,o8,w6,t3⟩
           ·linarith only[u7,u8,u4,u6,b7,b6,u2,x9,av,hg,la,high.eq,wax0,wax1,wax2,j7,j8,f3]
           ·linarith only[u7,u8,u4,u5,u6,b7,b9,b6,u2,um,hg,high.eq,wax0,wax1,wax2,j7,o1,o8]
          ·rcases splitMultiple53 hkpe (by decide) (88) with f3|f3
           ·exfalso;linarith only[u5,b2,h.b0,b9,ie,j0,j8,f3]
           ·rcases splitMultiple53 hgre (by decide) (-26) with f6|f6
            ·rcases splitMultiple53 hwke (by decide) (541) with f7|f7
             ·rcases h.uCases with f9|⟨f9,m7,m8,x3,x4⟩
              ·rcases h.vCases with g1|⟨g1,m9,x5,x6,x7,x8⟩
               ·rcases splitMultiple53 hkpe (by decide) (90) with g5|g5
                ·linarith only[u7,u8,u4,u6,b7,b6,u2,x9,hg,la,high.eq,wax0,wax1,wax2,f6,f9,g1,g5]
                ·linarith only[u7,u8,u4,u6,b7,b9,b6,u2,x9,hg,high.eq,wax0,wax1,wax2,f7,f9,g1,g5]
               ·linarith only[u7,u8,u4,u6,b7,b9,b6,u2,x9,hg,high.eq,wax0,wax1,wax2,j8,f9,g1,m9]
              ·linarith only[u7,u8,u4,u5,u6,b7,b9,b6,u2,um,hg,high.eq,wax0,wax1,wax2,j8,m7,m8]
             ·rcases step53 G (556) with f9|f9
              ·linarith only[u7,u8,u4,u5,u6,b7,b9,b6,u2,ut,av,hg,high.eq,wax0,wax1,wax2,f7,f9]
              ·rcases splitMultiple53 hwke (by decide) (542) with g1|g1
               ·exfalso;linarith only[high.eq,q7,wax0,f6,f9,g1]
               ·rcases splitGap53 h.q.hp (by decide) (194) with g5|g5
                ·exfalso;linarith only[hg,high.eq,wax0,f6,g1,g5]
                ·rcases splitMultiple53 hrp (by decide) (-85) with y0|y0
                 ·rcases splitMultiple53 htri (by decide) (27) with g8|g8
                  ·linarith only[u7,u8,u4,u5,u6,b6,u2,x9,un,av,hg,la,high.eq,wax0,wax1,wax2,y0,g8]
                  ·linarith only[u7,u8,u4,u5,u6,b7,b6,u2,x9,ut,av,hg,la,high.eq,wax0,wax1,wax2,g8]
                 ·linarith only[u7,u8,u4,u5,u6,b7,b9,b6,u2,ut,av,hg,high.eq,wax0,wax1,wax2,g5,y0]
            ·linarith only[u7,u8,u4,u5,u6,b6,u2,x9,un,av,hg,la,high.eq,wax0,wax1,wax2,f3,f6]
        ·linarith only[u7,u8,u4,u5,u6,b6,u2,x9,un,av,hg,la,high.eq,wax0,wax1,wax2,q4,j0]
   ·clear * - wax0 extra hmin
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩|⟨q0,q9,j3,j6,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q5⟩
      ·exfalso;linarith only[q0,q1]
      ·linarith only[u7,u8,b3,u4,u5,u6,b7,b6,u1,av,hmin,lm,high.eq,high.w2,q7,wax0,y7,q5]
     ·linarith only[u7,u8,b3,u4,u5,u6,b7,b6,ut,hmin,high.eq,high.w2,q7,wax0,y7,q0,j3,j6]
     ·linarith only[u7,u8,b3,u4,b7,b6,ut,hmin,ie,lm,high.eq,high.w5,q7,wax0,y7,q0,q9,j6]
     ·linarith only[u7,u8,b3,u5,u6,b7,b6,ut,hmin,ie,lm,high.eq,q7,wax0,y7,q0,q9,j6]
     ·linarith only[u7,u8,b3,u4,u5,b7,b6,ut,hmin,ie,lm,high.eq,q7,wax0,y7,q0,q9,j6]
    ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩|⟨q0,q9,j3,j6,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q5⟩
      ·exfalso;linarith only[q0,q1]
      ·linarith only[u7,u8,b3,u4,u5,u6,b7,b6,u1,av,hmin,lm,high.eq,high.w2,q7,wax1,ge8,q5]
     ·linarith only[u7,u8,b3,u4,u5,u6,b7,b6,ut,hmin,high.eq,high.w2,q7,wax1,ge8,q0,q9,j6]
     ·linarith only[u7,u8,b3,u4,b7,b6,ut,hmin,ie,lm,high.eq,high.w5,q7,wax1,ge8,q0,q9,j6]
     ·linarith only[u7,u8,b3,u5,u6,b7,b6,ut,hmin,ie,lm,high.eq,q7,wax1,ge8,q0,q9,j6]
     ·linarith only[u7,u8,b3,u4,u5,b7,b6,ut,hmin,ie,lm,high.eq,q7,wax1,ge8,q0,q9,j6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q7 with q0|⟨q0,q9⟩|q0
   ·linarith only[u8,b3,u4,u5,u6,b7,b6,u2,x9,ut,av,hmin,la,high.eq,q7,f0,y,q0]
   ·linarith only[b3,u4,u5,u6,b7,b6,u2,x9,ut,av,hmin,la,high.eq,q7,f0,y,q0,q9]
   ·linarith only[u8,b3,u4,u5,u6,b7,b6,u1,ut,av,hmin,lm,high.eq,high.w2,q7,f0,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q7 with q0|⟨q0,q9,j3⟩|q0
   ·linarith only[u8,b3,u4,u5,u6,b7,b6,u2,x9,ut,av,cm,hmin,la,high.eq,q7,y,q0]
   ·rcases splitMultiple53 hgap (by decide) (256) with q1|q1
    ·linarith only[u4,u5,u6,b7,b9,b6,u2,ut,av,cm,hmin,high.eq,q7,y,q0,q9,j3,q1]
    ·rcases splitMultiple53 h.hd (by decide) (32) with q3|q3
     ·exfalso;linarith only[u4,u5,u6,b2,lm,high.eq,q7,q1,q3]
     ·rcases splitMultiple53 hgap (by decide) (264) with q4|q4
      ·linarith only[u4,u5,u6,b7,b9,b6,u2,ut,av,cm,high.eq,q7,y,q0,q9,j3,q3,q4]
      ·rcases splitMultiple53 h.hd (by decide) (33) with j0|j0
       ·exfalso;linarith only[u4,u5,u6,b2,lm,high.eq,q7,q4,j0]
       ·rcases splitMultiple53 hgap (by decide) (272) with j7|j7
        ·linarith only[u4,u5,u6,b7,b9,b6,u2,ut,av,cm,high.eq,q7,y,q0,q9,j3,j0,j7]
        ·rcases splitMultiple53 h.hd (by decide) (34) with j8|j8
         ·exfalso;linarith only[u4,u5,u6,b2,lm,high.eq,q7,j7,j8]
         ·rcases splitMultiple53 hgap (by decide) (280) with f3|f3
          ·linarith only[u4,u5,u6,b7,b9,b6,u2,ut,av,cm,high.eq,q7,y,q0,q9,j3,j8,f3]
          ·rcases splitMultiple53 h.hd (by decide) (35) with f6|f6
           ·exfalso;linarith only[u4,u5,u6,b2,lm,high.eq,q7,f3,f6]
           ·rcases splitMultiple53 hgap (by decide) (288) with f7|f7
            ·linarith only[u4,u5,u6,b7,b9,b6,u2,ut,av,cm,high.eq,q7,y,q0,q9,j3,f6,f7]
            ·rcases splitMultiple53 h.hd (by decide) (36) with f9|f9
             ·exfalso;linarith only[u4,u5,u6,b2,lm,high.eq,q7,f7,f9]
             ·rcases splitMultiple53 hgap (by decide) (296) with g1|g1
              ·linarith only[u4,u5,u6,b7,b9,b6,u2,ut,av,cm,high.eq,q7,y,q0,q9,j3,f9,g1]
              ·rcases splitMultiple53 h.hd (by decide) (37) with g5|g5
               ·exfalso;linarith only[u4,u5,u6,b2,lm,high.eq,q7,g1,g5]
               ·rcases splitMultiple53 hgap (by decide) (304) with y0|y0
                ·linarith only[u4,u5,u6,b7,b9,b6,u2,ut,av,cm,high.eq,q7,y,q0,q9,j3,g5,y0]
                ·rcases splitMultiple53 h.hd (by decide) (38) with g8|g8
                 ·exfalso;linarith only[u4,u5,u6,b2,lm,high.eq,q7,y0,g8]
                 ·rcases splitMultiple53 hgap (by decide) (312) with y4|y4
                  ·linarith only[u4,u5,u6,b7,b9,b6,u2,ut,av,cm,high.eq,q7,y,q0,q9,j3,g8,y4]
                  ·rcases splitMultiple53 h.hd (by decide) (39) with y5|y5
                   ·exfalso;linarith only[u4,u5,u6,b2,lm,high.eq,q7,y4,y5]
                   ·rcases splitMultiple53 hgap (by decide) (320) with y1|y1
                    ·linarith only[u4,u5,u6,b7,b9,b6,u2,ut,av,cm,high.eq,q7,y,q0,q9,j3,y5,y1]
                    ·rcases splitMultiple53 h.hd (by decide) (40) with o4|o4
                     ·exfalso;linarith only[u4,u5,u6,b2,lm,high.eq,q7,y1,o4]
                     ·rcases splitMultiple53 hgap (by decide) (328) with y6|y6
                      ·linarith only[u4,u5,u6,b7,b9,b6,u2,ut,av,cm,high.eq,q7,y,q0,q9,j3,o4,y6]
                      ·rcases splitMultiple53 h.hd (by decide) (41) with o2|o2
                       ·exfalso;linarith only[u4,u5,u6,b2,lm,high.eq,q7,y6,o2]
                       ·rcases splitMultiple53 hgap (by decide) (336) with y8|y8
                        ·linarith only[u4,u5,u6,b7,b9,b6,u2,ut,av,cm,high.eq,q7,y,q0,q9,j3,o2,y8]
                        ·rcases splitMultiple53 h.hd (by decide) (42) with t4|t4
                         ·exfalso;linarith only[u4,u5,u6,b2,lm,high.eq,q7,y8,t4]
                         ·rcases splitMultiple53 hgap (by decide) (344) with t5|t5
                          ·linarith only[u4,u5,u6,b7,b9,b6,u2,ut,av,cm,high.eq,q7,y,q0,q9,j3,t4,t5]
                          ·rcases splitMultiple53 h.hd (by decide) (43) with o9|o9
                           ·exfalso;linarith only[u4,u5,u6,b2,lm,high.eq,q7,t5,o9]
                           ·rcases splitMultiple53 hgap (by decide) (352) with t6|t6
                            ·linarith only[u4,u5,u6,b7,b9,b6,u2,ut,av,cm,high.eq,q7,y,q0,q9,j3,o9,t6]
                            ·rcases splitMultiple53 h.hd (by decide) (44) with t7|t7
                             ·exfalso;linarith only[u4,u5,u6,b2,lm,high.eq,q7,t6,t7]
                             ·rcases splitMultiple53 hgap (by decide) (360) with t0|t0
                              ·linarith only[u4,u5,u6,b7,b9,b6,u2,ut,av,cm,high.eq,q7,y,q0,q9,j3,t7,t0]
                              ·rcases splitMultiple53 h.hd (by decide) (45) with t1|t1
                               ·exfalso;linarith only[u4,u5,u6,b2,lm,high.eq,q7,t0,t1]
                               ·rcases splitMultiple53 hgap (by decide) (368) with w4|w4
                                ·linarith only[u4,u5,u6,b7,b9,b6,u2,ut,av,cm,high.eq,q7,y,q0,q9,j3,t1,w4]
                                ·rcases splitMultiple53 h.hd (by decide) (46) with t8|t8
                                 ·exfalso;linarith only[u4,u5,u6,b2,lm,high.eq,q7,w4,t8]
                                 ·rcases splitMultiple53 hgap (by decide) (376) with y9|y9
                                  ·linarith only[u4,u5,u6,b7,b9,b6,u2,ut,av,cm,high.eq,q7,y,q0,q9,j3,t8,y9]
                                  ·rcases splitMultiple53 h.hd (by decide) (47) with o5|o5
                                   ·exfalso;linarith only[u4,u5,u6,b2,lm,high.eq,q7,y9,o5]
                                   ·rcases splitMultiple53 hgap (by decide) (384) with t9|t9
                                    ·linarith only[u4,u5,u6,b7,b9,b6,u2,ut,av,cm,high.eq,q7,y,q0,q9,j3,o5,t9]
                                    ·rcases splitMultiple53 h.hd (by decide) (48) with w0|w0
                                     ·exfalso;linarith only[u4,u5,u6,b2,lm,high.eq,q7,t9,w0]
                                     ·linarith only[u4,u5,u6,b7,b6,u2,x9,ut,av,cm,la,high.eq,q7,y,q0,q9,j3,w0]
   ·linarith only[u8,b3,u4,u5,u6,b7,b6,u1,ut,av,cm,hmin,lm,high.eq,high.w2,q7,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[u8,b3,u4,u5,u6,b2,b7,b6,u2,x9,av,cm,hmin,lm,la,high.w2,f0,y]
theorem anyG70s5h256 {P:ℤ} (hp0:256≤P):MixRules62 .aux P ⟨11760540692,2838935792,-11999997000,3717970742,6730374691,-4174068165,-287126915,-22,1580634004,5000,279073494,412740314,-5969817464,922269342,460913825,532142872,24896271⟩ 153711540:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  have pos70:0<H:=lt_of_lt_of_le (by decide) hmin
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u1:=h.pay.floor;have u2:=h.pay.pos;have u3:=h.q.he.1;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have u8:=h.q.hL;have b1:=h.q.hr;have b2:=h.q.ha;have b3:=h.q.hX;have b4:=h.oddLimit;have b5:=h.limit;have b6:=h.cz;have b7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q8,f4,g0⟩|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
  ·rcases compatibleZero67x0 (mix) q2 pos70 with ⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩
   ·linarith only[u7,u5,b1,b7,h.so,b6,u2,x9,b4,un,ezr,kwz,q2,q8,f4,g0,j6]
   ·linarith only[u7,u5,b1,b7,h.so,u2,x9,b4,un,hmin,ezr,kwz,q2,q8,f4,g0,j6,f8]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[u3,u5,u6,h.b0,h.so,hmin,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·rcases compatibleZero67x1 (mix) q2 pos70 with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·rcases splitGap53 h.modT (by decide) (130) with q4|q4
      ·linarith only[u7,u8,b3,u3,u5,u6,b2,b7,b6,av,ya,hmin,ezr,erz,q2,q8,q5,q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b2,b7,b6,u1,ya,ezr,erz,q2,q8,q5,q6,q4]
     ·linarith only[u7,u8,b3,u3,u5,u6,b1,b2,b7,u1,ya,hmin,ezr,erz,q2,q8,q5,q6,j5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·rcases compatibleZero67x1 (mix) q2 pos70 with ⟨q4,j4⟩|⟨q4,j4,j9⟩
      ·linarith only[u7,u8,b3,u3,u5,b2,b7,b6,av,ya,hmin,ez,ezr,erz,q2,q8,q0,q6,j4]
      ·linarith only[u7,u8,b3,u3,u5,b2,b7,av,ya,hmin,ez,ezr,erz,q2,q8,q0,q6,j4,j9]
    ·rcases compatibleZero67x1 (mix) q2 pos70 with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,b4,ut,hmin,ez,q2,q8,q0,q1,q5,q6]
     ·linarith only[u7,u8,b3,u3,u5,b1,b7,b5,b4,ut,hmin,ez,q2,q8,q0,q1,q5,q6,j5]
    ·rcases compatibleZero67x1 (mix) q2 pos70 with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j4⟩|q4|q4|q4
      ·exfalso;linarith only[q1,q4]
      ·exfalso;linarith only[q5,q4]
      ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,ut,ya,hmin,ez,erz,q2,q8,q1,j1,q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,b4,ut,hmin,erz,q2,q8,q1,q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,b4,ut,hmin,erz,q2,q8,q1,q6,j4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,ut,ya,hmin,erz,q2,q8,q1,j2,q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,b4,ut,hmin,erz,q2,q8,q1,q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,b4,ut,hmin,erz,q2,q8,q1,q6,q4]
     ·linarith only[u7,u8,b3,u3,u5,b1,b7,b5,b4,ut,hmin,ez,erz,q2,q8,q1,j1,q6,j5]
    ·rcases compatibleZero67x1 (mix) q2 pos70 with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j4⟩|q4|q4|q4
      ·exfalso;linarith only[q1,q4]
      ·exfalso;linarith only[q5,q4]
      ·linarith only[u7,u8,b3,u3,b1,b7,b6,ut,ya,hmin,ez,ezr,erz,q2,q8,q1,j1,q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,b4,ut,hmin,ez,erz,q2,q8,q1,q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,b4,ut,hmin,ez,erz,q2,q8,q1,q6,j4]
      ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,ut,ya,hmin,ez,erz,q2,q8,q1,j1,q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,b4,ut,hmin,ez,erz,q2,q8,q1,q6,q4]
      ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,b4,ut,hmin,ez,erz,q2,q8,q1,q6,q4]
     ·linarith only[u7,u8,b3,u5,u6,b1,b7,b5,b4,ut,hmin,ezr,erz,q2,q8,q1,j1,q6,j5]
    ·rcases compatibleZero67x1 (mix) q2 pos70 with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,ut,ya,hmin,ez,erz,q2,q8,q1,j2,j1,q6]
     ·linarith only[u7,u8,b3,u3,u5,b1,b7,ut,ya,hmin,ez,erz,q2,q8,q1,j2,j1,q6,j5]
    ·rcases compatibleZero67x1 (mix) q2 pos70 with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·rcases h.alignedZero73 q1 q5 with ⟨q4,alignedPay⟩|⟨⟨q4,j4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,u3,u6,b1,b7,b6,x9,un,ya,hmin,ezr,q2,q8,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,b4,ut,hmin,ez,erz,q2,q8,q1,q6,j0]
      ·rcases alignedPay with j0|⟨j0,f5⟩
       ·linarith only[u7,u8,b3,u3,b1,b7,b6,x9,un,ya,hmin,ez,ezr,q2,q8,j1,q6,j4,j0]
       ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,b4,ut,hmin,ez,erz,q2,q8,q1,q6,f5]
      ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,ut,ya,hmin,ez,erz,q2,q8,q1,j1,q6,q4]
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,u3,u6,b1,b7,b6,x9,un,ya,hmin,ezr,q2,q8,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,b4,ut,hmin,ez,erz,q2,q8,q1,q6,j0]
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,u3,u6,b1,b7,b6,x9,un,ya,hmin,ezr,q2,q8,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,b4,ut,hmin,ez,erz,q2,q8,q1,q6,j0]
     ·linarith only[u7,u8,b3,u5,u6,b1,b7,b5,x9,b4,un,hmin,ezr,q2,q8,q0,j1,q6,j5]
    ·rcases compatibleZero67x1 (mix) q2 pos70 with ⟨q3,q6⟩|⟨q3,q6,j5⟩
     ·rcases h.alignedZero73 q1 q5 with ⟨q4,alignedPay⟩|⟨⟨q4,j4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,u3,b1,b7,b6,x9,un,ya,hmin,ez,ezr,q2,q8,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,b4,ut,hmin,ez,erz,q2,q8,q1,q6,j0]
      ·rcases alignedPay with j0|⟨j0,f5⟩
       ·linarith only[u7,u8,b3,u3,u6,b1,b7,b6,x9,un,ya,hmin,ezr,q2,q8,j1,q6,j4,j0]
       ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,b4,ut,hmin,ez,erz,q2,q8,q1,q6,f5]
      ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,ut,ya,hmin,ez,erz,q2,q8,q1,j1,q6,q4]
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,u3,b1,b7,b6,x9,un,ya,hmin,ez,ezr,q2,q8,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,b4,ut,hmin,ez,erz,q2,q8,q1,q6,j0]
      ·rcases alignedPay with j0|j0
       ·linarith only[u7,u8,b3,u3,b1,b7,b6,x9,un,ya,hmin,ez,ezr,q2,q8,j1,q6,q4,j0]
       ·linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,b4,ut,hmin,ez,erz,q2,q8,q1,q6,j0]
     ·linarith only[u7,u8,b3,u5,u6,b1,b7,b5,x9,b4,un,hmin,ezr,q2,q8,q0,j1,q6,j5]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[u3,u5,u6,h.b0,h.so,hmin,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 pos70
     linarith only[u7,u8,b3,u3,u5,u6,b1,b2,b7,b6,u1,ya,hmin,ezr,erz,q2,q8,q5,q6]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q4,j4⟩:=compatibleZero67x2 (mix) q2 pos70
      linarith only[u7,u8,b3,u3,u5,b2,b7,b6,av,ya,hmin,ez,ezr,erz,q2,q8,q0,q6,j4]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 pos70
     linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,b4,ut,hmin,ez,q2,q8,q0,q1,q5,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 pos70
     linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,b4,ut,hmin,ez,erz,q2,q8,q1,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 pos70
     linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,b4,ut,hmin,ezr,erz,q2,q8,q1,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 pos70
     linarith only[u7,u8,b3,u3,u5,b1,b7,b6,ut,ya,hmin,ez,erz,q2,q8,q1,j2,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 pos70
     linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,x9,b4,un,hmin,ezr,q2,q8,q0,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x2 (mix) q2 pos70
     linarith only[u7,u8,b3,u5,u6,b1,b7,b6,b5,x9,b4,un,hmin,ezr,q2,q8,q0,j1,q6]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[u3,u5,u6,h.b0,h.so,hmin,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q0,q1]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 pos70
     linarith only[u7,u8,b3,u3,u5,u6,b1,b2,b7,b6,u1,ya,hmin,ezr,erz,q2,q8,q5,q6]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩|⟨q1,q5,j2,j1⟩
    ·rcases h.cash67 with q3|⟨q3,q6⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q4,j4⟩:=compatibleZero67x3 (mix) q2 pos70
      linarith only[u7,u8,b3,u3,u5,b2,b7,b6,av,ya,hmin,ez,ezr,erz,q2,q8,q0,q6,j4]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 pos70
     linarith only[u7,u8,b3,u3,u5,b1,b7,b6,b5,b4,ut,hmin,ez,q2,q8,q0,q1,q5,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 pos70
     linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,b5,b4,ut,hmin,erz,q2,q8,q1,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 pos70
     linarith only[u7,u8,b3,u3,b1,b7,b6,b5,b4,ut,hmin,ez,ezr,erz,q2,q8,q1,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 pos70
     linarith only[u7,u8,b3,u3,u5,u6,b1,b7,b6,ut,ya,hmin,erz,q2,q8,q1,j2,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 pos70
     linarith only[u7,u8,b3,u3,b1,b7,b6,b5,b4,ut,hmin,ez,ezr,q2,q8,q0,q1,j1,q6]
    ·obtain ⟨q3,q6⟩:=compatibleZero67x3 (mix) q2 pos70
     linarith only[u7,u8,b3,u3,b1,b7,b6,b5,b4,ut,hmin,ez,ezr,q2,q8,q0,q1,j1,q6]
  ·rcases compatibleZero67x4 (mix) q2 pos70 with ⟨q0,q9,j3⟩|⟨q0,q9,j3⟩|⟨q0,q9⟩
   ·rcases h.vCases with q1|⟨q1,q5,j2,j1,g7,o6⟩
    ·rcases h.fix with q3|⟨q3,q6,j5⟩
     ·rcases splitMultiple53 hwke (by decide) (-1) with q4|q4
      ·exfalso;linarith only[u5,ez,kwz,q4]
      ·linarith only[u7,u8,u3,b7,h.so,b6,u2,u1,ut,ya,hmin,kwz,q2,q8,q9,j3,q1,q3,q4]
     ·rcases h.cash67 with q4|⟨q4,j4⟩
      ·exfalso;linarith only[q3,q4]
      ·rcases h.uCases with j0|⟨j0,f5,g2,g6,o7⟩
       ·rcases splitMultiple53 hwke (by decide) (-1) with j7|j7
        ·exfalso;linarith only[u5,ez,kwz,j7]
        ·linarith only[u7,u8,u3,h.q.hi,b7,h.so,b6,u2,ya,hmin,q2,q8,q9,j3,q1,q3,j5,j0,j7]
       ·rcases h.neg hz with j7|⟨j7,g3⟩
        ·linarith only[u7,u8,u6,b7,b6,u2,uk,ya,hmin,ez,q2,q8,q9,j3,q1,j4,j0,g2,j7]
        ·rcases splitMultiple53 hwke (by decide) (-1) with j8|j8
         ·exfalso;linarith only[u5,ez,kwz,j8]
         ·linarith only[u7,u8,u3,b7,b6,u2,um,ya,hmin,kwz,q2,q8,q9,j3,q1,j4,g2,j7,j8]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     rcases h.neg hz with q3|⟨q3,q6⟩
     ·linarith only[u7,u8,h.q.hi,b7,b6,u2,x9,ya,hmin,q2,q8,q9,j3,q1,q5,j1,o6,ve,q3]
     ·linarith only[u7,u8,u6,b7,b6,u2,x9,ya,hmin,kz,q2,q8,q9,j3,q1,q5,o6,ve,q6]
   ·linarith only[u7,u8,b3,u3,b7,u2,u1,ut,uv,uk,ya,hmin,ez,kz,kwz,q2,q8,q9,j3]
   ·linarith only[u7,u8,b3,u6,b7,b6,u2,u1,ut,uv,uk,ya,hmin,ez,kz,kwz,q8,q0,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  have pos70:0<H:=lt_of_lt_of_le (by decide) hmin
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pole.1;have u1:=h.pay.floor;have u2:=h.pay.pos;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have u8:=h.q.hL;have b2:=h.q.ha;have b3:=h.q.hX;have b6:=h.cz;have b7:=h.bi;have b9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8,f4⟩|⟨q2,q8,f4⟩|⟨q2,q8⟩
  ·rcases hf with q0|q0
   ·rcases compatibleFar67x0 (costs53 mix hp) q2 pos70 with ⟨q1,q5⟩|⟨q1,q5,j2⟩
    ·linarith only[u7,u8,b3,u4,h.q.hK,b7,b6,u2,u1,ut,uv,av,uk,ya,hmin,hg,ie,q8,q0,q5]
    ·linarith only[u7,u8,b3,u4,u5,u6,b7,b9,b6,u2,u1,um,ut,ya,hmin,hg,q8,q0,q1,j2]
   ·rcases compatibleFar67x0 (costs53 mix hp) q2 pos70 with ⟨q1,q5⟩|⟨q1,q5,j2⟩
    ·linarith only[u7,u8,b3,u4,u5,b2,b7,b9,b6,u2,ut,av,ya,hmin,hg,ie,q2,q8,q0,q5]
    ·linarith only[u7,u8,b3,u4,u5,u6,b2,b7,b9,b6,u2,ut,av,ya,hmin,hg,q2,q8,q0,j2]
  ·rcases hf with q0|q0
   ·rcases h.far1 hg more q2 with q1|q1
    ·obtain ⟨q3,q6,j5⟩:=compatibleFar67x1 (costs53 mix hp) q2 pos70
     linarith only[u7,u8,u4,u5,u6,b7,b9,b6,u2,u1,um,ut,ya,hmin,hg,q2,q8,q0,q1,j5]
    ·rcases h.bucket hg with q3|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
     ·exfalso;linarith only[hmin,q1,q3]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 pos70
      linarith only[u8,b3,u4,u5,b7,b9,b6,u2,u1,um,ut,ya,hmin,ie,q2,q8,q0,q1,q6,j9]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 pos70
      linarith only[u8,b3,u4,u5,b7,b9,b6,u2,u1,um,ut,ya,cm,hmin,ie,q2,q8,q0,q3,j9]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 pos70
      linarith only[u8,b3,u4,u5,u6,b7,b9,b6,u2,u1,um,ut,ya,hmin,q2,q8,q0,q3,q6,j9]
   ·rcases h.far1 hg more q2 with q1|q1
    ·obtain ⟨q3,q6,j5⟩:=compatibleFar67x1 (costs53 mix hp) q2 pos70
     linarith only[u7,u8,u4,u5,b2,b7,b9,b6,u2,ut,av,ya,hmin,hg,ie,q2,q8,q0,q1,j5]
    ·rcases h.bucket hg with q3|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
     ·exfalso;linarith only[hmin,q1,q3]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 pos70
      linarith only[u8,b3,u4,u5,b2,b7,b9,b6,u2,ut,av,ya,hmin,ie,q2,q8,q0,q1,q6,j9]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 pos70
      linarith only[u8,b3,u4,u5,b2,b7,b9,b6,u2,ut,av,ya,cm,hmin,ie,q2,q8,q0,q3,j9]
     ·obtain ⟨q4,j4,j9⟩:=compatibleFar67x1 (costs53 mix hp) q2 pos70
      linarith only[u8,b3,u4,u5,b2,b7,b9,b6,u2,ut,av,ya,hmin,ie,q2,q8,q0,q3,q6,j9]
  ·rcases hf with q0|q0
   ·rcases id hp with q1|⟨q1,q5⟩|q1
    ·exfalso;linarith only[hmin,q2,q1]
    ·rcases compatibleFar67x2 (costs53 mix hp) q2 pos70 with ⟨q3,q6,j5⟩|⟨q3,q6⟩
     ·linarith only[u7,b3,u4,u5,u6,b7,b9,b6,u2,u1,um,ut,ya,hmin,hg,q2,f4,q0,q5,j5]
     ·exfalso;linarith only[hmin,q1,q3]
    ·rcases compatibleFar67x2 (costs53 mix hp) q2 pos70 with ⟨q3,q6,j5⟩|⟨q3,q6⟩
     ·exfalso;linarith only[hmin,q1,q3]
     ·linarith only[u7,u8,b3,u4,u5,b7,b9,b6,u2,u1,um,ut,ya,hmin,hg,ie,f4,q0,q1,q6]
   ·rcases id hp with q1|⟨q1,q5⟩|q1
    ·exfalso;linarith only[hmin,q2,q1]
    ·rcases compatibleFar67x2 (costs53 mix hp) q2 pos70 with ⟨q3,q6,j5⟩|⟨q3,q6⟩
     ·linarith only[b3,u4,u6,b7,b9,b6,u2,x9,un,av,ya,cm,hmin,hg,her,f4,q0,q1,q5,j5]
     ·exfalso;linarith only[hmin,q1,q3]
    ·rcases compatibleFar67x2 (costs53 mix hp) q2 pos70 with ⟨q3,q6,j5⟩|⟨q3,q6⟩
     ·exfalso;linarith only[hmin,q1,q3]
     ·linarith only[u8,b3,u4,b7,b6,x9,u1,un,uv,av,ya,cm,hmin,ie,her,hw,f4,q0,q1,q6]
  ·obtain ⟨q0,q9⟩:=compatibleFar67x3 (costs53 mix hp) q2 pos70
   linarith only[u8,b3,u4,b7,b6,x9,u1,un,uv,av,ya,cm,hmin,ie,gr,her,hw,q2,f4,q9]
  ·obtain ⟨q0,q9⟩:=compatibleFar67x4 (costs53 mix hp) q2 pos70
   linarith only[u8,b3,u4,u6,b7,b6,x9,u1,un,uv,av,ya,cm,hmin,gr,her,hw,q2,q8,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  have pos70:0<H:=lt_of_lt_of_le (by decide) hmin
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u1:=h.pay.floor;have u2:=h.pay.pos;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have b2:=h.q.ha;have b6:=h.cz;have b7:=h.bi;have b9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn2 q7
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 pos70 with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6⟩:=eqn2
      linarith only[u7,u4,u5,b2,b7,b9,b6,u2,ut,av,ya,hmin,hg,ie,hk,hX,lmu2,wax0,wax1,q0,q6]
     ·obtain ⟨q3,q6⟩:=eqn2
      linarith only[u7,u4,u5,u6,b7,b9,b6,u2,u1,um,ut,ya,hmin,hg,hk,hX,lmu,wax0,wax1,q1,q6]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4⟩:=eqn2
       linarith only[u7,u4,u5,b7,b9,b6,u2,u1,um,ut,ya,hmin,hg,ie,hk,hL,hX,wax1,q0,q4,j4]
      ·obtain ⟨q4,j4⟩:=eqn2
       linarith only[u7,u4,u5,u6,b7,b9,b6,u2,u1,um,ut,ya,hmin,hg,hk,hX,lmu2,wax0,wax1,q0,j4]
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4⟩:=eqn2
       exfalso;linarith only[hmin,hg,q5,q4]
      ·obtain ⟨q4,j4⟩:=eqn2
       exfalso;linarith only[hmin,hg,q5,q4]
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6,j5,f1⟩:=eqn2
      linarith only[u7,u4,u5,b2,b7,b9,b6,u2,ut,av,ya,hmin,hg,ie,hk,xmu2,wax0,wax1,wax3,q0,f1]
     ·obtain ⟨q3,q6,j5,f1⟩:=eqn2
      linarith only[u7,u4,u5,b7,b9,b6,u2,um,ut,ya,hmin,hg,ie,hk,xmu2,wax0,wax1,wax3,q0,q1,f1]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u4,u5,u6,b7,b9,b6,u2,um,ut,ya,hmin,hg,hk,xmu2,wax1,wax3,q0,q3,q4,f2]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u4,u5,b7,b9,b6,u2,u1,um,ut,ya,hmin,hg,ie,hk,xmu2,wax0,wax1,wax3,q0,f2]
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hmin,hg,q5,q4]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hmin,hg,q5,q4]
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6,j5,f1⟩:=eqn2
      linarith only[u7,u4,u5,b2,b7,b9,b6,u2,ut,av,ya,hmin,hg,ie,hk,wax0,wax1,wax2,wax3,q1,f1]
     ·rcases nearDiv53 nuq2 with q3|⟨q3,q6⟩
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u4,u5,u6,b2,b7,b9,b6,u2,ut,av,ya,hmin,hk,q7,wax1,wax2,wax3,q0,q3,f2]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hmin,hg,q6,q4]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       linarith only[u7,u4,u5,u6,b2,b7,b9,b6,u2,ut,av,ya,hmin,hg,hk,wax0,wax1,wax2,wax3,q3,f2]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       rcases h.fix with j0|⟨j0,f5,g2⟩
       ·linarith only[u7,u4,u5,u6,b7,b9,b6,u2,u1,ut,ya,hmin,hg,hk,wax0,wax1,wax2,wax3,q3,f2,j0]
       ·rcases h.cash67 with j7|⟨j7,g3⟩
        ·exfalso;linarith only[j0,j7]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j8|j8
         ·rcases step53 T (2) with f3|f3
          ·rcases h.uCases with f6|⟨f6,w7,w1,m3,m4⟩
           ·linarith only[u7,u4,u5,u6,b7,b9,b6,u2,hmin,hg,hk,xmu2,wax0,wax1,wax3,q0,f2,j0,j8,f6]
           ·rcases step53 k (41) with f7|f7
            ·exfalso;linarith only[u5,u6,h.b0,b9,hmin,hk,q0,q1,f7]
            ·rcases splitMultiple53 h.hd (by decide) (16) with f9|f9
             ·linarith only[u7,u4,b7,b6,u2,um,hk,q7,wax3,q0,q4,j4,j9,f2,j0,f5,g3,j8,w1,f7,f9]
             ·rcases step53 k (44) with g1|g1
              ·linarith only[u7,u4,u5,u6,b9,b6,u2,um,hg,hk,lmu2,xmu2,wax0,wax3,q0,f2,j0,j8,f9,g1]
              ·rcases splitMultiple53 h.hd (by decide) (17) with g5|g5
               ·linarith only[u7,u4,b7,b6,u2,um,hk,q7,wax3,q0,q4,j4,j9,f2,j0,f5,g3,j8,w1,g1,g5]
               ·linarith only[u7,u4,u5,u6,b7,b9,b6,um,hg,hk,lmu2,xmu2,wax0,wax3,q0,f2,g3,j8,f3,w1,g5]
          ·rcases splitGap53 h.modT (by decide) (0) with f6|f6
           ·exfalso;linarith only[um,f3,f6]
           ·rcases step53 k (41) with f7|f7
            ·exfalso;linarith only[u5,u6,h.b0,b9,hmin,hk,q0,q1,f7]
            ·rcases splitMultiple53 h.hd (by decide) (16) with f9|f9
             ·linarith only[u7,u4,b7,b6,u2,um,av,hk,q7,wax3,q0,q4,j4,j9,f2,f5,g3,j8,f6,f7,f9]
             ·linarith only[u7,u4,u5,u6,b7,b9,b6,u2,um,hg,hk,xmu2,wax0,wax1,wax3,q0,f2,j8,f6,f9]
         ·rcases splitGap53 h.modT (by decide) (0) with f3|f3
          ·rcases step53 k (41) with f6|f6
           ·exfalso;linarith only[u5,u6,h.b0,b9,hmin,hk,q0,q1,f6]
           ·rcases splitMultiple53 h.hd (by decide) (16) with f7|f7
            ·linarith only[u7,u4,u5,b7,b9,b6,um,ya,hk,q7,wax3,q0,q4,j4,j9,f2,g3,j8,f3,f6,f7]
            ·linarith only[u7,u4,u5,u6,b7,b9,b6,um,ya,hg,hk,wax0,wax1,wax2,wax3,q3,f2,g3,j8,f3,f7]
          ·rcases step53 k (41) with f6|f6
           ·exfalso;linarith only[u5,u6,h.b0,b9,hmin,hk,q0,q1,f6]
           ·rcases splitMultiple53 h.hd (by decide) (16) with f7|f7
            ·linarith only[u7,u4,b7,b6,u2,um,ya,hk,q7,wax3,q0,q4,j4,j9,f2,f5,g3,j8,f3,f6,f7]
            ·linarith only[u7,u4,u5,u6,b7,b9,b6,u2,um,ya,hg,hk,wax0,wax1,wax2,wax3,q3,f2,g3,f3,f7]
     ·rcases nu with q3|q3
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hmin,hg,q5,q4]
      ·obtain ⟨q4,j4,j9,f2⟩:=eqn2
       exfalso;linarith only[hmin,hg,q5,q4]
   ·rcases nu2 with q0|q0
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6,j5⟩:=eqn2
      linarith only[u7,u4,u5,b2,b7,b9,b6,u2,re,ut,av,ya,hmin,hg,ie,hk,lmu2,xmu2,wax2,q0,j5]
     ·obtain ⟨q3,q6,j5⟩:=eqn2
      linarith only[u7,u4,u5,b2,b7,b9,b6,u2,re,ut,av,ya,hmin,hg,ie,hk,lmu2,xmu2,wax2,q0,j5]
    ·rcases nu with q1|q1
     ·obtain ⟨q3,q6,j5⟩:=eqn2
      linarith only[u7,u4,u5,b2,b7,b9,b6,u2,re,ut,av,ya,hmin,hg,ie,hk,lmu,xmu,wax2,q1,j5]
     ·obtain ⟨q3,q6,j5⟩:=eqn2
      rcases h.vCases with q4|⟨q4,j4,j9,f2,t2,o0⟩
      ·rcases nearDiv53 nuq2 with j0|⟨j0,f5⟩
       ·linarith only[u7,u4,u5,u6,b7,b9,b6,u2,u1,um,ut,ya,hmin,hk,q7,wax0,wax1,wax2,q0,j5,j0]
       ·rcases nearDiv53 nuq with j7|⟨j7,g3⟩
        ·linarith only[u7,u4,u5,u6,b7,b9,b6,u2,u1,um,ut,ya,hmin,hk,q7,wax0,wax1,wax2,q1,j5,j7]
        ·rcases h.cash67 with j8|⟨j8,y3⟩
         ·linarith only[u7,h.q.hr,b7,b9,b6,u2,h.oddLimit,re,ut,ue,hmin,hk,q7,wax0,wax1,wax2,j5,q4,j8]
         ·rcases h.uCases with f3|⟨f3,o1,o8,w6,t3⟩
          ·linarith only[u7,h.q.hi,h.q.hr,b7,b9,b6,u2,h.oddLimit,re,hmin,hk,q7,wax0,wax1,wax2,j5,q4,j8,f3]
          ·linarith only[u7,u6,b7,b6,u2,uk,ue,ya,hmin,ie,hk,q7,wax0,wax1,wax2,j5,q4,y3,f3,o8]
      ·have vr:=hv q4
       linarith only[u7,u4,h.q.hi,b7,b9,b6,u2,h.pay.pole.1,ya,hmin,hk,q7,wax0,wax1,wax2,j5,q4,j4,o0,vr]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·rcases nu with q1|q1
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ya,cm,hmin,ie,hk,hL,lmu2,xmu2,q7,y2,y,q0,q1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,ya,cm,hmin,hk,lmu2,xmu2,xmu,q7,y2,y,q0,q1]
   ·rcases nearDiv53 nuq2 with q1|⟨q1,q5⟩
    ·rcases nu with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,ya,cm,hmin,ie,hk,lmu,xmu,q7,y2,y,q0,q1,q3]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.floor,um,ut,ya,cm,hmin,ie,hk,lmu2,xmu2,q7,y2,y,q0,q1,q3]
    ·rcases nu with q3|q3
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,re,ut,av,ya,cm,hmin,hk,lmu,xmu,q7,y2,y,q5,q3]
     ·rcases h.bucket hg with q4|⟨q4,j4⟩|⟨q4,j4⟩|⟨q4,j4⟩
      ·exfalso;linarith only[hmin,q7,q4]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.oddLimit,re,ut,ue,hmin,ie,hk,rv,xmu2,q7,y2,y,q1,q5,q3,j4]
      ·rcases h.vCases with j0|⟨j0,f5,g2,g6,o7,w3⟩
       ·rcases nearDiv53 nuq with j7|⟨j7,g3⟩
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.floor,um,ut,ya,cm,hmin,hk,xmu2,y2,y,q1,q5,q3,q4,j7]
        ·rcases h.cash67 with j8|⟨j8,y3⟩
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hi,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.oddLimit,re,ut,cm,hmin,hk,xmu2,y2,y,q1,q5,q4,j0,g3,j8]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.bi,h.cz,h.pay.pos,re,av,uk,ue,ya,cm,hmin,ie,hk,xmu2,y2,y,q1,q5,q4,j0,g3,j8,y3]
       ·have vr:=hv j0
        linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ya,cm,hmin,hk,xmu2,y2,y,q1,q5,q3,q4,j0,f5,w3,vr]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.oddLimit,re,ut,ue,cm,hmin,ie,hk,rv,xmu2,y2,y,q1,q5,q3,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  have pos70:0<H:=lt_of_lt_of_le (by decide) hmin
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u1:=h.pay.floor;have u2:=h.pay.pos;have u4:=h.q.he.2;have u5:=h.q.hv.1;have u6:=h.q.hv.2;have u7:=h.q.hc;have u8:=h.q.hL;have b2:=h.q.ha;have b3:=h.q.hX;have b6:=h.cz;have b7:=h.bi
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
  rcases h.bucket hg with q7|⟨q7,f0⟩|⟨q7,f0⟩|⟨q7,f0⟩
  ·have extra:=mainY q7
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[u5,u6,b2,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[u5,u6,b2,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·obtain ⟨q0,q9,j3⟩:=compatibleMain67x2 (extra) wax0 pos70
    linarith only[u7,b3,u4,u5,u6,h.so,b6,u2,ut,av,ya,hmin,hg,la,hw,high.eq,wax0,wax1,wax2,j3]
   ·obtain ⟨q0,q9⟩:=compatibleMain67x3 (extra) wax0 pos70
    linarith only[u7,u8,b3,u4,u5,u6,b7,h.so,b6,u2,ut,av,ya,hmin,hg,la,high.eq,wax0,wax1,q9]
   ·obtain ⟨q0,q9,j3,j6⟩:=compatibleMain67x4 (extra) wax0 pos70
    linarith only[u7,u4,u5,b7,h.so,b6,u2,ut,av,ya,hmin,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,j6]
   ·obtain ⟨q0,q9,j3⟩:=compatibleMain67x5 (extra) wax0 pos70
    rcases h.uCases with q1|⟨q1,q5,j2,j1,g7⟩
    ·linarith only[u7,u8,u4,u5,u6,b2,b7,b6,u2,h.pay.pole.1,ya,hmin,hg,la,high.eq,wax0,wax1,wax2,j3,q1]
    ·linarith only[u7,u8,u4,u5,u6,b7,h.so,b6,u2,um,ya,hmin,hg,high.eq,wax0,wax1,wax2,j3,q5,j2]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩|⟨q0,q9,j3,j6,f8⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·exfalso;linarith only[q0,q1]
     ·obtain ⟨q3,q6,j5,_⟩:=compatibleMain67x6 (extra) wax0 pos70
      rcases splitMultiple53 hgap (by decide) (43) with q4|q4
      ·rcases h.uCases with j0|⟨j0,f5,g2,g6,o7⟩
       ·linarith only[u7,b3,u6,b7,b6,u1,ya,hmin,ie,lm,high.eq,high.w2,q7,wax0,wax1,wax2,q5,j5,q4,j0]
       ·linarith only[u7,b3,u6,b7,b6,u1,um,uv,ya,hmin,ie,lm,high.eq,q7,wax0,wax1,wax2,q5,j5,g2]
      ·rcases splitMultiple53 hkpe (by decide) (54) with j0|j0
       ·exfalso;linarith only[u5,u6,b2,ie,lm,high.eq,q7,wax0,q4,j0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with j7|j7
        ·exfalso;linarith only[u4,wax0,q4,j0,j7]
        ·rcases splitGap53 h.modT (by decide) (94) with j8|j8
         ·linarith only[u7,b3,u4,b7,b6,u1,av,ya,ie,lm,high.eq,high.w2,q7,wax0,wax1,wax2,q5,j5,j7,j8]
         ·rcases splitMultiple53 h.hd (by decide) (17) with f3|f3
          ·linarith only[u7,b3,u4,u5,b7,b6,u1,av,ya,ie,lm,high.eq,high.w2,q7,wax0,wax1,wax2,j5,j8,f3]
          ·linarith only[u7,b3,u4,u5,b7,b6,u1,av,ya,ie,lm,high.eq,high.w2,q7,wax0,wax1,wax2,q5,j5,f3]
    ·obtain ⟨q1,q5,j2,_⟩:=compatibleMain67x6 (extra) wax0 pos70
     rcases splitMultiple53 hgap (by decide) (43) with q3|q3
     ·linarith only[u7,b3,u5,b7,b6,ut,ya,hmin,ie,high.eq,q7,wax0,wax1,wax2,q0,q9,j3,j6,j2,q3]
     ·rcases splitMultiple53 hkpe (by decide) (54) with q4|q4
      ·exfalso;linarith only[u4,b2,high.eq,q7,wax0,q9,q3,q4]
      ·rcases splitMultiple53 h.hd (by decide) (16) with j0|j0
       ·exfalso;linarith only[u4,wax0,q3,q4,j0]
       ·rcases step53 p (853) with j7|j7
        ·linarith only[u7,b3,u4,u5,b7,b6,ut,ya,ie,high.eq,q7,wax0,wax1,wax2,q0,j3,j6,j2,j0,j7]
        ·rcases splitMultiple53 h.hd (by decide) (17) with j8|j8
         ·linarith only[u7,b3,u4,u5,b2,b7,b6,ut,ya,ie,lm,high.w2,q7,wax0,wax1,wax2,q0,j2,j7,j8]
         ·linarith only[u7,b3,u4,u5,b7,b6,ut,ya,ie,high.eq,high.w2,q7,wax0,wax1,wax2,q0,j3,j6,j2,j8]
    ·obtain ⟨q1,q5,j2,_⟩:=compatibleMain67x6 (extra) wax0 pos70
     rcases h.vCases with q3|⟨q3,q6,j5,f1,g9,o3⟩
     ·linarith only[u7,b3,u4,b2,b7,b6,ut,ya,hmin,lm,high.eq,q7,wax0,wax1,wax2,q0,q9,j6,j2,q3]
     ·exfalso;linarith only[u4,h.q.hi,high.w2,j3,q3,q6]
    ·obtain ⟨q1,q5,j2,_⟩:=compatibleMain67x6 (extra) wax0 pos70
     linarith only[u7,b3,u4,u5,b7,b6,ut,ya,hmin,ie,lm,high.eq,q7,wax0,wax1,wax2,q0,q9,j6,j2]
    ·obtain ⟨q1,q5,j2,_⟩:=compatibleMain67x6 (extra) wax0 pos70
     linarith only[u7,b3,u4,u5,b7,b6,ut,ya,hmin,ie,lm,high.eq,q7,wax0,wax1,wax2,q0,q9,j6,j2]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩|⟨q0,q9,j3,j6,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q5⟩
      ·exfalso;linarith only[q0,q1]
      ·obtain ⟨q3,q6⟩:=compatibleMain67x7 (extra) wax0 pos70
       linarith only[u7,u8,b3,u4,u5,b7,b6,u1,av,ya,hmin,ie,lm,high.eq,high.w2,q7,wax0,y7,q5,q6]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 pos70
      linarith only[u7,u8,b3,u4,u5,b7,b6,ut,ya,hmin,ie,high.eq,high.w2,q7,wax0,y7,q0,j3,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 pos70
      linarith only[u7,u8,b3,u4,u6,b7,b6,ut,ya,hmin,lm,high.eq,high.w2,high.w5,q7,wax0,y7,q0,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 pos70
      linarith only[u7,u8,b3,u4,u5,b7,b6,ut,ya,hmin,ie,lm,high.eq,q7,wax0,y7,q0,q9,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 pos70
      linarith only[u7,u8,b3,u4,u5,b7,b6,ut,ya,hmin,ie,lm,high.eq,q7,wax0,y7,q0,q9,j6,q5]
    ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6⟩|⟨q0,q9,j3,j6,f8⟩|⟨q0,q9,j3,j6,f8⟩
     ·rcases h.cash67 with q1|⟨q1,q5⟩
      ·exfalso;linarith only[q0,q1]
      ·obtain ⟨q3,q6⟩:=compatibleMain67x7 (extra) wax0 pos70
       linarith only[u7,u8,b3,u5,u6,b7,b6,u1,av,ya,hmin,ie,lm,high.eq,high.w2,q7,wax1,ge8,q5,q6]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 pos70
      linarith only[u7,u8,b3,u4,u5,b7,b6,ut,ya,hmin,ie,high.eq,high.w2,q7,wax1,ge8,q0,j3,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 pos70
      linarith only[u7,u8,b3,u4,b7,b6,ut,ya,hmin,ie,lm,high.eq,high.w2,high.w5,q7,wax1,ge8,q0,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 pos70
      linarith only[u7,u8,b3,u4,u5,b7,b6,ut,ya,hmin,ie,lm,high.eq,q7,wax1,ge8,q0,q9,j6,q5]
     ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 pos70
      linarith only[u7,u8,b3,u4,u5,b7,b6,ut,ya,hmin,ie,lm,high.eq,q7,wax1,ge8,q0,q9,j6,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[u8,b3,u4,u5,b2,b7,b6,u2,ut,av,ya,hmin,ie,lm,la,high.eq,q7,f0,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[u8,b3,u4,u5,b2,b7,b6,u2,ut,av,ya,cm,hmin,ie,lm,la,high.eq,q7,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[u8,b3,u4,u5,u6,b2,b7,b6,u2,ut,av,ya,hmin,lm,la,high.eq,q7,f0,y,y2]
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

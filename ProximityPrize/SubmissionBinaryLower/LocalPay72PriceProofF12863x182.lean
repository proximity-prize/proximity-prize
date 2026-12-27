import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay72PriceProofF12863x182
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x182:Rules53 .f 128 ⟨30000003000,30000003000,-29999997000,954453284,21684791066,-22639228350,954445284,0,6923144721,5000,1120851987,10651896764,-14954546748,100,760334483,97732247,387333936⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y1:=h.pay.pos;have y2:=h.q.he.1;have y4:=h.q.hv.1;have y5:=h.q.hv.2;have y6:=h.q.hc;have y8:=h.q.hL;have o0:=h.q.hr;have o2:=h.q.hX;have o4:=h.limit;have o5:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[y6,h.q.hi,h.b0,h.so,o5,y1,g7,un,ue,ezr,kwz,t0,l0,x0,y0]
  ·rcases h.noGPay with q0|⟨q0,q5⟩|q0
   ·exfalso;linarith only[y2,y4,y5,h.b0,h.so,az,hz.hw,t0,q0]
   ·linarith only[y6,y8,o2,y2,y4,y5,o0,o5,h.pay.floor,av,ezr,erz,t0,y0,q5]
   ·rcases h.zeros60 with ⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4,j8,j0⟩|⟨q1,q4,j8,j0⟩|⟨q1,q4,j8,j0⟩|⟨q1,q4,j8,j0⟩|⟨q1,q4,j8,j0⟩
    ·linarith only[y6,y8,o2,y2,y4,y5,o0,h.q.ha,o5,av,erz,t0,y0,q0,q4]
    ·linarith only[y6,y8,o2,y4,y5,o5,o4,g7,un,ez,ezr,t0,y0,q0,q4]
    ·linarith only[y6,y8,o2,y4,y5,o5,o4,ut,ezr,erz,hz.hw,t0,y0,q1,j0]
    ·linarith only[y6,y8,o2,y4,y5,o5,o4,g7,un,ez,ezr,t0,y0,q0,j0]
    ·linarith only[y6,y8,o2,y4,y5,o0,o5,ut,ez,erz,t0,y0,q1,j8,j0]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q7⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q4,q2]
     ·linarith only[y6,y8,o2,y2,y4,y5,o0,o5,o4,ut,erz,t0,y0,q1,q2]
     ·linarith only[y6,y8,o2,y2,y5,o0,o5,o4,g7,un,ezr,t0,y0,q2,q7]
     ·linarith only[y6,y8,o2,y2,y5,o0,o5,g7,ut,ezr,hz.hw,t0,y0,j0,q2]
     ·linarith only[y6,y8,o2,y2,y5,o0,o5,o4,g7,ut,ezr,hz.hw,t0,y0,q2]
     ·linarith only[y6,y8,o2,y2,y4,y5,o0,o5,o4,ut,erz,t0,y0,q1,q2]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,q7⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q4,q2]
     ·linarith only[y6,y8,o2,y2,y4,y5,o0,o5,o4,ut,erz,t0,y0,q1,q2]
     ·linarith only[y6,y8,o2,y2,y5,o0,o5,o4,g7,un,ezr,t0,y0,q2,q7]
     ·linarith only[y6,y8,o2,y2,y5,o0,o5,g7,ut,ezr,hz.hw,t0,y0,j0,q2]
     ·linarith only[y6,y8,o2,y2,y5,o0,o5,o4,g7,ut,ezr,hz.hw,t0,y0,q2]
     ·linarith only[y6,y8,o2,y2,y5,o0,o5,o4,ut,erz,hz.hw,t0,y0,q1,q2]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.neg hz with q0|⟨q0,q5⟩
   ·linarith only[y6,y8,o2,h.q.he.2,h.q.hi,h.q.hK,o5,y1,ut,uk,kz,tf,y0,q0]
   ·linarith only[y6,y8,o2,h.q.he.2,h.q.hi,o5,y1,ut,uv,ez,tf,y0,q0,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pos;have y3:=h.q.he.2;have y8:=h.q.hL;have y9:=h.q.hi;have o2:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j4,j2⟩|⟨j4,j2⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q1|q1
    ·linarith only[y8,o2,y3,y9,h.q.hv.2,h.b0,h.so,h.cz,y1,h.pay.pole.1,un,av,cm,hg,j2,q0,q1]
    ·linarith only[y8,o2,y3,y9,h.q.hv.2,h.b0,h.so,h.cz,y1,ut,uv,cm,hg,j4,j2,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[y8,o2,y3,y9,h.q.ha,h.b0,h.so,h.cz,y1,h.pay.pole.1,un,av,cm,hg,j4,j2,q1]
    ·linarith only[y8,o2,y3,y9,h.q.hv.2,h.b0,h.so,h.cz,y1,ut,uv,cm,hg,j4,j2,q1]
  ·linarith only[y8,o2,y3,y9,h.b0,h.so,h.cz,y1,ut,uv,cm,ie,gr,her,j4,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y1:=h.pay.pos;have y3:=h.q.he.2;have y6:=h.q.hc;have y9:=h.q.hi;have o5:=h.cz;have o7:=h.b0;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q3|q3
  ·specialize eqn q3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,y9,h.q.ha,o7,o8,o5,y1,g7,un,av,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[y6,y3,y9,o7,o8,o5,y1,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,y9,h.q.ha,o7,o8,o5,y1,g7,un,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[y6,y3,y9,o7,o8,o5,y1,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,y9,h.q.ha,o7,o8,o5,y1,g7,un,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
     ·linarith only[y6,y3,o7,o8,o5,y1,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0,q1]
     ·linarith only[y6,y9,h.q.hv.2,o7,o8,o5,y1,ut,uv,ie,hk,q3,wax1,wax2,wax3,q1]
   ·rcases h.vCases with q0|⟨q0,q5,q8,q9,j9,f1⟩
    ·linarith only[y6,y9,h.q.hr,h.q.hs,o5,y1,g7,ut,ue,hk,q3,wax0,wax1,wax2,q0]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exfalso;linarith only[y3,vr,q1]
     ·linarith only[y6,y9,o7,o8,o5,y1,g7,ie,hk,q3,wax0,wax1,wax2,q0,f1,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[y3,y9,o7,o8,o5,y1,g7,un,av,ue,cm,hs,rv,lmu,xmu,q3,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,q4⟩
    ·linarith only[y3,y9,h.q.hv.2,o7,o8,o5,y1,ut,uv,cm,hk,lmu,xmu,q3,y,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩
     ·exfalso;linarith only[q3,q2]
     ·linarith only[y3,y9,o7,o8,o5,y1,g7,ut,ue,hk,rv,xmu,q3,y,q1,q4,q7]
     ·rcases h.vCases with q6|⟨q6,j3,j6,f0,g6,g0⟩
      ·linarith only[y9,h.q.hr,h.q.hs,o5,y1,g7,ut,ue,hk,xmu,y,q1,q4,q2,q7,q6]
      ·have vr:=hv q6
       rcases splitGap53 h.q.hp (by decide) (0) with j1|j1
       ·exfalso;linarith only[y3,vr,j1]
       ·linarith only[y9,o7,o8,o5,y1,g7,ie,hk,xmu,y,q1,q4,q2,q7,q6,g0,j1]
     ·linarith only[y3,y9,o7,o8,o5,y1,g7,ut,ue,cm,hk,rv,xmu,y,q1,q4,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have g9:=h.pay.floor;have y1:=h.pay.pos;have y3:=h.q.he.2;have y4:=h.q.hv.1;have y5:=h.q.hv.2;have y6:=h.q.hc;have y8:=h.q.hL;have y9:=h.q.hi;have o1:=h.q.ha;have o2:=h.q.hX;have o5:=h.cz;have o7:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q3|⟨q3,j7⟩|⟨q3,j7⟩|⟨q3,j7⟩
  ·specialize one q3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[y4,y5,o1,o7,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[y4,y5,o1,o7,h.so,hg,hw,high.eq,wax0]
   ·linarith only[y6,o2,y3,y4,o1,o7,o5,y1,g7,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (116) with q0|q0
    ·rcases h.vCases with q1|⟨q1,q4,j8,j0,f2,f3⟩
     ·linarith only[y6,y8,o2,y3,y9,o1,o7,o5,y1,ut,av,hg,la,high.eq,wax0,wax1,q1]
     ·exfalso;linarith only[hg,high.eq,wax0,q0,q4,j0]
    ·linarith only[y6,y8,o2,y3,y9,y5,o7,h.so,o5,y1,ut,uv,q3,wax0,wax1,q0]
   ·linarith only[y6,y3,y9,o7,h.so,o5,y1,g7,un,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[y6,y8,y3,y9,o7,h.so,o5,y1,g7,un,av,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q0,q5⟩|⟨q0,q5,q8,q9⟩|⟨q0,q5,q8,q9⟩|⟨q0,q5,q8,q9,j9⟩|⟨q0,q5,q8,q9,j9⟩
    ·linarith only[y6,o2,y3,y4,y5,o5,g9,av,lm,high.eq,high.w2,q3,wax0,wax1,wax2,q5]
    ·rcases step53 p (373) with q1|q1
     ·linarith only[y6,o2,y4,y5,o5,ut,ie,high.eq,q3,wax0,wax1,wax2,q0,q8,q9,q1]
     ·rcases h.vCases with q2|⟨q2,q7,g1,g2,g3,g5⟩
      ·rcases step53 k (106) with q6|q6
       ·linarith only[y6,o2,y4,o1,o5,ut,lm,high.w2,q3,wax0,wax1,wax2,q0,q8,q1,q6]
       ·linarith only[y6,o2,y3,o1,o5,ut,high.eq,q3,wax0,wax1,wax2,q0,q8,q9,q2,q6]
      ·linarith only[y6,o2,y3,y5,o5,g7,high.eq,high.w2,q3,wax0,wax1,wax2,q9,q2,q7,g5]
    ·rcases h.vCases with q1|⟨q1,q4,j8,j0,f2,f3⟩
     ·linarith only[y6,o2,y3,o1,o5,ut,lm,high.eq,q3,wax0,wax1,wax2,q0,q5,q9,q1]
     ·exfalso;linarith only[y3,y9,high.w2,q8,q1,q4]
    ·linarith only[y6,o2,y4,y5,o5,ut,ie,lm,high.eq,q3,wax0,wax1,wax2,q0,q5,q9]
    ·linarith only[y6,o2,y3,y4,o5,ut,ie,lm,high.eq,q3,wax0,wax1,wax2,q0,q5,q9]
   ·rcases se q3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[y6,y8,o2,y3,y4,o1,o5,g9,ut,av,ie,lm,high.w2,q3,wax0,y7]
    ·linarith only[y6,y8,o2,y3,y4,o1,o5,g9,ut,av,ie,lm,high.w2,q3,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,o2,y3,y9,o7,o5,y1,g7,un,av,lm,la,high.eq,high.w2,q3,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,o2,y3,y9,o7,o5,y1,g7,un,av,lm,la,high.eq,high.w2,q3,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,o2,y3,y9,o7,o5,y1,g7,un,av,lm,la,high.eq,high.w2,q3,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x182
section ProofsLocalPay71PriceProofF12863x170
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x170
section ProofsLocalPay71ScoreCaseF128x60x445gen71s0r1
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71ScoreCaseF128x60x445gen71s0r1 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y3:=h.q.he.2;have y6:=h.q.hc;have y8:=h.q.hL;have y9:=h.q.hi;have o5:=h.cz;have o7:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using splitMultiple53 hb0 (by omega) (-1)
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[y6,y9,h.q.hs,o7,o5,un,ut,ue,ezr,erz,t0,l0,y0]
  ·linarith only[y6,y8,y9,o7,o5,h.oddLimit,re,un,ut,yn,hmin,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   rcases h.vCases with q0|⟨q0,q5,q8,q9,j9,f1⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with q1|q1
    ·exfalso;linarith only[h.q.hv.1,ez,kwz,q1]
    ·rcases h.uCases with q2|⟨q2,q7,g1,g2,g3⟩
     ·rcases h.zeros60 with ⟨q6,j3⟩|⟨q6,j3⟩|⟨q6,j3,j6,f0⟩|⟨q6,j3,j6,f0⟩|⟨q6,j3,j6,f0⟩|⟨q6,j3,j6,f0⟩|⟨q6,j3,j6,f0⟩
      ·rcases splitGap53 h.modT (by decide) (0) with j1|j1
       ·exfalso;linarith only[q2,q6,j1]
       ·linarith only[y6,y8,y3,y9,o7,h.so,o5,hmin,tf,y0,q0,q1,q2,j1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j1|j1
       ·rcases step53 e (0) with j5|j5
        ·linarith only[y6,y8,h.q.hK,o7,o5,g7,hmin,kwz,tf,y0,q0,q1,q2,j5]
        ·linarith only[y6,y8,y9,o7,o5,g7,ay,hmin,tf,y0,q0,q1,q2,j3,j1,j5]
       ·rcases step53 w (0) with j5|j5
        ·linarith only[y6,y8,y9,o7,o5,g7,hmin,kwz,tf,y0,q0,q1,q2,j5]
        ·linarith only[y6,y8,y3,h.q.hv.1,o7,h.so,o5,g7,hmin,ez,tf,y0,q2,j5]
      ·linarith only[y6,y8,y3,y9,o7,h.so,o5,g7,hmin,tf,y0,q0,q2,j3,j6]
      ·linarith only[y6,y8,y3,y9,o7,h.so,o5,g7,hmin,tf,y0,q0,q2,j3,j6]
      ·linarith only[y6,y8,y3,y9,o7,h.so,o5,g7,hmin,tf,y0,q0,q2,j3,j6]
      ·linarith only[y6,y8,y3,y9,o7,h.so,o5,g7,hmin,tf,y0,q0,q2,j3,j6]
      ·linarith only[y6,y8,y3,y9,o7,h.so,o5,g7,hmin,tf,y0,q0,q2,j3,j6]
     ·linarith only[y6,y8,y3,y9,o7,o5,uk,hmin,tf,y0,q0,q1,q2,q7]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    rcases h.neg hz with q1|⟨q1,q4⟩
    ·linarith only[y6,y8,y9,o7,o5,g7,hmin,tf,y0,q0,q9,f1,ve,q1]
    ·rcases splitMultiple53 hwke (by decide) (0) with q2|q2
     ·exfalso;linarith only[q0,ve,q4,q2]
     ·linarith only[y6,y8,h.q.he.1,y9,o7,o5,g7,hmin,tf,y0,q0,f1,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j4,j2⟩|⟨j4,j2⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,hmin,hg,ie,j2,q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,hmin,hg,ie,j4,j2,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,hmin,hg,ie,j4,j2,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uv,hmin,hg,ie,j4,j2,q1]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uv,cm,hmin,ie,gr,her,j4,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.q.he.2;have y5:=h.q.hv.2;have y6:=h.q.hc;have y9:=h.q.hi;have o5:=h.cz;have o7:=h.b0;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q3|q3
  ·specialize eqn q3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[y6,y9,h.q.ha,o7,o8,o5,un,ut,av,hmin,hg,ie,hk,lmu,wax0,wax1,q0]
    ·linarith only[y6,y5,o7,o8,o5,un,ut,uv,hmin,hg,ie,hk,lmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y9,h.q.ha,o7,o8,o5,un,ut,av,hmin,hg,ie,hk,wax0,wax1,wax3,q0]
    ·linarith only[y6,y9,y5,o7,o8,o5,ut,uv,hmin,hg,ie,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y9,h.q.ha,o7,o8,o5,un,ut,av,hmin,hg,ie,hk,lmu,wax0,wax3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
     ·linarith only[y6,y3,y5,o7,o8,o5,um,ut,hmin,hg,hk,lmu,wax0,wax3,q0,q1]
     ·rcases splitMultiple53 h.hd (by decide) (8) with q2|q2
      ·linarith only[y6,y9,o7,o8,o5,um,ut,uv,ie,hk,q3,wax1,wax3,q1,q2]
      ·rcases splitGap53 h.q.hp (by decide) (35) with q6|q6
       ·linarith only[y6,y3,y5,o7,o8,o5,um,ut,hg,hk,lmu,wax0,wax3,q0,q2,q6]
       ·rcases splitMultiple53 h.hd (by decide) (9) with j1|j1
        ·linarith only[y6,y9,o7,o8,o5,um,ut,uv,ie,hk,q3,wax1,wax3,q6,j1]
        ·rcases splitGap53 h.q.hp (by decide) (39) with j5|j5
         ·linarith only[y6,y3,y5,o7,o8,o5,um,ut,hg,hk,lmu,wax0,wax3,q0,j1,j5]
         ·rcases splitMultiple53 h.hd (by decide) (10) with f4|f4
          ·linarith only[y6,y9,o7,o8,o5,um,ut,uv,ie,hk,q3,wax1,wax3,j5,f4]
          ·rcases splitGap53 h.q.hp (by decide) (43) with f5|f5
           ·linarith only[y6,y3,y5,o7,o8,o5,um,ut,hg,hk,lmu,wax0,wax3,q0,f4,f5]
           ·rcases splitMultiple53 h.hd (by decide) (11) with f6|f6
            ·linarith only[y6,y9,o7,o8,o5,um,ut,uv,ie,hk,q3,wax1,wax3,f5,f6]
            ·rcases splitGap53 h.q.hp (by decide) (47) with f7|f7
             ·linarith only[y6,y3,y5,o7,o8,o5,um,ut,hg,hk,lmu,wax0,wax3,q0,f6,f7]
             ·rcases splitMultiple53 h.hd (by decide) (12) with f8|f8
              ·linarith only[y6,y9,o7,o8,o5,um,ut,uv,ie,hk,q3,wax1,wax3,f7,f8]
              ·rcases splitGap53 h.q.hp (by decide) (51) with f9|f9
               ·linarith only[y6,y3,y5,o7,o8,o5,um,ut,hg,hk,lmu,wax0,wax3,q0,f8,f9]
               ·linarith only[y6,y9,y5,o7,o8,o5,ut,uv,hg,ie,hk,lmu,wax0,wax3,q0,f9]
   ·linarith only[y6,y9,o7,o8,o5,ut,uk,ur,hmin,ie,hk,rv,q3,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[h.q.he.1,h.q.hs,o7,o8,o5,un,ut,av,cm,hmin,ie,hk,rv,lmu,q3,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,q4⟩
    ·linarith only[y9,y5,o7,o8,o5,ut,uv,cm,hmin,ie,hk,lmu,q3,y,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩
     ·exfalso;linarith only[hmin,q3,q2]
     ·linarith only[y9,o7,o8,o5,ut,ur,hmin,ie,hk,rv,q3,y,q0,q1,q4,q7]
     ·linarith only[y9,o7,o8,o5,ut,ur,cm,hmin,ie,hk,rv,y,q0,q1,q4,q2]
     ·linarith only[y9,o7,o8,o5,ut,ur,cm,hmin,ie,hk,rv,y,q0,q1,q4,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.q.he.1;have y4:=h.q.hv.1;have y6:=h.q.hc;have y8:=h.q.hL;have y9:=h.q.hi;have o5:=h.cz;have o7:=h.b0;have o8:=h.so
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
  rcases h.bucket hg with q3|⟨q3,j7⟩|⟨q3,j7⟩|⟨q3,j7⟩
  ·specialize one q3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[y4,h.q.hv.2,h.q.ha,o7,o8,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[y4,h.q.hv.2,h.q.ha,o7,o8,hmin,hg,hw,high.eq,wax0]
   ·linarith only[y6,y4,o7,o8,o5,un,ut,av,hmin,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[y6,y8,y2,y4,o7,o8,o5,un,ut,av,hmin,hg,ie,high.eq,wax0,wax1]
   ·linarith only[y6,y2,y4,o7,o8,o5,un,ut,av,hmin,hg,ie,high.eq,wax0,wax1,wax3]
   ·linarith only[y6,y8,y9,h.q.ha,o7,o8,o5,un,ut,av,hmin,hg,ie,high.eq,wax0,wax2]
   ·rcases h.mains60 high with ⟨q0,q5⟩|⟨q0,q5,q8,q9⟩|⟨q0,q5,q8,q9⟩|⟨q0,q5,q8,q9,j9⟩|⟨q0,q5,q8,q9,j9⟩
    ·rcases h.vCases with q1|⟨q1,q4,j8,j0,f2,f3⟩
     ·linarith only[y6,y2,o7,o5,av,hmin,ie,lm,high.eq,high.w2,q3,wax0,wax1,wax2,q0,q1]
     ·exfalso;linarith only[q0,f2]
    ·linarith only[y6,y2,y9,o7,o5,ut,hmin,ie,high.eq,high.w2,q3,wax0,wax1,wax2,q0,q5]
    ·rcases h.vCases with q1|⟨q1,q4,j8,j0,f2,f3⟩
     ·linarith only[y6,y9,h.q.ha,o7,o5,ut,hmin,lm,high.eq,q3,wax0,wax1,wax2,q0,q5,q1]
     ·exfalso;linarith only[h.q.he.2,y9,high.w2,q8,q1,q4]
    ·linarith only[y6,y9,o7,o5,ut,hmin,ie,lm,high.eq,q3,wax0,wax1,wax2,q0,q5,q8]
    ·linarith only[y6,y9,o7,o5,ut,hmin,ie,lm,high.eq,q3,wax0,wax1,wax2,q0,q5,q8]
   ·rcases se q3 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[y6,y8,y9,o7,o5,ut,uv,av,hmin,ie,lm,high.eq,high.w2,q3,wax0,y7]
    ·linarith only[y6,y8,y9,o7,o5,ut,uv,av,hmin,ie,lm,high.eq,high.w2,q3,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,y2,o7,o8,o5,ut,av,hmin,ie,lm,la,high.eq,high.w2,q3,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,y2,o7,o8,o5,ut,av,cm,hmin,ie,lm,la,high.eq,high.w2,q3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,y2,o7,o8,o5,ut,av,hmin,ie,lm,la,high.eq,high.w2,q3,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71ScoreCaseF128x60x445gen71s0r1
section ProofsLocalPay71PriceProofF12863x66y0r11
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x66y0r11

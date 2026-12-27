import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay71PriceProofF6463x64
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
theorem pay71PriceProofF6463x64:Rules53 .f 64 ⟨30000003000,30000003000,-17008199340,951949758,23782710275,-24734644033,951941758,0,8038768506,30000005000,1328465767,7860092163,-16538743677,100,785200542,0,446598250⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y1:=h.pay.pos;have y2:=h.q.he.1;have y4:=h.q.hv.1;have y5:=h.q.hv.2;have y6:=h.q.hc;have y8:=h.q.hL;have y9:=h.q.hi;have o0:=h.q.hr;have o4:=h.limit;have o5:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[y6,y9,h.b0,h.so,o5,y1,g7,un,ue,ezr,kwz,t0,l0,y0]
  ·rcases h.noGPay with q0|⟨q0,q7⟩|q0
   ·linarith only[y6,y8,y2,y4,y5,o5,y1,um,ut,erz,az,t0,y0,q0]
   ·linarith only[y6,y8,y2,y4,y5,o0,o5,h.pay.floor,av,ezr,erz,t0,y0,q7]
   ·rcases h.zeros60 with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,j9,j7⟩|⟨q1,q8,j9,j7⟩|⟨q1,q8,j9,j7⟩|⟨q1,q8,j9,j7⟩|⟨q1,q8,j9,j7⟩
    ·linarith only[y6,y8,y2,y4,y5,o5,av,ezr,erz,az,t0,y0,q0,q8]
    ·linarith only[y6,y8,y4,y5,o5,o4,g7,ut,ez,ezr,t0,y0,q0,q8]
    ·linarith only[y6,y8,y4,y5,o5,o4,ut,erz,hz.hw,t0,y0,q0,q1,j7]
    ·linarith only[y6,y8,y4,y5,o5,o4,g7,un,ez,ezr,t0,y0,q0,j7]
    ·linarith only[y6,y8,y4,y5,o5,re,ut,erz,hz.hw,t0,y0,q1,j9,j7]
    ·rcases h.neg hz with q2|⟨q2,j3⟩
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j4⟩|q4|q4|q4
      ·exfalso;linarith only[q1,q4]
      ·exfalso;linarith only[q8,q4]
      ·linarith only[y6,y8,y2,y4,o5,o4,ut,ez,erz,t0,y0,q1,j7,q4]
      ·linarith only[y6,y8,y5,o0,o5,o4,re,ut,ezr,t0,y0,q1,q4,j4]
      ·linarith only[y6,y8,y2,y5,o0,o5,ut,ezr,hz.hw,t0,y0,q1,j7,q4]
      ·linarith only[y6,y8,y4,y5,o0,o5,o4,re,ut,hz.hw,t0,y0,q1,q4]
      ·linarith only[y6,y8,y4,y5,o0,o5,o4,ut,ezr,hz.hw,t0,y0,q1,q4]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j4⟩|q4|q4|q4
      ·exfalso;linarith only[q1,q4]
      ·exfalso;linarith only[q8,q4]
      ·linarith only[y6,y8,y2,y9,o0,o5,o4,g7,un,ezr,t0,y0,q2,q4]
      ·linarith only[y6,y8,y2,y5,o0,o5,o4,g7,ut,ezr,t0,y0,q2,j4]
      ·linarith only[y6,y8,y2,y9,o0,h.q.ha,o5,g7,ut,ezr,t0,y0,q2,q4]
      ·linarith only[y6,y8,y2,y5,o0,o5,o4,g7,ut,ezr,t0,y0,q2,q4]
      ·linarith only[y6,y8,y2,y5,o0,o5,o4,g7,ut,ezr,t0,y0,q2,q4]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j3⟩|q2|q2|q2
     ·exfalso;linarith only[q1,q2]
     ·exfalso;linarith only[q8,q2]
     ·linarith only[y6,y8,y2,y4,y5,o5,o4,ut,erz,t0,y0,q1,j7,q2]
     ·linarith only[y6,y8,y4,y5,o0,o5,o4,g7,ut,ezr,t0,y0,q2,j3]
     ·linarith only[y6,y8,y4,y5,o0,o5,ut,ezr,hz.hw,t0,y0,q1,j7,q2]
     ·linarith only[y6,y8,y4,y5,o0,o5,o4,re,ut,hz.hw,t0,y0,q1,q2]
     ·linarith only[y6,y8,y4,y5,o0,o5,o4,re,ut,hz.hw,t0,y0,q1,q2]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.fix with q0|⟨q0,q7,j0⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with q1|q1
    ·exfalso;linarith only[y4,ez,kwz,tf,q1]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
     ·linarith only[y6,y8,h.q.he.2,y9,o5,y1,ut,ez,kz,kwz,y0,q0,q2]
     ·rcases h.neg hz with q4|⟨q4,j4⟩
      ·linarith only[y6,y8,y9,o5,y1,ut,ez,kz,y0,q0,q1,q2,q4]
      ·linarith only[y6,y8,y9,o5,y1,ut,ez,y0,q0,q1,q2,q4,j4]
   ·rcases h.uCases with q1|⟨q1,q8,j9,j7,f9⟩
    ·linarith only[y6,y8,h.q.he.2,y9,h.b0,h.so,o5,y1,kwz,tf,y0,q0,q7,q1]
    ·linarith only[y6,y8,h.q.he.2,o5,y1,uk,ez,kwz,tf,y0,q7,j0,q1,j9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pos;have y8:=h.q.hL;have y9:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q6,q5⟩|⟨q6,q5⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q1|q1
    ·linarith only[y8,h.q.he.1,y9,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,y1,ut,av,cm,hg,q5,q0,q1]
    ·linarith only[y8,y9,h.b0,h.so,h.cz,y1,un,ut,uv,cm,hg,ie,q6,q5,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[y8,h.q.he.1,y9,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,y1,h.pay.pole.1,av,cm,hg,q6,q5,q1]
    ·linarith only[y8,y9,h.b0,h.so,h.cz,y1,un,ut,uv,cm,hg,ie,q6,q5,q1]
  ·linarith only[y8,y9,h.b0,h.so,h.cz,y1,ut,uv,cm,hg,ie,gr,her,q6,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y1:=h.pay.pos;have y2:=h.q.he.1;have y4:=h.q.hv.1;have y5:=h.q.hv.2;have y6:=h.q.hc;have y9:=h.q.hi;have o5:=h.cz;have o7:=h.b0;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q3|q3
  ·specialize eqn q3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[y6,y2,y9,y4,h.q.ha,o7,o8,o5,y1,g7,av,hg,hk,hL,wax0,wax1,q0]
    ·linarith only[y6,y9,y5,o7,o8,o5,y1,ut,uv,hg,ie,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y2,y9,y4,h.q.ha,o7,o8,o5,y1,g7,av,hg,hk,wax0,wax1,wax3,q0]
    ·linarith only[y6,y9,y5,o7,o8,o5,y1,ut,uv,hg,ie,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y2,y9,y4,h.q.ha,o7,o8,o5,y1,g7,av,hg,hk,wax0,wax1,wax3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (15) with q1|q1
     ·linarith only[y6,h.q.he.2,y5,o7,o8,o5,y1,um,ut,hg,hk,wax0,wax1,wax3,q0,q1]
     ·rcases step53 k (10) with q2|q2
      ·linarith only[y6,y4,o7,o8,o5,y1,um,ut,ie,hk,q3,wax1,wax3,q1,q2]
      ·rcases h.fix with q4|⟨q4,j4,f5⟩
       ·linarith only[y6,y2,y9,o5,y1,ut,ie,hk,q3,wax1,wax3,q1,q2,q4]
       ·rcases h.cash67 with q9|⟨q9,j8⟩
        ·exfalso;linarith only[q4,q9]
        ·linarith only[y6,y2,y9,o5,y1,av,hk,q3,wax1,wax3,q1,q2,q4,j4,j8]
   ·linarith only[y6,y2,y9,h.q.hr,h.q.hs,o5,y1,g7,ur,hk,rv,q3,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[y2,y9,y4,h.q.ha,h.q.hs,o5,y1,g7,av,ur,cm,hs,lmu,q3,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,q8⟩
    ·linarith only[y9,y5,o7,o8,o5,y1,ut,uv,cm,ie,hk,lmu,q3,y,q0,q1]
    ·rcases h.bucket hg with q2|⟨q2,j3⟩|⟨q2,j3⟩|⟨q2,j3⟩
     ·exfalso;linarith only[q3,q2]
     ·linarith only[y2,y9,h.q.hr,h.q.hs,o5,y1,g7,ur,hk,rv,q3,y,q1,q8,j3]
     ·linarith only[y2,y9,h.q.hr,h.q.hs,o5,y1,g7,ur,hk,rv,y,q1,q8,q2,j3]
     ·linarith only[y2,y9,o7,o8,o5,y1,g7,ur,cm,hk,rv,y,q0,q1,q8,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y1:=h.pay.pos;have y2:=h.q.he.1;have y3:=h.q.he.2;have y4:=h.q.hv.1;have y5:=h.q.hv.2;have y6:=h.q.hc;have y8:=h.q.hL;have y9:=h.q.hi;have o1:=h.q.ha;have o5:=h.cz;have o7:=h.b0;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q3|⟨q3,j1⟩|⟨q3,j1⟩|⟨q3,j1⟩
  ·specialize one q3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[y4,y5,o1,o7,o8,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[y4,y5,o1,o7,o8,hg,hw,high.eq,wax0]
   ·linarith only[y6,y4,o1,o7,o8,o5,y1,g7,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (57) with q0|q0
    ·linarith only[y6,y8,y4,o1,o7,o8,o5,y1,g7,av,hg,ie,high.eq,wax0,wax1,q0]
    ·rcases h.vCases with q1|⟨q1,q8,j9,j7,f9,g0⟩
     ·rcases h.uCases with q2|⟨q2,j3,f2,f4,g3⟩
      ·linarith only[y6,y8,y2,y9,o7,o8,o5,y1,g7,q3,wax0,wax1,q0,q1,q2]
      ·linarith only[y6,y8,y2,y9,y4,o7,o8,o5,y1,um,hg,high.eq,wax0,wax1,j3,f2]
     ·linarith only[y6,y8,y9,o7,o8,o5,y1,g7,hg,ie,high.eq,wax0,wax1,q1,q8,g0]
   ·linarith only[y6,y2,y9,y4,o1,o7,o8,o5,y1,g7,av,hg,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·linarith only[y6,y8,y4,o7,o8,o5,y1,g7,un,av,hg,la,high.eq,wax0,wax2,q0]
    ·linarith only[y6,y8,y2,y9,o7,o8,o5,y1,ut,av,ie,high.eq,q3,wax0,wax2,q0]
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j0,j6⟩|⟨q0,q7,j0,j6⟩|⟨q0,q7,j0,j6,g1⟩|⟨q0,q7,j0,j6,g1⟩
    ·rcases h.cash67 with q1|⟨q1,q8⟩
     ·exfalso;linarith only[q0,q1]
     ·linarith only[y6,y2,y9,y4,o5,av,lm,high.eq,high.w2,q3,wax0,wax1,wax2,q0,q8]
    ·rcases splitGap53 h.q.hp (by decide) (20) with q1|q1
     ·exfalso;linarith only[y3,y4,y5,o1,hg,lm,q1]
     ·rcases step53 r (42) with q2|q2
      ·exfalso;linarith only[o1,hg,high.eq,q7,q1,q2]
      ·rcases h.vCases with q4|⟨q4,j4,f5,f7,g2,g4⟩
       ·rcases step53 p (158) with q9|q9
        ·linarith only[y6,y4,y5,o5,ut,ie,high.eq,q3,wax0,wax1,wax2,q0,j0,j6,q9]
        ·rcases step53 i (0) with j5|j5
         ·linarith only[y6,o5,ut,lm,high.eq,q3,wax0,wax1,wax2,q0,q7,j6,q2,q4,j5]
         ·linarith only[y6,o5,ut,ie,high.eq,q3,wax0,wax1,wax2,q0,q7,q2,q4,q9,j5]
       ·linarith only[y6,y5,o5,g7,ie,high.eq,high.w2,q3,wax0,wax1,wax2,j6,q4,j4,g4]
    ·rcases h.vCases with q1|⟨q1,q8,j9,j7,f9,g0⟩
     ·rcases h.highCash64 high with ⟨q2,j3⟩|q2|⟨q2,j3,f2,f4⟩|⟨q2,j3,f2,f4⟩
      ·exfalso;linarith only[q0,q2]
      ·rcases step53 i (0) with q4|q4
       ·linarith only[y6,y3,o5,ut,lm,high.eq,q3,wax0,wax1,wax2,q0,j6,q1,q2,q4]
       ·exfalso;linarith only[y3,q7,q1,q4]
      ·linarith only[y6,y3,o5,ut,high.eq,q3,wax0,wax1,wax2,q0,q7,q1,j3,f2,f4]
      ·rcases step53 i (0) with q4|q4
       ·linarith only[y6,y3,o5,ut,lm,high.eq,high.w5,q3,wax0,wax1,wax2,q0,q1,f4,q4]
       ·exfalso;linarith only[y3,q7,q1,q4]
     ·exfalso;linarith only[y3,y9,high.w2,j0,q1,q8]
    ·linarith only[y6,y2,y4,o5,ut,ie,lm,high.eq,q3,wax0,wax1,wax2,q0,q7,j6]
    ·linarith only[y6,y2,y4,o5,ut,ie,lm,high.eq,q3,wax0,wax1,wax2,q0,q7,j6]
   ·rcases se q3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[y6,y8,y4,y5,o5,g7,h.pay.floor,ut,av,ie,lm,high.w2,q3,wax0,y7]
    ·linarith only[y6,y8,y4,y5,o5,g7,h.pay.floor,ut,av,ie,lm,high.w2,q3,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,y2,y9,o7,o8,o5,y1,g7,un,av,lm,high.eq,high.w2,q3,j1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,y2,y9,o7,o8,o5,y1,g7,un,av,lm,high.eq,high.w2,q3,j1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,y2,y9,o7,o8,o5,y1,g7,un,av,lm,high.eq,high.w2,q3,j1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF6463x64
section ProofsLocalPay71ScoreCaseP32x60x824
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
theorem pay71ScoreCaseP32x60x824:Rules53 .p 32 ⟨21154794155,5577398577,-24570021570,6091435566,6193592719,-3125109000,-3668396288,0,321572142,5000,0,6000,-3268964386,1482053253,267738187,50818005,340927270⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y2:=h.q.he.1;have y3:=h.q.he.2;have y4:=h.q.hv.1;have y5:=h.q.hv.2;have y6:=h.q.hc;have y8:=h.q.hL;have y9:=h.q.hi;have o0:=h.q.hr;have o2:=h.q.hX;have o5:=h.cz;have o6:=h.bi;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q6,q5,j2,f0⟩|⟨q6,q5,j2,f0,g6⟩|⟨q6,q5⟩|⟨q6,q5,j2⟩|⟨q6,q5⟩|⟨q6,q5,j2⟩|⟨q6,q5,j2⟩|⟨q6,q5⟩
  ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,j0,j6⟩|⟨q0,q7,j0,j6⟩|⟨q0,q7,j0,j6⟩|⟨q0,q7,j0,j6⟩|⟨q0,q7,j0,j6⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·linarith only[y6,y2,y4,y5,o6,o8,o5,ezr,q6,q5,j2,f0,q0,q1]
    ·rcases step53 k (-1) with q2|q2
     ·linarith only[y6,y4,y5,o0,o8,o5,re,ezr,q6,q5,j2,f0,q1,q2]
     ·rcases h.vCases with q4|⟨q4,j4,f5,f7,g2,g4⟩
      ·linarith only[y6,y2,o0,o6,o5,uk,ezr,erz,q5,j2,f0,q1,q2,q4]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
       exfalso;linarith only[q0,g2]
   ·rcases step53 k (-1) with q1|q1
    ·linarith only[y6,y4,y5,o0,o8,o5,g7,un,ezr,q6,q5,j2,f0,q1]
    ·rcases h.vCases with q2|⟨q2,j3,f2,f4,g3,g5⟩
     ·linarith only[y6,y2,y9,o0,o6,o5,ut,erz,q5,j2,f0,q0,q1,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith only[y6,y9,o6,o5,g7,q6,q5,j2,f0,q7,q2,j3,g5,ve,vr]
   ·linarith only[y6,y2,y5,o6,o8,o5,g7,un,ezr,q6,q5,j2,f0,q7,j0]
   ·linarith only[y6,y2,y5,o6,o8,o5,g7,un,ezr,q6,q5,j2,f0,q7,j0]
   ·linarith only[y6,y2,y5,o6,o8,o5,g7,un,ezr,q6,q5,j2,f0,q7,j0]
   ·linarith only[y6,y2,y5,o6,o8,o5,g7,un,ezr,q6,q5,j2,f0,q7,j0]
   ·linarith only[y6,y2,y5,o6,o8,o5,g7,un,ezr,q6,q5,j2,f0,q7,j0]
  ·linarith only[y6,y2,o0,o6,o8,un,ut,ez,ezr,q6,q5,j2,f0,g6]
  ·linarith only[y6,y8,o2,y2,o6,o5,un,ut,ez,ezr,erz,hz.hw,q6,q5]
  ·linarith only[y6,y8,o2,y2,o6,un,ut,ez,ezr,erz,hz.hw,q6,q5,j2]
  ·linarith only[y6,y8,o2,y2,y4,o0,o6,o5,ut,ez,ezr,erz,q6,q5]
  ·linarith only[y6,y8,y2,o6,o5,ut,uv,uk,ez,kz,kwz,q6,q5,j2]
  ·linarith only[y6,y8,o2,y2,o6,ut,uv,uk,ez,kz,kwz,q6,q5,j2]
  ·rcases h.vCases with q0|⟨q0,q7,j0,j6,g1,f3⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with q1|q1
    ·exfalso;linarith only[y4,ez,kwz,q6,q1]
    ·rcases splitMultiple53 hb0 (by decide) (-3) with q2|q2
     ·linarith only[y6,y8,o2,y5,o6,o8,o5,ut,uk,ez,kwz,q5,q0,q2]
     ·rcases h.uCases with q4|⟨q4,j4,f5,f7,g2⟩
      ·rcases h.zeros60 with ⟨q9,j8⟩|⟨q9,j8⟩|⟨q9,j8,f1,f8⟩|⟨q9,j8,f1,f8⟩|⟨q9,j8,f1,f8⟩|⟨q9,j8,f1,f8⟩|⟨q9,j8,f1,f8⟩
       ·rcases splitGap53 h.modT (by decide) (0) with j5|j5
        ·exfalso;linarith only[q4,q9,j5]
        ·rcases step53 k (-1) with f6|f6
         ·linarith only[y6,y8,o2,y2,y4,y5,o8,o5,q5,q1,q2,q4,j5,f6]
         ·linarith only[y6,y8,o2,y9,o6,o8,o5,q6,q5,q0,q1,q4,j5,f6]
       ·rcases step53 k (-1) with j5|j5
        ·linarith only[y6,y8,o2,y2,y4,y5,o8,o5,g7,q5,q1,q2,q4,j5]
        ·linarith only[y6,y8,o2,y9,o6,o8,o5,g7,q6,q5,q0,q1,q4,j5]
       ·linarith only[y6,y8,o2,y3,o6,o8,o5,g7,ez,q6,q5,q0,q4,j8,f1]
       ·linarith only[y6,y8,o2,y3,o6,o8,o5,g7,ez,q6,q5,q0,q4,j8,f1]
       ·linarith only[y6,y8,o2,y3,o6,o8,o5,g7,ez,q6,q5,q0,q4,j8,f1]
       ·linarith only[y6,y8,o2,y3,o6,o8,o5,g7,ez,q6,q5,q0,q4,j8,f1]
       ·linarith only[y6,y8,o2,y3,o6,o8,o5,g7,ez,q6,q5,q0,q4,j8,f1]
      ·linarith only[y6,y8,o2,y5,o6,o5,uk,ez,q6,q5,q0,q1,q4,j4]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    rcases h.neg hz with q1|⟨q1,q8⟩
    ·linarith only[y6,y8,o2,y9,o6,o5,g7,q6,q5,q0,j6,f3,ve,q1]
    ·rcases splitGap53 h.q.hp (by decide) (8) with q2|q2
     ·exfalso;linarith only[q6,q0,ve,q8,q2]
     ·linarith only[y6,y8,o2,y2,y5,o6,o5,g7,kz,q5,q0,f3,q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.q.he.2;have y5:=h.q.hv.2;have y8:=h.q.hL;have o2:=h.q.hX;have o5:=h.cz;have o6:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q6,q5⟩|⟨q6,q5,j2⟩|⟨q6,q5,j2⟩|⟨q6,q5⟩
  ·rcases hf with q0|q0
   ·linarith only[y8,o2,y3,h.q.hi,y5,o6,h.so,o5,un,ut,uk,cm,hg,q5,q0]
   ·linarith only[y8,o2,y3,h.q.hi,y5,o6,h.so,o5,un,ut,av,cm,hg,q6,q5,q0]
  ·rcases hf with q0|q0
   ·linarith only[y8,o2,y3,y5,h.b0,o6,h.so,o5,ut,uv,cm,hg,q5,j2,q0]
   ·linarith only[y8,o2,y3,y5,o6,h.so,o5,un,ut,uv,av,cm,hg,q5,j2,q0]
  ·rcases hf with q0|q0
   ·linarith only[o2,y3,y5,h.b0,o6,h.so,o5,ut,uv,cm,hg,q6,q5,j2,q0]
   ·rcases step53 r (33) with q1|q1
    ·rcases h.vCases with q2|⟨q2,j3,f2,f4,g3,g5⟩
     ·linarith only[o2,h.q.ha,o6,o5,ut,av,cm,ie,ef,her,hw,q6,q5,j2,q0,q2]
     ·exfalso;linarith only[hg,q6,q0,q1,j3,f4]
    ·linarith only[o2,y3,h.q.hi,y5,o6,h.so,o5,un,ut,av,cm,q6,q5,j2,q0,q1]
  ·linarith only[y8,o2,y3,h.q.hi,y5,o6,o5,ut,uv,cm,ef,gr,hw,q6,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.q.he.2;have y6:=h.q.hc;have o5:=h.cz;have o6:=h.bi;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q3|q3
  ·specialize eqn q3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,o6,o8,o5,un,ut,uv,av,hg,ie,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[y6,y3,o6,o8,o5,un,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,o6,o8,o5,un,ut,uv,av,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[y6,y3,o6,o8,o5,un,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,o6,o8,o5,un,ut,uv,av,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[y6,y3,o6,o8,o5,un,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q7,j0,j6,g1,f3⟩
    ·linarith only[y6,o6,o8,o5,re,ut,uk,ie,hk,hs,q3,wax0,wax1,wax2,q0]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exfalso;linarith only[y3,vr,q1]
     ·linarith only[y6,h.q.hi,o6,o8,o5,h.pay.pole.1,ie,hk,q3,wax0,wax1,wax2,q0,f3,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[y3,h.q.hv.2,h.b0,o6,o8,o5,un,ut,av,cm,hk,hL,hX,lmu,q3,y,q0]
   ·linarith only[y3,h.q.hv.2,o6,o8,o5,ut,uv,ue,cm,hk,rv,lmu,xmu,q3,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y3:=h.q.he.2;have y4:=h.q.hv.1;have y5:=h.q.hv.2;have y6:=h.q.hc;have y8:=h.q.hL;have y9:=h.q.hi;have o1:=h.q.ha;have o2:=h.q.hX;have o5:=h.cz;have o6:=h.bi;have o7:=h.b0;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q3|⟨q3,j1⟩|⟨q3,j1⟩|⟨q3,j1⟩
  ·specialize one q3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[y4,y5,o1,o7,o8,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[y4,y5,o1,o7,o8,hg,hw,high.eq,wax0]
   ·linarith only[y6,o2,y4,y5,o8,o5,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[y6,y8,o2,y3,y5,o7,o6,o8,o5,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[y6,y3,y5,o7,o6,o8,o5,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (11) with q0|q0
    ·rcases h.vCases with q1|⟨q1,q8,j9,j7,f9,g0⟩
     ·rcases h.uCases with q2|⟨q2,j3,f2,f4,g3⟩
      ·rcases step53 r (22) with q4|q4
       ·linarith only[y6,y8,y4,y5,o1,o5,g7,hg,ie,la,high.eq,wax0,wax1,wax2,q2,q4]
       ·rcases h.highCash64 high with ⟨q9,j8⟩|q9|⟨q9,j8,f1,f8⟩|⟨q9,j8,f1,f8⟩
        ·rcases splitGap53 h.modT (by decide) (0) with j5|j5
         ·exfalso;linarith only[q2,q9,j5]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f6|f6
          ·linarith only[y6,y8,y3,y9,o6,o5,ay,high.eq,q3,wax0,wax1,wax2,q1,q2,q4,j5,f6]
          ·linarith only[y6,y8,y3,y4,y5,o8,o5,ya,hg,high.eq,wax0,wax1,wax2,q0,q2,j5,f6]
        ·linarith only[y6,y8,y3,y9,o6,o5,g7,high.eq,q3,wax0,wax1,wax2,q1,q2,q4,q9]
        ·linarith only[y6,y8,y3,y4,y5,o8,o5,g7,hg,high.eq,wax0,wax1,wax2,q0,q2,j8]
        ·exfalso;linarith only[y3,y4,o7,o8,hg,high.eq,wax0,q0,f1]
      ·exfalso;linarith only[y3,y4,y5,o7,o8,hg,high.eq,wax0,q0,f2]
     ·exfalso;linarith only[y3,hg,high.eq,wax0,q0,q8,j7]
    ·linarith only[y6,y8,y9,o6,o8,o5,un,ut,uv,ie,q3,wax0,wax1,wax2,q0]
   ·linarith only[y6,o2,y3,y5,o7,o6,o5,ut,uv,high.w2,high.w5,q3,wax0,wax1,wax2]
   ·rcases se q3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q0|⟨q0,q7,j0,j6,g1,f3⟩
     ·linarith only[y6,y8,o2,y5,o6,o5,ut,av,ie,lm,high.eq,high.w2,q3,wax0,wax1,q0]
     ·linarith only[y6,y8,o2,y3,y5,o6,o5,g7,high.eq,high.w2,q3,wax0,wax1,q0,q7,f3]
    ·linarith only[y6,y8,o2,y3,y5,o7,o6,o5,ut,uv,high.w2,high.w5,q3,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q0|⟨q0,q7,j0,j6,g1,f3⟩
   ·rcases h.uCases with q1|⟨q1,q8,j9,j7,f9⟩
    ·rcases hb2 q3 with q2|⟨q2,j3⟩|q2
     ·linarith only[y8,o2,y5,o6,o8,o5,g7,ie,la,high.eq,q3,j1,y,q0,q1,q2]
     ·linarith only[o2,y5,o6,o8,o5,g7,ie,la,high.eq,q3,j1,y,q0,q1,q2,j3]
     ·linarith only[y8,o2,y3,y5,o6,o5,g7,lm,high.eq,high.w2,q3,j1,y,q0,q1,q2]
    ·rcases hb2 q3 with q2|⟨q2,j3⟩|q2
     ·linarith only[y8,o2,y3,y5,o6,o8,o5,um,high.eq,q3,j1,y,q0,q8,j9,q2]
     ·linarith only[o2,y3,y5,o6,o8,o5,um,high.eq,q3,j1,y,q0,q8,j9,q2,j3]
     ·linarith only[y8,o2,y5,o6,o5,um,ie,lm,high.eq,q3,j1,y,q0,q8,j9,q2]
   ·rcases hb2 q3 with q1|⟨q1,q8⟩|q1
    ·linarith only[y8,o2,y3,y5,o6,o8,o5,g7,high.eq,q3,j1,y,q0,q7,f3,q1]
    ·linarith only[o2,y3,y5,o6,o8,o5,g7,high.eq,q3,j1,y,q0,q7,f3,q1,q8]
    ·linarith only[y8,o2,y3,y5,o6,o5,g7,high.eq,high.w2,q3,j1,y,q0,q7,f3,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q3 with q0|⟨q0,q7,j0⟩|q0
   ·linarith only[y8,o2,y3,y5,o7,o6,o8,o5,ut,av,la,high.eq,q3,j1,y,q0]
   ·rcases h.vCases with q1|⟨q1,q8,j9,j7,f9,g0⟩
    ·rcases h.uCases with q2|⟨q2,j3,f2,f4,g3⟩
     ·rcases h.mains60 high with ⟨q4,j4⟩|⟨q4,j4,f5,f7⟩|⟨q4,j4,f5,f7⟩|⟨q4,j4,f5,f7,g2⟩|⟨q4,j4,f5,f7,g2⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q9|q9
       ·exfalso;linarith only[q2,q4,q9]
       ·rcases splitGap53 h.q.hp (by decide) (31) with j5|j5
        ·exfalso;linarith only[y3,y4,y5,o1,lm,q3,j5]
        ·linarith only[h.q.he.1,o6,o8,o5,ie,q3,j1,y,q0,q7,j0,q1,q2,q9,j5]
      ·rcases splitGap53 h.q.hp (by decide) (31) with q9|q9
       ·exfalso;linarith only[y3,y4,y5,o1,lm,q3,q9]
       ·linarith only[h.q.he.1,o6,o8,o5,g7,ie,q3,j1,y,q0,q7,j0,q1,q2,q9]
      ·rcases step53 b (0) with q9|q9
       ·linarith only[y9,o5,g7,lm,la,high.eq,q3,j1,y,q0,q7,j0,q1,q2,j4,q9]
       ·exfalso;linarith only[y3,o6,q1,j4,q9]
      ·linarith only[y4,y5,o6,o8,o5,g7,ie,high.eq,q3,j1,y,q0,q7,j0,q2,j4]
      ·linarith only[y4,y5,o6,o8,o5,g7,ie,high.eq,q3,j1,y,q0,q7,j0,q2,j4]
     ·linarith only[y3,y5,o6,o8,o5,um,high.eq,q3,j1,y,q0,q7,j0,q1,j3,f2]
    ·rcases splitGap53 h.q.hp (by decide) (32) with q2|q2
     ·exfalso;linarith only[y3,y5,high.eq,high.w2,q3,q1,q8,q2]
     ·linarith only[y9,o6,o5,g7,ie,high.eq,q3,j1,y,q0,q7,j0,q1,q8,g0,q2]
   ·linarith only[y8,o2,y3,y5,o7,o6,o5,ut,uv,high.w2,high.w5,q3,j1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,o2,y3,y5,o6,o8,o5,ut,av,lm,la,high.eq,high.w2,q3,j1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71ScoreCaseP32x60x824

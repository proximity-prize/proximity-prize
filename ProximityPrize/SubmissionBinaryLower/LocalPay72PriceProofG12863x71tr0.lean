import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay72PriceProofG12863x71tr0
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
theorem pay72PriceProofG12863x71tr0:Rules53 .g 128 ⟨9583045568,9790651988,-9398112841,2049180654,5627023514,-7676203768,-1518308598,0,221065909,9398115961,139567346,40000000200,-3035199143,10,297019635,67925553,182593794⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g3:=h.pay.pole.1;have g7:=h.q.he.1;have g8:=h.q.he.2;have g9:=h.q.hv.1;have y0:=h.q.hv.2;have y1:=h.q.hc;have y2:=h.q.hL;have y3:=h.q.hi;have y4:=h.q.hr;have y6:=h.q.hX;have y9:=h.limit;have o0:=h.cz;have o2:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q4,q5,j5,f2⟩|⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5⟩
  ·linarith only[y1,y3,o2,o0,h.pay.pos,g3,un,ue,ezr,erz,kwz,q4,q5,j5,f2]
  ·rcases h.zeros60 with ⟨q0,q3⟩|⟨q0,q3⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩
   ·linarith only[y1,y2,y6,g7,g9,y0,y4,o2,o0,av,ezr,erz,q4,q5,q0,q3]
   ·linarith only[y1,y2,y6,y3,o2,o0,y9,g3,ut,uv,rb,ez,ezr,q4,q5,q3]
   ·linarith only[y1,y2,y6,g7,y3,g9,y4,o2,o0,y9,g3,ut,erz,q4,q5,q6]
   ·rcases h.zero66 with q2|q2|q2|q2
    ·exfalso;linarith only[q0,q2]
    ·exfalso;linarith only[q3,q2]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q3,q1]
     ·linarith only[y1,y2,y6,g7,y3,y4,o2,o0,y9,g3,ut,erz,hz.hw,q4,q5,q1]
     ·linarith only[y1,y2,y6,y3,g9,y4,o2,o0,y9,g3,ut,erz,q4,q5,q2,j3]
     ·linarith only[y1,y2,y6,y3,g9,y4,o2,o0,g3,ut,erz,q4,q5,q6,q2,q1]
     ·linarith only[y1,y2,y6,y3,g9,y4,o2,o0,y9,g3,ut,erz,q4,q5,q2,q1]
     ·linarith only[y1,y2,y6,g7,y3,g9,y4,o2,o0,y9,g3,ut,erz,q4,q5,q1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q3,q1]
     ·linarith only[y1,y2,y6,g7,y3,g9,y4,o2,o0,g3,ut,erz,q4,q5,q2,q1]
     ·linarith only[y1,y2,y6,y3,g9,y4,o2,o0,g3,ut,ue,erz,q4,q5,q2,j3]
     ·linarith only[y1,y2,y6,y3,g9,y4,h.q.ha,o2,o0,g3,ut,erz,q4,q5,q6,q1]
     ·linarith only[y1,y2,y6,y3,g9,y4,o2,o0,g3,ut,ue,erz,q4,q5,q2,q1]
     ·linarith only[y1,y2,y6,g7,y3,g9,y4,o2,o0,g3,ut,erz,q4,q5,q2,q1]
   ·linarith only[y1,y2,y6,g9,h.q.ha,o2,o0,g3,re,ut,ue,erz,q4,q5,q8,q6]
   ·rcases h.noGPay with q2|⟨q2,q9⟩|q2
    ·exfalso;linarith only[g7,g9,y0,o2,h.so,az,hz.hw,q4,q2]
    ·exfalso;linarith only[q0,q2]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q3,q1]
     ·linarith only[y1,y2,y6,g7,y3,o2,o0,y9,g3,ut,ezr,erz,hz.hw,q4,q5,q1]
     ·linarith only[y1,y2,y6,y3,g9,y4,o2,o0,y9,g3,re,ut,erz,q4,q5,j3]
     ·linarith only[y1,y2,y6,g7,y3,g9,y4,o2,o0,g3,ut,erz,q4,q5,q6,q1]
     ·linarith only[y1,y2,y6,y3,g9,y4,o2,o0,y9,g3,ut,ue,erz,q4,q5,q1]
     ·linarith only[y1,y2,y6,g7,y3,g9,y4,o2,o0,y9,g3,ut,erz,q4,q5,q1]
   ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
    ·exfalso;linarith only[q0,q2]
    ·exfalso;linarith only[q3,q2]
    ·linarith only[y1,y2,y6,g7,y3,o2,o0,y9,g3,ut,ezr,erz,hz.hw,q4,q5,q2]
    ·linarith only[y1,y2,y6,y3,g9,y4,o2,o0,y9,g3,ut,ue,erz,q4,q5,q9]
    ·linarith only[y1,y2,y6,g7,y3,g9,y4,o2,o0,g3,ut,erz,q4,q5,q6,q2]
    ·linarith only[y1,y2,y6,y3,g9,y4,o2,o0,y9,g3,ut,ue,erz,q4,q5,q2]
    ·linarith only[y1,y2,y6,g7,y3,g9,y4,o2,o0,y9,g3,ut,erz,q4,q5,q2]
  ·rcases h.zeros60 with ⟨q0,q3⟩|⟨q0,q3⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩
   ·linarith only[y1,y2,y6,g7,g9,y0,y4,o2,o0,av,ezr,erz,q4,q5,q0,q3]
   ·linarith only[y1,y2,y6,y3,o2,o0,y9,g3,ut,uv,rb,ez,ezr,q4,q5,q3]
   ·linarith only[y1,y2,y6,g7,y3,g9,y4,o2,o0,y9,g3,ut,erz,q4,q5,q6]
   ·linarith only[y1,y2,y6,g8,y3,g9,o2,o0,y9,g3,un,ezr,erz,q4,q5,q6]
   ·linarith only[y1,y2,y6,g9,h.q.ha,o2,o0,g3,re,ut,ue,erz,q4,q5,q8,q6]
   ·linarith only[y1,y2,y6,g8,y3,o2,o0,y9,g3,un,rb,ez,ezr,q4,q5,q6]
   ·linarith only[y1,y2,y6,g8,y3,o2,o0,y9,g3,un,ez,ezr,erz,q4,q5,q6]
  ·linarith only[y1,y2,y6,g9,y0,y4,o2,o0,g3,ut,rb,ez,erz,q4,q5]
  ·linarith only[y1,y2,y6,g8,y3,o2,o0,h.pay.pos,g3,ut,ez,kz,kwz,q4,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g3:=h.pay.pole.1;have g5:=h.pay.floor;have g6:=h.pay.pos;have g8:=h.q.he.2;have y0:=h.q.hv.2;have y2:=h.q.hL;have y3:=h.q.hi;have y6:=h.q.hX;have o0:=h.cz;have o2:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5,j5⟩|⟨q4,q5,j5⟩|⟨q4,q5⟩
  ·rcases hf with q0|q0
   ·rcases splitGap53 h.q.hp (by decide) (127) with q2|q2
    ·linarith only[y2,y6,g8,h.q.ha,h.q.hK,o2,o0,g3,g5,ut,cm,hg,ie,lf,q5,q0,q2]
    ·rcases h.bucket hg with q1|⟨q1,j3⟩|⟨q1,j3⟩|⟨q1,j3⟩
     ·rcases splitMultiple53 hb0 (by decide) (-49) with j1|j1
      ·linarith only[h.q.hc,y2,y6,y0,h.q.hK,o2,o0,g3,un,uv,ie,lf,q5,q2,q1,j1]
      ·linarith only[h.q.hc,y2,y6,y3,h.q.hK,o2,o0,g3,g5,un,uv,av,ie,q5,q2,q1,j1]
     ·linarith only[y2,y6,g8,y3,h.q.hK,o2,o0,g3,g5,ut,av,ie,lf,q5,q0,q1,j3]
     ·linarith only[y2,y6,y0,h.q.hK,o2,o0,g3,g5,un,uv,av,ie,lf,q5,q0,q1,j3]
     ·linarith only[y2,y6,g8,y3,h.q.hK,o2,o0,g3,g5,ut,av,ie,lf,q5,q0,q1,j3]
   ·linarith only[y2,y6,h.q.he.1,y3,h.q.ha,o2,h.so,o0,g6,g3,ut,cm,hg,ie,q4,q5,q0]
  ·rcases hf with q0|q0
   ·linarith only[y2,y6,g8,y3,o2,h.so,o0,g6,g3,ut,cm,hg,ie,q4,q5,q0]
   ·linarith only[y2,y6,h.q.he.1,y3,h.q.ha,o2,h.so,o0,g6,g3,ut,av,cm,hg,q4,q5,q0]
  ·linarith only[y2,y6,y3,y0,o2,h.so,o0,g6,g3,ut,cm,ie,gr,her,q4,j5]
  ·linarith only[y2,y6,y3,y0,o2,o0,g3,g5,ut,av,cm,ie,gr,her,hw,q4,j5]
  ·linarith only[y2,y6,y3,y0,o2,o0,g3,g5,ut,av,cm,ie,gr,her,hw,q4,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g3:=h.pay.pole.1;have g6:=h.pay.pos;have g7:=h.q.he.1;have y1:=h.q.hc;have y3:=h.q.hi;have o0:=h.cz;have o2:=h.b0;have o3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[y1,g7,y3,h.q.ha,o2,o3,o0,g6,g3,ut,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[y1,y3,h.q.hv.2,o2,o3,o0,g6,g3,ut,hg,ie,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[y1,g7,y3,h.q.hv.1,h.q.ha,o2,o3,o0,g6,g3,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[y1,y3,h.q.hv.2,o2,o3,o0,g6,g3,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[y1,g7,y3,h.q.ha,o2,o3,o0,g6,g3,ut,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[y1,y3,h.q.hv.2,o2,o3,o0,g6,g3,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith only[y1,y3,o2,o3,o0,g6,g3,un,ur,ue,ie,hs,q7,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[g7,y3,h.q.ha,o2,o3,o0,g6,g3,ut,av,cm,hs,hL,hX,lmu,q7,y,q0]
   ·linarith only[g7,y3,h.q.hs,o2,o3,o0,g6,g3,ut,cm,hk,rv,lmu,xmu,q7,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g3:=h.pay.pole.1;have g6:=h.pay.pos;have g7:=h.q.he.1;have g8:=h.q.he.2;have g9:=h.q.hv.1;have y0:=h.q.hv.2;have y1:=h.q.hc;have y2:=h.q.hL;have y3:=h.q.hi;have y5:=h.q.ha;have y6:=h.q.hX;have o0:=h.cz;have o2:=h.b0;have o3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,j0⟩|⟨q7,j0⟩|⟨q7,j0⟩
  ·specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[g9,y0,y5,o2,o3,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[g9,y0,y5,o2,o3,hg,hw,high.eq,wax0]
   ·linarith only[y1,y6,g9,y5,o2,o3,o0,g6,g3,ut,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (57) with q0|q0
    ·rcases step53 k (69) with q2|q2
     ·exfalso;linarith only[g9,y0,y5,o2,o3,hg,high.eq,wax0,q2]
     ·rcases step53 i (0) with q1|q1
      ·exfalso;linarith only[g8,g9,y5,o2,hg,la,high.eq,wax0,q0,q1]
      ·linarith only[y1,y2,y6,y0,y5,o2,o0,g6,un,ut,hg,ie,high.eq,wax0,wax1,q2,q1]
    ·rcases h.highCash64 high with ⟨q2,q9⟩|q2|⟨q2,q9,j4,j2⟩|⟨q2,q9,j4,j2⟩
     ·linarith only[y1,y2,y6,g7,y3,o2,o3,o0,g6,av,ie,high.eq,q7,wax0,wax1,q0,q2]
     ·linarith only[y1,y2,y6,g7,y3,o2,o0,g6,g3,ut,ie,high.eq,q7,wax0,wax1,q0,q2]
     ·linarith only[y1,y2,y6,g7,y3,o2,o3,o0,g6,g3,ut,hg,ie,high.eq,wax0,wax1,q9]
     ·exfalso;linarith only[g8,g9,y0,o2,o3,hg,hw,high.eq,wax0,j4]
   ·linarith only[y1,g7,y3,y5,o2,o3,o0,g6,g3,ut,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with q0|q0
    ·linarith only[y1,y2,g9,y5,o2,o0,g6,g3,ut,hg,ie,la,high.eq,wax0,wax1,wax2,q0]
    ·rcases h.vCases with q2|⟨q2,q9,j4,j2,j8,f0⟩
     ·rcases step53 a (0) with q1|q1
      ·linarith only[y1,y2,g7,y3,o2,o0,g6,g3,av,high.eq,q7,wax0,wax1,wax2,q0,q2,q1]
      ·rcases step53 k (83) with j1|j1
       ·linarith only[y1,y2,g9,o2,o3,o0,g6,un,ut,hg,ie,high.eq,wax1,wax2,q0,q1,j1]
       ·linarith only[y1,y2,g7,y3,o2,o0,g6,g3,ut,hg,high.eq,wax0,wax1,wax2,q2,q1,j1]
     ·linarith only[y1,y2,y3,o2,o3,o0,g6,g3,hg,ie,high.eq,wax0,wax1,wax2,q2,q9,f0]
   ·rcases h.mains60 high with ⟨q0,q3⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6,j7⟩|⟨q0,q3,q8,q6,j7⟩
    ·linarith only[y1,y6,g7,y3,o2,o0,av,ie,lm,high.eq,high.w2,q7,wax0,wax1,wax2,q0,q3]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
     ·rcases step53 p (373) with q1|q1
      ·exfalso;linarith only[g8,g9,y0,high.eq,q7,wax0,q3,q6,q2,q1]
      ·linarith only[y1,y6,g8,g9,y5,o2,o0,g3,ut,hg,lm,high.w2,wax0,wax1,wax2,q2,q1]
     ·rcases h.vCases with q1|⟨q1,j3,f3,f4,f5,f1⟩
      ·rcases step53 p (399) with j1|j1
       ·linarith only[y1,y6,o2,o0,g3,ut,ie,high.eq,q7,wax0,wax1,wax2,q3,q6,q2,q1,j1]
       ·linarith only[y1,y6,g7,y3,o2,o0,g3,ut,high.eq,q7,wax0,wax1,wax2,q3,q2,q1,j1]
      ·linarith only[y1,y6,y3,o2,o0,g3,ie,high.eq,q7,wax0,wax1,wax2,q6,q2,q1,j3,f1]
    ·rcases h.vCases with q2|⟨q2,q9,j4,j2,j8,f0⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with q1|q1
      ·exfalso;linarith only[g8,y5,hg,lm,q3,q2,q1]
      ·linarith only[y1,y6,y3,o2,o0,g3,ut,lm,high.eq,q7,wax0,wax1,wax2,q3,q6,q2,q1]
     ·exfalso;linarith only[g8,y3,high.w2,q8,q2,q9]
    ·linarith only[y1,y6,g7,g9,o2,o0,g3,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q3,q6]
    ·linarith only[y1,y6,g7,g9,o2,o0,g3,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q3,q6]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q3⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6,j7⟩|⟨q0,q3,q8,q6,j7⟩
     ·linarith only[y1,y2,y6,g7,y3,o2,o0,av,ie,lm,high.eq,high.w2,q7,wax0,y7,q0,q3]
     ·linarith only[y1,y2,y6,g7,y3,g9,o2,o0,g3,ut,high.eq,high.w2,q7,wax0,y7,q3,q6]
     ·linarith only[y1,y2,y6,y3,o2,o0,g3,ut,ie,lm,high.w2,high.w5,q7,wax0,y7,q3,q6]
     ·linarith only[y1,y2,y6,g7,g9,o2,o0,g3,ut,ie,lm,high.eq,q7,wax0,y7,q3,q6]
     ·linarith only[y1,y2,y6,g7,g9,o2,o0,g3,ut,ie,lm,high.eq,q7,wax0,y7,q3,q6]
    ·rcases h.mains60 high with ⟨q0,q3⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6,j7⟩|⟨q0,q3,q8,q6,j7⟩
     ·linarith only[y1,y2,y6,g7,y3,o2,o0,av,ie,lm,high.eq,high.w2,q7,wax1,ge8,q0,q3]
     ·linarith only[y1,y2,y6,g7,y3,g9,o2,o0,g3,ut,high.eq,high.w2,q7,wax1,ge8,q3,q6]
     ·linarith only[y1,y2,y6,y3,o2,o0,g3,ut,ie,lm,high.w2,high.w5,q7,wax1,ge8,q3,q6]
     ·linarith only[y1,y2,y6,g7,g9,o2,o0,g3,ut,ie,lm,high.eq,q7,wax1,ge8,q3,q6]
     ·linarith only[y1,y2,y6,g7,g9,o2,o0,g3,ut,ie,lm,high.eq,q7,wax1,ge8,q3,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q7 with q0|⟨q0,q3⟩|q0
   ·linarith only[y2,y6,g7,y3,y5,o2,o0,g6,g3,ut,av,la,high.eq,q7,j0,y,q0]
   ·linarith only[y6,g7,y3,y5,o2,o3,o0,g6,g3,ut,av,high.eq,q7,j0,y,q0,q3]
   ·rcases h.mains60 high with ⟨q2,q9⟩|⟨q2,q9,j4,j2⟩|⟨q2,q9,j4,j2⟩|⟨q2,q9,j4,j2,j8⟩|⟨q2,q9,j4,j2,j8⟩
    ·linarith only[y2,y6,g7,y3,o2,o0,av,ie,lm,high.eq,high.w2,q7,j0,y,q0,q2,q9]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
     ·rcases step53 r (170) with j1|j1
      ·exfalso;linarith only[g9,y0,y5,lm,high.eq,q7,q9,j1]
      ·rcases h.vCases with j6|⟨j6,f8,f9,g0,g1,g2⟩
       ·linarith only[y2,y6,y5,o2,o0,g3,ut,high.eq,q7,j0,y,q0,j4,j2,q1,j1,j6]
       ·exfalso;linarith only[g8,y0,high.eq,high.w2,q7,q1,j6,f8]
     ·linarith only[y2,y6,y3,o2,o0,g3,ut,ie,high.eq,q7,j0,y,q0,q9,j4,j2,q1]
    ·rcases h.vCases with q1|⟨q1,j3,f3,f4,f5,f1⟩
     ·rcases step53 k (181) with j1|j1
      ·exfalso;linarith only[g8,lm,high.eq,q7,q0,q9,q1,j1]
      ·rcases step53 e (0) with j6|j6
       ·exfalso;linarith only[y3,q9,q1,j6]
       ·rcases step53 p (192) with f6|f6
        ·rcases step53 w (341) with j9|j9
         ·exfalso;linarith only[g8,high.eq,q7,q0,j4,j2,q1,j1,f6,j9]
         ·linarith only[y2,y6,y3,o2,o0,g3,ut,lm,high.eq,q7,j0,y,j2,q1,j1,j6,j9]
        ·rcases step53 r (170) with j9|j9
         ·exfalso;linarith only[g8,y5,lm,high.eq,high.w2,q7,q9,j9]
         ·rcases step53 w (341) with f7|f7
          ·linarith only[y2,y6,g8,y3,o2,o0,g3,ut,high.eq,q7,j0,y,j2,q1,j1,j9,f7]
          ·linarith only[y2,y6,y3,o2,o0,g3,ut,lm,high.eq,q7,j0,y,q1,j1,j6,f6,f7]
     ·exfalso;linarith only[g8,y3,high.w2,j4,q1,j3]
    ·linarith only[y2,y6,g7,g9,o2,o0,g3,ut,ie,lm,high.eq,q7,j0,y,q0,q9,j2]
    ·linarith only[y2,y6,g7,g9,o2,o0,g3,ut,ie,lm,high.eq,q7,j0,y,q0,q9,j2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q7 with q0|⟨q0,q3,q8⟩|q0
   ·linarith only[y2,y6,g7,y3,y5,o2,o3,o0,g6,g3,ut,av,high.eq,q7,j0,y,q0]
   ·linarith only[g7,y3,y5,o2,o3,o0,g6,g3,ut,lm,high.w2,q7,j0,y,q0,q3,q8]
   ·linarith only[y2,y6,g7,y3,g9,o2,o0,g3,h.pay.floor,ut,lm,high.eq,high.w2,q7,j0,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y2,y6,g7,y3,g9,y5,o2,o0,g6,g3,ut,la,high.eq,high.w2,q7,j0,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG12863x71tr0
section ProofsLocalPay72PriceProofG12863x74tnegr0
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
theorem pay72PriceProofG12863x74tnegr0:Rules53 .g 128 ⟨10000003000,9790651988,-9398112841,1964030348,5712173820,-7676203768,-1489865254,0,222417408,8095409536,139567346,9787358152,-3068930220,2527148601,293990046,9972283,207005932⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g3:=h.pay.pole.1;have g7:=h.q.he.1;have g8:=h.q.he.2;have g9:=h.q.hv.1;have y0:=h.q.hv.2;have y1:=h.q.hc;have y2:=h.q.hL;have y3:=h.q.hi;have y4:=h.q.hr;have y5:=h.q.ha;have y6:=h.q.hX;have y9:=h.limit;have o0:=h.cz;have o1:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q4,q5,j5,f2⟩|⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5⟩
  ·linarith only[y1,y3,h.q.hs,o1,o0,h.pay.pos,g3,un,ue,ezr,erz,q4,q5,j5,f2]
  ·rcases h.zeros60 with ⟨q0,q3⟩|⟨q0,q3⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩
   ·linarith only[y1,y2,y6,g7,g9,y0,y4,y5,o1,o0,ezr,erz,q4,q5,q0,q3]
   ·linarith only[y1,y2,y6,y3,o1,o0,y9,g3,ut,uv,rb,ez,ezr,q4,q5,q3]
   ·linarith only[y1,y2,y6,g7,y3,g9,y4,o1,o0,y9,g3,ut,erz,q4,q5,q6]
   ·rcases h.zero66 with q2|q2|q2|q2
    ·exfalso;linarith only[q0,q2]
    ·exfalso;linarith only[q3,q2]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q3,q1]
     ·linarith only[y1,y2,y6,g7,y3,y4,o1,o0,y9,g3,ut,erz,hz.hw,q4,q5,q1]
     ·linarith only[y1,y2,y6,y3,g9,y4,o1,o0,y9,g3,ut,erz,q4,q5,q2,j3]
     ·linarith only[y1,y2,y6,y3,g9,y4,o1,o0,g3,ut,erz,q4,q5,q6,q2,q1]
     ·linarith only[y1,y2,y6,y3,g9,y4,o1,o0,y9,g3,ut,erz,q4,q5,q2,q1]
     ·linarith only[y1,y2,y6,y3,g9,y4,o1,o0,y9,g3,ut,erz,q4,q5,q2,q1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q3,q1]
     ·linarith only[y1,y2,y6,g7,y3,g9,y4,o1,o0,g3,ut,erz,q4,q5,q2,q1]
     ·linarith only[y1,y2,y6,y3,g9,y4,o1,o0,g3,ut,ue,erz,q4,q5,q2,j3]
     ·linarith only[y1,y2,y6,y3,g9,y4,y5,o1,o0,g3,ut,erz,q4,q5,q6,q1]
     ·linarith only[y1,y2,y6,y3,g9,y4,o1,o0,g3,ut,ue,erz,q4,q5,q2,q1]
     ·linarith only[y1,y2,y6,y3,g9,y4,o1,o0,g3,ut,ue,erz,q4,q5,q2,q1]
   ·linarith only[y1,y2,y6,g9,y5,o1,o0,g3,re,ut,ue,erz,q4,q5,q8,q6]
   ·rcases h.noGPay with q2|⟨q2,q9⟩|q2
    ·exfalso;linarith only[g7,g9,y0,h.b0,h.so,az,hz.hw,q4,q2]
    ·exfalso;linarith only[q0,q2]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j3⟩|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[q3,q1]
     ·linarith only[y1,y2,y6,g7,y3,g9,y4,o1,o0,y9,g3,ut,erz,q4,q5,q1]
     ·linarith only[y1,y2,y6,y3,g9,y4,o1,o0,y9,g3,ut,ue,erz,q4,q5,j3]
     ·linarith only[y1,y2,y6,g7,y3,g9,y4,o1,o0,g3,ut,erz,q4,q5,q6,q1]
     ·linarith only[y1,y2,y6,y3,g9,y4,o1,o0,y9,g3,ut,ue,erz,q4,q5,q1]
     ·linarith only[y1,y2,y6,y3,g9,y4,o1,o0,y9,g3,ut,ue,erz,q4,q5,q1]
   ·rcases h.zero67 with q2|q2|q2|⟨q2,q9⟩|q2|q2|q2
    ·exfalso;linarith only[q0,q2]
    ·exfalso;linarith only[q3,q2]
    ·linarith only[y1,y2,y6,g7,y3,g9,y4,o1,o0,y9,g3,ut,erz,q4,q5,q2]
    ·linarith only[y1,y2,y6,y3,g9,y4,o1,o0,y9,g3,ut,ue,erz,q4,q5,q9]
    ·linarith only[y1,y2,y6,g7,y3,g9,y4,o1,o0,g3,ut,erz,q4,q5,q6,q2]
    ·linarith only[y1,y2,y6,y3,g9,y4,o1,o0,y9,g3,ut,ue,erz,q4,q5,q2]
    ·linarith only[y1,y2,y6,y3,g9,y4,o1,o0,y9,g3,ut,ue,erz,q4,q5,q2]
  ·rcases h.zeros60 with ⟨q0,q3⟩|⟨q0,q3⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩
   ·linarith only[y1,y2,y6,g7,g9,y0,y4,y5,o1,o0,ezr,erz,q4,q5,q0,q3]
   ·linarith only[y1,y2,y6,y3,o1,o0,y9,g3,ut,uv,rb,ez,ezr,q4,q5,q3]
   ·linarith only[y1,y2,y6,g7,y3,g9,y4,o1,o0,y9,g3,ut,erz,q4,q5,q6]
   ·linarith only[y1,y2,y6,g8,y3,g9,o1,o0,y9,g3,un,ezr,erz,q4,q5,q6]
   ·linarith only[y1,y2,y6,g9,y5,o1,o0,g3,re,ut,ue,erz,q4,q5,q8,q6]
   ·linarith only[y1,y2,y6,g8,y3,o1,o0,y9,g3,un,rb,ez,ezr,q4,q5,q6]
   ·linarith only[y1,y2,y6,g8,y3,o1,o0,y9,g3,un,ez,ezr,erz,q4,q5,q6]
  ·rcases h.zeros60 with ⟨q0,q3⟩|⟨q0,q3⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩
   ·linarith only[y1,y2,y6,g7,g9,y0,y4,y5,o1,o0,ezr,erz,q4,q5,q0,q3]
   ·linarith only[y1,y2,y6,y3,o1,o0,y9,g3,ut,uv,rb,ez,ezr,q4,q5,q3]
   ·linarith only[y1,y2,y6,g7,y3,g9,y4,o1,o0,y9,g3,ut,erz,q4,q5,q6]
   ·linarith only[y1,y2,y6,g8,y3,g9,o1,o0,y9,g3,un,ezr,erz,q4,q5,q6]
   ·linarith only[y1,y2,y6,g9,y5,o1,o0,g3,re,ut,ue,erz,q4,q5,q8,q6]
   ·linarith only[y1,y2,y6,g8,y3,o1,o0,y9,g3,un,rb,ez,ezr,q4,q5,q6]
   ·linarith only[y1,y2,y6,g8,y3,o1,o0,y9,g3,un,ez,ezr,erz,q4,q5,q6]
  ·linarith only[y1,y2,y6,g8,y3,o1,o0,h.pay.pos,g3,ut,ez,kz,kwz,q4,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g3:=h.pay.pole.1;have g5:=h.pay.floor;have g6:=h.pay.pos;have y0:=h.q.hv.2;have y2:=h.q.hL;have y3:=h.q.hi;have y6:=h.q.hX;have o0:=h.cz;have o2:=h.b0;have o3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have kw72:0≤k+w:=by
   by_cases neg:k-r+w<0
   ·have f72:=cost.2.2 neg
    have aa:=h.q.ha;have ii:=h.q.hi;have lo:=h.q.hv;have kk:=h.q.hK
    clear * - f72 aa ii lo kk hg gr;omega
   ·clear * - neg gr hg;omega
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5,j5⟩|⟨q4,q5,j5⟩|⟨q4,q5⟩
  ·rcases hf with q0|q0
   ·linarith only[y2,y6,y3,y0,o2,o3,o0,g6,g3,ut,cm,hg,ie,kw72,q5,q0]
   ·linarith only[y2,y6,h.q.he.1,y3,h.q.ha,o2,o3,o0,g6,g3,ut,av,cm,hg,q4,q5,q0]
  ·rcases hf with q0|q0
   ·linarith only[y2,y6,y3,y0,o2,o3,o0,g6,g3,ut,cm,hg,ie,q4,q5,q0]
   ·rcases h.far1 hg more q4 with q2|q2
    ·rcases splitGap53 h.q.hp (by decide) (70) with q1|q1
     ·rcases step53 k (57) with j1|j1
      ·rcases step53 r (140) with j6|j6
       ·exfalso;linarith only[h.q.hv.1,y0,h.q.ha,o2,o3,hg,q4,q0,j6]
       ·linarith only[y2,h.q.hv.1,o2,o3,o0,g6,un,ut,yn,ya,cm,q4,q5,q0,q2,q1,j1,j6]
      ·linarith only[y2,h.q.he.2,y3,h.bi,o0,g6,g3,un,av,cm,hg,q4,q5,q0,q2,q1,j1]
     ·linarith only[y2,h.q.he.1,y3,h.q.ha,o2,o3,o0,g6,g3,av,cm,ie,q4,q5,q0,q2,q1]
    ·linarith only[y2,y6,h.q.he.1,y3,h.q.ha,o2,o3,o0,g6,g3,ut,av,cm,q4,q5,q0,q2]
  ·rcases id hp with q0|⟨q0,q3⟩|q0
   ·exfalso;linarith only[q4,q0]
   ·linarith only[y6,y3,y0,o2,o3,o0,g6,g3,ut,cm,ie,gr,her,q4,j5,q3]
   ·linarith only[y2,y6,y3,y0,h.bi,o0,g3,g5,ut,av,cm,ie,gr,her,hw,j5,q0]
  ·linarith only[y2,y6,y3,y0,h.bi,o0,g3,g5,ut,av,cm,ie,gr,her,hw,q4,j5]
  ·linarith only[y2,y6,y3,y0,h.bi,o0,g3,g5,ut,av,cm,ie,gr,her,hw,q4,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g3:=h.pay.pole.1;have g6:=h.pay.pos;have g7:=h.q.he.1;have y1:=h.q.hc;have y3:=h.q.hi;have o0:=h.cz;have o2:=h.b0;have o3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[y1,g7,y3,h.q.ha,o2,o3,o0,g6,g3,ut,av,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[y1,y3,h.q.hv.2,o2,o3,o0,g6,g3,ut,hg,ie,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[y1,g7,y3,h.q.hv.1,h.q.ha,o2,o3,o0,g6,g3,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[y1,y3,h.q.hv.2,o2,o3,o0,g6,g3,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[y1,g7,y3,h.q.ha,o2,o3,o0,g6,g3,ut,av,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[y1,y3,h.q.hv.2,o2,o3,o0,g6,g3,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith only[y1,g7,y3,h.q.hr,h.q.hs,h.bi,o0,g6,g3,ut,hs,rv,q7,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[g7,y3,h.q.hv.1,h.q.ha,o2,o3,o0,g6,g3,av,cm,hs,hL,hX,lmu,q7,y,q0]
   ·linarith only[g7,y3,h.q.hr,o2,o3,o0,g6,g3,ut,cm,hk,rv,lmu,xmu,q7,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g3:=h.pay.pole.1;have g6:=h.pay.pos;have g7:=h.q.he.1;have g8:=h.q.he.2;have g9:=h.q.hv.1;have y0:=h.q.hv.2;have y1:=h.q.hc;have y2:=h.q.hL;have y3:=h.q.hi;have y5:=h.q.ha;have y6:=h.q.hX;have o0:=h.cz;have o1:=h.bi;have o2:=h.b0;have o3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,j0⟩|⟨q7,j0⟩|⟨q7,j0⟩
  ·specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[g9,y0,y5,o2,o3,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[g9,y0,y5,o2,o3,hg,hw,high.eq,wax0]
   ·linarith only[y1,y6,g9,y5,o2,o3,o0,g6,g3,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (57) with q0|q0
    ·rcases step53 k (69) with q2|q2
     ·exfalso;linarith only[g9,y0,y5,o2,o3,hg,high.eq,wax0,q2]
     ·rcases step53 i (0) with q1|q1
      ·exfalso;linarith only[g8,g9,y5,o2,hg,la,high.eq,wax0,q0,q1]
      ·linarith only[y1,y2,y6,y0,y5,o1,o0,g6,un,ut,hg,ie,high.eq,wax0,wax1,q2,q1]
    ·rcases h.highCash64 high with ⟨q2,q9⟩|q2|⟨q2,q9,j4,j2⟩|⟨q2,q9,j4,j2⟩
     ·linarith only[y1,y2,y6,g7,y3,o2,o3,o0,g6,av,ie,high.eq,q7,wax0,wax1,q0,q2]
     ·linarith only[y1,y2,y6,g7,y3,o1,o0,g6,g3,ut,ie,high.eq,q7,wax0,wax1,q0,q2]
     ·linarith only[y1,y2,y6,g8,y3,o2,o3,o0,g6,g3,ut,hg,ie,high.eq,wax0,wax1,q9]
     ·exfalso;linarith only[g8,g9,y0,o2,o3,hg,hw,high.eq,wax0,j4]
   ·linarith only[y1,g7,y3,y5,o2,o3,o0,g6,g3,ut,av,hg,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (89) with q0|q0
    ·linarith only[y1,y2,g9,y5,o2,o3,o0,g6,g3,ut,hg,ie,high.eq,wax0,wax1,wax2,q0]
    ·rcases h.vCases with q2|⟨q2,q9,j4,j2,j8,f0⟩
     ·rcases step53 a (0) with q1|q1
      ·linarith only[y1,y2,g7,y3,o1,o0,g6,g3,av,high.eq,q7,wax0,wax1,wax2,q0,q2,q1]
      ·linarith only[y1,y2,g7,y3,o2,o3,o0,g6,g3,ut,hg,high.eq,wax0,wax1,wax2,q2,q1]
     ·linarith only[y1,y2,y3,o2,o3,o0,g6,g3,hg,ie,high.eq,wax0,wax1,wax2,q2,q9,f0]
   ·rcases h.mains60 high with ⟨q0,q3⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6,j7⟩|⟨q0,q3,q8,q6,j7⟩
    ·linarith only[y1,y6,g7,y3,o1,o0,av,ie,lm,high.eq,high.w2,q7,wax0,wax1,wax2,q0,q3]
    ·rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
     ·rcases step53 p (373) with q1|q1
      ·exfalso;linarith only[g8,g9,y0,high.eq,q7,wax0,q3,q6,q2,q1]
      ·linarith only[y1,y6,g8,g9,y5,o1,o0,g3,ut,hg,lm,high.w2,wax0,wax1,wax2,q2,q1]
     ·rcases h.vCases with q1|⟨q1,j3,f3,f4,f5,f1⟩
      ·linarith only[y1,y6,g7,y3,o1,o0,g3,ut,high.eq,q7,wax0,wax1,wax2,q3,q6,q2,q1]
      ·linarith only[y1,y6,y3,o1,o0,g3,ie,high.eq,q7,wax0,wax1,wax2,q6,q2,q1,j3,f1]
    ·rcases h.vCases with q2|⟨q2,q9,j4,j2,j8,f0⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with q1|q1
      ·exfalso;linarith only[g8,y5,hg,lm,q3,q2,q1]
      ·linarith only[y1,y6,y3,o1,o0,g3,ut,lm,high.eq,q7,wax0,wax1,wax2,q3,q6,q2,q1]
     ·exfalso;linarith only[g8,y3,high.w2,q8,q2,q9]
    ·linarith only[y1,y6,g7,g9,o1,o0,g3,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q3,q6]
    ·linarith only[y1,y6,g7,g9,o1,o0,g3,ut,ie,lm,high.eq,q7,wax0,wax1,wax2,q3,q6]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q3⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6,j7⟩|⟨q0,q3,q8,q6,j7⟩
     ·linarith only[y1,y2,y6,g7,y3,o1,o0,av,ie,lm,high.eq,high.w2,q7,wax0,y7,q0,q3]
     ·linarith only[y1,y2,y6,y3,g9,o1,o0,g3,ut,lm,high.eq,high.w2,q7,wax0,y7,q3,q6]
     ·linarith only[y1,y2,y6,g8,y3,o1,o0,g3,ut,uv,high.eq,high.w2,high.w5,q7,wax0,y7,q6]
     ·linarith only[y1,y2,y6,g7,g9,o1,o0,g3,ut,ie,lm,high.eq,q7,wax0,y7,q3,q6]
     ·linarith only[y1,y2,y6,g7,g9,o1,o0,g3,ut,ie,lm,high.eq,q7,wax0,y7,q3,q6]
    ·rcases h.mains60 high with ⟨q0,q3⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6⟩|⟨q0,q3,q8,q6,j7⟩|⟨q0,q3,q8,q6,j7⟩
     ·linarith only[y1,y2,y6,g7,y3,o1,o0,av,ie,lm,high.eq,high.w2,q7,wax1,ge8,q0,q3]
     ·linarith only[y1,y2,y6,y3,g9,o1,o0,g3,ut,lm,high.eq,high.w2,q7,wax1,ge8,q3,q6]
     ·linarith only[y1,y2,y6,g8,y3,o1,o0,g3,ut,uv,high.eq,high.w2,high.w5,q7,wax1,ge8,q6]
     ·linarith only[y1,y2,y6,g7,g9,o1,o0,g3,ut,ie,lm,high.eq,q7,wax1,ge8,q3,q6]
     ·linarith only[y1,y2,y6,g7,g9,o1,o0,g3,ut,ie,lm,high.eq,q7,wax1,ge8,q3,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q7 with q0|⟨q0,q3⟩|q0
   ·linarith only[y2,y6,g7,y3,g9,y5,o2,o3,o0,g6,g3,av,high.eq,q7,j0,y,q0]
   ·linarith only[y6,g7,y3,g9,y5,o2,o3,o0,g6,g3,av,high.eq,q7,j0,y,q0,q3]
   ·rcases h.mains60 high with ⟨q2,q9⟩|⟨q2,q9,j4,j2⟩|⟨q2,q9,j4,j2⟩|⟨q2,q9,j4,j2,j8⟩|⟨q2,q9,j4,j2,j8⟩
    ·linarith only[y2,y6,g7,y3,o1,o0,av,ie,lm,high.eq,high.w2,q7,j0,y,q0,q2,q9]
    ·linarith only[y2,y6,y3,g9,o1,o0,g3,ut,lm,high.eq,high.w2,q7,j0,y,q0,q9,j2]
    ·rcases h.vCases with q1|⟨q1,j3,f3,f4,f5,f1⟩
     ·linarith only[y2,y6,y3,y5,o1,o0,g3,ut,lm,high.eq,q7,j0,y,q0,q9,j2,q1]
     ·exfalso;linarith only[g8,y3,high.w2,j4,q1,j3]
    ·linarith only[y2,y6,g7,g9,o1,o0,g3,ut,ie,lm,high.eq,q7,j0,y,q0,q9,j2]
    ·linarith only[y2,y6,g7,g9,o1,o0,g3,ut,ie,lm,high.eq,q7,j0,y,q0,q9,j2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q7 with q0|⟨q0,q3,q8⟩|q0
   ·linarith only[y2,y6,g7,y3,y5,o2,o3,o0,g6,g3,ut,av,high.eq,q7,j0,y,q0]
   ·linarith only[g7,y3,o2,o3,o0,g6,g3,un,av,lm,high.w2,q7,j0,y,q0,q3,q8]
   ·linarith only[y2,y6,g7,y3,g9,o1,o0,g3,h.pay.floor,ut,lm,high.eq,high.w2,q7,j0,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y2,y6,g7,y3,o2,o3,o0,g6,g3,un,av,lm,high.eq,high.w2,q7,j0,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG12863x74tnegr0
section ProofsLocalPay71PriceProofG12863x66y0r11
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
end ProofsLocalPay71PriceProofG12863x66y0r11
section ProofsLocalPay71PriceProofG12863x125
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
end ProofsLocalPay71PriceProofG12863x125

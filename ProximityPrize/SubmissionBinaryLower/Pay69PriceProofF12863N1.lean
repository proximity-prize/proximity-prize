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
theorem cashF512x68p9ed7eb5a8b:Rules53 .f 512 ⟨319518695,263774152,-361793545,71718665,225238262,-296940927,-11998662,0,71959204,593886855,6019011,9007522,-166015759,70076254,11522438,0,3997734⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have f6:=h.pay.pole.1;have g0:=h.q.he.1;have g2:=h.q.hv.1;have g3:=h.q.hv.2;have g4:=h.q.hc;have g5:=h.q.hL;have g7:=h.q.hr;have y2:=h.limit;have y3:=h.cz;have y4:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[g4,h.q.hi,y4,y3,h.pay.pos,f6,un,ue,ezr,erz,kz,t0,l0,y0]
  ·rcases h.noGPay with q3|⟨q3,q8⟩|q3
   ·exfalso;linarith only[g0,g2,g3,h.b0,h.so,az,hz.hw,t0,q3]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[g4,g5,g0,g2,g7,y4,y3,h.pay.floor,ez,ezr,erz,az,t0,y0,q5]
   ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,q9,q7⟩|⟨q1,q5,q9,q7⟩|⟨q1,q5,q9,q7⟩|⟨q1,q5,q9,q7⟩|⟨q1,q5,q9,q7⟩
    ·rcases h.cash67 with q0|⟨q0,j0⟩
     ·exfalso;linarith only[q1,q0]
     ·linarith only[g4,g5,g2,g7,y4,y3,ez,ezr,erz,az,hz.hw,t0,y0,q3,j0]
    ·linarith only[g4,g5,h.q.he.2,g2,y4,y3,y2,f6,un,ez,ezr,t0,y0,q3,q5]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
     ·exfalso;linarith only[q1,q0]
     ·exfalso;linarith only[q5,q0]
     ·linarith only[g4,g5,g2,g7,y4,y3,re,ut,ez,erz,t0,y0,q1,q7,q0]
     ·linarith only[g4,g5,g0,g2,g3,g7,y4,y3,y2,ut,erz,t0,y0,q1,q0]
     ·linarith only[g4,g5,g2,g3,y4,y3,y2,f6,un,ezr,erz,hz.hw,t0,y0,j0]
     ·linarith only[g4,g5,g0,g3,y4,y3,f6,un,ezr,erz,hz.hw,t0,y0,q9,q0]
     ·linarith only[g4,g5,g2,g3,y4,y3,y2,f6,un,ezr,erz,hz.hw,t0,y0,q0]
     ·linarith only[g4,g5,g2,g3,y4,y3,y2,f6,un,ezr,erz,hz.hw,t0,y0,q0]
    ·rcases h.zero66 with q0|q0|q0|q0
     ·exfalso;linarith only[q1,q0]
     ·exfalso;linarith only[q5,q0]
     ·rcases h.alignedZero73 q1 q5 with ⟨q2,alignedPay⟩|⟨⟨q2,j1⟩,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩
      ·rcases alignedPay with q6|q6
       ·linarith only[g4,g5,g0,g7,y4,y3,ut,erz,hz.hw,t0,y0,q1,q7,q2,q6]
       ·linarith only[g4,g5,g0,g3,g7,y4,y3,y2,ut,erz,hz.hw,t0,y0,q1,q6]
      ·rcases alignedPay with q6|⟨q6,j9⟩
       ·linarith only[g4,g5,g7,y4,y3,ut,ezr,erz,t0,y0,q1,q7,q0,j1,q6]
       ·linarith only[g4,g5,g3,g7,y4,y3,y2,ut,ezr,erz,t0,y0,q1,q0,j9]
      ·linarith only[g4,g5,g3,g7,y4,y3,ut,ezr,erz,t0,y0,q1,q7,q0,q2]
      ·rcases alignedPay with q6|q6
       ·linarith only[g4,g5,g7,y4,y3,ut,ezr,erz,t0,y0,q1,q7,q0,q2,q6]
       ·linarith only[g4,g5,g3,g7,y4,y3,y2,ut,ezr,erz,t0,y0,q1,q0,q6]
      ·rcases alignedPay with q6|q6
       ·linarith only[g4,g5,g7,y4,y3,ut,ezr,erz,t0,y0,q1,q7,q0,q2,q6]
       ·linarith only[g4,g5,g2,g3,g7,y4,y3,y2,ut,erz,t0,y0,q1,q0,q6]
     ·rcases h.zero67 with q2|q2|q2|⟨q2,j1⟩|q2|q2|q2
      ·exfalso;linarith only[q1,q2]
      ·exfalso;linarith only[q5,q2]
      ·linarith only[g4,g5,g0,h.q.hi,g7,y4,y3,ut,erz,t0,y0,q1,q7,q0,q2]
      ·linarith only[g4,g5,g2,y4,y3,f6,un,ezr,erz,hz.hw,t0,y0,q0,q2,j1]
      ·linarith only[g4,g5,g2,y4,y3,f6,un,ezr,erz,hz.hw,t0,y0,q7,q0,q2]
      ·linarith only[g4,g5,g2,y4,y3,f6,un,ezr,erz,hz.hw,t0,y0,q7,q0,q2]
      ·linarith only[g4,g5,g2,y4,y3,f6,un,ezr,erz,hz.hw,t0,y0,q9,q0,q2]
    ·linarith only[g4,g5,g2,g7,y4,y3,re,ut,ez,erz,t0,y0,q1,q9,q7]
    ·rcases h.alignedZero73 q1 q5 with ⟨q0,alignedPay⟩|⟨⟨q0,j0⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
     ·rcases alignedPay with q2|q2
      ·linarith only[g4,g5,g0,g2,g7,y4,y3,ut,erz,t0,y0,q1,q7,q0,q2]
      ·linarith only[g4,g5,g0,y4,y3,y2,ut,ez,ezr,erz,hz.hw,t0,y0,q1,q2]
     ·rcases alignedPay with q2|⟨q2,j1⟩
      ·linarith only[g4,g5,g2,g7,y4,y3,ut,ezr,erz,t0,y0,q1,q0,j0,q2]
      ·linarith only[g4,g5,g2,g7,y4,y3,y2,ut,ez,ezr,erz,t0,y0,q1,j1]
     ·linarith only[g4,g5,g3,g7,y4,y3,ut,ez,ezr,erz,t0,y0,q1,q7,q0]
     ·rcases alignedPay with q2|q2
      ·linarith only[g4,g5,g2,g7,y4,y3,ut,ezr,erz,t0,y0,q1,q7,q0,q2]
      ·linarith only[g4,g5,g2,g3,g7,y4,y3,y2,ut,ezr,erz,t0,y0,q1,q2]
     ·rcases alignedPay with q2|q2
      ·linarith only[g4,g5,g2,g7,y4,y3,ut,ezr,erz,t0,y0,q1,q7,q0,q2]
      ·linarith only[g4,g5,g2,g3,g7,y4,y3,y2,ut,ez,erz,t0,y0,q1,q2]
    ·rcases h.alignedZero73 q1 q5 with ⟨q0,alignedPay⟩|⟨⟨q0,j0⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
     ·rcases alignedPay with q2|q2
      ·linarith only[g4,g5,g0,g2,g7,y4,y3,ut,erz,t0,y0,q1,q7,q0,q2]
      ·linarith only[g4,g5,g0,y4,y3,y2,ut,ez,ezr,erz,hz.hw,t0,y0,q1,q2]
     ·rcases alignedPay with q2|⟨q2,j1⟩
      ·linarith only[g4,g5,g2,g7,y4,y3,ut,ezr,erz,t0,y0,q1,q7,j0,q2]
      ·linarith only[g4,g5,g2,g3,g7,y4,y3,y2,ut,ezr,erz,t0,y0,q1,j1]
     ·linarith only[g4,g5,g2,g3,g7,y4,y3,ut,ez,erz,t0,y0,q1,q7,q0]
     ·rcases alignedPay with q2|q2
      ·linarith only[g4,g5,g2,g7,y4,y3,ut,ezr,erz,t0,y0,q1,q7,q0,q2]
      ·linarith only[g4,g5,g2,g3,g7,y4,y3,y2,ut,ezr,erz,t0,y0,q1,q2]
     ·rcases alignedPay with q2|q2
      ·linarith only[g4,g5,g2,g7,y4,y3,ut,ezr,erz,t0,y0,q1,q7,q0,q2]
      ·linarith only[g4,g5,g2,g3,g7,y4,y3,y2,ut,ez,erz,t0,y0,q1,q2]
  ·have tf:4*(k-r+w)≤ -512:=by omega
   linarith only[g4,g5,h.q.hi,y4,y3,h.pay.pos,um,ut,uv,uk,ez,kwz,tf,y0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have f9:=h.pay.pos;have g0:=h.q.he.1;have g5:=h.q.hL;have g6:=h.q.hi;have y3:=h.cz;have y6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j4,j2⟩|⟨j4,j2⟩
  ·rcases h.fix with q3|⟨q3,q8,j8⟩
   ·rcases hf with q1|q1
    ·rcases more (by omega) with q0|q0
     ·linarith only[g5,g0,g6,h.q.ha,h.b0,y6,y3,f9,ut,cm,hg,ie,j2,q3,q1,q0]
     ·linarith only[g5,g0,g6,h.bi,y6,y3,f9,ut,cm,hg,ie,j4,j2,q3,q0]
    ·rcases more (by omega) with q0|q0
     ·linarith only[g5,g0,g6,h.q.ha,h.b0,y6,y3,f9,ut,cm,hg,ie,j4,j2,q3,q0]
     ·linarith only[g5,g0,g6,h.bi,y6,y3,f9,ut,cm,hg,ie,j4,j2,q3,q0]
   ·rcases h.cash67 with q1|⟨q1,q5⟩
    ·exfalso;linarith only[q3,q1]
    ·rcases hf with q0|q0
     ·rcases more (by omega) with q2|q2
      ·linarith only[g5,g0,g6,h.q.ha,h.b0,y6,y3,f9,av,cm,hg,j2,q3,q8,q0,q2]
      ·linarith only[g5,g0,h.bi,y6,y3,f9,um,cm,hg,ie,j4,j2,q3,q8,q2]
     ·rcases more (by omega) with q2|q2
      ·linarith only[g5,g0,g6,h.q.hv.1,h.q.ha,h.b0,y6,y3,f9,av,cm,hg,j4,j2,q3,q2]
      ·linarith only[g5,g0,h.bi,y6,y3,f9,um,cm,hg,ie,j4,j2,q3,q8,q2]
  ·linarith only[g5,g0,g6,h.bi,y6,y3,f9,um,ut,cm,hg,ie,gr,j4,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have f6:=h.pay.pole.1;have f9:=h.pay.pos;have g0:=h.q.he.1;have g4:=h.q.hc;have g6:=h.q.hi;have y3:=h.cz;have y4:=h.bi;have y6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[g4,g0,g6,h.q.hv.1,h.q.ha,h.b0,y6,y3,f9,f6,av,hg,hk,hL,wax0,wax1,q3]
    ·linarith only[g4,g0,g6,y4,y6,y3,f9,um,ut,hg,ie,hk,hL,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[g4,g0,g6,h.q.hv.1,h.q.ha,h.b0,y6,y3,f9,f6,av,hg,hk,wax0,wax1,wax3,q3]
    ·linarith only[g4,g0,g6,y4,y6,y3,f9,um,ut,hg,ie,hk,wax0,wax1,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[g4,g0,g6,h.q.hv.1,h.q.ha,h.b0,y6,y3,f9,f6,av,hg,hk,wax0,wax1,wax3,q3]
    ·linarith only[g4,g0,g6,y4,y6,y3,f9,um,ut,hg,ie,hk,wax0,wax1,wax3,q3]
   ·linarith only[g4,g0,g6,h.q.hr,h.q.hs,y4,y3,f9,f6,ue,ie,hk,q4,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[g0,g6,h.q.ha,y6,y3,f9,f6,av,ur,cm,ie,hk,hs,lmu,q4,y,q3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q5⟩
    ·linarith only[g0,g6,y4,y6,y3,f9,ut,uv,cm,ie,hk,lmu,q4,y,q3,q1]
    ·rcases h.bucket hg with q0|⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0⟩
     ·exfalso;linarith only[q4,q0]
     ·linarith only[g0,g6,h.q.hr,h.q.hs,y4,y3,f9,f6,ue,ie,hk,q4,y,q1,q5,j0]
     ·linarith only[g0,g6,h.q.hr,h.q.hs,y4,y3,f9,f6,ue,ie,hk,y,q1,q5,q0,j0]
     ·linarith only[g0,g6,h.q.hs,y4,y3,f9,f6,uk,ue,cm,ie,hk,y,q3,q1,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have f6:=h.pay.pole.1;have f8:=h.pay.floor;have f9:=h.pay.pos;have g0:=h.q.he.1;have g2:=h.q.hv.1;have g3:=h.q.hv.2;have g4:=h.q.hc;have g5:=h.q.hL;have g6:=h.q.hi;have g8:=h.q.ha;have y3:=h.cz;have y4:=h.bi;have y5:=h.b0;have y6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q4|⟨q4,j7⟩|⟨q4,j7⟩|⟨q4,j7⟩
  ·specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[g2,g3,g8,y5,y6,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[g2,g3,g8,y5,y6,hg,hw,high.eq,wax0]
   ·linarith only[g4,g2,g8,y5,y6,y3,f9,f6,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (230) with q3|q3
    ·rcases step53 r (460) with q1|q1
     ·exfalso;linarith only[g2,g3,g8,y5,y6,hg,high.eq,wax0,q1]
     ·linarith only[g4,g5,g2,g8,y5,y3,f9,ut,av,hg,la,high.eq,wax0,wax1,q3,q1]
    ·rcases h.uCases with q1|⟨q1,q5,q9,q7,f2⟩
     ·linarith only[g4,g5,g0,g6,y4,y6,y3,f9,f6,ie,q4,wax0,wax1,q3,q1]
     ·rcases step53 r (462) with q0|q0
      ·exfalso;linarith only[g2,y5,y6,hg,ie,high.eq,wax0,q3,q9,q0]
      ·linarith only[g4,g5,g0,g6,y4,y6,y3,f9,uv,q4,wax0,wax1,q1,q5,q0]
   ·linarith only[g4,g0,g6,g2,g8,y5,y6,y3,f9,f6,av,hg,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (358) with q3|q3
    ·rcases splitGap53 h.q.hp (by decide) (178) with q1|q1
     ·exfalso;linarith only[h.q.he.2,g2,g3,g8,y5,y6,hg,high.eq,wax0,q1]
     ·exfalso;linarith only[g2,g8,y5,y6,hg,ie,high.eq,wax0,q3,q1]
    ·rcases h.uCases with q1|⟨q1,q5,q9,q7,f2⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with q0|q0
      ·rcases h.vCases with q2|⟨q2,j1,f0,f1,f3,f5⟩
       ·linarith only[g4,g5,g6,y5,y3,f9,f6,la,high.eq,q4,wax0,wax2,q3,q1,q0,q2]
       ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,q0,j1,f1]
      ·rcases step53 w (666) with q2|q2
       ·linarith only[g4,g5,g6,g2,y4,y3,f9,f6,ie,q4,wax0,wax2,q1,q0,q2]
       ·linarith only[g4,g5,g0,g2,y5,y6,y3,f9,f6,ie,q4,wax0,wax2,q1,q2]
     ·rcases step53 k (333) with q0|q0
      ·rcases step53 e (0) with q2|q2
       ·exfalso;linarith only[g2,y5,y6,hg,ie,high.eq,wax0,q9,q0,q2]
       ·linarith only[g4,g5,g2,y5,y6,y3,f9,um,hg,high.eq,wax0,wax2,q5,q9,q0,q2]
      ·rcases h.fix with q2|⟨q2,j1,f0⟩
       ·exfalso;linarith only[q5,q2]
       ·rcases h.cash67 with q6|⟨q6,j9⟩
        ·exfalso;linarith only[q5,q6]
        ·rcases step53 r (360) with j3|j3
         ·exfalso;linarith only[hg,high.eq,wax0,q9,q0,j3]
         ·linarith only[g4,g5,g0,g6,y4,y3,f9,um,high.eq,q4,wax0,wax2,q0,j1,j9,j3]
   ·rcases h.mains60 high with ⟨q3,q8⟩|⟨q3,q8,j8,j5⟩|⟨q3,q8,j8,j5⟩|⟨q3,q8,j8,j5,f4⟩|⟨q3,q8,j8,j5,f4⟩
    ·rcases h.cash67 with q1|⟨q1,q5⟩
     ·exfalso;linarith only[q3,q1]
     ·rcases splitGap53 h.q.hp (by decide) (170) with q0|q0
      ·linarith only[g4,g2,g8,y4,y3,f8,av,ie,lm,high.w2,q4,wax0,wax1,wax2,q5,q0]
      ·rcases h.uCases with q2|⟨q2,j1,f0,f1,f3⟩
       ·rcases splitGap53 h.modT (by decide) (170) with q6|q6
        ·rcases step53 p (658) with j3|j3
         ·rcases step53 a (1) with j6|j6
          ·exfalso;linarith only[g0,g6,un,high.eq,q4,wax0,q5,q0,q6,j3,j6]
          ·linarith only[g4,g0,g6,y4,y3,ie,lm,high.eq,q4,wax0,wax1,wax2,q5,q2,q6,j6]
         ·rcases step53 k (426) with j6|j6
          ·linarith only[g4,g2,y4,y3,ie,high.eq,high.w5,q4,wax0,wax1,wax2,q5,q0,q2,q6,j6]
          ·linarith only[g4,g0,g6,y4,y3,ie,high.eq,q4,wax0,wax1,wax2,q5,q0,q2,q6,j6]
        ·rcases step53 k (426) with j3|j3
         ·linarith only[g4,g2,y4,y3,f8,ie,lm,high.eq,q4,wax0,wax1,wax2,q5,q0,q2,j3]
         ·linarith only[g4,g0,g6,y4,y3,f8,ie,high.eq,q4,wax0,wax1,wax2,q5,q0,q2,j3]
       ·rcases splitGap53 h.q.hp (by decide) (171) with q6|q6
        ·linarith only[g4,y4,y3,f8,um,uv,ie,lm,high.eq,q4,wax0,wax1,wax2,q5,f0,q6]
        ·linarith only[g4,g0,g6,y4,y3,f8,uv,high.eq,high.w5,q4,wax0,wax1,wax2,q5,q2,q6]
    ·rcases splitGap53 h.q.hp (by decide) (170) with q1|q1
     ·linarith only[g4,g2,g8,y4,y3,ut,ie,lm,high.w2,q4,wax0,wax1,wax2,q3,j5,q1]
     ·linarith only[g4,g0,g6,y4,y3,ut,ie,high.eq,q4,wax0,wax1,wax2,q3,q8,j5,q1]
    ·linarith only[g4,g6,y4,y3,ut,ie,lm,high.w2,high.w5,q4,wax0,wax1,wax2,q3,q8,j5]
    ·linarith only[g4,g0,g2,y4,y3,ut,ie,lm,high.eq,q4,wax0,wax1,wax2,q3,q8,j5]
    ·linarith only[g4,g0,g2,y4,y3,ut,ie,lm,high.eq,q4,wax0,wax1,wax2,q3,q8,j5]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[g4,g5,g0,g2,y4,y3,f8,ut,av,ie,lm,high.eq,high.w2,q4,wax0,y7]
    ·linarith only[g4,g5,g0,g2,y4,y3,f8,ut,av,ie,lm,high.eq,high.w2,q4,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g5,g0,g6,y4,y6,y3,f9,f6,un,av,ie,lm,high.eq,q4,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g5,g0,g6,y4,y6,y3,f9,f6,un,av,ie,lm,high.eq,q4,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g5,g0,g6,g8,y4,y6,y3,f9,f6,av,ie,lm,high.eq,q4,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

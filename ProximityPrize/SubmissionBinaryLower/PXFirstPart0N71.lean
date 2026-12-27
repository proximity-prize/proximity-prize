import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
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
theorem pay71PX205fewx0q3:Rules53 .p 64 ⟨691912950,335061991,36850294,87458330,366304319,-453746648,-92595484,0,22473128,327886613,13685542,24639075,-179832063,419181,13051906,38833,21252323⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g2:=h.pay.floor;have g3:=h.pay.pos;have g4:=h.q.he.1;have g5:=h.q.he.2;have g6:=h.q.hv.1;have g7:=h.q.hv.2;have g8:=h.q.hc;have g9:=h.q.hL;have y0:=h.q.hi;have y1:=h.q.hr;have y3:=h.q.hX;have y5:=h.limit;have y6:=h.cz;have y8:=h.bi;have o0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q1,j6,f5⟩|⟨q2,q1,j6,f5,f7⟩|⟨q2,q1⟩|⟨q2,q1,j6⟩|⟨q2,q1⟩|⟨q2,q1,j6⟩|⟨q2,q1,j6⟩|⟨q2,q1⟩
  ·linarith only[g8,g6,y1,y8,y6,g3,h.pay.pole.1,re,ue,ezr,erz,q2,q1,j6,f5]
  ·linarith only[g8,g6,y1,y8,g3,h.pay.pole.1,re,ue,ezr,erz,q2,q1,j6,f5,f7]
  ·rcases h.fix with q0|⟨q0,j0,j4⟩
   ·rcases h.noGPay with q4|⟨q4,j2⟩|q4
    ·linarith only[g8,g9,y3,g4,g6,g7,y8,y6,g3,ut,erz,az,q2,q1,q0,q4]
    ·exfalso;linarith only[q0,q4]
    ·rcases h.zeros60 with ⟨q7,j1⟩|⟨q7,j1⟩|⟨q7,j1,j7,q8⟩|⟨q7,j1,j7,q8⟩|⟨q7,j1,j7,q8⟩|⟨q7,j1,j7,q8⟩|⟨q7,j1,j7,q8⟩
     ·exfalso;linarith only[q0,q7]
     ·linarith only[g8,g9,y3,g6,g7,y1,y8,y6,y5,ut,ez,q2,q1,q0,q4,j1]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
      ·exfalso;linarith only[q0,q3]
      ·exfalso;linarith only[j1,q3]
      ·linarith only[g8,g9,y3,g6,y1,y8,y6,ut,ez,erz,q2,q1,q0,j7,q8,q3]
      ·linarith only[g8,g9,y3,g4,g6,y8,y6,y5,g2,ut,ez,hz.hw,q2,q1,q0,q3]
      ·linarith only[g8,g9,y3,g6,y1,y8,y6,y5,re,ut,ez,erz,q2,q1,q0,q3]
      ·linarith only[g8,g9,y3,g4,g6,y1,y8,y6,ut,ez,erz,q2,q1,q0,j7,q3]
      ·linarith only[g8,g9,y3,g4,g6,y1,y8,y6,y5,ut,ez,erz,q2,q1,q0,q3]
      ·linarith only[g8,g9,y3,g4,g6,y1,y8,y6,y5,ut,ez,erz,q2,q1,q0,q3]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
      ·exfalso;linarith only[q0,q3]
      ·exfalso;linarith only[j1,q3]
      ·linarith only[g8,g9,y3,g6,y1,y8,y6,re,ut,ue,erz,q2,q1,q0,q8,q3]
      ·linarith only[g8,g9,y3,g4,g6,y8,y6,y5,ut,ez,hz.hw,q2,q1,q0,q8,q3]
      ·linarith only[g8,g9,y3,g6,y1,y8,y6,y5,ut,ez,erz,q2,q1,q0,q3,j3]
      ·linarith only[g8,g9,y3,g4,g6,g7,y1,y8,y6,ut,erz,q2,q1,q0,q8,q3]
      ·linarith only[g8,g9,y3,g4,g6,g7,y1,y8,y6,y5,ut,erz,q2,q1,q0,q3]
      ·linarith only[g8,g9,y3,g4,g6,g7,y1,y8,y6,y5,ut,erz,q2,q1,q0,q3]
     ·linarith only[g8,g9,y3,g6,g7,y1,y8,y6,ut,ez,erz,q2,q1,q0,j7,q8]
     ·rcases h.neg hz with q3|⟨q3,j3⟩
      ·rcases h.alignedZero73 q7 j1 with ⟨q5,alignedPay⟩|⟨⟨q5,f3⟩,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩
       ·rcases alignedPay with q9|q9
        ·linarith only[g8,g9,y3,g6,y1,y8,y6,re,ut,erz,q2,q1,q0,q8,q5,q9]
        ·linarith only[g8,g9,y3,g4,g6,y8,y6,y5,ut,ez,hz.hw,q2,q1,q0,q8,q9]
       ·rcases alignedPay with q9|⟨q9,f8⟩
        ·linarith only[g8,g9,y3,g6,y1,y8,y6,re,ut,erz,q2,q1,q0,q8,f3,q9]
        ·linarith only[g8,g9,y3,g6,y1,y8,y6,y5,ut,ez,erz,q2,q1,q0,q9,f8]
       ·linarith only[g8,g9,y3,g4,g6,g7,y1,y8,y6,ut,erz,q2,q1,q0,q8,q5]
       ·rcases alignedPay with q9|q9
        ·linarith only[g8,g9,y3,g6,y1,y8,y6,re,ut,erz,q2,q1,q0,q8,q5,q9]
        ·linarith only[g8,g9,y3,g4,g6,g7,y1,y8,y6,y5,ut,erz,q2,q1,q0,q9]
       ·rcases alignedPay with q9|q9
        ·linarith only[g8,g9,y3,g6,y1,y8,y6,re,ut,erz,q2,q1,q0,q8,q5,q9]
        ·linarith only[g8,g9,y3,g4,g6,g7,y1,y8,y6,y5,ut,erz,q2,q1,q0,q9]
      ·rcases h.zero67 with q5|q5|q5|⟨q5,f3⟩|q5|q5|q5
       ·exfalso;linarith only[q0,q5]
       ·exfalso;linarith only[j1,q5]
       ·linarith only[g8,g9,y3,y0,g6,y1,y8,y6,y5,ut,ezr,q2,q1,q0,q3,q5]
       ·linarith only[g8,g9,y3,g6,y1,y8,y6,y5,re,ut,ez,q2,q1,q0,q3,f3]
       ·linarith only[g8,g9,y3,g6,y1,h.q.ha,y8,y6,re,ut,ue,q2,q1,q0,q3,q5]
       ·linarith only[g8,g9,y3,g6,y1,y8,y6,y5,re,ut,ez,q2,q1,q0,q3,q5]
       ·linarith only[g8,g9,y3,g6,y1,y8,y6,y5,re,ut,ue,q2,q1,q0,q3,q5]
     ·rcases h.alignedZero73 q7 j1 with ⟨q3,alignedPay⟩|⟨⟨q3,j3⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
      ·rcases alignedPay with q5|q5
       ·linarith only[g8,g9,y3,y1,y8,y6,re,ut,erz,hz.hw,q2,q1,q0,q8,q3,q5]
       ·linarith only[g8,g9,y3,g4,g6,y8,y6,y5,ut,ez,hz.hw,q2,q1,q0,q8,q5]
      ·rcases alignedPay with q5|⟨q5,f3⟩
       ·linarith only[g8,g9,y3,g6,y1,y8,y6,re,ut,erz,q2,q1,q0,q8,j3,q5]
       ·linarith only[g8,g9,y3,g4,g6,g7,y1,y8,y6,y5,ut,erz,q2,q1,q0,f3]
      ·linarith only[g8,g9,y3,g4,g6,g7,y1,y8,y6,ut,erz,q2,q1,q0,q8,q3]
      ·rcases alignedPay with q5|q5
       ·linarith only[g8,g9,y3,g6,y1,y8,y6,re,ut,erz,q2,q1,q0,q8,q3,q5]
       ·linarith only[g8,g9,y3,g4,g6,g7,y1,y8,y6,y5,ut,erz,q2,q1,q0,q5]
      ·rcases alignedPay with q5|q5
       ·linarith only[g8,g9,y3,g6,y1,y8,y6,re,ut,erz,q2,q1,q0,q8,q3,q5]
       ·linarith only[g8,g9,y3,g4,g6,g7,y1,y8,y6,y5,ut,erz,q2,q1,q0,q5]
   ·rcases h.cash67 with q4|⟨q4,j2⟩
    ·exfalso;linarith only[q0,q4]
    ·linarith only[g8,g9,y3,g4,g6,g7,y1,y8,y6,g2,av,ezr,erz,q2,q1,j2]
  ·linarith only[g8,g9,y3,g4,g6,g7,y1,h.q.ha,y8,g2,rb,ezr,erz,q2,q1,j6]
  ·rcases h.fix with q0|⟨q0,j0,j4⟩
   ·rcases h.noGPay with q4|⟨q4,j2⟩|q4
    ·exfalso;linarith only[g4,g6,g7,h.b0,o0,az,hz.hw,q2,q4]
    ·exfalso;linarith only[q0,q4]
    ·rcases h.zeros60 with ⟨q7,j1⟩|⟨q7,j1⟩|⟨q7,j1,j7,q8⟩|⟨q7,j1,j7,q8⟩|⟨q7,j1,j7,q8⟩|⟨q7,j1,j7,q8⟩|⟨q7,j1,j7,q8⟩
     ·exfalso;linarith only[q0,q7]
     ·linarith only[g8,g9,y3,g6,g7,y1,y8,y6,y5,ut,ez,q2,q1,q0,q4,j1]
     ·linarith only[g8,g9,y3,g4,g6,y8,y6,y5,ut,ez,erz,q2,q1,q0,q4,q8]
     ·linarith only[g8,g9,y3,g6,y1,y8,y6,y5,re,ut,ez,erz,q2,q1,q0,q8]
     ·linarith only[g8,g9,y3,g6,g7,y1,y8,y6,ut,ez,erz,q2,q1,q0,j7,q8]
     ·linarith only[g8,g9,y3,g6,y1,y8,y6,y5,re,ut,ez,q2,q1,q0,q4,q8]
     ·linarith only[g8,g9,y3,g6,y1,y8,y6,y5,re,ut,ez,q2,q1,q0,q4,q8]
   ·rcases h.cash67 with q4|⟨q4,j2⟩
    ·exfalso;linarith only[q0,q4]
    ·linarith only[g8,g9,y3,g4,g6,g7,y1,y8,y6,g2,av,ezr,erz,q2,q1,j2]
  ·linarith only[g8,g9,g5,g6,y8,y6,g3,um,ut,uk,ez,kwz,q2,q1,j6]
  ·linarith only[g8,g9,y3,g5,g6,y8,g3,um,ut,uk,ez,kwz,q2,q1,j6]
  ·rcases h.fix with q0|⟨q0,j0,j4⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with q4|q4
    ·exfalso;linarith only[g6,ez,kwz,q2,q4]
    ·rcases splitMultiple53 hb0 (by decide) (-3) with q7|q7
     ·linarith only[g8,g9,y3,g5,g6,y8,o0,y6,g3,ut,ez,kwz,q1,q0,q7]
     ·rcases h.zeros60 with ⟨q3,j3⟩|⟨q3,j3⟩|⟨q3,j3,j9,f1⟩|⟨q3,j3,j9,f1⟩|⟨q3,j3,j9,f1⟩|⟨q3,j3,j9,f1⟩|⟨q3,j3,j9,f1⟩
      ·exfalso;linarith only[q0,q3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·rcases step53 w (0) with q9|q9
        ·linarith only[g8,g9,y3,y0,g6,y8,o0,y6,g3,ut,q1,q0,q4,q7,q9]
        ·linarith only[g8,g9,y3,g6,o0,y6,g3,ut,ay,ez,q2,q1,q0,q4,j3,q5,q9]
       ·rcases step53 w (0) with q9|q9
        ·linarith only[g8,g9,y3,y0,g6,y8,o0,y6,g3,ut,q1,q0,q4,q7,q9]
        ·linarith only[g8,g9,y3,g5,g6,y8,o0,y6,g3,ut,ez,q2,q1,q0,q9]
      ·linarith only[g8,g9,y3,g5,g6,y8,o0,y6,g2,ut,ez,q2,q1,q0,j3,j9]
      ·linarith only[g8,g9,y3,g5,g6,y8,o0,y6,ut,ez,q2,q1,q0,j3,j9,f1]
      ·linarith only[g8,g9,y3,g5,g6,y8,o0,y6,g2,ut,ez,q2,q1,q0,j3,j9]
      ·linarith only[g8,g9,y3,g5,g6,y8,o0,y6,ut,ez,q2,q1,q0,j3,j9,f1]
      ·linarith only[g8,g9,y3,g5,g6,y8,o0,y6,ut,ez,q2,q1,q0,j3,j9,f1]
   ·rcases h.uCases with q4|⟨q4,j2,f2,f0,f6⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q7|q7
     ·exfalso;linarith only[g6,ez,kwz,q2,q7]
     ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
      ·exfalso;linarith only[q0,q4,q3]
      ·rcases splitMultiple53 hb0 (by decide) (-3) with q5|q5
       ·linarith only[g8,g9,y3,g5,g6,y8,o0,y6,g3,ez,kwz,q1,q4,q3,q5]
       ·rcases step53 w (0) with q9|q9
        ·linarith only[g8,g9,y3,y0,g6,y8,o0,y6,g3,q1,q4,q7,q3,q5,q9]
        ·linarith only[g8,g9,y3,g5,g6,y8,o0,y6,g3,ez,q2,q1,q4,q3,q9]
    ·rcases h.cash67 with q7|⟨q7,j1⟩
     ·exfalso;linarith only[q0,q7]
     ·rcases splitGap53 h.q.hp (by decide) (15) with q3|q3
      ·exfalso;linarith only[g6,ez,kwz,q2,q3]
      ·rcases step53 T (10) with q5|q5
       ·linarith only[g8,g9,y3,g5,g6,y8,y6,g3,uk,ez,q2,q1,q4,f2,j1,q5]
       ·rcases splitGap53 h.modT (by decide) (2) with q9|q9
        ·exfalso;linarith only[um,q5,q9]
        ·linarith only[g8,g9,y3,g5,y0,g6,y8,y6,g3,um,uk,q2,q1,q3,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g3:=h.pay.pos;have g6:=h.q.hv.1;have y3:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q1⟩|⟨q2,q1,j6⟩|⟨q2,q1,j6⟩|⟨q2,q1⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,y3,h.q.he.2,g6,h.q.hv.2,h.bi,h.so,h.cz,g3,um,ut,uk,cm,hg,q1,q0]
   ·linarith only[h.q.hL,y3,h.q.he.2,h.q.hi,g6,h.q.ha,h.bi,h.so,h.cz,g3,h.pay.pole.1,av,cm,hg,q2,q1,q0]
  ·linarith only[h.q.hL,y3,h.q.hi,g6,h.bi,h.so,h.cz,g3,um,ut,cm,hg,gr,her,q1,j6]
  ·linarith only[y3,h.q.hi,g6,h.bi,h.cz,g3,um,ut,cm,hg,ef,gr,her,q2,q1,j6]
  ·linarith only[h.q.hL,y3,h.q.he.2,g6,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,gr,her,hw,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g3:=h.pay.pos;have g5:=h.q.he.2;have g6:=h.q.hv.1;have g8:=h.q.hc;have y6:=h.cz;have y8:=h.bi;have o0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[g8,g5,g6,h.q.ha,y8,o0,y6,g3,ut,av,hg,hk,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[g8,g5,g6,h.q.hv.2,y8,o0,y6,g3,um,ut,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[g8,g5,g6,h.q.ha,y8,o0,y6,g3,ut,av,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[g8,g5,g6,h.q.hv.2,y8,o0,y6,g3,um,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[g8,g5,g6,h.q.ha,y8,o0,y6,g3,ut,av,hg,hk,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[g8,g5,g6,h.q.hv.2,y8,o0,y6,g3,um,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith only[g8,h.q.hi,g6,h.q.hr,h.q.hs,y8,y6,g3,h.pay.pole.1,re,ur,hs,q6,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[g5,g6,h.q.ha,y8,o0,y6,g3,ut,av,cm,hk,hs,hL,hX,lmu,q6,y,q0]
   ·linarith only[h.q.hi,g6,y8,o0,y6,g3,re,ut,uk,ur,cm,hk,lmu,xmu,q6,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g0:=h.pay.pole.1;have g2:=h.pay.floor;have g3:=h.pay.pos;have g5:=h.q.he.2;have g6:=h.q.hv.1;have g7:=h.q.hv.2;have g8:=h.q.hc;have g9:=h.q.hL;have y0:=h.q.hi;have y2:=h.q.ha;have y3:=h.q.hX;have y6:=h.cz;have y8:=h.bi;have o0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,j8⟩|⟨q6,j8⟩|⟨q6,j8⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[g6,g7,y2,h.b0,o0,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[g6,g7,y2,h.b0,o0,hg,hw,high.eq,wax0]
   ·linarith only[g8,y3,g6,g7,o0,y6,g3,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[g8,g9,y3,g5,y0,g6,y8,o0,y6,g3,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[g8,g5,y0,g6,y8,o0,y6,g3,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases h.uCases with q0|⟨q0,j0,j4,j5,f4⟩
    ·linarith only[g8,g9,y0,g6,y2,y8,o0,y6,g3,g0,hg,la,high.eq,wax0,wax1,wax2,q0]
    ·linarith only[g8,g9,g5,y0,g6,y8,o0,y6,g3,um,hg,high.eq,wax0,wax1,wax2,j0,j4]
   ·linarith only[g8,y3,g6,g7,y8,y6,g0,g2,av,ie,lm,high.eq,high.w2,q6,wax0,wax1,wax2]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j4,j5⟩|⟨q0,j0,j4,j5⟩|⟨q0,j0,j4,j5,f4⟩|⟨q0,j0,j4,j5,f4⟩
     ·rcases h.cash67 with q4|⟨q4,j2⟩
      ·exfalso;linarith only[q0,q4]
      ·linarith only[g8,g9,y3,g6,g7,y8,y6,g2,av,ie,lm,high.eq,high.w2,q6,wax0,wax1,j2]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q4|q4
      ·exfalso;linarith only[g5,g6,g7,y2,hg,lm,q4]
      ·linarith only[g8,g9,y3,g6,y8,y6,ut,lm,high.eq,high.w2,q6,wax0,wax1,q0,j0,j5,q4]
     ·rcases h.vCases with q4|⟨q4,j2,f2,f0,f6,f9⟩
      ·linarith only[g8,g9,y3,g5,y8,y6,ut,lm,high.eq,high.w5,q6,wax0,wax1,q0,j0,j5,q4]
      ·exfalso;linarith only[g5,y0,high.w2,j4,q4,j2]
     ·linarith only[g8,g9,y3,g6,g7,y8,y6,ut,ie,lm,high.eq,q6,wax0,wax1,q0,j0,j5]
     ·linarith only[g8,g9,y3,g5,g6,y8,y6,ut,ie,lm,high.eq,q6,wax0,wax1,q0,j0,j5]
    ·rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j4,j5⟩|⟨q0,j0,j4,j5⟩|⟨q0,j0,j4,j5,f4⟩|⟨q0,j0,j4,j5,f4⟩
     ·linarith only[g8,g9,y3,g6,g7,y8,y6,g2,av,ie,lm,high.eq,high.w2,q6,wax1,ge8,j0]
     ·linarith only[g8,g9,y3,g5,g6,y2,y8,y6,ut,high.eq,q6,wax1,ge8,q0,j0,j4,j5]
     ·linarith only[g8,g9,y3,g5,g7,y8,y6,ut,lm,high.eq,high.w5,q6,wax1,ge8,q0,j0,j5]
     ·linarith only[g8,g9,y3,g6,g7,y8,y6,ut,ie,lm,high.eq,q6,wax1,ge8,q0,j0,j5]
     ·linarith only[g8,g9,y3,g5,g6,y8,y6,ut,ie,lm,high.eq,q6,wax1,ge8,q0,j0,j5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q6 with q0|⟨q0,j0⟩|q0
   ·linarith only[g9,y3,g5,y0,g6,y8,o0,y6,g3,ut,av,la,high.eq,q6,j8,y,q0]
   ·linarith only[y3,g5,y0,g6,y8,o0,y6,g3,ut,av,la,high.eq,q6,j8,y,q0,j0]
   ·rcases h.mains60 high with ⟨q4,j2⟩|⟨q4,j2,f2,f0⟩|⟨q4,j2,f2,f0⟩|⟨q4,j2,f2,f0,f6⟩|⟨q4,j2,f2,f0,f6⟩
    ·rcases h.cash67 with q7|⟨q7,j1⟩
     ·exfalso;linarith only[q4,q7]
     ·linarith only[g9,y3,g6,y8,y6,g3,g2,av,ie,lm,high.eq,high.w2,q6,j8,y,q0,j1]
    ·linarith only[g9,y3,g5,g6,y2,y8,y6,ut,high.eq,q6,j8,y,q0,q4,j2,f2,f0]
    ·linarith only[g9,y3,g5,y8,y6,ut,ie,lm,high.eq,high.w5,q6,j8,y,q0,q4,j2,f0]
    ·linarith only[g9,y3,g6,g7,y8,y6,ut,ie,lm,high.eq,q6,j8,y,q0,q4,j2,f0]
    ·linarith only[g9,y3,g5,g6,y8,y6,ut,ie,lm,high.eq,q6,j8,y,q0,q4,j2,f0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q6 with q0|⟨q0,j0,j4⟩|q0
   ·linarith only[g9,y3,g5,y0,g6,y8,o0,y6,g3,ut,av,la,high.eq,q6,j8,y,q0]
   ·linarith only[y0,g6,y8,y6,g3,g0,ut,av,lm,la,high.eq,q6,j8,y,q0,j0,j4]
   ·linarith only[g9,y3,g6,g7,y8,y6,g0,g2,av,ie,lm,high.eq,high.w2,q6,j8,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g9,y3,g5,y0,g6,y2,y8,y6,g3,g0,av,cm,lm,la,high.eq,j8,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

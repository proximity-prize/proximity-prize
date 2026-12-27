import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.AuxBudget70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 6200000
set_option maxRecDepth 6500
theorem soloPrices70:SoloRules70 16 ⟨261938463,242830696,-237387451,100000000,89415520,-53415097,-20495114,0,26230133,0,0,34459703,-93167253,16312825,7588362,4627385,4077824⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,solo70] at cost
  rcases cost with ⟨q4,q3,q7,j3⟩|⟨q4,q3,q7,j3,j9⟩|⟨q4,q3⟩|⟨q4,q3,q7⟩|⟨q4,q3⟩|⟨q4,q3,q7⟩|⟨q4,q3,q7⟩|⟨q4,q3⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,ut,ur,erz,kz,kwz,q3,q7,j3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,ut,ur,erz,kz,kwz,q3,q7,j3,j9]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,ur,erz,hz.hw,q4,q3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,ut,ur,erz,hz.hw,q4,q3,q7]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,ur,erz,hz.hw,q4,q3]
  ·rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
   ·linarith only[h.q.hv.1,ez,kwz,q4,q0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,uk,kz,kwz,q4,q3,q7,q0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,ut,uk,ez,kz,kwz,q4,q3,q7]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,ut,uk,ez,kz,kwz,q4,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[solo70] at cost
  rcases costs53 cost hp with ⟨q4,q3⟩|⟨q4,q3,q7⟩|⟨q4,q3,q7⟩|⟨q4,q3⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.so,h.cz,ut,uv,cm,hg,ie,q3,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,cm,hg,q4,q3,q0]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uv,cm,hg,ie,q4,q7,q0]
   ·rcases step53 w (14) with q2|q2
    ·rcases splitGap53 h.q.hp (by decide) (8) with q1|q1
     ·linarith only[h.q.he.2,h.q.ha,hg,q0,q2,q1]
     ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,ie,q3,q7,q0,q2,q1]
    ·rcases h.bucket hg with q1|⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ut,av,her,q3,q7,q0,q2,q1]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,q3,q7,q0,q1,q9]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,q3,q7,q0,q1,q9]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,q3,q7,q0,q1,q9]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uv,cm,hg,ie,q4,q3,q7,q0]
   ·linarith only[h.q.hX,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,ef,her,q4,q3,q7,q0]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uv,cm,hg,ie,q4,q3,q0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,cm,ie,her,hw,q4,q3,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g0:=h.pay.pole.1;have g5:=h.q.he.2;have g6:=h.q.hv.1;have g8:=h.q.hc;have y0:=h.q.hi;have y5:=h.cz;have y8:=h.b0;have y9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[solo70,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[g8,g5,y0,g6,h.q.ha,y8,y9,y5,ut,av,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[g8,g5,y0,y8,y9,y5,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[g8,g5,y0,g6,h.q.ha,y8,y9,y5,ut,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[g8,g5,y0,y8,y9,y5,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[g8,g5,y0,g6,h.q.ha,y8,y9,y5,ut,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (3) with q2|q2
     ·rcases step53 w (5) with q1|q1
      ·linarith only[g8,g5,h.bi,y5,um,ut,hg,ie,hk,wax0,wax1,wax2,wax3,q0,q2,q1]
      ·linarith only[g5,g6,h.q.hv.2,hs,q2,q1]
     ·rcases step53 w (4) with q1|q1
      ·linarith only[g8,g5,y0,h.bi,y5,ut,uv,ie,hk,g0x0,wax1,wax2,wax3,q2,q1]
      ·rcases h.vCases with q5|⟨q5,j0,j4,j5,f0,f1⟩
       ·rcases step53 k (2) with q8|q8
        ·linarith only[g8,g6,y9,y5,um,ut,ie,hk,hs,g0x0,wax1,wax2,wax3,q2,q8]
        ·linarith only[g8,h.q.he.1,y0,h.bi,y5,um,ut,hk,g0x0,wax1,wax2,wax3,q2,q5,q8]
       ·have vr:=hv q5
        rcases step53 k (4) with q8|q8
        ·linarith only[q1,j5,q8]
        ·linarith only[g8,g5,y0,h.bi,y5,g0,hk,g0x0,wax1,wax2,wax3,q1,q5,f1,q8]
   ·linarith only[g8,y0,y8,y9,y5,re,ut,ur,ie,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[solo70,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[g5,y0,g6,h.q.ha,y8,y9,y5,ut,av,cm,hs,hL,lmu,xmu,g0x0,y,q0]
   ·rcases h.bucket hg with q2|⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6⟩
    ·linarith only[g0x0,q2]
    ·linarith only[g5,y0,y8,y9,y5,re,ut,ue,hk,rv,lmu,xmu,g0x0,y,q0,q6]
    ·rcases h.vCases with q1|⟨q1,q9,j6,f2,f3,j7⟩
     ·rcases nearDiv53 nuq with q5|⟨q5,j0⟩
      ·linarith only[g5,y0,y8,y9,y5,um,ut,hk,lmu,xmu,y,q0,q2,q6,q1,q5]
      ·linarith only[y0,h.q.hr,y8,y9,y5,re,ut,ur,hk,xmu,y,q2,q6,q1,q5,j0]
     ·have vr:=hv q1
      rcases nearDiv53 nuq with q5|⟨q5,j0⟩
      ·linarith only[g5,y0,y8,y9,y5,g0,hk,lmu,xmu,y,q0,q2,q6,q1,j7,q5]
      ·linarith only[g5,y0,y8,y9,y5,g0,hk,xmu,y,q2,q6,q1,j7,vr,q5,j0]
    ·linarith only[g5,y0,y8,y9,y5,re,ut,ue,cm,hk,rv,lmu,xmu,y,q0,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,solo70,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·rcases step53 i (0) with q2|q2
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,q0,q2]
     ·rcases step53 r (10) with q1|q1
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,q1]
      ·rcases h.uCases with q5|⟨q5,j0,j4,j5,f0⟩
       ·rcases step53 k (9) with q8|q8
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,q1,q8]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,g0x0,wax0,wax1,wax2,q2,q1,q5,q8]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,q0,j4]
    ·rcases h.vCases with q2|⟨q2,q6,j1,j2,j8,f4⟩
     ·rcases h.uCases with q1|⟨q1,q9,j6,f2,f3⟩
      ·rcases step53 k (10) with q5|q5
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,q0,q1,q5]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,g0x0,wax0,wax1,wax2,q0,q2,q1,q5]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hg,high.eq,wax0,wax1,wax2,q9,j6]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,q0,q2,q6,f4]
   ·rcases h.vCases with q0|⟨q0,f5,f7,f8,f9,f6⟩
    ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,j1,j2⟩|⟨q2,q6,j1,j2⟩|⟨q2,q6,j1,j2,j8⟩|⟨q2,q6,j1,j2,j8⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q2]
     ·rcases step53 k (13) with q1|q1
      ·rcases step53 r (10) with q5|q5
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,q6,q5]
       ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q2,q6,j1,q1,q5]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q2,q1]
     ·rcases step53 k (13) with q1|q1
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,q0,q6,q1]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,q0,q2,q1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q2,q6]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,q0,q2,q6]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,q0,f5,f6]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·skip
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[solo70,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[solo70,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[solo70,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.cz,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

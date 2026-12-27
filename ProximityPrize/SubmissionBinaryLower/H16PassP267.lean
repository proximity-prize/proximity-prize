import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Strong53
set_option Elab.async false
set_option linter.all false
section ProofsH16PassP267
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payP267:Rules53 .p 16 ⟨576214657,288103274,-272386279,100000200,123622022,-223621622,-65989593,3424552,6050555,50,0,100000000,-58930621,20,5977962,3025253,4323844⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.q.hv.1;have o0:=h.q.hc;have o1:=h.q.hL;have o2:=h.q.hi;have o5:=h.q.hX;have o9:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨j1,q7,j7,f8⟩|⟨j1,q7,j7,f8,g2⟩|⟨j1,q7⟩|⟨j1,q7,j7⟩|⟨j1,q7⟩|⟨j1,q7,j7⟩|⟨j1,q7,j7⟩|⟨j1,q7⟩
  ·linarith only[o0,o2,y8,o9,h.so,h.cz,un,ut,yn,ezr,erz,j1,q7,j7,f8]
  ·linarith only[o0,o2,y8,o9,h.so,un,ut,yn,ezr,erz,j1,q7,j7,f8,g2]
  ·linarith only[o0,o1,o5,o2,y8,h.q.hr,o9,h.cz,re,un,ut,yn,erz,j1,q7]
  ·linarith only[o0,o1,o5,o2,y8,h.q.hr,o9,re,un,ut,yn,erz,j1,q7,j7]
  ·linarith only[o0,o1,o5,o2,y8,h.q.hr,o9,h.cz,re,un,ut,yn,erz,j1,q7]
  ·rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
   ·linarith only[y8,ez,kwz,j1,q0]
   ·linarith only[o0,o1,h.q.he.2,o2,o9,h.so,h.cz,un,ut,ay,ez,az,j1,q7,j7,q0]
  ·linarith only[o0,o1,o5,h.q.he.2,o2,o9,h.so,un,ut,yn,ez,kwz,j1,q7,j7]
  ·linarith only[o0,o1,o5,h.q.he.2,o2,o9,h.so,h.cz,un,ut,yn,ez,kwz,j1,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.q.he.2;have o1:=h.q.hL;have o2:=h.q.hi;have o5:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨j1,q7⟩|⟨j1,q7,j7⟩|⟨j1,q7,j7⟩|⟨j1,q7⟩
  ·rcases hf with q0|q0
   ·linarith only[o1,o5,y6,o2,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,yn,cm,hg,q7,q0]
   ·linarith only[o1,o5,y6,o2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,cm,hg,j1,q7,q0]
  ·rcases hf with q0|q0
   ·linarith only[o1,o5,y6,o2,h.bi,h.so,h.cz,un,ut,uv,yn,cm,hg,q7,j7,q0]
   ·linarith only[o1,o5,y6,o2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,cm,hg,q7,j7,q0]
  ·linarith only[o5,y6,o2,h.bi,h.so,h.cz,un,ut,uv,yn,cm,gr,her,j1,q7,j7]
  ·linarith only[o1,o5,y6,o2,h.bi,h.cz,un,ut,uv,yn,cm,gr,her,hw,j1,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y6:=h.q.he.2;have y8:=h.q.hv.1;have o0:=h.q.hc;have o2:=h.q.hi;have o8:=h.cz;have o9:=h.bi;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o0,y6,o2,y8,h.q.ha,o9,t2,o8,un,ut,yn,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[o0,y6,o2,o9,t2,o8,un,ut,uv,yn,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o0,y6,o2,y8,h.q.ha,o9,t2,o8,un,ut,yn,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o0,y6,o2,o9,t2,o8,un,ut,uv,yn,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,j4,f3,f4,f0,j5⟩
    ·rcases nu with q1|q1
     ·linarith only[o0,y6,o2,y8,h.q.ha,o9,t2,o8,un,ut,yn,hg,hk,wax0,wax1,wax2,wax3,q1]
     ·linarith only[o0,y6,o2,o9,t2,o8,un,ut,yn,hg,hk,wax0,wax1,wax2,wax3,q0,q1]
    ·have vr:=hv q0
     rcases nu with q1|q1
     ·linarith only[o0,y6,o2,o9,t2,o8,y1,yn,hg,hk,wax0,wax1,wax2,wax3,q0,j4,j5,q1]
     ·linarith only[o0,y6,o2,o9,t2,o8,y1,yn,hg,hk,wax0,wax1,wax2,wax3,q0,j5,q1]
   ·rcases h.vCases with q0|⟨q0,j4,f3,f4,f0,j5⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith only[o0,o2,h.q.hr,o9,o8,re,un,ut,yn,hk,q2,wax0,wax1,wax2,q0,q1]
     ·rcases step53 k (0) with q3|q3
      ·rcases step53 b (0) with q6|q6
       ·linarith only[o0,y6,y8,t2,o8,un,ut,yn,hs,q2,wax0,wax1,wax2,q1,q3,q6]
       ·linarith only[o0,y6,o9,t2,o8,re,un,ut,yn,hk,q2,wax0,wax1,wax2,q0,q6]
      ·linarith only[o0,y6,o2,o9,o8,un,ut,yn,hk,q2,wax0,wax1,wax2,q0,q1,q3]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith only[y6,vr,q1]
     ·linarith only[o0,y6,o2,o9,t2,o8,y1,yn,hk,q2,wax0,wax1,wax2,q0,j5,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[y6,o2,y8,h.q.ha,o9,t2,o8,un,ut,yn,cm,hk,hX,lmu,xmu,q2,y,q0]
   ·rcases h.bucket hg with q1|⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4⟩
    ·linarith only[q2,q1]
    ·linarith only[y6,o2,o9,t2,o8,re,un,ut,yn,hk,rv,lmu,xmu,q2,y,q0,q4]
    ·linarith only[y6,o2,o9,t2,o8,re,un,ut,yn,hk,rv,lmu,xmu,y,q0,q1,q4]
    ·linarith only[y6,o2,o9,t2,o8,re,un,ut,yn,hk,rv,lmu,xmu,y,q0,q1,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y6:=h.q.he.2;have y8:=h.q.hv.1;have y9:=h.q.hv.2;have o0:=h.q.hc;have o1:=h.q.hL;have o2:=h.q.hi;have o4:=h.q.ha;have o5:=h.q.hX;have o8:=h.cz;have o9:=h.bi;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,j3⟩|⟨q2,j3⟩|⟨q2,j3⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[y8,y9,o4,h.b0,t2,hg,hw,high.eq,wax0]
   ·linarith only[y8,y9,o4,h.b0,t2,hg,hw,high.eq,wax0]
   ·linarith only[o0,o5,y6,y8,y9,t2,o8,un,ut,yn,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[o0,o1,o5,y6,o2,y8,o9,t2,o8,un,ut,yn,hg,la,high.eq,wax0,wax1]
   ·rcases step53 r (13) with q0|q0
    ·linarith only[o0,y6,o2,y8,o9,o8,un,ut,yn,hg,la,high.eq,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o0,y6,o2,o9,t2,o8,un,ut,yn,hg,la,high.eq,wax0,wax1,wax2,wax3,q0]
   ·rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·linarith only[o0,o1,y6,y8,o4,o9,o8,un,ut,yn,hg,la,high.eq,wax0,wax1,wax2,q0]
    ·rcases h.vCases with q1|⟨q1,q4,q8,j2,j8,f1⟩
     ·linarith only[o0,o1,y6,o2,o9,t2,o8,un,ut,ay,high.eq,q2,wax0,wax1,wax2,q0,q1]
     ·linarith only[o0,o1,o2,o9,o8,y1,yn,ie,high.eq,q2,wax0,wax1,wax2,q0,q1,q4,f1]
   ·linarith only[o0,o5,y6,o2,o9,o8,un,ut,ay,lm,high.eq,high.w2,high.w5,q2,wax0,wax1,wax2]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q0|⟨q0,j4,f3,f4,f0,j5⟩
     ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,q8,j2⟩|⟨q1,q4,q8,j2⟩|⟨q1,q4,q8,j2,j8⟩|⟨q1,q4,q8,j2,j8⟩
      ·linarith only[o0,o1,o5,y6,o2,o4,o9,o8,av,yn,lm,high.eq,q2,wax0,wax1,q0,q1]
      ·rcases step53 k (17) with q3|q3
       ·linarith only[o0,o1,o5,o4,o9,o8,y1,ut,yn,lm,high.eq,q2,wax0,wax1,q0,q8,q3]
       ·linarith only[o0,o1,o5,y6,o2,o4,o9,o8,y1,ut,yn,high.eq,q2,wax1,eq7,q0,q3]
      ·rcases step53 k (17) with q3|q3
       ·linarith only[y6,lm,high.eq,q2,wax0,q0,q4,q3]
       ·linarith only[o0,o1,o5,y6,o2,o4,o9,o8,y1,ut,yn,high.eq,q2,wax1,eq7,q0,q3]
      ·linarith only[o0,o1,o5,y6,y9,o9,o8,y1,ut,ay,lm,high.eq,q2,wax0,wax1,q0,q4]
      ·linarith only[o0,o1,o5,y6,y9,o9,o8,y1,ut,ay,lm,high.eq,q2,wax0,wax1,q0,q4]
     ·linarith only[o0,o1,o5,y6,o2,o9,o8,y1,yn,high.eq,high.w2,q2,wax0,wax1,q0,j4,j5]
    ·linarith only[o0,o1,o5,y6,o2,o9,o8,un,ut,ay,lm,high.eq,high.w2,high.w5,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q0|⟨q0,j4,f3,f4,f0,j5⟩
   ·rcases hb2 q2 with q1|⟨q1,q4⟩|q1
    ·linarith only[o1,o5,y6,o2,y8,o9,t2,o8,un,ut,yn,la,high.eq,q2,j3,y,q1]
    ·linarith only[o5,y6,o2,y8,o9,t2,o8,un,ut,yn,la,high.eq,q2,j3,y,q1,q4]
    ·rcases step53 r (21) with q3|q3
     ·linarith only[o1,o5,y6,y8,o4,o9,o8,un,ut,yn,lm,high.w2,q2,j3,y,q1,q3]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q6|q6
      ·linarith only[y6,q3,q6]
      ·linarith only[o1,o5,y6,o2,o9,o8,un,ut,ay,high.eq,high.w5,q2,j3,y,q0,q1,q6]
   ·rcases hb2 q2 with q1|⟨q1,q4⟩|q1
    ·linarith only[o1,o5,y6,o2,o9,t2,o8,y1,yn,high.eq,q2,j3,y,q0,j4,j5,q1]
    ·linarith only[o5,y6,o2,o9,t2,o8,y1,yn,high.eq,q2,j3,y,q0,j4,j5,q1,q4]
    ·linarith only[o1,o5,y6,o2,o9,o8,y1,yn,high.eq,high.w2,q2,j3,y,q0,j4,j5,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q0|⟨q0,j4,f3,f4,f0,j5⟩
   ·rcases hb3 q2 with q1|⟨q1,q4,q8⟩|q1
    ·linarith only[o1,o5,y6,o2,y8,o9,t2,o8,un,ut,yn,la,high.eq,q2,j3,y,q1]
    ·rcases splitGap53 h.q.hp (by decide) (15) with q3|q3
     ·linarith only[y6,y8,y9,o4,lm,q2,q3]
     ·linarith only[y6,o2,o9,t2,o8,un,ut,ay,high.eq,q2,j3,y,q0,q1,q4,q8,q3]
    ·linarith only[o1,o5,y6,o2,o4,o9,o8,un,ut,yn,lm,high.eq,q2,j3,y,q0,q1]
   ·rcases hb3 q2 with q1|⟨q1,q4,q8⟩|q1
    ·linarith only[o1,o5,y6,o2,o9,t2,o8,y1,yn,high.eq,q2,j3,y,q0,j4,j5,q1]
    ·linarith only[y6,o2,o9,o8,y1,yn,high.eq,high.w2,q2,j3,y,q0,j4,j5,q1,q4,q8]
    ·linarith only[o1,o5,y6,o2,o9,o8,y1,yn,high.eq,high.w2,q2,j3,y,q0,j4,j5,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o1,o5,y6,o2,o9,t2,o8,un,ut,yn,lm,la,high.eq,high.w2,q2,j3,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
theorem passP267 {x:ℕ→ℚ} {z back joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .p ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .p 16 d → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
 (hy:31000≤x 15-2*x 19) (cap:joint≤x 15-2*x 19):Tight71 x z:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have row:=prices ⟨576214657,288103274,-272386279,100000200,123622022,-223621622,-65989593,3424552,6050555,50,0,100000000,-58930621,20,5977962,3025253,4323844⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payP267⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  exfalso
  linarith only[b.hz,b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross13,band.cap,band.cc,band.xx,fee,hy,row]
 ·rw[max_eq_right sig] at fee
  exfalso
  linarith only[gate.short41b,gate.cross13,b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,band.xx,fee,hy,row,sig]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end ProofsH16PassP267
section ProofsH16PassF067
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payF067:Rules53 .f 16 ⟨456040149,163111762,-377255591,100000200,119849754,56738113,-45846919,0,39805591,50,0,100000000,-86731436,20,5097229,0,2211419⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y5:=h.q.he.1;have o0:=h.q.hc;have o1:=h.q.hL;have o2:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o0,y5,o2,h.q.hs,h.bi,h.cz,un,ut,ezr,erz,kz,l0,y0]
  ·linarith only[o0,o1,y5,o2,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   rcases h.neg hz with q0|⟨q0,j4⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with q1|q1
    ·linarith only[h.q.hv.1,ez,kwz,tf,q1]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with q3|q3
     ·linarith only[o0,o1,y5,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,y0,q0,q3]
     ·rcases h.vCases with q6|⟨q6,f9,g0,f5,g1,f2⟩
      ·linarith only[o0,o1,y5,h.bi,h.so,h.cz,un,ut,y0,q0,q1,q3,q6]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       linarith only[o0,o1,y5,o2,h.bi,h.cz,h.pay.pole.1,tf,y0,q0,q6,f5,f2]
   ·rcases splitGap53 h.q.hp (by decide) (2) with q1|q1
    ·linarith only[o0,o1,o2,h.bi,h.cz,un,ut,ez,tf,y0,q0,j4,q1]
    ·linarith only[o0,o1,y5,o2,h.bi,h.cz,un,ut,uv,y0,q0,j4,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j1,q7⟩|⟨j1,q7⟩
  ·rcases more (by omega) with q0|q0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,j1,q7,q0]
   ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,j1,q7,q0]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,j1,q7,q0]
   ·rcases hp with q1|⟨q1,q4⟩|q1
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,q7,q0,q1]
    ·linarith only[h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,av,cm,hg,ie,ef,q7,q0,q1,q4]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,av,cm,ie,her,hw,q7,q0,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y5:=h.q.he.1;have y9:=h.q.hv.2;have o0:=h.q.hc;have o8:=h.cz;have o9:=h.bi;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o0,y5,h.b0,o9,t2,o8,un,ut,av,hg,ie,hk,hL,wax0,wax1,q0]
    ·linarith only[o0,y9,o9,t2,o8,un,ut,uv,hg,ie,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o0,y5,h.b0,o9,t2,o8,un,ut,av,hg,ie,hk,wax0,wax1,wax3,q0]
    ·linarith only[o0,y9,o9,t2,o8,un,ut,uv,hg,ie,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o0,y5,h.b0,o9,t2,o8,un,ut,av,hg,ie,hk,wax0,wax1,wax3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (3) with q1|q1
     ·rcases step53 w (5) with q3|q3
      ·linarith only[o0,h.q.he.2,o9,o8,un,ut,hg,ie,hk,wax0,wax1,wax3,q0,q1,q3]
      ·linarith only[h.q.he.2,h.q.hv.1,y9,hs,q1,q3]
     ·rcases step53 w (4) with q3|q3
      ·linarith only[o0,h.q.hi,o9,o8,un,ut,uv,ie,hk,q2,wax1,wax3,q1,q3]
      ·rcases h.vCases with q6|⟨q6,f9,g0,f5,g1,f2⟩
       ·rcases step53 k (2) with q5|q5
        ·linarith only[o0,h.q.hv.1,t2,o8,un,ut,ie,hk,hs,q2,wax1,wax3,q1,q5]
        ·linarith only[o0,y5,h.q.hi,o9,o8,un,ut,hk,q2,wax1,wax3,q1,q6,q5]
       ·have vr:=hv q6
        linarith only[o0,y9,o9,t2,o8,h.pay.pole.1,ie,hk,q2,wax1,wax3,q3,q6,f2]
   ·linarith only[o0,h.q.hi,h.q.hs,o9,t2,o8,un,ut,ie,hk,rv,q2,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[h.q.ha,h.b0,o9,t2,o8,un,ut,av,cm,ie,hs,rv,lmu,q2,y,q0]
   ·rcases h.bucket hg with q1|⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4⟩
    ·linarith only[q2,q1]
    ·linarith only[y5,h.b0,o9,t2,o8,un,ut,ie,hk,rv,lmu,q2,y,q0,q4]
    ·rcases nearDiv53 nuq with q3|⟨q3,f6⟩
     ·linarith only[h.q.he.2,o9,t2,o8,un,ut,uv,ie,hk,lmu,y,q0,q1,q4,q3]
     ·linarith only[h.q.hi,h.q.hs,o9,t2,o8,un,ut,ie,hk,rv,y,q1,q4,q3,f6]
    ·linarith only[y5,h.b0,o9,t2,o8,un,ut,cm,ie,hk,rv,lmu,y,q0,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y5:=h.q.he.1;have y6:=h.q.he.2;have y8:=h.q.hv.1;have y9:=h.q.hv.2;have o0:=h.q.hc;have o1:=h.q.hL;have o2:=h.q.hi;have o4:=h.q.ha;have o8:=h.cz;have o9:=h.bi;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,j3⟩|⟨q2,j3⟩|⟨q2,j3⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[y8,y9,o4,h.b0,t2,hg,hw,high.eq,wax0]
   ·linarith only[y8,y9,o4,h.b0,t2,hg,hw,high.eq,wax0]
   ·linarith only[o0,y8,o4,t2,o8,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with q0|q0
    ·linarith only[o0,o1,y8,t2,o8,un,ut,av,hg,ie,la,high.eq,wax0,wax1,q0]
    ·rcases h.vCases with q1|⟨q1,q4,q8,j2,j8,f1⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with q3|q3
      ·linarith only[o0,o1,o2,o9,o8,un,ut,hg,la,high.eq,wax0,wax1,q0,q1,q3]
      ·linarith only[o0,o1,y5,o2,o9,t2,o8,un,ut,q2,wax0,wax1,q1,q3]
     ·rcases splitGap53 h.q.hp (by decide) (7) with q3|q3
      ·linarith only[y6,hg,high.eq,wax0,q4,j2,q3]
      ·linarith only[o2,ie,hw,high.eq,q2,q1,q4,q3]
   ·linarith only[o0,y5,h.b0,o9,t2,o8,un,ut,av,hg,ie,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·linarith only[o0,o1,y8,o9,o8,un,ut,av,hg,ie,la,high.eq,wax0,wax2,q0]
    ·rcases h.vCases with q1|⟨q1,q4,q8,j2,j8,f1⟩
     ·rcases step53 k (10) with q3|q3
      ·linarith only[o0,o1,y8,h.b0,t2,o8,un,ut,ie,q2,wax0,wax2,q0,q3]
      ·linarith only[o0,o1,y5,o2,o9,o8,un,ut,q2,wax0,wax2,q0,q1,q3]
     ·linarith only[o0,o1,o2,o9,o8,y1,ie,high.eq,q2,wax0,wax2,q0,q1,q4,f1]
   ·rcases h.vCases with q0|⟨q0,j4,f3,f4,f0,j5⟩
    ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,q8,j2⟩|⟨q1,q4,q8,j2⟩|⟨q1,q4,q8,j2,j8⟩|⟨q1,q4,q8,j2,j8⟩
     ·linarith only[o0,y5,o9,o8,av,ie,lm,high.eq,high.w2,q2,wax0,wax1,wax2,q0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (5) with q3|q3
      ·rcases step53 r (10) with q6|q6
       ·linarith only[y8,y9,o4,hg,lm,high.eq,q4,q6]
       ·linarith only[o0,o4,o9,o8,y1,ut,high.eq,q2,wax0,wax1,wax2,q0,q8,q3,q6]
      ·linarith only[o0,y5,o2,o9,o8,y1,ut,high.eq,q2,wax0,wax1,wax2,q0,q4,q3]
     ·rcases step53 k (13) with q3|q3
      ·linarith only[y6,lm,high.eq,q2,wax0,q0,q4,q3]
      ·linarith only[o0,o2,o4,o9,o8,y1,ut,hg,high.eq,wax0,wax1,wax2,q0,q8,q3]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·linarith only[y8,ay,ie,lm,high.eq,q4,q3]
      ·rcases step53 p (71) with q6|q6
       ·rcases step53 r (11) with q5|q5
        ·linarith only[y8,y9,ya,hg,ie,lm,q3,q5]
        ·rcases step53 k (13) with q9|q9
         ·rcases step53 e (0) with j0|j0
          ·linarith only[y8,ie,lm,high.eq,q2,wax0,q9,j0]
          ·linarith only[o0,o9,o8,y1,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q8,q5,j0]
         ·linarith only[o0,y5,o2,o9,o8,y1,ut,high.eq,q2,wax0,wax1,wax2,q0,j2,q6,q9]
       ·rcases step53 w (22) with q5|q5
        ·linarith only[y5,ya,hg,high.eq,q4,q3,q5]
        ·rcases step53 r (12) with q9|q9
         ·rcases step53 e (0) with j0|j0
          ·linarith only[y8,ie,lm,high.eq,q2,q5,q9,j0]
          ·linarith only[o0,y9,o9,o8,y1,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q5,j0]
         ·linarith only[o0,y5,o2,o9,o8,y1,ut,high.w5,q2,wax0,wax1,wax2,q0,q9]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·linarith only[y8,ay,ie,lm,high.eq,q4,q3]
      ·rcases step53 p (71) with q6|q6
       ·rcases step53 r (11) with q5|q5
        ·linarith only[y8,y9,ya,hg,ie,lm,q3,q5]
        ·rcases step53 k (13) with q9|q9
         ·rcases step53 e (0) with j0|j0
          ·linarith only[y8,ie,lm,high.eq,q2,wax0,q9,j0]
          ·linarith only[o0,o9,o8,y1,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q8,q5,j0]
         ·linarith only[o0,y5,o2,o9,o8,y1,ut,high.eq,q2,wax0,wax1,wax2,q0,j2,q6,q9]
       ·rcases step53 w (22) with q5|q5
        ·linarith only[y5,ya,hg,high.eq,q4,q3,q5]
        ·rcases step53 r (12) with q9|q9
         ·rcases step53 e (0) with j0|j0
          ·linarith only[y8,ie,lm,high.eq,q2,q5,q9,j0]
          ·linarith only[o0,y9,o9,o8,y1,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q5,j0]
         ·linarith only[o0,y5,o2,o9,o8,y1,ut,high.w5,q2,wax0,wax1,wax2,q0,q9]
    ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,q8,j2⟩|⟨q1,q4,q8,j2⟩|⟨q1,q4,q8,j2,j8⟩|⟨q1,q4,q8,j2,j8⟩
     ·linarith only[f0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (5) with q3|q3
      ·linarith only[y6,y9,hg,high.eq,high.w2,q0,j4,q3]
      ·linarith only[o0,o2,o9,o8,y1,ie,high.eq,q2,wax0,wax1,wax2,q0,j4,j5,q3]
     ·linarith only[y6,o2,high.w2,q0,j4,q8]
     ·linarith only[ie,high.w2,q0,j4,q4]
     ·linarith only[ie,high.w2,q0,j4,q4]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o0,o1,o2,o9,o8,un,ut,ie,lm,high.eq,high.w2,high.w5,q2,wax0,y7]
    ·linarith only[o0,o1,o2,o9,o8,un,ut,ie,lm,high.eq,high.w2,high.w5,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o1,y5,o4,h.b0,o9,t2,o8,un,ut,av,high.eq,high.w2,q2,j3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o1,y5,o4,h.b0,o9,t2,o8,un,ut,av,high.eq,high.w2,q2,j3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o1,o2,o9,o8,un,ut,av,cm,ie,lm,la,high.eq,high.w2,j3,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
theorem passF067 {x:ℕ→ℚ} {z back joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .f ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .f 16 d → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
 (ly:x 15-2*x 19≤11200) (cap:joint≤x 15-2*x 19):Tight71 x z:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have row:=prices ⟨456040149,163111762,-377255591,100000200,119849754,56738113,-45846919,0,39805591,50,0,100000000,-86731436,20,5097229,0,2211419⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payF067⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  constructor
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.n3,b.p8,b.p10,gate.short41b,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.short63,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.p8,b.p10,gate.short41b,ri,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.cross3,gate.cross15,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,gate.short41b,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,b.r3,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.hz,b.n3,b.short39,b.r0,b.r3,gate.cross13,ri,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.short63,mn,ly,fee,row,band.cc,band.xx,cap]
  ·by_contra! bad
   obtain ⟨bad0,bad1⟩:=bad
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,b.r3,gate.cross3,mn,bad0,ly,fee,row,band.cc,band.xx,cap]
 ·rw[max_eq_right sig] at fee
  constructor
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.n3,b.p8,b.p10,gate.short41b,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.short63,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.p8,b.p10,gate.short41b,ri,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.cross3,gate.cross15,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,gate.short41b,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.short39,b.r0,ri,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.short63,mn,ly,fee,row,band.cc,band.xx,cap]
  ·by_contra! bad
   obtain ⟨bad0,bad1⟩:=bad
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,gate.cross3,mn,bad0,ly,fee,row,band.cc,band.xx,cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end ProofsH16PassF067
section ProofsH16PassF167
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payF167:Rules53 .f 16 ⟨446484530,163111762,-409856911,100000200,119849754,-182572903,-45846919,0,39805591,239311066,0,100000000,-86731436,20,5097229,0,2211419⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y5:=h.q.he.1;have y6:=h.q.he.2;have y8:=h.q.hv.1;have o0:=h.q.hc;have o1:=h.q.hL;have o2:=h.q.hi;have o8:=h.cz;have o9:=h.bi;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[o0,o2,y8,o9,o8,un,ut,ezr,erz,kz,t0,l0,y0]
  ·linarith only[o0,o1,y5,o2,y8,o9,o8,un,ut,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
   ·linarith only[y8,ez,kwz,tf,q0]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (3) with q3|q3
     ·linarith only[y8,ez,kwz,q1,q3]
     ·rcases splitMultiple53 hb0 (by decide) (-3) with q6|q6
      ·linarith only[o0,o1,y6,o2,o9,o8,un,ut,ez,kz,kwz,y0,q6]
      ·rcases h.neg hz with q5|⟨q5,j6⟩
       ·rcases h.vCases with q9|⟨q9,g5,g6,g3,g7,g4⟩
        ·linarith only[o0,o1,y6,o2,o9,t2,o8,un,ut,y0,q3,q6,q9]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q9
         linarith only[o0,o1,o2,o9,o8,y1,y0,q1,q5,q9,g3,g4,ve]
       ·linarith only[o0,o1,o2,o9,o8,un,ut,uv,ez,y0,q1,q5,j6]
    ·rcases h.neg hz with q3|⟨q3,f6⟩
     ·rcases h.vCases with q6|⟨q6,f9,g0,f5,g1,f2⟩
      ·rcases h.zeros60 with ⟨q5,j6⟩|⟨q5,j6⟩|⟨q5,j6,j9,f7⟩|⟨q5,j6,j9,f7⟩|⟨q5,j6,j9,f7⟩|⟨q5,j6,j9,f7⟩|⟨q5,j6,j9,f7⟩
       ·linarith only[o0,o1,y6,o2,o9,t2,o8,uk,y0,q0,q1,q6,q5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
        ·rcases step53 w (0) with j0|j0
         ·linarith only[o0,o1,y5,o2,o9,o8,y1,ut,y0,q0,q1,q6,j0]
         ·linarith only[o0,o1,y8,h.q.hv.2,t2,o8,y1,ut,ay,ez,tf,y0,j6,q9,j0]
        ·rcases step53 w (0) with j0|j0
         ·linarith only[o0,o1,y5,o2,o9,o8,y1,ut,y0,q0,q1,q6,j0]
         ·linarith only[o0,o1,y6,y8,o9,t2,o8,y1,ut,ez,tf,y0,j0]
       ·linarith only[o0,o1,y6,o2,o9,t2,o8,y1,ut,tf,y0,q6,j6,j9]
       ·linarith only[o0,o1,y6,o2,o9,t2,o8,y1,ut,tf,y0,q6,j6,j9]
       ·linarith only[o0,o1,y6,o2,o9,t2,o8,y1,ut,tf,y0,q6,j6,j9]
       ·linarith only[o0,o1,y6,o2,o9,t2,o8,y1,ut,tf,y0,q6,j6,j9]
       ·linarith only[o0,o1,y6,o2,o9,t2,o8,y1,ut,tf,y0,q6,j6,j9]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       linarith only[o0,o1,o2,o9,o8,y1,tf,y0,q3,q6,f5,f2,ve]
     ·rcases splitGap53 h.q.hp (by decide) (2) with q6|q6
      ·rcases h.vCases with q5|⟨q5,j6,j9,f7,g8,g9⟩
       ·linarith only[o0,o1,o2,o9,o8,un,ut,y0,q0,q1,q3,f6,q5]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
        linarith only[tf,f6,q6,q5,ve]
      ·linarith only[o0,o1,y5,o2,o9,o8,un,ut,uv,y0,q1,q3,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j1,q7⟩|⟨j1,q7⟩
  ·rcases more (by omega) with q0|q0
   ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,av,yn,ya,cm,hg,ie,j1,q7,q0]
   ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,j1,q7,q0]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,j1,q7,q0]
   ·rcases hp with q1|⟨q1,q4⟩|q1
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,q7,q0,q1]
    ·linarith only[h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,ef,q7,q0,q1,q4]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,av,cm,ie,her,hw,q7,q0,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y5:=h.q.he.1;have o0:=h.q.hc;have o2:=h.q.hi;have o8:=h.cz;have o9:=h.bi;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o0,y5,h.b0,o9,t2,o8,un,ut,av,hg,ie,hk,hL,wax0,wax1,q0]
    ·linarith only[o0,h.q.hv.2,o9,t2,o8,un,ut,uv,hg,ie,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o0,y5,h.b0,o9,t2,o8,un,ut,av,hg,ie,hk,wax0,wax1,wax3,q0]
    ·linarith only[o0,h.q.hv.2,o9,t2,o8,un,ut,uv,hg,ie,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o0,y5,h.b0,o9,t2,o8,un,ut,av,hg,ie,hk,wax0,wax1,wax3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (3) with q1|q1
     ·rcases step53 w (5) with q3|q3
      ·linarith only[o0,h.q.he.2,o9,o8,un,ut,hg,ie,hk,wax0,wax1,wax3,q0,q1,q3]
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hs,q1,q3]
     ·rcases step53 w (4) with q3|q3
      ·linarith only[o0,o2,o9,o8,un,ut,uv,ie,hk,q2,wax1,wax3,q1,q3]
      ·rcases h.vCases with q6|⟨q6,f9,g0,f5,g1,f2⟩
       ·rcases step53 k (2) with q5|q5
        ·linarith only[o0,h.q.hv.1,t2,o8,un,ut,ie,hk,hs,q2,wax1,wax3,q1,q5]
        ·linarith only[o0,y5,o2,o9,o8,un,ut,hk,q2,wax1,wax3,q1,q6,q5]
       ·have vr:=hv q6
        rcases step53 k (4) with q5|q5
        ·linarith only[q3,f5,q5]
        ·linarith only[o0,o2,o9,o8,h.pay.pole.1,ie,hk,q2,wax1,wax3,q3,q6,f2,q5]
   ·linarith only[o0,o2,h.q.hs,o9,t2,o8,un,ut,ie,hk,rv,q2,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[h.q.ha,h.b0,o9,t2,o8,un,ut,av,cm,ie,hs,rv,lmu,q2,y,q0]
   ·rcases h.bucket hg with q1|⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4⟩
    ·linarith only[q2,q1]
    ·linarith only[y5,h.b0,o9,t2,o8,un,ut,ie,hk,rv,lmu,q2,y,q0,q4]
    ·rcases nearDiv53 nuq with q3|⟨q3,f6⟩
     ·linarith only[h.q.he.2,o9,t2,o8,un,ut,uv,ie,hk,lmu,y,q0,q1,q4,q3]
     ·linarith only[o2,h.q.hs,o9,t2,o8,un,ut,ie,hk,rv,y,q1,q4,q3,f6]
    ·linarith only[y5,h.b0,o9,t2,o8,un,ut,cm,ie,hk,rv,lmu,y,q0,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y5:=h.q.he.1;have y6:=h.q.he.2;have y8:=h.q.hv.1;have y9:=h.q.hv.2;have o0:=h.q.hc;have o1:=h.q.hL;have o2:=h.q.hi;have o4:=h.q.ha;have o8:=h.cz;have o9:=h.bi;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,j3⟩|⟨q2,j3⟩|⟨q2,j3⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[y8,y9,o4,h.b0,t2,hg,hw,high.eq,wax0]
   ·linarith only[y8,y9,o4,h.b0,t2,hg,hw,high.eq,wax0]
   ·linarith only[o0,y8,o4,t2,o8,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with q0|q0
    ·linarith only[o0,o1,y8,t2,o8,un,ut,av,hg,ie,la,high.eq,wax0,wax1,q0]
    ·rcases h.vCases with q1|⟨q1,q4,q8,j2,j8,f1⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with q3|q3
      ·linarith only[o0,o1,o2,o9,o8,un,ut,hg,la,high.eq,wax0,wax1,q0,q1,q3]
      ·linarith only[o0,o1,y5,o2,o9,t2,o8,un,ut,q2,wax0,wax1,q1,q3]
     ·rcases splitGap53 h.q.hp (by decide) (7) with q3|q3
      ·linarith only[y6,hg,high.eq,wax0,q4,j2,q3]
      ·linarith only[o2,ie,hw,high.eq,q2,q1,q4,q3]
   ·linarith only[o0,y5,h.b0,o9,t2,o8,un,ut,av,hg,ie,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·linarith only[o0,o1,y8,o9,o8,un,ut,av,hg,ie,la,high.eq,wax0,wax2,q0]
    ·rcases h.vCases with q1|⟨q1,q4,q8,j2,j8,f1⟩
     ·rcases step53 k (10) with q3|q3
      ·linarith only[o0,o1,y8,h.b0,t2,o8,un,ut,ie,q2,wax0,wax2,q0,q3]
      ·linarith only[o0,o1,y5,o2,o9,o8,un,ut,q2,wax0,wax2,q0,q1,q3]
     ·linarith only[o0,o1,o2,o9,o8,y1,ie,high.eq,q2,wax0,wax2,q0,q1,q4,f1]
   ·rcases h.vCases with q0|⟨q0,j4,f3,f4,f0,j5⟩
    ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,q8,j2⟩|⟨q1,q4,q8,j2⟩|⟨q1,q4,q8,j2,j8⟩|⟨q1,q4,q8,j2,j8⟩
     ·linarith only[o0,y5,o9,o8,av,ie,lm,high.eq,high.w2,q2,wax0,wax1,wax2,q0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (5) with q3|q3
      ·rcases step53 r (10) with q6|q6
       ·linarith only[y8,y9,o4,hg,lm,high.eq,q4,q6]
       ·linarith only[o0,o4,o9,o8,y1,ut,high.eq,q2,wax0,wax1,wax2,q0,q8,q3,q6]
      ·linarith only[o0,y5,o2,o9,o8,y1,ut,high.eq,q2,wax0,wax1,wax2,q0,q4,q3]
     ·rcases step53 k (13) with q3|q3
      ·linarith only[y6,lm,high.eq,q2,wax0,q0,q4,q3]
      ·linarith only[o0,o2,o4,o9,o8,y1,ut,hg,high.eq,wax0,wax1,wax2,q0,q8,q3]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·linarith only[y8,ay,ie,lm,high.eq,q4,q3]
      ·rcases step53 p (71) with q6|q6
       ·rcases step53 r (11) with q5|q5
        ·linarith only[y8,y9,ya,hg,ie,lm,q3,q5]
        ·rcases step53 k (13) with q9|q9
         ·rcases step53 e (0) with j0|j0
          ·linarith only[y8,ie,lm,high.eq,q2,wax0,q9,j0]
          ·linarith only[o0,o9,o8,y1,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q8,q5,j0]
         ·linarith only[o0,y5,o2,o9,o8,y1,ut,high.eq,q2,wax0,wax1,wax2,q0,j2,q6,q9]
       ·rcases step53 w (22) with q5|q5
        ·linarith only[y5,ya,hg,high.eq,q4,q3,q5]
        ·rcases step53 r (12) with q9|q9
         ·rcases step53 e (0) with j0|j0
          ·linarith only[y8,ie,lm,high.eq,q2,q5,q9,j0]
          ·linarith only[o0,y9,o9,o8,y1,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q5,j0]
         ·linarith only[o0,y5,o2,o9,o8,y1,ut,high.w5,q2,wax0,wax1,wax2,q0,q9]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·linarith only[y8,ay,ie,lm,high.eq,q4,q3]
      ·rcases step53 p (71) with q6|q6
       ·rcases step53 r (11) with q5|q5
        ·linarith only[y8,y9,ya,hg,ie,lm,q3,q5]
        ·rcases step53 k (13) with q9|q9
         ·rcases step53 e (0) with j0|j0
          ·linarith only[y8,ie,lm,high.eq,q2,wax0,q9,j0]
          ·linarith only[o0,o9,o8,y1,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q8,q5,j0]
         ·linarith only[o0,y5,o2,o9,o8,y1,ut,high.eq,q2,wax0,wax1,wax2,q0,j2,q6,q9]
       ·rcases step53 w (22) with q5|q5
        ·linarith only[y5,ya,hg,high.eq,q4,q3,q5]
        ·rcases step53 r (12) with q9|q9
         ·rcases step53 e (0) with j0|j0
          ·linarith only[y8,ie,lm,high.eq,q2,q5,q9,j0]
          ·linarith only[o0,y9,o9,o8,y1,ut,lm,high.eq,q2,wax0,wax1,wax2,q0,q5,j0]
         ·linarith only[o0,y5,o2,o9,o8,y1,ut,high.w5,q2,wax0,wax1,wax2,q0,q9]
    ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,q8,j2⟩|⟨q1,q4,q8,j2⟩|⟨q1,q4,q8,j2,j8⟩|⟨q1,q4,q8,j2,j8⟩
     ·linarith only[f0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (5) with q3|q3
      ·linarith only[y6,y9,hg,high.eq,high.w2,q0,j4,q3]
      ·linarith only[o0,o2,o9,o8,y1,ie,high.eq,q2,wax0,wax1,wax2,q0,j4,j5,q3]
     ·linarith only[y6,o2,high.w2,q0,j4,q8]
     ·linarith only[ie,high.w2,q0,j4,q4]
     ·linarith only[ie,high.w2,q0,j4,q4]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o0,o1,o2,o9,o8,un,ut,ie,lm,high.eq,high.w2,high.w5,q2,wax0,y7]
    ·linarith only[o0,o1,o2,o9,o8,un,ut,ie,lm,high.eq,high.w2,high.w5,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o1,y5,h.b0,o9,t2,o8,un,ut,av,ie,high.eq,high.w2,q2,j3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o1,y5,h.b0,o9,t2,o8,un,ut,av,ie,high.eq,high.w2,q2,j3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o1,o2,o9,o8,un,ut,av,cm,ie,lm,la,high.eq,high.w2,j3,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
theorem passF167 {x:ℕ→ℚ} {z back joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .f ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .f 16 d → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
 (hy:11200≤x 15-2*x 19) (ly:x 15-2*x 19≤31000) (cap:320*joint≤2097152+133*(x 15-2*x 19)):Tight71 x z:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have row:=prices ⟨446484530,163111762,-409856911,100000200,119849754,-182572903,-45846919,0,39805591,239311066,0,100000000,-86731436,20,5097229,0,2211419⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payF167⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  constructor
  ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,band.cap,band.cc,fee,cap,mn,row]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.p8,b.p10,b.tight42,gate.short63,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,band.cap,band.cc,fee,cap,mn,row]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.cross3,gate.cross15,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,gate.short41b,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,b.r3,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.hz,b.n1,b.n3,b.r0,b.r3,gate.short41b,gate.cross15,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.short41b,mn,ly,fee,row,band.cc,band.xx,cap]
  ·by_contra! bad
   obtain ⟨bad0,bad1⟩:=bad
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,b.r3,gate.cross3,mn,bad0,ly,fee,row,band.cc,band.xx,cap]
 ·rw[max_eq_right sig] at fee
  constructor
  ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,fee,cap,mn,row,sig]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.p8,b.p10,b.tight42,gate.short63,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,fee,cap,mn,row,sig]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.cross3,gate.cross15,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,gate.short41b,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,gate.short41b,band.cc,fee,ly,cap,mn,row,sig]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.short41b,mn,ly,fee,row,band.cc,band.xx,cap]
  ·by_contra! bad
   obtain ⟨bad0,bad1⟩:=bad
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,gate.cross3,mn,bad0,ly,fee,row,band.cc,band.xx,cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end ProofsH16PassF167

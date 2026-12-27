import ProximityPrize.SubmissionBinaryLower.SB73F16x209n0A
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
section ProofsH16PassF267
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payF267:Rules53 .f 16 ⟨612512162,306256251,-289697742,100000200,137592151,-237591751,-43396982,0,30859061,50,0,100000000,-89713613,20,9570495,0,1714389⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w1:=h.q.hc;have w3:=h.q.hL;have w4:=h.q.hi;have m1:=h.cz;have m2:=h.bi;have m4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[w1,w4,t9,m2,m1,un,ut,ezr,erz,kz,t0,l0,y0]
  ·linarith only[w1,w3,h.q.he.1,w4,t9,m2,m1,un,ut,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
   ·linarith only[t9,ez,kwz,tf,q0]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with q1|q1
    ·linarith only[w1,w3,w4,m2,m1,un,ut,uk,ez,kz,kwz,y0,q1]
    ·rcases h.vCases with q2|⟨q2,j2,o3,o0,o4,y2⟩
     ·rcases h.zeros60 with ⟨q7,j6⟩|⟨q7,j6⟩|⟨q7,j6,y3,y5⟩|⟨q7,j6,y3,y5⟩|⟨q7,j6,y3,y5⟩|⟨q7,j6,y3,y5⟩|⟨q7,j6,y3,y5⟩
      ·linarith only[w1,w3,t8,w4,m2,m4,m1,uk,y0,q0,q1,q2,q7]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
       ·linarith only[w1,w3,w4,m2,m4,m1,t3,ut,ay,y0,q0,q1,q2,j6,q9]
       ·rcases step53 w (0) with j9|j9
        ·linarith only[w1,w3,w4,m2,m1,t3,ut,kwz,y0,q0,q1,q2,j9]
        ·linarith only[w1,w3,t8,w4,t9,m2,m4,m1,t3,ut,tf,y0,j9]
      ·linarith only[w1,w3,t8,w4,m2,m4,m1,t3,ut,tf,y0,q2,j6,y3]
      ·linarith only[w1,w3,t8,w4,m2,m4,m1,t3,ut,tf,y0,q2,j6,y3]
      ·linarith only[w1,w3,t8,w4,m2,m4,m1,t3,ut,tf,y0,q2,j6,y3]
      ·linarith only[w1,w3,t8,w4,m2,m4,m1,t3,ut,tf,y0,q2,j6,y3]
      ·linarith only[w1,w3,t8,w4,m2,m4,m1,t3,ut,tf,y0,q2,j6,y3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith only[w1,w3,w4,m2,m1,t3,kz,kwz,y0,q0,q2,y2,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩
  ·rcases more (by omega) with q0|q0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,av,cm,hg,q3,q5,q0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,q3,q5,q0]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,gr,her,q3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w1:=h.q.hc;have w4:=h.q.hi;have m1:=h.cz;have m2:=h.bi;have m4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[w1,t8,w4,t9,h.q.ha,m2,m4,m1,un,ut,hg,hk,hL,wax0,wax1,q0]
    ·linarith only[w1,t8,w4,m2,m4,m1,un,ut,uv,hg,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[w1,t8,w4,t9,h.q.ha,m2,m4,m1,un,ut,hg,hk,wax0,wax1,wax3,q0]
    ·linarith only[w1,t8,w4,m2,m4,m1,un,ut,uv,hg,hk,wax0,wax1,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,j0,j3,j8,y6,y1⟩
    ·rcases nu with q1|q1
     ·linarith only[w1,t8,w4,t9,h.q.ha,m2,m4,m1,un,ut,hg,hk,wax0,wax1,wax3,q1]
     ·rcases splitGap53 h.q.hp (by decide) (3) with q2|q2
      ·linarith only[w1,t8,m2,m4,m1,un,ut,hg,hk,wax0,wax1,wax3,q0,q1,q2]
      ·linarith only[w1,t8,w4,m2,m4,m1,un,ut,hk,q4,wax1,wax3,q0,q2]
    ·have vr:=hv q0
     rcases nu with q1|q1
     ·linarith only[w1,t8,w4,m2,m4,m1,t3,hg,hs,wax0,wax1,wax3,q0,j0,y1,q1]
     ·rcases splitGap53 h.q.hp (by decide) (3) with q2|q2
      ·linarith only[t8,h.q.hv.2,hg,wax0,q0,q1,q2]
      ·rcases step53 w (4) with q7|q7
       ·linarith only[w1,w4,m2,m1,t3,ie,hk,q4,wax1,wax3,q0,y1,q2,q7]
       ·linarith only[w1,t8,w4,m2,m4,m1,t3,hk,q4,wax1,wax3,q0,y1,q7]
   ·rcases h.vCases with q0|⟨q0,j0,j3,j8,y6,y1⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith only[w1,w4,h.q.hr,m2,m1,re,un,ut,hk,q4,wax0,wax2,q0,q1]
     ·rcases step53 k (0) with q2|q2
      ·linarith only[w1,t8,t9,m2,m4,m1,re,un,ut,q4,wax0,wax2,q1,q2]
      ·linarith only[w1,t8,w4,m2,m1,un,ut,hk,q4,wax0,wax2,q0,q1,q2]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith only[t8,vr,q1]
     ·linarith only[w1,t8,w4,m2,m4,m1,t3,hk,q4,wax0,wax2,q0,y1,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t8,w4,h.q.ha,m2,m4,m1,un,ut,av,ue,cm,hs,lmu,q4,y,q0]
   ·rcases h.bucket hg with q1|⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6⟩
    ·linarith only[q4,q1]
    ·rcases h.vCases with q2|⟨q2,j2,o3,o0,o4,y2⟩
     ·rcases nearDiv53 nuq with q7|⟨q7,j6⟩
      ·linarith only[t8,w4,m2,m4,m1,un,ut,hk,lmu,q4,y,q0,q6,q2,q7]
      ·linarith only[t8,w4,m2,m4,m1,un,ut,ue,hk,q4,y,q6,q2,q7,j6]
     ·have vr:=hv q2
      rcases nearDiv53 nuq with q7|⟨q7,j6⟩
      ·linarith only[t8,w4,m2,m4,m1,t3,hk,lmu,q4,y,q0,q6,q2,y2,q7]
      ·linarith only[t8,w4,m2,m4,m1,t3,hk,q4,y,q6,q2,y2,vr,q7,j6]
    ·rcases h.vCases with q2|⟨q2,j2,o3,o0,o4,y2⟩
     ·rcases nearDiv53 nuq with q7|⟨q7,j6⟩
      ·linarith only[t8,w4,m2,m4,m1,un,ut,hk,lmu,y,q0,q1,q6,q2,q7]
      ·rcases step53 w (0) with q9|q9
       ·linarith only[w4,h.q.hr,m2,m1,re,un,ut,hk,y,q1,q6,q2,q7,j6,q9]
       ·rcases step53 k (0) with j9|j9
        ·linarith only[t8,t9,m2,m4,m1,re,un,ut,y,q1,q6,q7,j6,q9,j9]
        ·linarith only[t8,w4,m2,m1,un,ut,hk,y,q1,q6,q2,q7,j6,q9,j9]
     ·have vr:=hv q2
      rcases nearDiv53 nuq with q7|⟨q7,j6⟩
      ·linarith only[t8,w4,m2,m4,m1,t3,hk,lmu,y,q0,q1,q6,q2,y2,q7]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q9|q9
       ·linarith only[t8,vr,q9]
       ·linarith only[t8,w4,m2,m4,m1,t3,hk,y,q1,q6,q2,y2,q7,j6,q9]
    ·linarith only[t8,w4,m2,m4,m1,un,ut,ue,cm,hk,rv,lmu,y,q0,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w0:=h.q.hv.2;have w1:=h.q.hc;have w3:=h.q.hL;have w4:=h.q.hi;have w7:=h.q.ha;have m1:=h.cz;have m2:=h.bi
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
   ·linarith only[t9,w0,w7,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[t9,w0,w7,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[w1,t8,t9,w0,h.so,m1,un,ut,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with q0|q0
    ·linarith only[w1,w3,t8,t9,w7,h.b0,m1,un,ut,hg,la,high.eq,wax0,wax1,q0]
    ·rcases h.vCases with q1|⟨q1,q6,j1,j4,y8,o1⟩
     ·linarith only[w1,w3,t8,w4,m2,h.so,m1,un,ut,q4,wax0,wax1,q0,q1]
     ·linarith only[w1,w3,t8,w4,m2,h.so,m1,t3,hg,high.eq,wax0,wax1,q1,q6,o1]
   ·linarith only[w1,t8,w4,t9,w7,m2,m1,un,ut,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (11) with q0|q0
    ·linarith only[w1,w3,t8,t9,h.b0,m1,un,ut,av,hg,la,high.eq,wax0,wax2,q0]
    ·rcases h.vCases with q1|⟨q1,q6,j1,j4,y8,o1⟩
     ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
      ·linarith only[t8,q0,q2]
      ·linarith only[w1,w3,t8,w4,m2,h.so,m1,un,ut,q4,wax0,wax2,q1,q2]
     ·rcases step53 r (12) with q2|q2
      ·linarith only[hg,high.eq,wax0,q6,j4,q2]
      ·linarith only[w1,w3,t8,w4,m2,m1,t3,high.eq,q4,wax0,wax2,q1,q6,o1,q2]
   ·rcases h.vCases with q0|⟨q0,j0,j3,j8,y6,y1⟩
    ·rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j1,j4⟩|⟨q1,q6,j1,j4⟩|⟨q1,q6,j1,j4,y8⟩|⟨q1,q6,j1,j4,y8⟩
     ·linarith only[w1,t8,w4,w7,m2,m1,av,lm,high.eq,q4,wax0,wax1,wax2,q0,q1]
     ·rcases step53 k (13) with q2|q2
      ·linarith only[w1,w7,m2,m1,t3,ut,lm,high.eq,q4,wax0,wax1,wax2,q0,j1,q2]
      ·linarith only[w1,t8,w4,w7,m2,m1,t3,ut,hg,high.eq,wax0,wax1,wax2,q0,q2]
     ·rcases step53 k (13) with q2|q2
      ·linarith only[t8,lm,high.eq,q4,wax0,q0,q6,q2]
      ·linarith only[w1,t8,w4,w7,m2,m1,t3,ut,hg,high.eq,wax0,wax1,wax2,q0,q2]
     ·linarith only[w1,t8,w0,m2,m1,t3,ut,lm,high.eq,q4,wax0,wax1,wax2,q0,q6]
     ·linarith only[w1,t8,w0,m2,m1,t3,ut,lm,high.eq,q4,wax0,wax1,wax2,q0,q6]
    ·linarith only[w1,t8,w4,m2,m1,t3,high.eq,high.w2,q4,wax0,wax1,wax2,q0,j0,y1]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[w1,w3,t8,w4,m2,m1,un,ut,av,lm,high.eq,high.w2,q4,wax0,y7]
    ·linarith only[w1,w3,t8,w4,m2,m1,un,ut,av,lm,high.eq,high.w2,q4,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w3,t8,w4,m2,m1,un,ut,av,lm,la,high.eq,high.w2,q4,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w3,t8,w4,m2,m1,un,ut,av,lm,la,high.eq,high.w2,q4,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w3,t8,w4,m2,m1,un,ut,av,lm,la,high.eq,high.w2,q4,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
theorem passF267 {x:ℕ→ℚ} {z back joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .f ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .f 16 d → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
 (hy:31000≤x 15-2*x 19) (cap:joint≤x 15-2*x 19):Tight71 x z:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have row:=prices ⟨612512162,306256251,-289697742,100000200,137592151,-237591751,-43396982,0,30859061,50,0,100000000,-89713613,20,9570495,0,1714389⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payF267⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  exfalso
  rcases (band.pair1671 rfl).1 with hy73|⟨j73,_⟩
  ·linarith only[fee,cap,row,gate.short41b,gate.cross13,b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cc,hy73]
  ·have paySB73F16x209n0A:=prices ⟨940608,940608,-1002496,316548,419452,-736000,-154556,0,99486,531392,0,102304,-283386,0,29394,0,5527⟩ ⟨by decide,by decide,by decide,SB73F16x209n0A⟩
   norm_num[Line53.total,Line53.offset] at paySB73F16x209n0A
   linarith only[fee,hy,gate.short41b,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cc,paySB73F16x209n0A,j73]
 ·rw[max_eq_right sig] at fee
  exfalso
  linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,gate.cross13,band.cap,band.cc,fee,hy,row,sig]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end ProofsH16PassF267
section ProofsStableA6463
namespace ProximityPrize.SubmissionBinaryLower
namespace _F518_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def ic:=a (a (a (a (a (a (m 313513874 (s v0 v1)) (m 156757107 v1)) (m (-245700146) v2)) (m 61425261 v3)) (m 61425411 (s v4 v5))) (m (-49899751) v6)) (m (-11504097) (s v7 v5))
def ie:=a (a (a (a (a (a (m 100000360 (s v0 v1)) (m 350 v1)) (m (-93793538) v2)) (m 40303022 v3)) (m 37277047 (s v4 v5))) (m (-30923129) v6)) (m (-8115182) (s v7 v5))
def ig:=m 4 (a (s v3 v4) v7)
def ih:=a (a (a (a (a (a (a (a (m 775119238 (s v0 v1)) (m 287542544 v1)) (m (-459250669) v2)) (m 218250967 v3)) (m 159723995 (s v4 v5))) (m (-377974362) v6)) (m (-69291427) (s v7 v5))) (m 14229108 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 36960874 v11)
def ii:=m 2 (k 64)
def ij:=m 3 (k 64)
def ik:=m (-6) (k 64)
def il:=m (-4) (k 64)
def im:=m 4 (k 64)
def io:=a (s (m 4 v2) (m 3 v0)) v1
def ip:=m (-2) (k 64)
def iq:=a z0 z1
def ir:=n (k 64)
def it:=m 20000000500 v8
def iu:=s v4 v6
def iv:=m 4 (a (s v3 v4) v5)
def iw:=s (m 2 v3) v7
def ix:=m 50 v6
def iy:=m 2 v16
def iz:=m 2 v14
def iA:=s (a (a (s (m 2 v4) v7) z1) v6) v8
def iB:=s (a (a (s (m 2 v2) v4) z1) v3) v5
def W:=T (a (a (a (a (a ih (m 150000500 v10)) (m 21716055 v12)) (m 11130582 v13)) (m 14631780 v14)) (m 3542137 v15)) z0
def e:=L z0 v11
def j:=L z0 v2
def U:=L z0 v1
def b:=L v1 v0
def f:=L io iw
def i:=L z0 v12
def c:=L z0 v5
def l:=L (m 2 v5) v10
def r:=L z0 (s v8 v9)
def cs:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def bO:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def bI:=E (a (s v3 v4) v7) z0
def bv:=L z0 v13
def dy:=L z0 v14
def hm:=L z0 v15
def cv:=L (k 64) v12
def V:=L ik v15
def A:=L ir v13
def D:=L ip v14
def br:=L z0 v4
def ba:=L v6 v4
def eQ:=L (a v6 v5) (a v4 v0)
def dA:=E ig (k 64)
def ca:=L il v15
def h:=L z0 v0
def fX:=L ii ig
def i0:=L (a (a v4 v0) v1) z1
def i6:=L z0 (a (a v2 v5) v0)
def i7:=E (m 4 (a (s v2 v3) v5)) ir
def i8:=L (s v3 v4) (m 2 (k 7))
def bw:=L (a v2 (m 3 v5)) v8
def g1:=L v5 (a v3 v0)
def cJ:=L v8 (a z1 (s v8 v9))
def M:=L (a (a v6 v0) v2) z1
def gW:=L (s (m 2 v7) (m 2 v0)) v8
def N:=E ig ir
def co:=L ir v14
def bQ:=L (m 2 (a (k 7) z1)) iu
def g2:=L (k 2) v10
def e0:=L (n v0) v3
def d:=L z0 v10
def B:=L v2 z0
def gX:=L v4 (k 16)
def eS:=L v3 (s v8 (m 2 v7))
def gY:=L (s v8 v9) (m 2 z0)
def gZ:=L (a (k 16) z1) v4
def dk:=L (m 2 v2) (a v3 v0)
def bC:=E v2 z1
def bD:=L v5 z0
def dB:=E v6 z0
def d0:=L z0 (a (a v3 v7) v0)
def dC:=L (m 2 iq) (s v8 v9)
def e1:=L v7 z0
def i9:=L (s v0 v1) v0
def ia:=L (m 2 iq) (s v0 v1)
def h0:=E v0 z1
def dl:=L iq v7
def g3:=L v3 z0
def eT:=L iq v3
def g:=L v6 z1
def e2:=L (a (s v8 (m 2 v7)) z1) v3
def e3:=L (a v4 (m 2 v7)) (m 2 v8)
def g4:=L ig ip
def g5:=L (a ik (m 0 ig)) v15
def x:=T (a (a (a (a (a (a (a ih ix) (m 150000500 v10)) (m (-141549677) v16)) (m 21716055 v12)) (m 11130582 v13)) (m 14631780 v14)) (m 3542137 v15)) z0
def w:=L (a v0 v2) z1
def J:=L (a v2 v5) z1
def cK:=L (s v16 (k 64)) v11
def bK:=L (k 64) v16
def h1:=L (s iy v0) v4
def y:=L z0 v8
def g6:=L ig z0
def h2:=L (a iy v8) (a v7 v4)
def g7:=L z0 ig
def g8:=L ig (k 64)
def h3:=L v16 v4
def e4:=L (a (k 64) v6) v4
def dD:=E ig ii
def h4:=L v6 (s (a (s (s (a iw (m 4 v0)) (m 4 v2)) v1) v4) v7)
def g9:=L v7 v4
def ga:=L ij ig
def t:=E v3 (s v4 v7)
def h5:=L v17 (k 64)
def eU:=L ip v15
def eV:=L (m 4 (s (s (a v8 iy) v7) v4)) v17
def b0:=L (a v0 v2) v6
def eW:=L (s (m 4 v16) (m 2 (a v4 v0))) v17
def h6:=L v17 ii
def d1:=L ii v13
def gb:=L (m 0 (k 64)) v15
def h7:=L v17 ij
def bk:=L (k 64) v14
def h8:=L (m 7 (k 64)) v15
def bL:=E v16 (k 64)
def dE:=L im v13
def dF:=L ij v14
def dG:=L (m 15 (k 64)) v15
def ib:=L io (s (m 2 v3) v4)
def gc:=L iq v4
def gi:=L v0 z0
def dw:=L v1 z0
def gj:=L iq v0
def fL:=L iq v1
def eC:=L v7 z1
def eD:=L (a z1 z1) v7
def h9:=L v1 z1
def gk:=L (k 2) v0
def ha:=L (s v0 v1) (m 2 z0)
def eE:=L (m 2 iq) iu
def gl:=L (s v17 (k 64)) v13
def ct:=L (s v17 ii) v14
def fM:=L ii v16
def cu:=L (a il (m 2 v17)) v15
def hb:=L v17 (s (m 4 v16) (k 64))
def hc:=L ii v0
def hd:=E v0 (k 64)
def dU:=L (m 2 v2) v4
def cU:=L (m 4 v16) v13
def cV:=L (m 4 v16) v17
def gm:=E v11 v16
def dg:=E v16 ij
def dh:=L iy (m 3 v11)
def di:=L im v11
def bn:=L z0 v6
def fN:=L io (s (m 2 v3) v5)
def fO:=L (k 64) v7
def gn:=L (a v4 z1) v5
def fP:=E v5 (s (a (m 2 v7) v6) v4)
def he:=E iv (m 0 (k 64))
def hf:=E iv (m 1 (k 64))
def b9:=L (a v6 v1) (a (a (s (s (a iw (m 3 v0)) (m 4 v2)) v1) v8) v0)
def fQ:=L (a v4 z1) v7
def bJ:=E v7 (s (a iy v8) v4)
def fR:=E ig ij
def fS:=E ig im
def hg:=L ij v15
def dx:=E ig (m 5 (k 64))
def hh:=L v7 (k 83)
def hi:=L (a (k 83) z1) v7
def cW:=G (m 2 (s (m 3 v4) iy)) (a (m 3 (s v8 v0)) v6)
def bo:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def ck:=E ig (m 6 (k 64))
def eF:=L v3 z1
def go:=L (a v0 v1) z1
def hj:=L (k 64) v5
def hk:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v4 v0)) v3)
def hl:=L (s v2 v3) (m 2 (k 20))
def gp:=L (s (a (m 3 v6) v2) (m 2 v0)) iA
def gq:=L (m 2 (a (k 20) z1)) iu
def hn:=L v4 z1
def ho:=G (m 2 (s (m 3 v3) (m 2 v7))) (a (m 3 (s v6 v0)) v4)
def hp:=E v5 (s (a (m 2 v7) v6) v3)
def hq:=E v7 (k 64)
def hr:=E (m 4 (a (s v2 v3) v5)) (m 6 (k 64))
def hs:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def ht:=L v2 (k 53)
def hu:=L (a (k 53) z1) v3
def hv:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def gr:=L iA z0
def dV:=E v8 z1
def fT:=L (m 7 (k 64)) ig
def fU:=L (m 8 (k 64)) ig
def hw:=E v16 ii
def hx:=L im v16
def bi:=T (a (a (a (a (a ie (m 23612206 v9)) it) (m 11347079 v10)) (m 1754476 v11)) (m 1891175 v12)) z0
def o:=L z0 v9
def fV:=L (k 2) v8
def q:=L (m 2 v5) v8
def fW:=L v3 (n z1)
def cX:=L (a (n z1) z1) v3
def gs:=L v4 z0
def dW:=T (a (a (a (a (a ie (m 23612206 v10)) (m 20000000500 v9)) (m 11347079 v11)) (m 1754476 v12)) (m 1891175 v13)) z0
def eG:=L (k 2) v4
def z:=L (m 2 v5) v9
def cD:=L (k 64) v10
def bg:=L ik v12
def gu:=L (k 64) v11
def bP:=L ik v13
def I:=L ir v11
def cl:=L il v12
def bp:=L ir v12
def dj:=L il v13
def eH:=L (a ik (m 0 ig)) v12
def bq:=T (a (a (a (a (a (a (a ie (m 23612206 v9)) ix) it) (m (-35357946) v13)) (m 11347079 v10)) (m 1754476 v11)) (m 1891175 v12)) z0
def bZ:=L (s v13 (k 64)) v9
def cw:=L (k 64) v13
def eI:=L (s (m 2 v13) v0) v4
def bj:=T (a (a (a (a (a (a (a ie (m 23612206 v10)) ix) (m 20000000500 v9)) (m (-35357946) v14)) (m 11347079 v11)) (m 1754476 v12)) (m 1891175 v13)) z0
def dz:=L (s v14 (k 64)) v10
def gv:=L (a ik (m 0 ig)) v13
def eJ:=L (a iz v8) (a v7 v4)
def eK:=L v13 v4
def gw:=L v15 (k 64)
def eL:=L ip v13
def cY:=L (m 4 (s (s (a v8 iz) v7) v4)) v15
def gx:=L v14 (k 64)
def eM:=L ip v12
def cZ:=L (s (m 4 v13) (m 2 (a v4 v0))) v14
def gy:=L v15 ii
def eN:=L ii v12
def eO:=L (m 0 (k 64)) v13
def gz:=L v14 ii
def eP:=L ii v11
def gA:=L (m 0 (k 64)) v12
def gB:=L v15 ij
def gC:=L (m 7 (k 64)) v13
def gD:=L v14 ij
def gE:=L (m 7 (k 64)) v12
def hy:=L (s (s (m 2 v5) v3) (m 6 v0)) (m 4 v2)
def hz:=L v4 v3
def hA:=L (a v0 v1) v4
def hB:=E v2 (s v3 v5)
def hC:=L v5 z1
def hD:=L v2 (n z1)
def cE:=E v13 (k 64)
def dX:=L (m 15 (k 64)) v12
def gF:=L (s v15 (k 64)) v12
def gG:=L ii v14
def gH:=L (a il (m 2 v15)) v13
def gI:=L (s v14 (k 64)) v11
def cm:=L (a il iz) v12
def gJ:=L v14 (s (m 4 v13) (k 64))
def cF:=L (m 4 v13) v11
def cG:=L (m 4 v13) v14
def gK:=E v9 v13
def dY:=E v13 ij
def dZ:=L (m 2 v13) (m 3 v9)
def gL:=L im v9
def b7:=E v7 (s (a iz v8) v4)
def gM:=L ij v13
def hE:=E iv (m 5 (k 64))
def hF:=L v4 (k 44)
def hG:=L (a (k 44) z1) v4
def cH:=G (m 2 (s (m 3 v4) iz)) (a (m 3 (s v8 v0)) v6)
def cI:=E v14 (k 64)
def hH:=L (k 2) v9
def hI:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def hJ:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def gN:=E v14 ii
def gO:=E v10 v14
def gP:=E v14 ij
def gQ:=L iz (m 3 v10)
def gR:=L im v14
def gS:=L im v10
def cn:=T (a (a (a (a (a ic (m 37419610 v9)) it) (m 17961421 v10)) (m 3382006 v11)) (m 2993565 v12)) z0
def eR:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def hK:=L z0 v7
def hL:=L (k 4) iw
def gT:=L v7 (n z1)
def hM:=L v2 (a v3 v7)
def hN:=E (m 4 (a (s v1 v2) v4)) ir
def hO:=L v0 (a v1 v4)
def hP:=L (s v2 v3) (m 2 (k 8))
def hQ:=E v3 z0
def hR:=L (m 2 (a (k 8) z1)) iu
def bs:=T (a (a (a (a (a (a (a ic (m 37419610 v9)) ix) it) (m (-58431447) v13)) (m 17961421 v10)) (m 3382006 v11)) (m 2993565 v12)) z0
def bB:=T (a (a (a (a (a (a (a ic (m 37419610 v10)) ix) (m 20000000500 v9)) (m (-58431447) v14)) (m 17961421 v11)) (m 3382006 v12)) (m 2993565 v13)) z0
def hS:=T (a (a (a (a (a (a (a ic (m 37419610 v11)) ix) (m 20000000500 v10)) (m (-58431447) v15)) (m 17961421 v12)) (m 3382006 v13)) (m 2993565 v14)) z0
def hT:=L (s v8 v9) v8
def hU:=L (k 64) v15
def hV:=E v7 (s (a (m 2 v15) v8) v4)
def hW:=L ik v14
def hX:=L iu (m 2 (k 22))
def gU:=L (m 2 (a (k 22) z1)) iu
def hY:=L (k 64) v6
def hZ:=E v4 (s (a (m 2 v6) v5) v2)
def fY:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def fZ:=E v1 z1
def g0:=E v5 z1
def i1:=L (s v2 v3) (m 2 (k 21))
def i2:=L (m 2 (a (k 21) z1)) iu
def i3:=L iB (s (a (m 3 v3) v1) (m 2 v0))
def i4:=L (a v0 v1) v3
def i5:=L iB z0
def gV:=L (m 5 v7) (a (a (s (a (m 4 v13) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def b1:Int:=11974260
def b2:Int:=13528024
def b3:Int:=135903799
def b4:Int:=149678440
def b5:Int:=71845684
def b6:Int:=80000002000
def b8:Int:=11347050
def bb:Int:=14168548
def bc:Int:=147843496
def bd:Int:=44522328
def be:Int:=58527120
def bf:Int:=86864220
def bh:Int:=96836408
def bl:Int:=20000000500
def bm:Int:=56916432
def bt:Int:=10526856
def bu:Int:=68082474
def bx:Int:=1150169576
def bz:Int:=141673236
def bA:Int:=47224412
def bE:Int:=22694158
def bF:Int:=279420049
def bG:Int:=3508952
def bH:Int:=3782350
def bM:Int:=503163652
def bN:Int:=627027068
def bR:Int:=120000003000
def bS:Int:=17961421
def bT:Int:=200000020
def bU:Int:=291717432
def bV:Int:=2993565
def bW:Int:=3382006
def bX:Int:=36960874
def bY:Int:=37419610
def cb:Int:=10626411
def cc:Int:=119912517405
def cd:Int:=1950306776
def ce:Int:=33391746
def cf:Int:=42687324
def cg:Int:=43895340
def ch:Int:=535376148
def ci:Int:=60000001500
def cj:Int:=65148165
def cp:Int:=237781568
def cq:Int:=39970839135
def cr:Int:=476053296
def cx:=-12805689
def cy:Int:=1511897448
def cz:Int:=287542394
def cA:Int:=29161865
def cB:Int:=58323730
def cC:Int:=714079944
def cL:=-79668113
def cM:Int:=239825034810
def cN:Int:=34041237
def cO:Int:=40000001000
def cP:Int:=49899701
def cQ:Int:=5263428
def cR:Int:=5673525
def cS:Int:=713834864
def cT:Int:=87485595
def d2:Int:=1175187688
def d3:Int:=132446981
def d4:Int:=133566984
def d5:Int:=159723995
def d6:Int:=170749296
def d7:Int:=175581360
def d8:Int:=2235360392
def d9:Int:=23612206
def da:Int:=24309786
def db:Int:=260592660
def dc:Int:=42505644
def dd:Int:=443530488
def de:Int:=48418204
def df:Int:=543615196
def dm:Int:=11130582
def dn:Int:=12620359
def dp:Int:=14229108
def dq:Int:=14631780
def dr:Int:=16886751
def ds:Int:=178458716
def dt:Int:=21716055
def du:Int:=3542137
def dv:Int:=37115550
def dH:=-43432349
def dI:=-48145316
def dJ:=-61425261
def dK:Int:=100000002500
def dL:Int:=110882622
def dM:Int:=11134665
def dN:Int:=125998273
def dO:Int:=185538474
def dP:Int:=227582431
def dQ:Int:=465478314
def dR:Int:=61425261
def dS:Int:=61425411
def dT:Int:=65148162
def e5:=-654752901
def e6:Int:=1117680196
def e7:Int:=11347079
def e8:Int:=1331034712
def e9:Int:=1428159888
def ea:Int:=148461002
def eb:Int:=160199684464
def ec:Int:=1754476
def ed:Int:=1837002676
def ee:Int:=1891175
def ef:Int:=199685256
def eg:Int:=2141504592
def eh:Int:=2662069424
def ei:Int:=267133968
def ej:Int:=271297254
def ek:Int:=271807598
def el:Int:=289173032
def em:Int:=290062718
def en:Int:=292561191
def eo:Int:=292564791
def ep:Int:=335310996
def er:Int:=33906435
def es:Int:=351162720
def et:Int:=4283009184
def eu:Int:=521185320
def ev:Int:=5712639552
def ew:Int:=600000060
def ey:Int:=60454533
def ez:Int:=69291427
def eA:Int:=79941678270
def eB:Int:=85011288
def eX:=-218250367
def eY:=-218250967
def eZ:=-24072658
def f0:Int:=1093253144
def f1:Int:=1150167176
def f2:Int:=1150167776
def f3:Int:=118061030
def f4:Int:=1405220190
def f5:Int:=141549677
def f6:Int:=142291080
def f7:Int:=146317800
def f8:Int:=1463264316
def f9:Int:=156624024
def fa:Int:=159800318744
def fb:Int:=174971190
def fc:Int:=178154640
def fd:Int:=1784587160
def fe:Int:=187587076
def ff:Int:=199599004
def fg:Int:=199854195675
def fh:Int:=213356016
def fi:Int:=217160550
def fj:Int:=222611640
def fk:Int:=238026648
def fl:Int:=2380266480
def fm:Int:=239779877
def fo:Int:=251581826
def fp:Int:=251994796
def fq:Int:=284582160
def fr:Int:=287020198
def fs:Int:=292635600
def ft:Int:=313780380
def fu:Int:=3569174320
def fv:Int:=369608740
def fw:Int:=3758088244
def fx:Int:=377974312
def fy:Int:=3779743120
def fz:Int:=40098540688
def fA:Int:=426712032
def fB:Int:=434321100
def fC:Int:=4760532960
def fD:Int:=479559754
def fE:Int:=558840098
def fF:Int:=575082838
def fG:Int:=627028428
def fH:Int:=731632158
def fI:Int:=739217480
def fJ:Int:=952106592
def fK:Int:=982800584
def gd:=-1092509766
def gf:Int:=240000006000
def gg:Int:=400000010000
def gh:Int:=799416782700
@[reducible] def c0:List FQ.C:=[p [hc,hd] [1,1],p [gi,gk] [1,1]]
@[reducible] def c1:List FQ.C:=[p [i9,ia,h0] [1,1,1],p [h9,gk,ha] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [eF,b,B,hv,fL] [3,2,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [j,U,ib,gc,g3,gi] [4,1,1,1,2,3],p [hN,hO,hP,h0,hQ] [1,4,4,-4,4]]
@[reducible] def c4:List FQ.C:=[p [U,i0,i6,i7,i8] [4,4,4,1,4],p [eF,U,go,br,hj,hk,hl] [5,3,3,3,4,1,6],p [U,hy,hz,hA,hB,hC,hD] [6,1,6,6,-7,5,11],p [eF,h,fY,fZ,g0,i3] [2,1,1,-3,1,1],p [i4,fY,fZ,g0,i5] [1,1,-5,1,1]]
@[reducible] def c5:List FQ.C:=[p [eF,go,hY,hZ,fY,fZ,g0,i1] [3,1,2,-1,1,-5,-1,3]]
@[reducible] def c6:List FQ.C:=[p [j,w,bn,U,fN,fO,gn,fP,he] [14,6,1,2,2,2,5,-1,1],p [j,w,bn,U,fN,fO,gn,fP,hf] [14,6,1,2,2,2,5,-1,1],p [hn,ho,hp,hq,hr,dw,hs,ht] [14,4,12,8,-3,6,6,12],p [j,w,bn,U,fN,fO,fP,hE,hF] [14,6,6,2,2,12,-6,1,10]]
@[reducible] def c7:List FQ.C:=[p [bi,o,j,w,br,b,f,d,M,cs,bI,e,i,fV] [6,bz,193226310,95617537,184322003,bM,bh,bu,98053179,cT,dI,bt,b8,bR],p [bi,o,j,w,br,f,d,y,q,M,bI,e,i,fW] [2,bA,1012412344,338153082,258323750,bT,bE,cq,cA,61846258,-183769656,bG,bH,bM],p [bi,o,h,b,d,y,ba,q,bI,e,i,cX,B,gs] [2,bA,700,bT,bE,cq,61846258,cA,16230364,bG,bH,bh,fe,3522528],p [bi,o,b,d,y,q,M,bO,bI,e,i,cX,B,gc] [2,bA,bT,bE,cq,cA,30922779,30923479,-14693115,bG,bH,65912929,94817339,cB],p [bi,o,j,w,br,b,f,M,cs,bI,e,cD,bg,fV] [6,bz,193226310,95617537,184322003,bM,bh,98053179,cT,dI,bt,bu,b8,bR],p [bi,o,j,w,br,f,y,q,M,bI,e,cD,bg,fW] [2,bA,1012412344,338153082,258323750,bT,cq,cA,61846258,-183769656,bG,bE,bH,bM],p [bi,o,h,b,y,ba,q,bI,e,cD,bg,cX,B,gs] [2,bA,700,bT,cq,61846258,cA,16230364,bG,bE,bH,bh,fe,3522528],p [bi,o,b,y,q,M,bO,bI,e,cD,bg,cX,B,gc] [2,bA,bT,cq,cA,30922779,30923479,-14693115,bG,bE,bH,65912929,94817339,cB],p [bi,o,I,bn,j,w,br,b,d,c,q,bO,dA,cl] [2,bA,bG,34990150,102921448,96835708,cB,bT,bE,eA,cO,bh,-20151511,bH],p [bi,o,I,bn,j,w,br,b,c,q,bO,dA,cD,bg] [2,bA,bG,34990150,102921448,96835708,cB,bT,eA,cO,bh,-20151511,bE,bH],p [bi,o,I,bn,j,w,b,d,c,q,cs,bO,fX,bg] [2,bA,bG,93313880,219568908,96835708,bT,bE,80058325730,cO,cB,bh,20151511,bH],p [bi,o,I,bn,b,f,d,J,g1,M,N,cl,bQ,fV] [24,566692944,42107424,1119758160,2141472148,258528092,272329896,313432140,386452620,903500404,-15940931,45388200,958412852,480000012000],p [bi,o,I,bn,j,f,d,y,q,M,N,cl,bQ,fW] [2,bA,bG,596476832,1012412344,bT,bE,cq,cA,399999340,-45942414,bH,258323750,bM],p [bi,o,I,bn,h,b,d,y,q,cl,bQ,cX,B,e1] [2,bA,bG,12707836,700,bT,bE,cq,cA,bH,74554094,80606044,fe,16230364],p [bi,o,I,b,f,d,y,q,M,N,cl,cX,B,dl] [4,94448824,7017904,338153082,61846958,45388316,eA,cB,123692516,37277047,7564700,186626360,4093804,178494418],p [bi,o,I,w,b,d,y,dk,N,cl,bQ,bC,bD,dB] [2,bA,bG,96835708,bT,bE,cO,bh,4057591,bH,cB,-102921448,cB,3522528],p [bi,o,I,j,w,b,f,c,q,M,d0,N,cD,bg] [12,283346472,21053712,580125436,559879080,1006327304,193672816,479650069620,gf,371077548,df,111831141,136164948,22694100],p [bi,o,I,j,w,b,f,d,c,q,M,d0,g4,eH] [12,283346472,21053712,580125436,559879080,1006327304,193672816,136164948,479650069620,gf,371077548,df,111831141,22694100],p [cn,o,bn,h,eR,b,f,d,c,q,cs,dk,e,i] [5,187098050,57627701,476658032,599,726264548,57519287,89807105,200364651342,dK,307126456,192085335,16910030,14967825],p [cn,o,bn,h,eR,b,f,c,q,cs,dk,e,cD,bg] [5,187098050,57627701,476658032,599,726264548,57519287,200364651342,dK,307126456,192085335,16910030,89807105,14967825],p [cn,o,I,bn,h,br,b,d,c,q,cs,bO,dA,cl] [4,b4,b2,291801288,ep,2396,bN,b5,eb,b6,199682860,bU,dJ,b1],p [cn,o,I,bn,h,br,b,c,q,cs,bO,dA,cD,bg] [4,b4,b2,291801288,ep,2396,bN,eb,b6,199682860,bU,dJ,b5,b1],p [cn,o,I,bn,h,br,b,d,c,q,cs,bO,fX,bg] [4,b4,b2,291801288,ep,2396,bN,b5,eb,b6,199682860,bU,dR,b1],p [cn,o,I,bn,h,b,f,d,c,q,d0,cl,bQ,B] [1,bY,bW,11525660,95331846,d3,da,bS,39950079686,bl,12805689,bV,dS,ea],p [cn,o,I,h,b,d,y,N,cl,hK,bC,hL,bD,dB] [4,b4,b2,fG,bN,b5,b6,dS,b1,445386600,fK,245701344,ef,ff],p [cn,o,I,g,h,b,d,c,q,N,cl,gT,hM,B] [4,b4,b2,ff,fG,bN,b5,fa,b6,dS,b1,bU,491402688,491397896],p [cn,o,I,bn,h,b,d,c,q,J,N,cl,gT,hR] [4,b4,b2,291803684,fG,bN,b5,160783119328,b6,fK,dJ,b1,bU,491402688],p [cn,o,I,h,b,c,q,J,M,dk,d0,N,cD,bg] [4,b4,b2,335224744,bN,160000085460,b6,199766716,ff,bU,ef,dS,b5,b1],p [cn,o,I,h,b,d,c,q,J,M,dk,d0,g4,eH] [4,b4,b2,335224744,bN,b5,160000085460,b6,199766716,ff,bU,ef,dS,b1]]
@[reducible] def c8:List FQ.C:=[p [dW,d,h,b,e,o,bI,i,bv,eS,bC,dV,bD,dB,eG] [1,d9,350,100000010,e7,bl,-88721226,ec,ee,de,93793538,de,cA,30923129,dN],p [dW,d,j,w,b,f,e,o,z,M,bI,i,bv,e2,e3] [6,bz,18255120,8131942,bM,bh,bu,cc,cT,185538774,495469880,bt,b8,df,ek],p [dW,d,h,b,o,bI,i,gu,bP,eS,bC,dV,bD,dB,eG] [1,d9,350,100000010,bl,-88721226,ec,e7,ee,de,93793538,de,cA,30923129,dN],p [dW,d,j,w,b,f,o,z,M,bI,i,gu,bP,e2,e3] [6,bz,18255120,8131942,bM,bh,cc,cT,185538774,495469880,bt,bu,b8,df,ek],p [dW,d,bp,j,w,b,f,e,o,z,M,N,dj,e2,e3] [6,bz,bt,18255120,8131942,bM,bh,bu,cc,cT,185538774,123867470,b8,df,ek],p [bq,I,g,j,w,e0,b,f,d,c,q,bZ,cw,eH,eI] [1,ec,30923079,16246909,77579719,24072658,91884828,8115182,e7,cq,bl,d9,62808354,ee,37277047],p [bq,I,g,j,w,b,f,d,c,q,bZ,cw,g7,bg,eI] [6,bt,dO,em,dQ,bM,bh,bu,cM,bR,bz,473140756,12036329,b8,ek],p [bq,w,b,f,d,c,q,bZ,b0,h4,eK,e4,dD,e,bg] [2,57263664,169749564,24165416,bE,eA,cO,bA,9321588,6085040,23491480,65082706,-5026283,bG,bH],p [bq,I,g,h,b,d,c,q,J,bZ,eK,e4,g9,ga,bg] [2,bG,27013908,700,bT,bE,80129265346,cO,fe,bA,23491480,34832250,bh,20151511,bH],p [bq,o,b,f,d,ba,c,q,t,cE,di,dX,eC,B,cX] [1,d9,99999835,175,e7,30923079,cq,bl,6353968,35357946,ec,ee,1761039,93792838,46656640],p [bq,o,g,w,b,f,d,y,t,cE,di,dX,bC,bD,eG] [3,70836618,92769237,96835358,fo,de,cN,ci,eZ,106073838,cQ,cR,-9127560,cT,b3],p [bq,o,g,j,b,f,d,c,q,b0,t,cE,di,dX,eD] [2,bA,217005596,277892638,122419951,77580069,bE,eA,cO,155159438,74554094,70715892,bG,bH,b3],p [bq,o,I,g,j,w,b,f,d,c,q,cE,dx,eM,hG] [6,bz,bt,dO,18255120,193670716,bM,bh,bu,cM,bR,212147676,-12036329,b8,ek],p [bs,I,g,h,e0,b,f,d,c,q,J,bZ,cw,eH,eI] [1,bW,cP,er,38417067,145252670,11504097,bS,40149763444,bl,199683758,bY,101838985,bV,dS],p [bs,I,g,h,b,f,d,c,q,J,bZ,cw,g7,bg,eI] [4,b2,199598804,135625740,529787924,97239144,b5,160394162752,b6,593844008,b4,509801452,12805689,b1,296924400],p [bs,h,b,f,d,c,q,J,bZ,b0,eK,e4,dD,e,bg] [4,445828388,529787924,97239144,b5,160380884504,b6,580565760,b4,13278248,84047348,212877052,cx,b2,b1],p [bs,I,g,h,b,d,c,q,J,bZ,eK,e4,g9,ga,bg] [4,b2,83960896,fG,bN,b5,160783119328,b6,fK,b4,84047348,115637908,bU,dR,b1],p [bs,o,h,br,eR,b,d,c,q,eQ,t,cE,di,dX,B] [1,bY,33928048,12176506,12154893,156756767,bS,39999979387,bl,cP,cx,58431447,bW,bV,245700146],p [bs,o,h,b,f,d,y,b0,t,cE,di,dX,bC,bD,eE] [1,bY,132468934,d3,da,bS,bl,24331399,cx,58431447,bW,bV,124129603,49921314,74231100],p [bs,o,I,bn,h,b,f,d,c,q,cE,dx,eM,gU,B] [4,b4,b2,97325596,432550140,529787924,97239144,b5,fa,b6,233725788,cx,b1,296924400,593844008],p [bs,o,I,g,h,b,d,c,q,J,bo,gV,cE,fT,bg] [4,b4,b2,168921412,ep,bN,b5,159923023520,b6,122704776,215023952,15338696,295080572,dR,b1],p [bs,o,I,g,h,b,d,c,q,J,bo,gV,cE,bg,fU] [4,b4,b2,168921412,ep,bN,b5,159923023520,b6,122704776,215023952,15338696,295080572,b1,dR]]
@[reducible] def c9:List FQ.C:=[p [bj,bp,g,j,w,y,b,f,e,c,z,dz,bk,g6,gv,eJ] [5,8772380,154615395,fr,fp,b3,374001777,dN,56735395,fg,dK,f3,213078898,dn,9455875,b3],p [bj,bp,g,j,w,y,b,f,e,c,z,dz,bk,g8,bP,eJ] [5,8772380,154615395,fr,fp,b3,374001777,dN,56735395,fg,dK,f3,213078898,dn,9455875,b3],p [bq,o,g,j,w,b,f,d,c,q,cw,t,e,gx,eM,cZ] [6,bz,dO,em,dQ,bM,bh,bu,cM,bR,331467520,dI,bt,b3,b8,b3],p [bq,o,g,j,w,b,f,d,c,q,cw,t,gz,eP,gA,cZ] [6,bz,dO,em,dQ,bM,bh,bu,cM,bR,331467520,dI,b3,bt,b8,b3],p [bq,o,g,j,w,b,f,d,c,q,cw,t,gD,eP,gE,cZ] [6,bz,dO,em,dQ,bM,bh,bu,cM,bR,331467520,dI,b3,bt,b8,b3],p [bq,g,j,w,b,f,d,c,q,bZ,t,gI,d1,cm,cZ,gJ] [6,dO,em,dQ,bM,bh,bu,cM,bR,bz,dI,bt,62409384,b8,b3,102682843],p [bq,g,j,b,f,d,ba,c,q,b0,t,d1,cm,cF,cG,gK] [3,53700796,9127560,fo,de,cN,b3,cc,ci,96835358,eZ,31204692,cR,cQ,b8,-70836618],p [bq,b,f,d,ba,c,q,t,cm,cF,cG,dY,dZ,eC,B,cX] [3,299999505,525,cN,92769237,cc,ci,19061904,cR,cQ,b8,-7592486,d9,5283117,281378514,139969920],p [bq,g,w,b,f,d,y,t,cm,cF,cG,dY,dZ,bC,bD,eG] [3,92769237,96835358,fo,de,cN,ci,eZ,cR,cQ,b8,-7592486,d9,-9127560,cT,b3],p [bq,g,j,b,f,d,c,q,b0,t,cm,cF,cG,dY,dZ,eD] [6,651016788,833677914,367259853,232740207,bu,cM,bR,dQ,223662282,b8,bt,22694100,-15184972,bA,407711397],p [bq,g,j,b,f,d,ba,c,q,bZ,b0,t,cm,cF,cG,gL] [3,53700796,9127560,fo,de,cN,b3,cc,ci,39631926,96835358,eZ,cR,cQ,b8,31204692],p [bj,d,j,w,f,e,c,z,bk,b0,b9,fQ,b7,dD,i,bP] [3,70836618,743647266,305282622,41676280,cN,cc,ci,152249912,36392638,129161875,238097978,-129161875,55191811,cQ,cR],p [bj,d,bp,g,j,w,y,b,e,c,z,bk,b9,b7,fR,eO] [5,f3,8772380,28617122,fr,fp,9905526,248003504,56735395,fg,dK,95017868,dN,-135903799,dn,9455875],p [bj,d,g,j,w,y,b,e,c,z,bk,b9,b7,fS,i,gM] [5,f3,28617122,fr,fp,9905526,248003504,56735395,fg,dK,95017868,dN,-135903799,dn,8772380,9455875],p [bj,d,g,j,w,b,e,bw,cH,b7,bo,cI,ck,i,bP,hH] [6,bz,88702066,77688276,348830854,ew,bu,cB,bh,232185494,cB,el,-60454533,bt,b8,bR],p [bj,d,b,e,o,z,b0,b7,bo,cI,ck,i,bP,hI,gp,gq] [22,519468532,2200000220,249635738,439679230485,320780515,962583276,444088948,177022592,1666052708,-221666621,38598472,41605850,51304756,392784192,908627386],p [bj,d,g,w,b,e,o,z,cH,b7,bo,cI,ck,i,bP,hJ] [6,bz,574656452,5420020,ew,bu,cc,cT,38512678,115538034,fb,el,-60454533,bt,b8,142543552],p [bj,d,j,w,b,e,o,z,b0,cH,b7,cI,ck,i,bP,gr] [6,bz,77688276,437532920,ew,bu,cc,cT,202916584,213483868,465480414,el,-60454533,bt,b8,fb],p [bj,d,bp,g,j,w,b,e,c,z,cH,b7,bo,cI,fT,bP] [6,bz,bt,147025796,427630656,290507124,ew,bu,cM,bR,38512678,115538034,fb,el,ey,b8],p [bj,d,bp,g,j,w,b,e,c,z,cH,b7,bo,cI,bP,fU] [6,bz,bt,147025796,427630656,290507124,ew,bu,cM,bR,38512678,115538034,fb,el,b8,ey],p [bj,bp,g,j,w,y,b,e,c,z,cH,b9,b7,gN,gO,dj] [3,cQ,19694345,119206611,158769093,13515531,179090964,cN,cc,ci,dn,ey,-36108987,-87462190,-70836618,cR],p [bj,bp,g,j,w,y,b,e,c,z,cH,b9,b7,gP,gQ,dj] [3,cQ,19694345,119206611,158769093,13515531,179090964,cN,cc,ci,dn,ey,-36108987,-63849984,d9,cR],p [bj,bp,g,j,w,y,b,e,c,z,cH,b9,b7,gR,gS,dj] [3,cQ,19694345,119206611,158769093,13515531,179090964,cN,cc,ci,dn,ey,-36108987,16625572,70836618,cR],p [bB,bp,g,h,b,f,e,c,z,J,bw,dz,bk,g6,gv,eJ] [4,b2,199598804,ft,470403044,f9,b5,160512932512,b6,178149848,fc,b4,272261932,dr,b1,fc],p [bB,bp,g,h,b,f,e,c,z,J,bw,dz,bk,g8,bP,eJ] [4,b2,199598804,ft,470403044,f9,b5,160512932512,b6,178149848,fc,b4,272261932,dr,b1,fc],p [bs,o,g,h,b,f,d,c,q,J,cw,t,e,gx,eM,cZ] [1,bY,cP,er,d3,da,bS,fz,bl,ea,90030753,cx,bW,dv,bV,dv],p [bs,o,g,h,b,f,d,c,q,J,cw,t,gz,eP,gA,cZ] [1,bY,cP,er,d3,da,bS,fz,bl,ea,90030753,cx,dv,bW,bV,dv],p [bs,o,g,h,b,f,d,c,q,J,cw,t,gD,eP,gE,cZ] [1,bY,cP,er,d3,da,bS,fz,bl,ea,90030753,cx,dv,bW,bV,dv],p [bs,g,h,b,f,d,c,q,J,bZ,t,gI,d1,cm,cZ,gJ] [1,cP,er,d3,da,bS,fz,bl,ea,bY,cx,bW,16464707,bV,dv,27746414],p [bs,g,h,b,f,d,ba,c,q,t,dU,d1,cm,cF,cG,gK] [1,49899102,108137535,d3,da,bS,599,39950079686,bl,cx,74230501,16464707,bV,bW,5987130,-37419610],p [bs,h,br,eR,b,d,c,q,eQ,t,cm,cF,cG,dY,dZ,B] [3,101784144,36529518,36464679,470270301,53884263,119999938161,ci,149699103,-38417067,8980695,10146018,17961390,-11974511,bY,737100438],p [bs,h,b,f,d,y,b0,t,cm,cF,cG,dY,dZ,bC,bD,eE] [3,397406802,397340943,72929358,53884263,ci,72994197,-38417067,8980695,10146018,17961390,-11974511,bY,372388809,149763942,222693300]]
@[reducible] def c10:List FQ.C:=[p [bs,g,h,b,f,d,ba,c,q,bZ,t,dU,cm,cF,cG,gL] [1,49899102,108137535,d3,da,bS,599,39950079686,bl,20954903,cx,74230501,bV,bW,5987130,16464707],p [bB,d,bp,g,h,b,e,c,z,J,bw,bk,b9,b7,fR,eO] [4,b4,b2,42974780,ft,313779020,b5,eb,b6,334773872,21530616,122583492,f9,-178154640,dr,b1],p [bB,d,g,h,b,e,c,z,J,bw,bk,b9,b7,fS,i,gM] [4,b4,42974780,ft,313779020,b5,eb,b6,334773872,21530616,122583492,f9,-178154640,dr,b2,b1],p [bB,d,bp,g,h,b,e,c,z,bw,bk,b9,b7,dx,eL,hX] [12,449035320,40584072,798472084,606567268,606563188,215537052,480599053392,gf,399365720,1372072092,637259008,-1036624728,134353721,35922780,836934680],p [bB,d,bp,h,b,e,o,b0,b7,cI,dx,eL,gU,bC,dV,bD] [4,b4,b2,1210549744,bN,b5,b6,583521316,bU,817160652,dJ,b1,783120120,399279268,bU,ef],p [bB,d,g,h,y,b,e,c,z,cH,b7,cI,ck,i,bP,B] [4,b4,69078784,235468368,99842628,bN,b5,fa,b6,130520020,bU,295080572,dJ,b2,b1,fK],p [bB,d,h,b,e,o,b0,b7,cI,ck,i,bP,bC,dV,bD,i2] [4,b4,1210549744,bN,b5,b6,583521316,bU,817160652,dJ,b2,b1,399279268,bU,ef,783120120],p [bB,bp,g,h,b,e,c,z,J,bw,b9,b7,bo,gN,gO,dj] [2,6764012,38374141,162519107,190663012,35922842,80043553062,cO,127984517,5136391,dR,-66561652,28144585,-91099630,-74839220,5987130],p [bB,bp,g,h,b,e,c,z,J,bw,b9,b7,bo,gP,gQ,dj] [6,20292036,115122423,487557321,571989036,107768526,240130659186,bR,383953551,15409173,184275783,-199684956,84433755,-198459670,74839220,17961390],p [bB,bp,g,h,b,e,c,z,J,bw,b9,b7,bo,gR,gS,dj] [2,6764012,38374141,162519107,190663012,35922842,80043553062,cO,127984517,5136391,dR,-66561652,28144585,16260410,74839220,5987130]]
@[reducible] def c11:List FQ.C:=[p [W,e,j,U,b,f,i,c,l,r,cs,bO,bI,bv,dy,hm] [1,bX,296699255,450,487576844,300,dt,418892384,ds,dp,90432868,287541494,eX,dm,dq,du],p [W,e,j,U,b,f,c,l,r,cs,bO,bI,bv,dy,cv,V] [1,bX,296699255,450,487576844,300,418892384,ds,dp,90432868,287541494,eX,dm,dq,dt,du],p [W,e,A,D,j,br,b,i,ba,c,l,eQ,r,bO,dA,ca] [4,bc,bd,be,463336476,2400,cd,bf,361727272,952107192,cS,600,bm,bx,eY,bb],p [W,e,A,D,j,br,b,ba,c,l,eQ,r,bO,dA,cv,V] [4,bc,bd,be,463336476,2400,cd,361727272,952107192,cS,600,bm,bx,eY,bf,bb],p [W,e,A,D,h,j,br,b,i,ba,c,l,r,bO,fX,V] [4,bc,bd,be,600,463336476,2400,cd,bf,361727872,fJ,cS,bm,bx,218250967,bb],p [W,e,A,h,b,f,i,bw,g1,cJ,M,gW,N,co,ca,bQ,g2] [96,3548243904,1068535872,26311406616,41121700076,5685662548,2084741280,719684364,9254462172,1365994368,20625729668,646310004,-81576391,1404650880,340045152,15659809084,17132036736],p [W,e,A,h,e0,b,i,d,l,r,N,co,ca,bQ,B,gX] [4,bc,bd,600,bx,cd,bf,cr,cp,bm,ez,be,bb,cy,ed,f1],p [W,e,A,h,b,i,d,l,cJ,M,N,co,ca,eS,gY,B,gZ] [4,bc,bd,2662067624,cd,bf,cr,cp,bx,cy,-505793361,be,bb,bx,f0,325105228,eh],p [W,e,A,h,b,i,d,r,dk,N,co,ca,bQ,bC,bD,dB] [4,bc,bd,600,cd,bf,cS,bm,bx,ez,be,bb,361730272,-463336476,475563136,f1],p [W,e,A,h,b,i,d,l,d0,N,co,ca,bQ,dC,e1,B] [4,bc,bd,f2,cd,bf,cr,cp,2400,eX,be,bb,cy,bm,bx,ed],p [W,e,A,j,b,f,i,d,l,M,N,co,ca,dC,dl,g3] [4,bc,bd,4999030020,619272964,1331033812,bf,cr,cp,cy,d5,be,bb,bm,1692764084,f2],p [W,e,A,U,b,f,i,d,l,M,N,co,ca,dC,dl,eT] [4,bc,bd,2499515010,4368545479,81276307,bf,cr,cp,cy,d5,be,bb,bm,443006579,1349347234],p [W,e,A,g,h,b,f,i,d,l,cJ,M,N,co,ca,e2,e3] [12,dd,d4,3397696892,2401999692,4757667184,f0,db,e9,713344704,d6,1137995452,1109157623,d7,dc,4869135808,2519942552],p [W,e,A,D,h,b,f,bw,g1,cJ,M,gW,N,cv,V,bQ,g2] [96,3548243904,1068535872,1404650880,26311406616,41121700076,5685662548,719684364,9254462172,1365994368,20625729668,646310004,-81576391,2084741280,340045152,15659809084,17132036736],p [W,e,A,D,h,e0,b,d,l,r,N,cv,V,bQ,B,gX] [4,bc,bd,be,600,bx,cd,cr,cp,bm,ez,bf,bb,cy,ed,f1],p [W,e,A,D,h,b,d,l,cJ,M,N,cv,V,eS,gY,B,gZ] [4,bc,bd,be,2662067624,cd,cr,cp,bx,cy,-505793361,bf,bb,bx,f0,325105228,eh],p [W,e,A,D,h,b,d,r,dk,N,cv,V,bQ,bC,bD,dB] [4,bc,bd,be,600,cd,cS,bm,bx,ez,bf,bb,361730272,-463336476,475563136,f1],p [W,e,A,D,h,b,d,l,d0,N,cv,V,bQ,dC,e1,B] [4,bc,bd,be,f2,cd,cr,cp,2400,eX,bf,bb,cy,bm,bx,ed],p [W,e,A,D,j,b,f,d,l,M,N,cv,V,dC,dl,g3] [4,bc,bd,be,4999030020,619272964,1331033812,cr,cp,cy,d5,bf,bb,bm,1692764084,f2],p [W,e,A,D,U,b,f,d,l,M,N,cv,V,dC,dl,eT] [4,bc,bd,be,2499515010,4368545479,81276307,cr,cp,cy,d5,bf,bb,bm,443006579,1349347234],p [W,e,A,D,g,h,b,f,d,l,cJ,M,N,cv,V,e2,e3] [12,dd,d4,d7,3397696892,2401999692,4757667184,f0,e9,713344704,d6,1137995452,1109157623,db,dc,4869135808,2519942552],p [W,e,A,D,g,j,b,f,i,c,l,r,M,d0,g4,g5] [12,dd,d4,d7,3450503328,174859292,4700750752,bx,db,2856319776,eg,d6,1085189016,d8,479171985,dc],p [bj,d,g,j,w,y,b,f,e,c,z,bk,t,i,gw,eL,cY] [20,472244120,618461580,1148080792,1007979184,df,1496007108,503993092,226941580,gh,gg,380071472,201925744,35089520,b3,37823500,b3],p [bj,d,g,j,w,y,b,f,e,c,z,bk,t,gy,eN,eO,cY] [20,472244120,618461580,1148080792,1007979184,df,1496007108,503993092,226941580,gh,gg,380071472,201925744,b3,35089520,37823500,b3],p [bj,d,g,j,w,y,b,f,e,c,z,bk,t,gB,eN,gC,cY] [20,472244120,618461580,1148080792,1007979184,df,1496007108,503993092,226941580,gh,gg,380071472,201925744,b3,35089520,37823500,b3],p [bj,g,j,w,y,b,f,e,ba,c,z,dz,t,gF,gG,gH,cY] [1,22533986,47337128,47043322,22147304,76478174,23521836,e7,8389093,cq,bl,d9,6740650,ec,32548868,ee,5536826],p [bB,d,g,h,b,f,e,c,z,J,bw,bk,t,i,gw,eL,cY] [1,bY,cP,78445095,117600761,39156006,bS,40128233128,bl,44537462,44538660,30645873,dr,bW,dM,bV,dM],p [bB,d,g,h,b,f,e,c,z,J,bw,bk,t,gy,eN,eO,cY] [1,bY,cP,78445095,117600761,39156006,bS,40128233128,bl,44537462,44538660,30645873,dr,dM,bW,bV,dM],p [bB,d,g,h,b,f,e,c,z,J,bw,bk,t,gB,eN,gC,cY] [1,bY,cP,78445095,117600761,39156006,bS,40128233128,bl,44537462,44538660,30645873,dr,dM,bW,bV,dM],p [bB,g,h,b,f,e,c,z,J,bw,dz,t,dU,gF,gG,gH,cY] [3,149699103,249459517,359864399,110405902,53884263,120299953992,ci,112426038,112429632,112258830,36536021,35310580,10146018,161823753,8980695,28107408],p [hS,e,j,f,i,c,l,r,hT,hU,b0,b9,fQ,hV,dD,bv,hW] [4,b4,499084372,75944060,b5,fa,b6,43906,43906,317445032,75942700,275541504,487153850,-275585410,114317521,b2,b1]]
@[reducible] def c12:List FQ.C:=[p [x,A,D,g,w,e0,b,f,i,c,l,J,r,cK,bK,g5,h1] [1,dm,dq,fx,90432418,79668113,418285267,ez,dt,329679191,ds,91652543,dp,bX,214859187,du,d5],p [x,A,D,g,j,y,U,b,f,i,c,l,r,cK,bK,g6,g5,h2] [20,fj,fs,7559486240,f8,d8,fA,7516176488,eh,fB,fC,fu,fq,fI,2378944724,fm,70842740,d8],p [x,A,D,g,j,w,b,f,i,c,l,r,cK,bK,g7,V,h1] [12,d4,d7,4535691744,174859292,1085189016,4700750752,bx,db,2856319776,eg,d6,dd,3215655148,79668113,dc,d8],p [x,A,D,g,j,y,U,b,f,i,c,l,r,cK,bK,g8,V,h2] [20,fj,fs,7559486240,f8,d8,fA,7516176488,eh,fB,fC,fu,fq,fI,2378944724,fm,70842740,d8],p [x,D,g,h,b,f,i,c,l,J,r,cK,h3,e4,dD,bv,V] [12,d7,3555396988,1150171376,4700750752,bx,db,3766649500,eg,910329724,d6,dd,1255065636,980294756,cL,d4,dc],p [x,A,D,g,h,b,i,c,l,J,r,cK,h4,h3,g9,ga,V] [4,bd,be,1455272308,980295356,1893681836,bf,2562609508,cS,1610502916,bm,bc,56624940,418355212,923669816,189938497,bb],p [x,e,h,br,b,i,ba,c,l,r,t,bL,dE,dF,dG,B,e1] [1,bX,287542544,650,487576694,dt,fx,fk,ds,dp,eY,f5,dm,dq,du,459250669,cz],p [x,e,g,f,i,ba,c,l,r,t,bL,dE,dF,dG,B,dw,gj] [3,dL,fF,cz,cj,fE,cC,ch,cf,cL,424649031,ce,cg,cb,dP,d2,1462730532],p [x,e,g,h,i,c,l,r,t,bL,dE,dF,dG,B,dl,dw,eT] [1,bX,fx,775119238,dt,fk,ds,dp,d5,f5,dm,dq,du,459250669,90432568,487576694,377974962],p [x,e,b,i,ba,c,l,r,b0,t,bL,dE,dF,dG,B,fL,eC] [1,bX,775119888,dt,377974962,fk,ds,dp,650,eY,f5,dm,dq,du,459250019,287543194,cz],p [x,e,g,j,w,b,f,i,c,l,r,t,bL,dE,dF,dG,eD] [1,bX,fx,387131673,90432418,298589213,188987481,dt,fk,ds,dp,d5,f5,dm,dq,du,bF],p [x,e,g,h,b,f,i,d,r,t,bL,dE,dF,dG,bC,bD,eE] [3,dL,fF,287542844,d2,cz,cj,ch,cf,cL,424649031,ce,cg,cb,dP,356672352,fE],p [x,e,D,g,j,f,i,c,l,r,bK,b0,b9,fQ,bJ,dD,bv,V] [4,bc,be,1950303576,4090593708,408948744,bf,fJ,cS,bm,975159324,1209085344,770679016,1618034688,-770679016,371562913,bd,bb],p [x,e,A,D,g,j,U,b,f,i,c,l,r,bK,b9,bJ,fR,gb] [20,fI,fj,fs,5324125848,f8,fA,5280816096,426709032,fB,fC,fu,fq,1639727244,d8,-2235360392,fm,70842740],p [x,e,g,j,U,b,f,i,c,l,r,bK,b9,bJ,fS,bv,co,hg] [20,fI,5324125848,f8,fA,5280816096,426709032,fB,fC,fu,fq,1639727244,d8,-2235360392,fm,fj,fs,70842740],p [x,e,A,g,j,U,b,i,c,l,r,bK,b9,bJ,dx,dy,eU,hh] [4,bc,bd,1007930632,178863788,142236944,1084610488,bf,fJ,cS,bm,441734524,503966616,-503966616,33732341,be,bb,142236344],p [x,e,A,g,j,b,f,i,c,l,r,b0,bL,dx,dy,eU,hi] [4,bc,bd,1873626920,1548526692,1194356852,755949924,bf,fJ,cS,bm,361729672,566198708,d5,be,bb,e6],p [x,e,D,g,w,b,i,bw,r,cW,bJ,bo,bL,ck,bv,V,B,g2] [12,dd,d7,3271689304,475561336,5850920328,db,475563136,d6,1264002440,3316444184,134064544,3275474732,e5,d4,dc,4023625380,eg],p [x,e,D,y,b,i,d,l,r,cW,bJ,bL,ck,bv,V,B,gp,gq] [28,1034904472,409689840,4200,13652147432,608049540,3332373072,1664470976,398415024,1150174176,5750852680,10864399612,-1527756769,311656296,99179836,10558684380,2300334352,4832437856],p [x,e,D,g,h,y,i,d,l,r,bJ,bL,ck,bv,V,B,dw,hu] [4,bc,be,1511897248,3100476952,180865136,bf,cr,cp,bm,-180865136,204468436,114507711,bd,bb,ed,cd,e8],p [x,e,D,g,w,b,i,d,l,cJ,cW,bJ,bL,ck,bv,V,B,gr] [12,dd,d7,1064622920,2682627720,5850920328,db,e9,713344704,d6,2044379416,4877198136,3275474732,e5,d4,dc,2828380308,1426689408],p [x,e,D,g,h,b,i,d,r,bJ,bo,bL,ck,bv,V,bC,dV,bD] [12,dd,d7,4535691744,788441104,5850920328,db,eg,d6,788439304,eh,3275474732,e5,d4,dc,-5137269668,788439304,1426689408],p [x,e,A,D,g,h,b,i,c,l,r,cJ,cW,bJ,bo,bL,fT,V] [24,887060976,ei,es,7787066071,eo,11701840656,eu,ev,et,48937401,en,1284317417,4145513442,2755504014,6550949464,1309505802,eB],p [x,e,A,D,g,h,b,i,c,l,r,cJ,cW,bJ,bo,bL,V,fU] [24,887060976,ei,es,7787066071,eo,11701840656,eu,ev,et,48937401,en,1284317417,4145513442,2755504014,6550949464,eB,1309505802],p [x,A,D,g,U,b,f,i,c,l,r,cW,b9,bJ,bo,hw,gm,ca] [24,ei,es,6333619526,eo,7048943430,en,eu,ev,et,341498592,411313549,2326450413,gd,136492410,-1320142456,-887060976,eB],p [x,A,D,g,U,b,f,i,c,l,r,cW,b9,bJ,bo,dg,dh,ca] [24,ei,es,6333619526,eo,7048943430,en,eu,ev,et,341498592,411313549,2326450413,gd,136492410,-1024455464,295686992,eB],p [x,A,D,g,U,b,f,i,c,l,r,cW,b9,bJ,bo,hx,di,ca] [24,ei,es,6333619526,eo,7048943430,en,eu,ev,et,341498592,411313549,2326450413,gd,136492410,433081480,887060976,eB]]
@[reducible] def c13:List FQ.C:=[p [x,e,g,j,y,U,b,f,i,c,l,r,bK,t,bv,co,h5,eU,eV] [10,fv,fy,fH,e6,fh,fw,e8,fi,fl,fd,f6,819863622,fD,111305820,f7,bF,35421370,bF],p [x,e,g,j,b,f,i,c,l,r,bK,b0,t,bv,co,h5,eU,eW] [3,dL,f4,43714823,d2,cz,cj,cC,ch,cf,693031165,ej,cL,ce,cg,bF,cb,bF],p [x,e,g,j,y,U,b,f,i,c,l,r,bK,t,h6,d1,dy,gb,eV] [10,fv,fy,fH,e6,fh,fw,e8,fi,fl,fd,f6,819863622,fD,bF,111305820,f7,35421370,bF],p [x,e,g,j,b,f,i,c,l,r,bK,b0,t,h6,d1,dy,gb,eW] [3,dL,f4,43714823,d2,cz,cj,cC,ch,cf,693031165,ej,cL,bF,ce,cg,cb,bF],p [x,e,g,j,y,U,b,f,i,c,l,r,bK,t,h7,d1,bk,h8,eV] [10,fv,fy,fH,e6,fh,fw,e8,fi,fl,fd,f6,819863622,fD,bF,111305820,f7,35421370,bF],p [x,e,g,j,b,f,i,c,l,r,bK,b0,t,h7,d1,bk,h8,eW] [3,dL,f4,43714823,d2,cz,cj,cC,ch,cf,693031165,ej,cL,bF,ce,cg,cb,bF],p [x,g,j,y,U,b,f,i,c,l,r,cK,t,bv,gl,ct,fM,cu,eV] [10,fy,fH,e6,fh,fw,e8,fi,fl,fd,f6,fv,fD,49046311,62259509,f7,1189472362,35421370,bF],p [x,g,j,b,f,i,c,l,r,cK,b0,t,gl,ct,fM,cu,eW,hb] [3,f4,43714823,d2,cz,cj,cC,ch,cf,dL,ej,cL,ce,cg,80393223,cb,bF,180880141],p [x,g,h,b,f,i,ba,c,l,r,t,dU,ct,fM,cu,cU,cV,gm] [6,1377748107,575085688,2350375376,575084788,130296330,890097765,e9,1070752296,85374648,-159336226,dP,87790680,160786446,21252822,66783492,130296324,-221765244],p [x,h,br,b,i,ba,c,l,r,t,ct,cu,cU,cV,dg,dh,B,e1] [3,862627632,1950,1462730082,cj,1133922936,cC,ch,cf,e5,cg,cb,ce,dT,dH,bX,1377752007,862627182],p [x,g,f,i,ba,c,l,r,t,ct,cu,cU,cV,dg,dh,B,dw,gj] [3,fF,cz,cj,fE,cC,ch,cf,cL,cg,cb,ce,dT,dH,bX,dP,d2,1462730532],p [x,g,h,i,c,l,r,t,ct,cu,cU,cV,dg,dh,B,dl,dw,eT] [3,1133922936,2325357714,cj,cC,ch,cf,479171985,cg,cb,ce,dT,dH,bX,1377752007,271297704,1462730082,1133924886],p [x,b,i,ba,c,l,r,b0,t,ct,cu,cU,cV,dg,dh,B,fL,eC] [3,2325359664,cj,1133924886,cC,ch,cf,1950,e5,cg,cb,ce,dT,dH,bX,1377750057,862629582,862627182],p [x,g,j,w,b,f,i,c,l,r,t,ct,cu,cU,cV,dg,dh,eD] [3,1133922936,1161395019,ej,895767639,566962443,cj,cC,ch,cf,479171985,cg,cb,ce,dT,dH,bX,838260147],p [x,g,h,b,f,i,d,r,t,ct,cu,cU,cV,dg,dh,bC,bD,eE] [3,fF,287542844,d2,cz,cj,ch,cf,cL,cg,cb,ce,dT,dH,bX,dP,356672352,fE],p [x,g,U,b,f,i,ba,c,l,r,cK,t,dU,ct,cu,cU,cV,di] [6,1377748107,575085688,2925461064,575084788,130296330,890097765,e9,1070752296,85374648,60978798,-159336226,dP,87790680,21252822,66783492,130296324,160786446]]
end _F518_0
private theorem _k0:FQ.allOk 1 _F518_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F518_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 4 _F518_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 5 _F518_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _F518_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 7 _F518_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _F518_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 13 _F518_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 14 _F518_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 15 _F518_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 15 _F518_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 16 _F518_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 17 _F518_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 18 _F518_0.c13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stableA64_0_63:Rules53 .a 64 ⟨775119238,287542544,-459250669,218250967,159723995,-377974362,-69291427,14229108,36960874,50,0,150000500,-141549677,21716055,11130582,14631780,3542137⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w1:=h.q.hc;have w3:=h.q.hL;have w4:=h.q.hi;have w8:=h.q.hX;have m1:=h.cz;have m2:=h.bi;have m4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q5,q8,j5⟩|⟨q3,q5,q8,j5,y4⟩|⟨q3,q5⟩|⟨q3,q5,q8⟩|⟨q3,q5⟩|⟨q3,q5,q8⟩|⟨q3,q5,q8⟩|⟨q3,q5⟩
  ·exact FQ.g16 _k11 0 w1 t9 h.b0 m2 m4 m1 un ut yn ezr erz q3 q5 q8 j5
  ·exact FQ.g16 _k11 1 w1 t9 h.b0 m2 m4 un ut yn ezr erz q3 q5 q8 j5 y4
  ·exact FQ.g16 _k11 2 w1 w3 w8 t9 h.q.hr m2 m1 re un ut ue yn erz q3 q5
  ·exact FQ.g16 _k11 3 w1 w3 w8 t9 h.q.hr m2 re un ut ue yn erz q3 q5 q8
  ·exact FQ.g16 _k11 4 w1 w3 w8 w4 t9 h.q.hr m2 m1 re un ut yn erz q3 q5
  ·rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
   ·exact _P fun z=>FQ.f6 _k4 0 t9 ez kwz q3 q0
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j1,j4⟩|⟨q1,q6,j1,j4⟩|⟨q1,q6,j1,j4⟩|⟨q1,q6,j1,j4⟩|⟨q1,q6,j1,j4⟩
    ·exact FQ.g16 _k11 5 w1 w3 w4 m2 m4 m1 av uk ay ez az q3 q5 q8 q0 q1
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
     ·rcases h.vCases with q7|⟨q7,j6,y3,y5,o5,y9⟩
      ·rcases step53 r (16) with q9|q9
       ·exact FQ.g16 _k11 6 w1 w3 w4 h.q.hK m2 m1 t3 ut yn q3 q5 q8 q0 q7 q9
       ·exact FQ.g16 _k11 7 w1 w3 w4 m2 m1 t3 ut ay ez q3 q5 q8 q6 q2 q7 q9
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
       exact FQ.g16 _k11 8 w1 w3 w4 m2 m1 t3 yn kz q3 q5 q8 q0 q7 y9 ve
     ·rcases step53 w (0) with q7|q7
      ·rcases h.vCases with q9|⟨q9,o6,o9,t1,t2,o7⟩
       ·exact FQ.g16 _k11 9 w1 w3 w4 m2 m1 t3 ut kwz q3 q5 q8 q0 q2 q7 q9
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q9
        exact _P fun z=>FQ.f2 _k1 0 ya q2 o6
      ·rcases step53 k (0) with q9|q9
       ·exact FQ.g16 _k11 10 w1 w3 t9 m2 m4 m1 t3 ut ez q3 q5 q8 q2 q7 q9
       ·exact FQ.g16 _k11 11 w1 w3 h.b0 m2 m4 m1 t3 ut ez q3 q5 q8 q2 q7 q9
    ·exact FQ.g16 _k11 12 w1 w3 t8 w4 m2 m4 m1 t3 ut ay ez q3 q5 q8 q6 j1
    ·exact FQ.g16 _k11 12 w1 w3 t8 w4 m2 m4 m1 t3 ut ay ez q3 q5 q8 q6 j1
    ·exact FQ.g16 _k11 12 w1 w3 t8 w4 m2 m4 m1 t3 ut ay ez q3 q5 q8 q6 j1
    ·exact FQ.g16 _k11 12 w1 w3 t8 w4 m2 m4 m1 t3 ut ay ez q3 q5 q8 q6 j1
    ·exact FQ.g16 _k11 12 w1 w3 t8 w4 m2 m4 m1 t3 ut ay ez q3 q5 q8 q6 j1
  ·rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
   ·exact _P fun z=>FQ.f6 _k4 0 t9 ez kwz q3 q0
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j1,j4⟩|⟨q1,q6,j1,j4⟩|⟨q1,q6,j1,j4⟩|⟨q1,q6,j1,j4⟩|⟨q1,q6,j1,j4⟩
    ·exact FQ.g16 _k11 13 w1 w3 w8 w4 m2 m4 av uk ay ez az q3 q5 q8 q0 q1
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
     ·rcases h.vCases with q7|⟨q7,j6,y3,y5,o5,y9⟩
      ·rcases step53 r (16) with q9|q9
       ·exact FQ.g16 _k11 14 w1 w3 w8 w4 h.q.hK m2 t3 ut yn q3 q5 q8 q0 q7 q9
       ·exact FQ.g16 _k11 15 w1 w3 w8 w4 m2 t3 ut ay ez q3 q5 q8 q6 q2 q7 q9
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
       exact FQ.g16 _k11 16 w1 w3 w8 w4 m2 t3 yn kz q3 q5 q8 q0 q7 y9 ve
     ·rcases step53 w (0) with q7|q7
      ·rcases h.vCases with q9|⟨q9,o6,o9,t1,t2,o7⟩
       ·exact FQ.g16 _k11 17 w1 w3 w8 w4 m2 t3 ut kwz q3 q5 q8 q0 q2 q7 q9
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q9
        exact _P fun z=>FQ.f2 _k1 0 ya q2 o6
      ·rcases step53 k (0) with q9|q9
       ·exact FQ.g16 _k11 18 w1 w3 w8 t9 m2 m4 t3 ut ez q3 q5 q8 q2 q7 q9
       ·exact FQ.g16 _k11 19 w1 w3 w8 h.b0 m2 m4 t3 ut ez q3 q5 q8 q2 q7 q9
    ·exact FQ.g16 _k11 20 w1 w3 w8 t8 w4 m2 m4 t3 ut ay ez q3 q5 q8 q6 j1
    ·exact FQ.g16 _k11 20 w1 w3 w8 t8 w4 m2 m4 t3 ut ay ez q3 q5 q8 q6 j1
    ·exact FQ.g16 _k11 20 w1 w3 w8 t8 w4 m2 m4 t3 ut ay ez q3 q5 q8 q6 j1
    ·exact FQ.g16 _k11 20 w1 w3 w8 t8 w4 m2 m4 t3 ut ay ez q3 q5 q8 q6 j1
    ·exact FQ.g16 _k11 20 w1 w3 w8 t8 w4 m2 m4 t3 ut ay ez q3 q5 q8 q6 j1
  ·exact FQ.g16 _k11 21 w1 w3 w8 t8 t9 m2 m4 m1 un ut yn ez kwz q3 q5
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.q.he.2;have w3:=h.q.hL;have w8:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q5⟩|⟨q3,q5,q8⟩|⟨q3,q5,q8⟩|⟨q3,q5⟩
  ·rcases hf with q0|q0
   ·exact FQ.g17 _k12 0 w3 w8 t8 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut uv yn cm hg q5 q0
   ·exact FQ.g17 _k12 1 w3 w8 t8 h.q.hv.1 h.q.ha h.b0 h.bi h.so h.cz un ut yn cm hg q3 q5 q0
  ·rcases hf with q0|q0
   ·exact FQ.g17 _k12 2 w3 w8 t8 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut yn cm hg q3 q8 q0
   ·exact FQ.g17 _k12 3 w3 w8 t8 h.q.hv.1 h.q.ha h.b0 h.bi h.so h.cz un ut yn cm hg q5 q8 q0
  ·exact FQ.g17 _k12 4 w8 t8 h.q.hi h.bi h.so h.cz un ut uv yn cm gr her q3 q5 q8
  ·exact FQ.g17 _k12 5 w3 w8 t8 h.q.hi h.bi h.cz un ut uv yn cm ef gr hw q3 q5
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.q.he.2;have t9:=h.q.hv.1;have w1:=h.q.hc;have w4:=h.q.hi;have m1:=h.cz;have m2:=h.bi;have m4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k13 0 w1 t8 t9 h.q.ha h.b0 m2 m4 m1 un ut yn hg hk hL hX wax0 wax1 q0
    ·exact FQ.g18 _k13 1 w1 t8 t9 m2 m4 m1 un ut yn hg ie hk hL hX wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k13 2 w1 t8 t9 h.q.ha h.b0 m2 m4 m1 un ut yn hg hk wax0 wax1 wax2 wax3 q0
    ·exact FQ.g18 _k13 3 w1 t8 t9 m2 m4 m1 un ut yn hg ie hk wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k13 4 w1 t8 t9 h.q.ha h.b0 m2 m4 m1 un ut yn hg hk wax0 wax1 wax2 wax3 q0
    ·exact FQ.g18 _k13 5 w1 t8 t9 m2 m4 m1 un ut yn hg ie hk wax0 wax1 wax2 wax3 q0
   ·rcases h.vCases with q0|⟨q0,j0,j3,j8,y6,y1⟩
    ·rcases step53 w (0) with q1|q1
     ·exact FQ.g17 _k12 6 w1 w4 h.q.hr m2 m1 re un ut yn hk q4 wax0 wax1 wax2 q0 q1
     ·rcases step53 b (0) with q2|q2
      ·rcases step53 k (0) with q7|q7
       ·rcases step53 i (0) with q9|q9
        ·exact _P fun z=>FQ.f5 _k3 0 t9 h.b0 m4 q1 q7 q9
        ·exact FQ.g17 _k12 7 w1 t8 m4 m1 re un ut yn hk q4 wax0 wax1 wax2 q0 q2 q9
       ·exact FQ.g17 _k12 8 w1 t8 w4 m1 un ut yn hk q4 wax0 wax1 wax2 q0 q1 q2 q7
      ·rcases step53 w (1) with q7|q7
       ·exact FQ.g17 _k12 9 w1 m2 m1 re un ut yn ie hk q4 wax0 wax1 wax2 q0 q2 q7
       ·exact FQ.g17 _k12 10 w1 t8 t9 h.q.hv.2 m2 m4 m1 un ut yn hk q4 wax0 wax1 wax2 q7
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exact _P fun z=>FQ.f2 _k1 1 t8 vr q1
     ·exact FQ.g17 _k12 11 w1 t8 w4 m2 m4 m1 h.pay.pole.1 yn hk q4 wax0 wax1 wax2 q0 y1 q1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g18 _k13 6 t8 t9 h.q.ha h.b0 m2 m4 m1 un ut yn cm hk hL lmu xmu q4 y q0
   ·rcases nearDiv53 nuq with q1|⟨q1,q6⟩
    ·exact FQ.g18 _k13 7 t8 t9 m2 m4 m1 un ut yn cm ie hk lmu xmu q4 y q0 q1
    ·rcases h.bucket hg with q2|⟨q2,j2⟩|⟨q2,j2⟩|⟨q2,j2⟩
     ·exact _P fun z=>FQ.f1 _k0 0 q4 q2
     ·exact FQ.g18 _k13 8 t8 w4 m2 m4 m1 re un ut yn hk rv xmu q4 y q1 q6 j2
     ·rcases h.vCases with q7|⟨q7,j6,y3,y5,o5,y9⟩
      ·rcases step53 w (0) with q9|q9
       ·exact FQ.g18 _k13 9 w4 h.q.hr m2 m1 re un ut yn hk xmu y q1 q6 q2 j2 q7 q9
       ·rcases step53 b (0) with j9|j9
        ·rcases step53 k (0) with o2|o2
         ·rcases step53 i (0) with o8|o8
          ·exact _P fun z=>FQ.f5 _k3 0 t9 h.b0 m4 q9 o2 o8
          ·exact FQ.g18 _k13 10 t8 m4 m1 re un ut yn hk xmu y q1 q6 q2 j2 q7 j9 o8
         ·exact FQ.g18 _k13 11 t8 w4 m1 un ut yn hk xmu y q1 q6 q2 j2 q7 q9 j9 o2
        ·rcases step53 w (1) with o2|o2
         ·exact FQ.g18 _k13 12 m2 m1 re un ut yn ie hk xmu y q1 q6 q2 j2 q7 j9 o2
         ·exact FQ.g18 _k13 13 t8 t9 h.q.hv.2 m2 m4 m1 un ut yn hk xmu y q1 q6 q2 j2 o2
      ·have vr:=hv q7
       rcases splitGap53 h.q.hp (by decide) (0) with q9|q9
       ·exact _P fun z=>FQ.f2 _k1 1 t8 vr q9
       ·exact FQ.g18 _k13 14 t8 w4 m2 m4 m1 h.pay.pole.1 yn hk xmu y q1 q6 q2 j2 q7 y9 q9
     ·exact FQ.g18 _k13 15 t8 h.b0 m2 m4 m1 re un ut yn cm hk rv xmu y q1 q6 j2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w0:=h.q.hv.2;have w1:=h.q.hc;have w3:=h.q.hL;have w7:=h.q.ha;have w8:=h.q.hX;have m1:=h.cz;have m2:=h.bi;have m3:=h.b0;have m4:=h.so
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
   ·exact _P fun z=>FQ.f8 _k6 0 t9 w0 w7 m3 m4 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k6 1 t9 w0 w7 m3 m4 hg hw high.eq wax0
   ·exact FQ.g17 _k12 12 w1 w8 t8 t9 m4 m1 un ut yn hg ie la hw high.eq wax0 wax1 wax2
   ·exact FQ.g17 _k12 13 w1 w3 w8 t8 t9 m3 m2 m4 m1 un ut yn hg la high.eq wax0 wax1
   ·exact FQ.g17 _k12 14 w1 t8 t9 m3 m2 m4 m1 un ut yn hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 w (83) with q0|q0
    ·exact FQ.g17 _k12 15 w1 w3 t8 t9 m3 m2 m1 un ut yn hg la high.eq wax0 wax1 wax2 q0
    ·exact FQ.g17 _k12 16 w1 w3 t8 t9 m2 m4 m1 un ut yn ie q4 wax0 wax1 wax2 q0
   ·rcases h.vCases with q0|⟨q0,j0,j3,j8,y6,y1⟩
    ·rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j1,j4⟩|⟨q1,q6,j1,j4⟩|⟨q1,q6,j1,j4,y8⟩|⟨q1,q6,j1,j4,y8⟩
     ·exact FQ.g17 _k12 17 w1 w8 t8 w0 m2 m1 av yn lm high.eq high.w2 q4 wax0 wax1 wax2 q0 q1
     ·rcases splitGap53 h.q.hp (by decide) (20) with q2|q2
      ·exact _P fun z=>FQ.f6 _k4 1 t8 t9 w0 w7 hg lm q2
      ·exact FQ.g17 _k12 18 w1 w8 w7 m2 m1 t3 ut yn lm high.eq q4 wax0 wax1 wax2 q0 j1 q2
     ·rcases step53 b (0) with q2|q2
      ·rcases step53 k (53) with q7|q7
       ·exact _P fun z=>FQ.f8 _k6 2 t8 lm high.eq q4 wax0 q0 q6 q7
       ·exact FQ.g17 _k12 19 w1 w8 t8 h.q.hi w7 m1 t3 ut yn high.eq q4 wax0 wax1 wax2 q0 q2 q7
      ·exact _P fun z=>FQ.f4 _k2 0 t8 m2 q0 q6 q2
     ·exact FQ.g17 _k12 20 w1 w8 t8 w0 m2 m1 t3 ut ay lm high.eq q4 wax0 wax1 wax2 q0 q6
     ·exact FQ.g17 _k12 20 w1 w8 t8 w0 m2 m1 t3 ut ay lm high.eq q4 wax0 wax1 wax2 q0 q6
    ·exact FQ.g17 _k12 21 w1 w8 t8 h.q.hi m2 m1 t3 yn high.eq high.w2 q4 wax0 wax1 wax2 q0 j0 y1
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact FQ.g17 _k12 22 w1 w3 w8 t8 h.q.hi m2 m1 un ut yn ay lm high.eq high.w2 q4 wax0 wax1
    ·exact FQ.g17 _k12 23 w1 w3 w8 t8 h.q.hi m2 m1 un ut yn ay lm high.eq high.w2 q4 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k12 24 w3 w8 t8 m3 m2 m4 m1 un ut yn lm la high.eq high.w2 q4 j7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k12 25 w3 w8 t8 m3 m2 m4 m1 un ut yn lm la high.eq high.w2 q4 j7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k12 26 w3 w8 t8 m3 m2 m4 m1 un ut yn lm la high.eq high.w2 q4 j7 y
theorem stableA64_1_63:Rules53 .a 64 ⟨100000360,350,-93793538,40303022,37277047,-30923129,-8115182,0,23612206,50,0,20000000500,-35357946,11347079,1754476,0,1891175⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t7:=h.q.he.1;have t9:=h.q.hv.1;have w0:=h.q.hv.2;have w1:=h.q.hc;have w3:=h.q.hL;have w4:=h.q.hi;have w6:=h.q.hr;have m1:=h.cz;have m2:=h.bi;have m4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q5,q8,j5⟩|⟨q3,q5,q8,j5,y4⟩|⟨q3,q5⟩|⟨q3,q5,q8⟩|⟨q3,q5⟩|⟨q3,q5,q8⟩|⟨q3,q5,q8⟩|⟨q3,q5⟩
  ·rcases h.zeros60 with ⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0,j3,j8⟩|⟨q0,j0,j3,j8⟩|⟨q0,j0,j3,j8⟩|⟨q0,j0,j3,j8⟩|⟨q0,j0,j3,j8⟩
   ·exact FQ.g13 _k7 0 w1 t9 w0 w6 m2 m4 m1 ez ezr q3 q5 j5 q0
   ·rcases step53 k (-1) with q1|q1
    ·exact FQ.g13 _k7 1 w1 t9 w0 w6 m4 m1 t3 ut ez q3 q5 j5 q1
    ·rcases h.vCases with q2|⟨q2,j2,o3,o0,o4,y2⟩
     ·rcases step53 r (0) with q7|q7
      ·exact FQ.g13 _k7 2 w1 w4 m2 m1 t3 re ut q3 q5 j5 q1 q2 q7
      ·exact FQ.g13 _k7 3 w1 m2 m1 t3 ut ez erz q3 q5 j5 q1 q2 q7
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      exact FQ.g14 _k8 0 w1 w4 m2 m1 t3 q3 q5 j5 j0 q2 j2 y2 ve vr
   ·exact FQ.g14 _k8 1 w1 t9 w0 m2 m4 m1 t3 ut ez q3 q5 j5 j0 j3
   ·exact FQ.g14 _k8 1 w1 t9 w0 m2 m4 m1 t3 ut ez q3 q5 j5 j0 j3
   ·exact FQ.g14 _k8 1 w1 t9 w0 m2 m4 m1 t3 ut ez q3 q5 j5 j0 j3
   ·exact FQ.g14 _k8 1 w1 t9 w0 m2 m4 m1 t3 ut ez q3 q5 j5 j0 j3
   ·exact FQ.g14 _k8 1 w1 t9 w0 m2 m4 m1 t3 ut ez q3 q5 j5 j0 j3
  ·rcases h.zeros60 with ⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0,j3,j8⟩|⟨q0,j0,j3,j8⟩|⟨q0,j0,j3,j8⟩|⟨q0,j0,j3,j8⟩|⟨q0,j0,j3,j8⟩
   ·exact FQ.g13 _k7 4 w1 t9 w0 w6 m2 m4 ez ezr q3 q5 j5 y4 q0
   ·rcases step53 k (-1) with q1|q1
    ·exact FQ.g13 _k7 5 w1 t9 w0 w6 m4 t3 ut ez q3 q5 j5 y4 q1
    ·rcases h.vCases with q2|⟨q2,j2,o3,o0,o4,y2⟩
     ·rcases step53 r (0) with q7|q7
      ·exact FQ.g13 _k7 6 w1 w4 m2 t3 re ut q3 q5 j5 y4 q1 q2 q7
      ·exact FQ.g13 _k7 7 w1 m2 t3 ut ez erz q3 q5 j5 y4 q1 q2 q7
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      exact FQ.g14 _k8 2 w1 w4 m2 t3 q3 q5 j5 y4 j0 q2 j2 y2 ve vr
   ·exact FQ.g14 _k8 3 w1 t9 w0 m2 m4 t3 ut ez q3 q5 j5 y4 j0 j3
   ·exact FQ.g14 _k8 3 w1 t9 w0 m2 m4 t3 ut ez q3 q5 j5 y4 j0 j3
   ·exact FQ.g14 _k8 3 w1 t9 w0 m2 m4 t3 ut ez q3 q5 j5 y4 j0 j3
   ·exact FQ.g14 _k8 3 w1 t9 w0 m2 m4 t3 ut ez q3 q5 j5 y4 j0 j3
   ·exact FQ.g14 _k8 3 w1 t9 w0 m2 m4 t3 ut ez q3 q5 j5 y4 j0 j3
  ·exact FQ.g13 _k7 8 w1 w3 t7 t9 w0 w6 m2 m1 un ut erz q3 q5
  ·exact FQ.g13 _k7 9 w1 w3 t7 t9 w0 w6 m2 un ut erz q3 q5 q8
  ·exact FQ.g13 _k7 10 w1 w3 t7 t9 w0 m2 m1 un ut ezr erz q3 q5
  ·rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
   ·exact _P fun z=>FQ.f6 _k4 0 t9 ez kwz q3 q0
   ·rcases h.zeros60 with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,j1,j4⟩|⟨q1,q6,j1,j4⟩|⟨q1,q6,j1,j4⟩|⟨q1,q6,j1,j4⟩|⟨q1,q6,j1,j4⟩
    ·exact FQ.g13 _k7 11 w1 w3 t7 m2 m4 m1 uv uk ez q3 q8 q0 q1
    ·rcases step53 k (-1) with q2|q2
     ·exact FQ.g13 _k7 12 w1 w3 t7 t9 m4 m1 t3 ut ez q3 q8 q0 q2
     ·rcases h.vCases with q7|⟨q7,j6,y3,y5,o5,y9⟩
      ·rcases step53 w (0) with q9|q9
       ·exact FQ.g13 _k7 13 w1 w3 t7 w4 m2 m1 t3 ut q8 q0 q2 q7 q9
       ·exact FQ.g13 _k7 14 w1 w3 m2 m4 m1 t3 ut ez q3 q8 q2 q7 q9
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
       exact FQ.g13 _k7 15 w1 w3 w0 m2 m1 t3 kz q3 q8 q0 q7 y9 ve
    ·exact FQ.g14 _k8 4 w1 w3 t9 w0 m2 m4 m1 t3 ut ez q3 q8 q6 j1
    ·exact FQ.g14 _k8 4 w1 w3 t9 w0 m2 m4 m1 t3 ut ez q3 q8 q6 j1
    ·exact FQ.g14 _k8 4 w1 w3 t9 w0 m2 m4 m1 t3 ut ez q3 q8 q6 j1
    ·exact FQ.g14 _k8 4 w1 w3 t9 w0 m2 m4 m1 t3 ut ez q3 q8 q6 j1
    ·exact FQ.g14 _k8 4 w1 w3 t9 w0 m2 m4 m1 t3 ut ez q3 q8 q6 j1
  ·exact FQ.g13 _k7 16 w1 w3 t9 w0 m2 m4 un ut ez kwz q3 q5 q8
  ·exact FQ.g13 _k7 17 w1 w3 t9 w0 m2 m4 m1 un ut ez kwz q3 q5
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.q.he.2;have t9:=h.q.hv.1;have w0:=h.q.hv.2;have w3:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q5⟩|⟨q3,q5,q8⟩|⟨q3,q5,q8⟩|⟨q3,q5⟩
  ·rcases hf with q0|q0
   ·exact FQ.g14 _k8 5 w3 t8 t9 w0 h.q.hK h.bi h.so h.cz un ut cm hg q5 q0
   ·exact FQ.g15 _k9 0 w3 t8 t9 w0 h.q.ha h.bi h.so h.cz un ut cm hg q3 q5 q0
  ·rcases hf with q0|q0
   ·exact FQ.g14 _k8 6 w3 t8 t9 w0 h.bi h.so h.cz un ut cm hg q3 q8 q0
   ·exact FQ.g15 _k9 1 w3 t8 t9 w0 h.q.ha h.bi h.so h.cz un ut cm hg q5 q8 q0
  ·exact FQ.g14 _k8 7 w0 h.bi h.so h.cz un ut cm ie ef gr her q3 q5 q8
  ·exact FQ.g14 _k8 8 w3 t8 h.q.hi h.bi h.cz un ut uv cm gr her hw q3 q5
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.q.he.2;have t9:=h.q.hv.1;have w0:=h.q.hv.2;have w1:=h.q.hc;have m1:=h.cz;have m2:=h.bi;have m4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g16 _k11 22 w1 t8 t9 w0 h.q.ha m2 m4 m1 un ut hg hk hL wax0 wax1 q0
    ·exact FQ.g15 _k9 2 w1 t8 t9 w0 m2 m4 m1 un ut hg hk hL wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g16 _k11 23 w1 t8 t9 w0 h.q.ha m2 m4 m1 un ut hg hk wax0 wax1 wax3 q0
    ·exact FQ.g15 _k9 3 w1 t8 t9 w0 m2 m4 m1 un ut hg hk wax0 wax1 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g16 _k11 24 w1 t8 t9 w0 h.q.ha m2 m4 m1 un ut hg hk wax0 wax1 wax3 q0
    ·exact FQ.g15 _k9 4 w1 t8 t9 w0 m2 m4 m1 un ut hg hk wax0 wax1 wax3 q0
   ·rcases step53 w (1) with q0|q0
    ·rcases h.vCases with q1|⟨q1,q6,j1,j4,y8,o1⟩
     ·rcases step53 k (-1) with q2|q2
      ·exact _P fun z=>FQ.f6 _k4 2 t9 h.q.hs re ie hk q0 q2
      ·exact FQ.g14 _k8 9 w1 m2 m4 m1 re un ut hk q4 wax0 wax2 q0 q1 q2
     ·have vr:=hv q1
      exact FQ.g14 _k8 10 w1 t8 w0 m2 m4 m1 h.pay.pole.1 hk q4 wax0 wax2 q1 o1 vr
    ·exact FQ.g14 _k8 11 w1 t8 t9 m2 m4 m1 un ut ie hk q4 wax0 wax2 q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g16 _k11 25 t8 t9 w0 h.q.ha m2 m4 m1 re un ut cm hk lmu q4 y q0
   ·rcases nearDiv53 nuq with q1|⟨q1,q6⟩
    ·exact FQ.g15 _k9 5 t8 t9 w0 m2 m4 m1 un ut cm hk lmu q4 y q0 q1
    ·rcases h.bucket hg with q2|⟨q2,j2⟩|⟨q2,j2⟩|⟨q2,j2⟩
     ·exact _P fun z=>FQ.f1 _k0 0 q4 q2
     ·exact FQ.g15 _k9 6 t8 t9 m2 m4 m1 re un ut ie hk q4 y q1 q6 j2
     ·rcases step53 w (1) with q7|q7
      ·rcases h.vCases with q9|⟨q9,o6,o9,t1,t2,o7⟩
       ·rcases step53 k (-1) with j9|j9
        ·exact _P fun z=>FQ.f6 _k4 2 t9 h.q.hs re ie hk q7 j9
        ·exact FQ.g15 _k9 7 m2 m4 m1 re un ut hk y q1 q6 q2 j2 q7 q9 j9
       ·have vr:=hv q9
        exact FQ.g15 _k9 8 t8 w0 m2 m4 m1 h.pay.pole.1 hk y q1 q6 q2 j2 q9 o7 vr
      ·exact FQ.g15 _k9 9 t8 t9 m2 m4 m1 un ut ie hk y q1 q6 q2 j2 q7
     ·exact FQ.g15 _k9 10 t8 t9 m2 m4 m1 re un ut cm ie hk y q1 q6 j2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w0:=h.q.hv.2;have w1:=h.q.hc;have w3:=h.q.hL;have w7:=h.q.ha;have m1:=h.cz;have m2:=h.bi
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
   ·exact _P fun z=>FQ.f8 _k6 0 t9 w0 w7 h.b0 h.so hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k6 1 t9 w0 w7 h.b0 h.so hg hw high.eq wax0
   ·exact FQ.g15 _k9 11 w1 t9 w0 h.so m1 un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact FQ.g15 _k9 12 w1 w3 t8 t9 w0 w7 m2 m1 un ut hg la high.eq wax0 wax1
   ·exact FQ.g15 _k9 13 w1 t8 t9 w0 w7 m2 m1 un ut hg la high.eq wax0 wax1 wax3
   ·rcases step53 r (44) with q0|q0
    ·exact _P fun z=>FQ.f8 _k6 3 t9 w0 w7 h.b0 h.so hg high.eq wax0 q0
    ·exact FQ.g14 _k8 12 w1 w3 t8 t9 w0 m2 h.so m1 un ut q4 wax0 wax2 q0
   ·rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j3,j8⟩|⟨q0,j0,j3,j8⟩|⟨q0,j0,j3,j8,y6⟩|⟨q0,j0,j3,j8,y6⟩
    ·exact FQ.g15 _k9 14 w1 t8 t9 w0 m2 m1 av lm high.eq high.w2 q4 wax0 wax1 wax2 q0
    ·rcases splitGap53 h.q.hp (by decide) (20) with q1|q1
     ·exact _P fun z=>FQ.f6 _k4 1 t8 t9 w0 w7 hg lm q1
     ·exact FQ.g15 _k9 15 w1 m2 m1 t3 ut ie high.eq high.w2 q4 wax0 wax1 wax2 j0 j3 q1
    ·exact FQ.g15 _k9 16 w1 t8 w0 m2 m1 t3 ut lm high.eq high.w2 q4 wax0 wax1 wax2 j0
    ·exact FQ.g15 _k9 17 w1 t9 w0 m2 m1 t3 ut ie lm high.eq q4 wax0 wax1 wax2 j0
    ·exact FQ.g15 _k9 17 w1 t9 w0 m2 m1 t3 ut ie lm high.eq q4 wax0 wax1 wax2 j0
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact FQ.g15 _k9 18 w1 w3 t8 t9 w0 m2 m1 un ut lm high.eq high.w2 q4 wax0 wax1
    ·exact FQ.g15 _k9 19 w1 w3 t8 t9 w0 m2 m1 un ut lm high.eq high.w2 q4 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g15 _k9 20 w3 t8 t9 w0 w7 m2 m1 un ut lm la high.eq q4 j7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g15 _k9 21 w3 t8 t9 w0 w7 m2 m1 un ut lm la high.eq q4 j7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g15 _k9 22 w3 t8 t9 w0 w7 m2 m1 un ut lm la high.eq q4 j7 y
theorem stableA64_2_63:Rules53 .a 64 ⟨313513874,156757107,-245700146,61425261,61425411,-49899751,-11504097,0,37419610,50,0,20000000500,-58431447,17961421,3382006,0,2993565⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.q.he.1;have w1:=h.q.hc;have w3:=h.q.hL;have w4:=h.q.hi;have m1:=h.cz;have m2:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q5,q8,j5⟩|⟨q3,q5,q8,j5,y4⟩|⟨q3,q5⟩|⟨q3,q5,q8⟩|⟨q3,q5⟩|⟨q3,q5,q8⟩|⟨q3,q5,q8⟩|⟨q3,q5⟩
  ·exact FQ.g13 _k7 18 w1 t7 w4 h.q.hs m2 h.so m1 un ut ezr kz q5 j5
  ·exact FQ.g13 _k7 19 w1 t7 w4 h.q.hs m2 h.so un ut ezr kz q5 j5 y4
  ·exact FQ.g13 _k7 20 w1 w3 t7 w4 h.q.hr m2 m1 un ut ezr erz q3 q5
  ·exact FQ.g13 _k7 21 w1 w3 t7 w4 h.q.hr m2 un ut ezr erz q3 q5 q8
  ·exact FQ.g13 _k7 22 w1 w3 t7 w4 h.q.hr m2 m1 un ut ezr erz q3 q5
  ·rcases h.neg hz with q0|⟨q0,j0⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with q1|q1
    ·exact _P fun z=>FQ.f6 _k4 0 h.q.hv.1 ez kwz q3 q1
    ·rcases h.vCases with q2|⟨q2,j2,o3,o0,o4,y2⟩
     ·exact FQ.g13 _k7 23 w1 w3 t7 w4 m2 h.so m1 un ut kwz q8 q1 q2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      exact FQ.g13 _k7 24 w1 w3 w4 m2 m1 h.pay.pole.1 q3 q8 q0 q2 o0 y2 ve
   ·rcases splitGap53 h.q.hp (by decide) (8) with q1|q1
    ·rcases h.vCases with q2|⟨q2,j2,o3,o0,o4,y2⟩
     ·exact FQ.g13 _k7 25 w1 w3 h.q.he.2 w4 m2 m1 un ut q3 q8 q0 j0 q2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      exact _P fun z=>FQ.f5 _k3 1 q3 j0 q1 q2 ve
    ·exact FQ.g13 _k7 26 w1 w3 t7 w4 m2 m1 un ut uv q3 q8 q0 q1
  ·exact FQ.g13 _k7 27 w1 w3 w4 m2 un ut uv ez kz kwz q3 q5 q8
  ·exact FQ.g13 _k7 28 w1 w3 w4 m2 m1 un ut uv ez kz kwz q3 q5
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.q.he.2;have w3:=h.q.hL;have w4:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q5⟩|⟨q3,q5,q8⟩|⟨q3,q5,q8⟩|⟨q3,q5⟩
  ·rcases hf with q0|q0
   ·exact FQ.g14 _k8 13 w3 t8 w4 h.q.hK h.bi h.so h.cz un ut uv cm hg q5 q0
   ·exact FQ.g15 _k9 23 w3 t8 w4 h.bi h.so h.cz un ut uv av cm hg q3 q5 q0
  ·rcases hf with q0|q0
   ·exact FQ.g14 _k8 14 w3 t8 w4 h.bi h.so h.cz un ut uv cm hg q3 q8 q0
   ·exact FQ.g15 _k9 24 w3 t8 w4 h.bi h.so h.cz un ut uv av cm hg q5 q8 q0
  ·exact FQ.g14 _k8 15 w4 h.bi h.so h.cz un ut uv cm ie gr her q3 q5 q8
  ·exact FQ.g14 _k8 16 w3 t8 w4 h.bi h.cz un ut uv cm gr her hw q3 q5
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.q.he.2;have w1:=h.q.hc;have w4:=h.q.hi;have m1:=h.cz;have m2:=h.bi;have m4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g16 _k11 26 w1 t8 w4 m2 m4 m1 un ut uv av hg hk hL wax0 wax1 q0
    ·exact FQ.g15 _k9 25 w1 t8 w4 m2 m4 m1 un ut uv hg hk hL wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g16 _k11 27 w1 t8 w4 m2 m4 m1 un ut uv av hg hk wax0 wax1 wax3 q0
    ·exact FQ.g15 _k9 26 w1 t8 w4 m2 m4 m1 un ut uv hg hk wax0 wax1 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g16 _k11 28 w1 t8 w4 m2 m4 m1 un ut uv av hg hk wax0 wax1 wax3 q0
    ·exact FQ.g15 _k9 27 w1 t8 w4 m2 m4 m1 un ut uv hg hk wax0 wax1 wax3 q0
   ·rcases h.vCases with q0|⟨q0,j0,j3,j8,y6,y1⟩
    ·exact FQ.g14 _k8 17 w1 w4 h.q.hr h.q.hs m2 m1 un ut ue hk q4 wax0 wax2 q0
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exact _P fun z=>FQ.f2 _k1 1 t8 vr q1
     ·exact FQ.g14 _k8 18 w1 w4 m2 m4 m1 h.pay.pole.1 ie hk q4 wax0 wax2 q0 y1 q1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g16 _k11 29 t8 w4 m2 m4 m1 un ut uv av cm hk rv lmu q4 y q0
   ·rcases nearDiv53 nuq with q1|⟨q1,q6⟩
    ·exact FQ.g15 _k9 28 t8 w4 m2 m4 m1 un ut uv cm hk lmu q4 y q0 q1
    ·rcases h.bucket hg with q2|⟨q2,j2⟩|⟨q2,j2⟩|⟨q2,j2⟩
     ·exact _P fun z=>FQ.f1 _k0 0 q4 q2
     ·exact FQ.g15 _k9 29 t8 w4 m2 m4 m1 re un ut hk rv q4 y q1 q6 j2
     ·rcases h.vCases with q7|⟨q7,j6,y3,y5,o5,y9⟩
      ·exact FQ.g15 _k9 30 w4 h.q.hr h.q.hs m2 m1 un ut ue hk y q1 q6 q2 j2 q7
      ·have vr:=hv q7
       rcases splitGap53 h.q.hp (by decide) (0) with q9|q9
       ·exact _P fun z=>FQ.f2 _k1 1 t8 vr q9
       ·exact FQ.g15 _k9 31 w4 m2 m4 m1 h.pay.pole.1 ie hk y q1 q6 q2 j2 q7 y9 q9
     ·exact FQ.g15 _k10 0 t8 w4 m2 m4 m1 re un ut cm hk rv y q1 q6 j2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.q.he.2;have w1:=h.q.hc;have w3:=h.q.hL;have w4:=h.q.hi;have m1:=h.cz;have m2:=h.bi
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
   ·exact _P fun z=>FQ.f8 _k6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact FQ.g16 _k11 30 w1 h.q.hv.1 h.so m1 un ut yn ya hg ie la hw high.eq wax0 wax1 wax2
   ·exact FQ.g15 _k10 1 w1 w3 t8 w4 m2 m1 un ut uv av hg la high.eq wax0 wax1
   ·exact FQ.g15 _k10 2 w1 t8 w4 m2 m1 un ut uv av hg la high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·exact FQ.g15 _k10 3 w1 w3 t8 w4 m2 m1 un ut av hg la high.eq wax0 wax2 q0
    ·rcases h.vCases with q1|⟨q1,q6,j1,j4,y8,o1⟩
     ·exact FQ.g14 _k8 19 w1 w3 h.q.he.1 w4 m2 h.so m1 un ut q4 wax0 wax2 q0 q1
     ·exact FQ.g15 _k10 4 w1 w3 w4 m2 m1 h.pay.pole.1 ie high.eq q4 wax0 wax2 q0 q1 q6 o1
   ·rcases h.vCases with q0|⟨q0,j0,j3,j8,y6,y1⟩
    ·exact FQ.g15 _k10 5 w1 t8 w4 h.q.ha m2 m1 un ut lm high.eq q4 wax0 wax1 wax2 q0
    ·rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j1,j4⟩|⟨q1,q6,j1,j4⟩|⟨q1,q6,j1,j4,y8⟩|⟨q1,q6,j1,j4,y8⟩
     ·exact _P fun z=>FQ.f1 _k0 1 y6 q1
     ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
      ·exact _P fun z=>FQ.f7 _k5 0 t8 h.q.hv.2 hg high.eq high.w2 q0 j0 q2
      ·exact FQ.g15 _k10 6 w1 w4 m2 m1 h.pay.pole.1 ie high.eq q4 wax0 wax1 wax2 q0 j0 y1 q2
     ·exact _P fun z=>FQ.f6 _k4 3 t8 w4 high.w2 q0 j0 j1
     ·exact _P fun z=>FQ.f6 _k4 4 ie high.w2 q0 j0 q6
     ·exact _P fun z=>FQ.f6 _k4 4 ie high.w2 q0 j0 q6
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact FQ.g14 _k8 20 w1 w3 t8 w4 m2 m1 un ut uv high.w2 high.w5 q4 wax0 wax1
    ·exact FQ.g14 _k8 21 w1 w3 t8 w4 m2 m1 un ut uv high.w2 high.w5 q4 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g15 _k10 7 w3 t8 w4 m2 m1 un ut uv av la high.eq high.w2 q4 j7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g15 _k10 8 w3 t8 w4 m2 m1 un ut uv av la high.eq high.w2 q4 j7 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g15 _k10 9 w3 t8 w4 m2 m1 un ut uv av la high.eq high.w2 q4 j7 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsStableA6463

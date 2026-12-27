import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.LocalF128At1024x65
set_option Elab.async false
set_option linter.all false
section ProofsH16PassF367
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payExtraF72:Rules53 .f 16 ⟨8665986809,7729226918,-7259613170,2234746599,3763566188,-5998296786,-1233505709,0,988963578,3848003699,109129969,865469566,-2368878315,100,180152921,0,54942421⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y1:=h.pay.pos;have y3:=h.q.he.2;have y4:=h.q.hv.1;have y6:=h.q.hc;have y8:=h.q.hL;have y9:=h.q.hi;have o3:=h.oddLimit;have o4:=h.limit;have o5:=h.cz;have o6:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[y6,y9,o6,h.so,o5,y1,g7,un,ue,ezr,erz,t0,l0,y0]
  ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,j4⟩|⟨q0,j2,j7,j4⟩|⟨q0,j2,j7,j4⟩|⟨q0,j2,j7,j4⟩|⟨q0,j2,j7,j4⟩
   ·linarith only[y6,y8,y9,y4,o6,o5,y1,un,av,ezr,erz,hz.hw,t0,y0,j2]
   ·linarith only[y6,y8,y9,o6,o5,o4,g7,h.pay.floor,ut,rb,ez,ezr,t0,y0,j2]
   ·linarith only[y6,y8,h.q.he.1,y9,y4,h.q.hr,o6,o5,o4,ut,erz,t0,y0,q0,j4]
   ·linarith only[y6,y8,y3,y9,y4,o6,o5,o4,g7,un,ezr,erz,t0,y0,j4]
   ·linarith only[y6,y8,y4,h.q.ha,o6,o5,g7,ut,ue,ezr,erz,t0,y0,j7,j4]
   ·rcases h.noGPay with q1|⟨q1,q4⟩|q1
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·linarith only[y6,y8,h.q.he.1,h.q.hr,o6,o5,g7,un,ue,ay,ezr,erz,t0,y0,j4,q3]
     ·rcases step53 k (4) with q5|q5
      ·linarith only[y6,y8,y4,o6,o5,y1,o3,ut,ez,erz,t0,y0,q0,q3,q5]
      ·rcases step53 a (2) with q6|q6
       ·linarith only[y6,y8,y4,o6,o5,y1,g7,o3,un,ezr,y0,j4,q1,q3,q5,q6]
       ·rcases step53 w (0) with f0|f0
        ·linarith only[y6,y8,o6,o5,o4,y1,g7,un,ez,ezr,y0,q1,q5,q6,f0]
        ·linarith only[y6,y8,y4,o6,o5,y1,ut,ez,erz,y0,q0,j4,q1,q5,f0]
    ·linarith only[q0,q1]
    ·linarith only[y6,y8,y4,o6,o5,o4,y1,g7,un,ezr,erz,t0,y0,j4,q1]
   ·rcases h.noGPay with q1|⟨q1,q4⟩|q1
    ·rcases step53 k (4) with q3|q3
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
      ·linarith only[y6,y8,h.q.hr,o6,o5,g7,re,ut,ay,ezr,erz,t0,y0,j4,q1,q5]
      ·linarith only[y6,y8,y4,o6,o5,y1,o3,ut,ez,erz,t0,y0,q0,q3,q5]
     ·linarith only[y6,y8,o6,o5,o4,y1,g7,ut,ez,ezr,erz,y0,j4,q1,q3]
    ·linarith only[q0,q1]
    ·linarith only[y6,y8,y4,o6,o5,o4,y1,g7,un,ezr,erz,t0,y0,j4,q1]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
   ·linarith only[y4,ez,kwz,tf,q0]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with q1|q1
    ·linarith only[y6,y8,y3,y9,o6,h.so,o5,y1,ut,uk,ez,kwz,y0,q1]
    ·rcases h.vCases with q3|⟨q3,j9,f1,f4,f5,f2⟩
     ·rcases h.uCases with q5|⟨q5,j8,f7,g0,g6⟩
      ·linarith only[y6,y8,y3,y9,h.b0,h.so,o5,y1,g7,y0,q0,q1,q3,q5]
      ·linarith only[y6,y8,y3,y9,o6,o5,y1,uk,y0,q0,q1,q3,q5,j8]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      linarith only[y6,y8,y9,o6,o5,y1,g7,kz,y0,q0,q1,q3,f2,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pos;have y3:=h.q.he.2;have y8:=h.q.hL;have y9:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q8,q7⟩|⟨q8,q7⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q1|q1
    ·linarith only[y8,y3,y9,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,y1,h.pay.pole.1,av,cm,hg,q7,q0,q1]
    ·linarith only[y8,y3,y9,h.q.hv.2,h.b0,h.so,h.cz,y1,ut,uv,cm,hg,q8,q7,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[y8,y3,y9,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,y1,h.pay.pole.1,av,cm,hg,q8,q7,q1]
    ·linarith only[y8,y3,y9,h.q.hv.2,h.b0,h.so,h.cz,y1,ut,uv,cm,hg,q8,q7,q1]
  ·linarith only[y8,y9,h.q.hv.2,h.b0,h.so,h.cz,y1,ut,uv,cm,ie,ef,gr,her,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y1:=h.pay.pos;have y3:=h.q.he.2;have y4:=h.q.hv.1;have y6:=h.q.hc;have y9:=h.q.hi;have o5:=h.cz;have o7:=h.b0;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,y9,y4,h.q.ha,o7,o8,o5,y1,g7,av,hg,hs,hL,wax0,wax1,q0]
    ·linarith only[y6,y3,y9,o7,o8,o5,y1,g7,un,uv,hg,hs,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,y9,y4,h.q.ha,o7,o8,o5,y1,g7,av,hg,hs,wax0,wax1,wax3,q0]
    ·linarith only[y6,y3,y9,o7,o8,o5,y1,g7,un,uv,hg,hs,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,y9,y4,h.q.ha,o7,o8,o5,y1,g7,av,hg,hs,wax0,wax1,wax3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (3) with q1|q1
     ·linarith only[y6,y3,h.q.hv.2,o7,o8,o5,y1,ut,uv,hg,hs,wax0,wax1,wax3,q0,q1]
     ·linarith only[y6,y9,h.q.hv.2,o7,o8,o5,y1,ut,uv,ie,hs,q2,wax1,wax3,q1]
   ·linarith only[y6,h.q.he.1,y9,o7,o8,o5,y1,g7,ut,ue,hs,rv,q2,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[y3,y9,y4,h.q.ha,o7,o8,o5,y1,g7,av,ue,cm,hs,lmu,q2,y,q0]
   ·rcases h.bucket hg with q1|⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4⟩
    ·linarith only[q2,q1]
    ·linarith only[y3,y9,o7,o8,o5,y1,g7,ut,ue,hs,rv,lmu,q2,y,q0,q4]
    ·rcases h.vCases with q3|⟨q3,j9,f1,f4,f5,f2⟩
     ·rcases nearDiv53 nuq with q5|⟨q5,j8⟩
      ·linarith only[y3,y9,o7,o8,o5,y1,um,ut,hs,lmu,y,q0,q1,q4,q3,q5]
      ·linarith only[y9,h.q.hs,h.bi,o5,y1,g7,re,uk,ur,hs,y,q1,q4,q3,q5,j8]
     ·have vr:=hv q3
      rcases nearDiv53 nuq with q5|⟨q5,j8⟩
      ·linarith only[y3,y9,o7,o8,o5,y1,g7,hk,lmu,y,q0,q1,q4,q3,f2,q5]
      ·linarith only[y3,y9,o7,o8,o5,y1,g7,hs,y,q1,q4,q3,f2,vr,q5,j8]
    ·linarith only[y3,y9,o7,o8,o5,y1,g7,ut,ue,cm,hs,rv,lmu,y,q0,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y1:=h.pay.pos;have y2:=h.q.he.1;have y3:=h.q.he.2;have y4:=h.q.hv.1;have y5:=h.q.hv.2;have y6:=h.q.hc;have y8:=h.q.hL;have y9:=h.q.hi;have o1:=h.q.ha;have o5:=h.cz;have o6:=h.bi;have o7:=h.b0;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[y4,y5,o1,o7,o8,hg,hw,high.eq,wax0]
   ·linarith only[y4,y5,o1,o7,o8,hg,hw,high.eq,wax0]
   ·linarith only[y6,y3,y4,o7,o8,o5,y1,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with q0|q0
    ·linarith only[y6,y8,y4,o7,o5,y1,g7,un,av,hg,ie,la,high.eq,wax0,wax1,q0]
    ·rcases h.uCases with q1|⟨q1,q4,q9,j0,j6⟩
     ·rcases h.vCases with q3|⟨q3,j9,f1,f4,f5,f2⟩
      ·linarith only[y6,y8,y3,y9,o7,o8,o5,y1,g7,q2,wax0,wax1,q0,q1,q3]
      ·linarith only[y6,y8,y3,y9,o7,o8,o5,y1,g7,hg,high.eq,wax0,wax1,q1,q3,j9]
     ·linarith only[y6,y8,y3,y9,y4,o7,o8,o5,y1,um,hg,high.eq,wax0,wax1,q4,q9]
   ·linarith only[y6,y3,y9,y4,o7,o5,y1,g7,ut,av,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (11) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (5) with q1|q1
     ·rcases step53 i (0) with q3|q3
      ·linarith only[y4,o1,o7,hg,la,high.eq,wax0,q0,q1,q3]
      ·rcases step53 r (10) with q5|q5
       ·linarith only[y4,y5,o1,o7,o8,hg,high.eq,wax0,q5]
       ·rcases h.uCases with q6|⟨q6,f8,f9,g1,g2⟩
        ·rcases step53 k (9) with f0|f0
         ·linarith only[y4,y5,o7,o8,wax0,q5,f0]
         ·linarith only[y6,y8,y3,y5,o6,o5,y1,g7,q2,wax0,wax2,q3,q5,q6,f0]
        ·linarith only[y4,y5,hg,lm,q0,q1,f9]
     ·linarith only[y2,q0,q1]
    ·rcases h.vCases with q1|⟨q1,q4,q9,j0,j6,g3⟩
     ·rcases h.uCases with q3|⟨q3,j9,f1,f4,f5⟩
      ·rcases splitGap53 h.q.hp (by decide) (5) with q5|q5
       ·linarith only[y3,q0,q5]
       ·rcases step53 k (10) with q6|q6
        ·linarith only[y6,y8,y4,o7,o8,o5,y1,g7,ie,q2,wax0,wax2,q3,q5,q6]
        ·linarith only[y6,y8,y9,o6,o5,y1,g7,q2,wax0,wax2,q0,q1,q3,q5,q6]
      ·linarith only[y6,y8,y3,y9,y4,o7,o8,o5,y1,um,hg,high.eq,wax0,wax2,j9,f1]
     ·rcases step53 r (12) with q3|q3
      ·linarith only[hg,high.eq,wax0,q4,j0,q3]
      ·linarith only[y6,y8,y3,y9,o6,o5,y1,g7,high.eq,q2,wax0,wax2,q1,q4,g3,q3]
   ·rcases h.vCases with q0|⟨q0,j2,j7,j4,f3,j5⟩
    ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,q9,j0⟩|⟨q1,q4,q9,j0⟩|⟨q1,q4,q9,j0,j6⟩|⟨q1,q4,q9,j0,j6⟩
     ·linarith only[y6,y2,y9,o6,o5,y1,av,lm,high.eq,high.w2,q2,wax0,wax1,wax2,q0,q4]
     ·rcases splitGap53 h.q.hp (by decide) (4) with q3|q3
      ·linarith only[y3,y4,y5,o1,hg,lm,q3]
      ·rcases step53 r (10) with q5|q5
       ·linarith only[o1,hg,high.eq,q4,q3,q5]
       ·rcases step53 k (13) with q6|q6
        ·linarith only[y6,o6,o5,y1,ut,high.eq,q2,wax0,wax1,wax2,q0,q1,q4,q9,q5,q6]
        ·rcases step53 p (34) with f0|f0
         ·linarith only[y6,y3,o6,o5,ut,high.eq,q2,wax0,wax1,wax2,q0,q1,q9,j0,q6,f0]
         ·linarith only[y6,y3,y9,o6,o5,ut,q2,wax0,wax1,wax2,q0,q1,q5,q6,f0]
     ·rcases step53 k (13) with q3|q3
      ·linarith only[y3,lm,high.eq,q2,wax0,q0,q4,q3]
      ·rcases step53 p (34) with q5|q5
       ·rcases step53 a (0) with q6|q6
        ·linarith only[y3,high.eq,q2,wax0,q0,q9,j0,q3,q5,q6]
        ·linarith only[y6,y3,y9,o6,o5,ut,high.eq,q2,wax0,wax1,wax2,q0,q1,j0,q3,q6]
       ·linarith only[y6,y3,y9,o1,o6,o5,ut,hg,high.eq,wax0,wax1,wax2,q0,q1,q3,q5]
     ·linarith only[y6,y2,o6,o5,ut,ie,lm,high.eq,q2,wax0,wax1,wax2,q0,q1,q4,j0]
     ·linarith only[y6,y2,o6,o5,ut,ie,lm,high.eq,q2,wax0,wax1,wax2,q0,q1,q4,j0]
    ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,q9,j0⟩|⟨q1,q4,q9,j0⟩|⟨q1,q4,q9,j0,j6⟩|⟨q1,q4,q9,j0,j6⟩
     ·linarith only[f3,q1]
     ·linarith only[y6,y3,y9,o6,o5,g7,high.eq,high.w2,q2,wax0,wax1,wax2,q0,j2,j5,j0]
     ·linarith only[y3,y9,high.w2,q0,j2,q9]
     ·linarith only[ie,high.w2,q0,j2,q4]
     ·linarith only[ie,high.w2,q0,j2,q4]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[y6,y8,y3,o6,o5,y1,g7,h.pay.floor,ut,av,lm,high.eq,high.w2,q2,wax0,y7]
    ·linarith only[y6,y8,y3,y5,o6,o5,g7,h.pay.floor,ut,av,lm,high.eq,high.w2,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,y3,y9,o7,o5,y1,g7,ut,av,lm,la,high.eq,high.w2,q2,j1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,y3,y9,o7,o5,y1,g7,ut,av,lm,la,high.eq,high.w2,q2,j1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,y3,y9,o7,o5,y1,g7,ut,av,cm,lm,la,high.eq,high.w2,j1,y]
theorem payF367:Rules53 .f 16 ⟨337723762,305746660,-288208737,100000200,133320828,-72425712,-49016583,0,30890910,50,0,36212881,-89702997,17624393,9554570,0,1716159⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,un,ut,ue,ezr,kwz,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,ur,erz,hz.hw,t0,y0]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,ut,uk,ez,kz,kwz,tf,y0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q8,q7⟩|⟨q8,q7⟩
  ·rcases more (by omega) with q0|q0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,yn,ya,cm,hg,q8,q7,q0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,cm,hg,q8,q7,q0]
  ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,cm,ie,gr,her,q8,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.q.he.2;have y4:=h.q.hv.1;have y6:=h.q.hc;have y9:=h.q.hi;have o5:=h.cz;have o7:=h.b0;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,y9,y4,h.q.ha,o7,o8,o5,ut,av,hg,hs,hL,wax0,wax1,q0]
    ·linarith only[y6,y3,y9,o7,o8,o5,un,ut,uv,hg,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,y9,y4,h.q.ha,o7,o8,o5,ut,av,hg,hs,wax0,wax1,wax3,q0]
    ·linarith only[y6,y3,y9,o7,o8,o5,un,ut,uv,hg,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,y9,y4,h.q.ha,o7,o8,o5,ut,av,hg,hs,wax0,wax1,wax3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (3) with q1|q1
     ·linarith only[y6,y3,o7,o8,o5,ut,uv,hg,ie,hk,wax0,wax1,wax3,q0,q1]
     ·linarith only[y6,y3,y9,o7,o8,o5,ut,uv,ie,hk,q2,wax1,wax3,q1]
   ·linarith only[y6,y9,h.q.hr,o7,o8,o5,un,ut,ue,hk,rv,q2,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[y3,y9,y4,h.q.ha,o7,o8,o5,un,ut,ue,cm,hs,lmu,q2,y,q0]
   ·rcases h.bucket hg with q1|⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4⟩
    ·linarith only[q2,q1]
    ·linarith only[y3,y9,o7,o8,o5,un,ut,ue,hk,rv,lmu,q2,y,q0,q4]
    ·rcases h.vCases with q3|⟨q3,j9,f1,f4,f5,f2⟩
     ·rcases nearDiv53 nuq with q5|⟨q5,j8⟩
      ·linarith only[y3,y9,o7,o8,o5,um,ut,hk,lmu,y,q0,q1,q4,q3,q5]
      ·linarith only[y9,h.q.hr,h.q.hs,h.bi,o5,un,ut,ue,hk,y,q1,q4,q3,q5,j8]
     ·have vr:=hv q3
      rcases nearDiv53 nuq with q5|⟨q5,j8⟩
      ·linarith only[y3,y9,o7,o8,o5,h.pay.pole.1,hk,lmu,y,q0,q1,q4,q3,f2,q5]
      ·linarith only[y3,y9,o7,o8,o5,h.pay.pole.1,hk,y,q1,q4,q3,f2,vr,q5,j8]
    ·linarith only[y3,y9,o7,o8,o5,un,ut,ue,cm,hk,rv,lmu,y,q0,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y2:=h.q.he.1;have y3:=h.q.he.2;have y4:=h.q.hv.1;have y5:=h.q.hv.2;have y6:=h.q.hc;have y8:=h.q.hL;have y9:=h.q.hi;have o1:=h.q.ha;have o5:=h.cz;have o6:=h.bi;have o7:=h.b0;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[y4,y5,o1,o7,o8,hg,hw,high.eq,wax0]
   ·linarith only[y4,y5,o1,o7,o8,hg,hw,high.eq,wax0]
   ·linarith only[y6,y4,o7,o8,o5,un,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with q0|q0
    ·linarith only[y6,y8,y4,o7,o5,un,ut,av,hg,ie,la,high.eq,wax0,wax1,q0]
    ·rcases h.uCases with q1|⟨q1,q4,q9,j0,j6⟩
     ·linarith only[y6,y8,y3,y9,o7,o8,o5,g7,hg,la,high.eq,wax0,wax1,q0,q1]
     ·linarith only[y6,y8,y3,y9,y4,o7,o8,o5,um,hg,high.eq,wax0,wax1,q4,q9]
   ·linarith only[y6,y2,y9,y4,o7,o8,o5,ut,av,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·rcases step53 i (0) with q1|q1
     ·linarith only[y3,y4,o1,o7,hg,la,high.eq,wax0,q0,q1]
     ·rcases step53 r (10) with q3|q3
      ·linarith only[y4,y5,o1,o7,o8,hg,high.eq,wax0,q3]
      ·rcases h.uCases with q5|⟨q5,j8,f7,g0,g6⟩
       ·rcases step53 k (9) with q6|q6
        ·linarith only[y4,y5,o7,o8,wax0,q3,q6]
        ·linarith only[y6,y8,y3,y5,o6,o5,g7,q2,wax0,wax2,q1,q3,q5,q6]
       ·linarith only[y3,y4,y5,o7,o8,hg,high.eq,wax0,q0,f7]
    ·rcases h.vCases with q1|⟨q1,q4,q9,j0,j6,g3⟩
     ·rcases h.uCases with q3|⟨q3,j9,f1,f4,f5⟩
      ·rcases step53 k (10) with q5|q5
       ·linarith only[y6,y8,y4,o7,o8,o5,g7,ie,q2,wax0,wax2,q0,q3,q5]
       ·linarith only[y6,y8,y2,y9,o6,o5,g7,q2,wax0,wax2,q0,q1,q3,q5]
      ·linarith only[y6,y8,y3,y9,y4,o7,o8,o5,um,hg,high.eq,wax0,wax2,j9,f1]
     ·linarith only[y6,y8,y9,o6,o5,g7,ie,high.eq,q2,wax0,wax2,q0,q1,q4,g3]
   ·rcases h.vCases with q0|⟨q0,j2,j7,j4,f3,j5⟩
    ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,q9,j0⟩|⟨q1,q4,q9,j0⟩|⟨q1,q4,q9,j0,j6⟩|⟨q1,q4,q9,j0,j6⟩
     ·linarith only[y6,y3,y9,o1,o6,o5,av,lm,high.eq,q2,wax0,wax1,wax2,q0,q1]
     ·rcases step53 k (13) with q3|q3
      ·rcases step53 r (10) with q5|q5
       ·linarith only[y4,y5,o1,hg,lm,high.eq,q4,q5]
       ·linarith only[y6,o6,o5,ut,high.eq,q2,wax0,wax1,wax2,q0,q1,q4,q9,q3,q5]
      ·linarith only[y6,y3,y9,o1,o6,o5,ut,high.eq,q2,wax0,wax1,wax2,q0,q1,q3]
     ·rcases step53 k (13) with q3|q3
      ·linarith only[y3,lm,high.eq,q2,wax0,q0,q4,q3]
      ·linarith only[y6,y3,y9,o1,o6,o5,ut,high.eq,q2,wax0,wax1,wax2,q0,q1,q3]
     ·linarith only[y6,y2,o6,o5,ut,ie,lm,high.eq,q2,wax0,wax1,wax2,q0,q1,q4]
     ·linarith only[y6,y2,o6,o5,ut,ie,lm,high.eq,q2,wax0,wax1,wax2,q0,q1,q4]
    ·linarith only[y6,y3,y9,o6,o5,g7,high.eq,high.w2,q2,wax0,wax1,wax2,q0,j2,j5]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[y6,y8,y3,y9,o6,o5,un,ut,av,lm,high.eq,high.w2,q2,wax0,y7]
    ·linarith only[y6,y8,y3,y9,o6,o5,un,ut,av,lm,high.eq,high.w2,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,y3,y9,o7,o5,un,ut,av,lm,la,high.eq,high.w2,q2,j1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,y3,y9,o7,o5,un,ut,av,lm,la,high.eq,high.w2,q2,j1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,y3,y9,o7,o5,un,ut,av,lm,la,high.eq,high.w2,q2,j1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
theorem passF367 {x:ℕ→ℚ} {z back ee db dt du ix sl joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (fit:Fits60 x z) (b:Base53 x z ee db dt du ix sl back) (bound:du≤db) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .f ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .f 16 d → 0≤d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
  (cap:joint≤x 15-2*x 19):Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have pf72:=prices ⟨8665986809,7729226918,-7259613170,2234746599,3763566188,-5998296786,-1233505709,0,988963578,3848003699,109129969,865469566,-2368878315,100,180152921,0,54942421⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payExtraF72⟩
 norm_num[Line53.total,Line53.offset] at pf72
 have row:=prices ⟨337723762,305746660,-288208737,100000200,133320828,-72425712,-49016583,0,30890910,50,0,36212881,-89702997,17624393,9554570,0,1716159⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payF367⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  constructor
  ·linarith only[b.tn,sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,gate.cross15,mn,fit.range,fit.volume,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.cor,b.dn,b.tn,b.un,gate.short41b,fit.low,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro h0 h1 h2 h3; left
   linarith only[ri,le,fee,cap,pf72,h0,h1,h2,h3,gate.cross13,b.hz,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.p17,b.s,b.r7,band.cc,fit.width]
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_⟩
   ·left;linarith only[b.n0,b.n1,b.p9,b.p14,b.p15,b.p16,b.p17,b.sn,b.hb,b.r0,b.r4,b.r6,fit.high,fit.volume,bound,cap,band.cc,fee,row,h0,h3,h5,h6,h7,pf72]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,mn,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap]
 ·rw[max_eq_right sig] at fee
  constructor
  ·linarith only[b.tn,sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,gate.cross15,mn,fit.range,fit.volume,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.dn,b.tn,b.un,gate.short41b,mn,fit.low,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro h0 h1 h2 h3; left
   linarith only[fee,cap,mn,pf72,row,sig,h0,h1,h2,gate.cross18,b.hz,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cc,fit.width]
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_⟩
   ·left;linarith only[b.tn,b.n0,b.n1,b.p14,b.p15,b.dn,b.sn,b.ha,b.hb,b.hm,b.ixn,fit.high,mn,bound,cap,band.cc,sig,fee,row,h0,h3,h6,h7,pf72]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,mn,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end ProofsH16PassF367
section ProofsH16PassP367
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71H16PassP367x217q0:Rules53 .p 16 ⟨5944339829,5944339829,-5395520094,1905129942,2625802761,-1413420126,-1290702487,227329968,333246026,5000,36952774,252056128,-1431196006,100,153868385,0,135954744⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y1:=h.pay.pos;have y2:=h.q.he.1;have y6:=h.q.hc;have y8:=h.q.hL;have y9:=h.q.hi;have o5:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q8,q7,j3,f6⟩|⟨q8,q7,j3,f6,g4⟩|⟨q8,q7⟩|⟨q8,q7,j3⟩|⟨q8,q7⟩|⟨q8,q7,j3⟩|⟨q8,q7,j3⟩|⟨q8,q7⟩
  ·linarith only[y6,y9,h.q.hr,h.q.hs,o5,y1,g7,un,yn,ezr,kz,q8,q7,f6]
  ·linarith only[y6,y9,h.q.hr,h.q.hs,y1,g7,un,yn,ezr,kz,q8,q7,f6,g4]
  ·rcases h.zero67 with q0|q0|q0|⟨q0,j2⟩|q0|q0|q0
   ·linarith only[y6,y8,y2,y9,o5,y1,un,yn,ezr,erz,hz.hw,q8,q7,q0]
   ·linarith only[y6,y8,y2,y9,h.q.hv.2,o5,h.limit,g7,h.pay.floor,un,ay,ezr,q8,q7,q0]
   ·linarith only[y6,y8,y2,y9,h.q.hv.1,o5,h.limit,g7,ur,yn,ay,erz,q8,q7,q0]
   ·linarith only[y6,y8,y2,y9,o5,h.limit,g7,un,yn,ezr,erz,hz.hw,q8,q7,j2]
   ·linarith only[y6,y8,y2,y9,o5,g7,un,yn,ezr,erz,az,hz.hw,q8,q7,q0]
   ·linarith only[y6,y8,y2,y9,o5,g7,un,yn,ay,ezr,erz,hz.hw,q8,q7,q0]
   ·linarith only[y6,y8,y2,y9,o5,g7,un,yn,ay,ezr,erz,hz.hw,q8,q7,q0]
  ·linarith only[y6,y8,y2,y9,y1,g7,un,yn,ezr,erz,hz.hw,q8,q7,j3]
  ·linarith only[y6,y8,y2,y9,o5,g7,ut,yn,rb,ezr,erz,hz.hw,q8,q7]
  ·linarith only[y6,y8,h.q.he.2,y9,o5,y1,g7,ut,uk,yn,kz,kwz,q8,j3]
  ·linarith only[y6,y8,h.q.he.2,y9,y1,g7,ut,uk,yn,kz,kwz,q8,q7,j3]
  ·rcases splitGap53 h.q.hp (by decide) (3) with q0|q0
   ·linarith only[h.q.hv.1,ez,kwz,q8,q0]
   ·linarith only[y6,y8,y9,h.b0,h.so,o5,y1,g7,ut,uk,yn,kz,q8,q7,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y1:=h.pay.pos;have y3:=h.q.he.2;have y5:=h.q.hv.2;have y8:=h.q.hL;have y9:=h.q.hi;have o5:=h.cz;have o7:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q8,q7⟩|⟨q8,q7,j3⟩|⟨q8,q7,j3⟩|⟨q8,q7⟩
  ·rcases hf with q0|q0
   ·linarith only[y8,y3,y9,y5,o7,h.so,o5,y1,g7,ut,av,uk,ay,cm,hg,q7,q0]
   ·linarith only[y8,y3,y9,h.q.hv.1,h.q.ha,o7,h.so,o5,y1,g7,av,yn,cm,hg,q8,q7,q0]
  ·rcases hf with q0|q0
   ·linarith only[y8,y3,y9,y5,o7,h.so,o5,y1,g7,ut,av,ay,cm,hg,q7,j3,q0]
   ·linarith only[y8,y3,y9,h.q.hv.1,h.q.ha,o7,h.so,o5,y1,g7,av,yn,cm,hg,q7,j3,q0]
  ·rcases hf with q0|q0
   ·linarith only[y3,y9,y5,o7,h.so,o5,y1,g7,ut,av,ay,cm,hg,q8,q7,j3,q0]
   ·linarith only[y9,o7,h.so,o5,y1,g7,un,av,yn,cm,hg,ef,her,q8,q7,j3,q0]
  ·rcases hf with q0|q0
   ·linarith only[y8,y3,y9,y5,o7,h.so,o5,y1,g7,ut,av,ay,cm,hg,ef,q7,q0]
   ·rcases h.bucket hg with q1|⟨q1,q4⟩|⟨q1,q4⟩|⟨q1,q4⟩
    ·linarith only[h.q.hc,y8,y3,y9,y5,o5,y1,g7,uv,av,ay,her,hw,q8,q7,q1]
    ·linarith only[y8,y3,y9,y5,o7,o5,y1,g7,un,av,yn,ef,hw,q7,q0,q1,q4]
    ·linarith only[y8,y3,y9,y5,o7,o5,y1,g7,un,av,yn,ef,hw,q7,q0,q1,q4]
    ·linarith only[y8,y3,y9,y5,o7,o5,y1,g7,un,av,yn,ef,hw,q7,q0,q1,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y1:=h.pay.pos;have y3:=h.q.he.2;have y4:=h.q.hv.1;have y6:=h.q.hc;have y9:=h.q.hi;have o5:=h.cz;have o7:=h.b0;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,y9,y4,h.q.ha,o7,o8,o5,y1,g7,av,yn,hg,hk,hL,wax0,wax1,q0]
    ·linarith only[y6,y3,y9,h.q.hv.2,o7,o8,o5,y1,g7,ut,av,ay,hg,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,y9,y4,h.q.ha,o7,o8,o5,y1,g7,av,yn,hg,hk,wax0,wax1,wax3,q0]
    ·linarith only[y6,y3,y9,h.q.hv.2,o7,o8,o5,y1,g7,ut,av,ay,hg,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,y9,y4,h.q.ha,o7,o8,o5,y1,g7,av,yn,hg,hk,wax0,wax1,wax3,q0]
    ·linarith only[y6,y3,y9,h.q.hv.2,o7,o8,o5,y1,g7,ut,av,ay,hg,hk,wax0,wax1,wax3,q0]
   ·linarith only[y6,y9,h.q.hs,o7,o8,o5,y1,g7,uk,ue,yn,hk,rv,q2,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[y3,y9,y4,h.q.ha,o7,o8,o5,y1,g7,av,yn,cm,hk,hL,lmu,q2,y,q0]
   ·linarith only[y3,y9,o7,o8,o5,y1,g7,ut,ue,yn,cm,hs,rv,lmu,q2,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have g9:=h.pay.floor;have y1:=h.pay.pos;have y2:=h.q.he.1;have y3:=h.q.he.2;have y4:=h.q.hv.1;have y5:=h.q.hv.2;have y6:=h.q.hc;have y8:=h.q.hL;have y9:=h.q.hi;have o1:=h.q.ha;have o5:=h.cz;have o7:=h.b0;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[y4,y5,o1,o7,o8,hg,hw,high.eq,wax0]
   ·linarith only[y4,y5,o1,o7,o8,hg,hw,high.eq,wax0]
   ·linarith only[y6,y3,y4,o7,o8,o5,y1,g7,ut,av,yn,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (6) with q0|q0
    ·linarith only[y3,y4,y5,o1,o7,o8,hg,high.eq,wax0,q0]
    ·rcases h.uCases with q1|⟨q1,q4,q9,j0,j6⟩
     ·rcases step53 k (8) with q3|q3
      ·linarith only[y6,y8,y4,o7,o8,o5,y1,g7,ay,ie,high.eq,q2,wax0,wax1,q0,q1,q3]
      ·linarith only[y6,y8,y3,y9,o7,o8,o5,y1,g7,yn,hg,la,high.eq,wax0,wax1,q1,q3]
     ·linarith only[y6,y8,y3,y9,y4,o7,o8,o5,y1,um,ay,hg,high.eq,wax0,wax1,q4,q9]
   ·rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·linarith only[y3,y4,y5,o1,o7,o8,hg,high.eq,wax0,q0]
    ·rcases h.uCases with q1|⟨q1,q4,q9,j0,j6⟩
     ·rcases step53 r (12) with q3|q3
      ·linarith only[y4,o1,o7,o8,hg,ie,high.eq,wax0,q0,q3]
      ·rcases step53 w (19) with q5|q5
       ·linarith only[y6,y3,y9,o7,o5,y1,g7,yn,hg,la,high.eq,wax0,wax1,wax3,q1,q3,q5]
       ·linarith only[y6,y3,y4,o7,o8,o5,y1,g7,yn,q2,wax0,wax1,wax3,q1,q3,q5]
     ·linarith only[y6,y3,y9,y4,o7,o8,o5,y1,um,ay,hg,high.eq,wax0,wax1,wax3,q4,q9]
   ·rcases step53 r (10) with q0|q0
    ·linarith only[y4,y5,o1,o7,o8,hg,high.eq,wax0,q0]
    ·rcases h.uCases with q1|⟨q1,q4,q9,j0,j6⟩
     ·rcases step53 w (21) with q3|q3
      ·rcases splitGap53 h.q.hp (by decide) (5) with q5|q5
       ·rcases step53 i (0) with q6|q6
        ·linarith only[y3,y4,o1,o7,hg,la,high.eq,wax0,q5,q6]
        ·linarith only[y6,y8,y3,y5,o5,y1,g7,yn,q2,wax0,wax2,q0,q1,q3,q6]
       ·rcases h.vCases with q6|⟨q6,f8,f9,g1,g2,g5⟩
        ·linarith only[y6,y8,y2,y9,o5,y1,g7,yn,q2,wax0,wax2,q1,q3,q5,q6]
        ·linarith only[y6,y8,y9,o5,y1,g7,yn,ie,high.eq,q2,wax0,wax2,q1,q5,q6,f8]
      ·rcases h.highCash64 high with ⟨q5,j8⟩|q5|⟨q5,j8,f7,g0⟩|⟨q5,j8,f7,g0⟩
       ·linarith only[y6,y8,y3,y4,y5,o7,o8,o5,y1,ay,high.eq,q2,wax0,wax2,q1,q3,q5]
       ·linarith only[y4,y5,o7,o8,high.eq,q2,wax0,q3,q5]
       ·rcases splitGap53 h.q.hp (by decide) (5) with q6|q6
        ·linarith only[y3,y4,y5,hg,high.eq,j8,f7,q6]
        ·linarith only[y6,y8,y9,y4,o7,o8,o5,y1,g7,ay,high.eq,q2,wax0,wax2,q1,q3,q6]
       ·linarith only[y6,y8,y3,y4,o7,o8,o5,y1,g7,ay,hg,high.eq,wax0,wax2,q1,q3,f7]
     ·linarith only[y6,y8,y3,y9,y4,o7,o8,o5,y1,um,ay,hg,high.eq,wax0,wax2,q4,q9]
   ·linarith only[y6,y3,y9,o5,y1,ut,av,yn,ay,lm,high.eq,high.w2,q2,wax0,wax1,wax2]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q0|⟨q0,j2,j7,j4,f3,j5⟩
     ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,q9,j0⟩|⟨q1,q4,q9,j0⟩|⟨q1,q4,q9,j0,j6⟩|⟨q1,q4,q9,j0,j6⟩
      ·linarith only[y6,y8,y2,y9,o5,av,yn,lm,high.eq,high.w2,q2,wax0,wax1,q0,q1,q4]
      ·rcases step53 k (17) with q3|q3
       ·rcases step53 r (10) with q5|q5
        ·linarith only[y4,y5,o1,hg,lm,high.eq,q4,q5]
        ·linarith only[y6,y8,o5,ut,yn,high.eq,q2,wax0,wax1,q0,q1,q4,q9,j0,q3,q5]
       ·linarith only[y6,y8,y3,y9,o1,o5,ut,yn,high.eq,q2,wax1,eq7,q0,q1,j0,q3]
      ·rcases step53 k (17) with q3|q3
       ·linarith only[y3,lm,high.eq,q2,wax0,q0,q4,q3]
       ·linarith only[y6,y8,y3,y9,o1,o5,ut,yn,high.eq,q2,wax1,eq7,q0,q1,j0,q3]
      ·linarith only[y6,y8,y2,o5,ut,ay,ie,lm,high.eq,q2,wax0,wax1,q0,q1,q4,j0]
      ·linarith only[y6,y8,y2,o5,ut,ay,ie,lm,high.eq,q2,wax0,wax1,q0,q1,q4,j0]
     ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,q9,j0⟩|⟨q1,q4,q9,j0⟩|⟨q1,q4,q9,j0,j6⟩|⟨q1,q4,q9,j0,j6⟩
      ·linarith only[f3,q1]
      ·linarith only[y6,y8,y3,y9,o5,g7,yn,high.eq,high.w2,q2,wax0,wax1,q0,j2,j5,j0]
      ·linarith only[y3,y9,high.w2,q0,j2,q9]
      ·linarith only[ie,high.w2,q0,j2,q4]
      ·linarith only[ie,high.w2,q0,j2,q4]
    ·linarith only[y6,y8,y3,y9,o5,g9,ut,av,yn,ay,lm,high.eq,high.w2,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q0|⟨q0,j2,j7,j4,f3,j5⟩
   ·rcases hb2 q2 with q1|⟨q1,q4⟩|q1
    ·linarith only[y8,y3,y4,o1,o7,o8,o5,y1,ut,av,yn,la,high.eq,q2,j1,y,q1]
    ·linarith only[y3,y4,o1,o7,o8,o5,y1,ut,av,yn,la,high.eq,q2,j1,y,q1,q4]
    ·linarith only[y8,y3,y9,o1,o5,y1,g7,av,yn,lm,high.eq,q2,j1,y,q0,q1]
   ·linarith only[y8,y3,y9,o7,o8,o5,y1,g7,yn,high.eq,high.w2,q2,j1,y,q0,j2,j5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q0|⟨q0,j2,j7,j4,f3,j5⟩
   ·rcases hb3 q2 with q1|⟨q1,q4,q9⟩|q1
    ·linarith only[y8,y3,y4,o1,o7,o8,o5,y1,ut,av,yn,la,high.eq,q2,j1,y,q1]
    ·linarith only[y9,o7,o8,o5,y1,g7,ut,av,yn,lm,la,high.eq,q2,j1,y,q0,q4]
    ·linarith only[y8,y9,o1,o5,y1,g9,ut,av,yn,lm,high.eq,q2,j1,y,q0,q1]
   ·rcases hb3 q2 with q1|⟨q1,q4,q9⟩|q1
    ·linarith only[y8,y3,y9,o7,o8,o5,y1,g7,yn,high.eq,q2,j1,y,q0,j2,j5,q1]
    ·linarith only[y3,y9,o5,y1,g7,yn,high.eq,high.w2,q2,j1,y,q0,j2,j5,q1,q4]
    ·linarith only[y8,y3,y9,o5,g7,g9,yn,high.eq,high.w2,q2,j1,y,q0,j2,j5,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,y3,y9,o7,o8,o5,y1,ut,av,yn,cm,lm,la,high.eq,high.w2,j1,y]
theorem payP367:Rules53 .p 16 ⟨278412983,275743634,-282665429,100000200,118268338,-57475176,-71822490,5514864,17966444,50,0,17707885,-57733685,15812170,5450237,3166738,4405429⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.q.he.1;have y6:=h.q.hc;have y8:=h.q.hL;have y9:=h.q.hi;have o0:=h.q.hr;have o2:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q8,q7,j3,f6⟩|⟨q8,q7,j3,f6,g4⟩|⟨q8,q7⟩|⟨q8,q7,j3⟩|⟨q8,q7⟩|⟨q8,q7,j3⟩|⟨q8,q7,j3⟩|⟨q8,q7⟩
  ·linarith only[y6,y2,y9,o0,h.b0,h.so,h.cz,ut,ur,yn,erz,q8,q7,j3,f6]
  ·linarith only[y6,y2,y9,o0,h.b0,h.so,ut,ur,yn,erz,q8,q7,j3,f6,g4]
  ·linarith only[y6,y8,o2,y2,y9,o0,h.bi,h.cz,ut,ur,yn,erz,hz.hw,q8,q7]
  ·linarith only[y6,y8,o2,y2,y9,o0,h.bi,ut,ur,yn,erz,hz.hw,q8,q7,j3]
  ·linarith only[y6,y8,o2,y2,y9,o0,h.bi,h.cz,ut,ur,yn,erz,hz.hw,q8,q7]
  ·linarith only[y6,y8,h.q.he.2,y9,h.b0,h.so,h.cz,ut,uk,yn,ez,kwz,q8,q7,j3]
  ·linarith only[y6,y8,o2,h.q.he.2,y9,h.b0,h.so,ut,uk,yn,ez,kwz,q8,q7,j3]
  ·linarith only[y6,y8,o2,h.q.he.2,y9,h.b0,h.so,h.cz,ut,uk,yn,ez,kwz,q8,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q8,q7⟩|⟨q8,q7,j3⟩|⟨q8,q7,j3⟩|⟨q8,q7⟩
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.so,h.cz,ut,uk,yn,cm,ie,gr,her,q7]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,yn,ay,cm,ie,gr,her,q7,j3]
  ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,yn,ay,cm,ie,gr,her,q8,q7,j3]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,av,yn,ay,cm,ie,gr,her,hw,q8,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.q.he.2;have y4:=h.q.hv.1;have y6:=h.q.hc;have y9:=h.q.hi;have o5:=h.cz;have o7:=h.b0;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,y9,y4,h.q.ha,o7,o8,o5,ut,av,yn,hg,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[y6,y3,y9,o7,o8,o5,ut,av,yn,ay,hg,ie,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,y9,y4,h.q.ha,o7,o8,o5,ut,av,yn,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[y6,y3,y9,o7,o8,o5,ut,av,yn,ay,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,y9,y4,h.q.ha,o7,o8,o5,ut,av,yn,hg,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[y6,y3,y9,o7,o8,o5,ut,av,yn,ay,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith only[y6,y9,h.q.hr,o7,o8,o5,re,ut,ur,yn,hs,rv,q2,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[y3,y9,y4,h.q.ha,o7,o8,o5,ut,av,yn,cm,hs,hX,lmu,xmu,q2,y,q0]
   ·linarith only[y3,y9,o7,o8,o5,re,ut,ue,yn,cm,hs,rv,lmu,xmu,q2,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y2:=h.q.he.1;have y3:=h.q.he.2;have y4:=h.q.hv.1;have y5:=h.q.hv.2;have y6:=h.q.hc;have y8:=h.q.hL;have y9:=h.q.hi;have o1:=h.q.ha;have o2:=h.q.hX;have o5:=h.cz;have o6:=h.bi;have o7:=h.b0;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[y4,y5,o1,o7,o8,hg,hw,high.eq,wax0]
   ·linarith only[y4,y5,o1,o7,o8,hg,hw,high.eq,wax0]
   ·linarith only[y6,o2,y3,y4,o1,o7,o8,o5,ut,av,yn,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (6) with q0|q0
    ·linarith only[y3,y4,y5,o1,o7,o8,hg,high.eq,wax0,q0]
    ·rcases step53 k (8) with q1|q1
     ·linarith only[y6,y8,o2,y4,o7,o8,o5,ut,av,ay,ie,high.eq,q2,wax0,wax1,q0,q1]
     ·rcases h.vCases with q3|⟨q3,j9,f1,f4,f5,f2⟩
      ·linarith only[y6,y8,o2,y3,y9,o8,o5,ut,av,yn,high.eq,q2,wax0,wax1,q0,q1,q3]
      ·linarith only[y6,y8,o2,y3,y9,o7,o8,o5,g7,yn,hg,high.eq,wax0,wax1,q3,j9,f2]
   ·rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·linarith only[y3,y4,y5,o1,o7,o8,hg,high.eq,wax0,q0]
    ·rcases step53 r (12) with q1|q1
     ·linarith only[y4,o1,o7,o8,hg,ie,high.eq,wax0,q0,q1]
     ·rcases h.uCases with q3|⟨q3,j9,f1,f4,f5⟩
      ·rcases step53 w (19) with q5|q5
       ·rcases h.vCases with q6|⟨q6,f8,f9,g1,g2,g5⟩
        ·linarith only[y6,y3,y9,o6,o5,g7,yn,q2,wax0,wax1,wax2,wax3,q1,q3,q5,q6]
        ·linarith only[y6,y3,y9,o7,o8,o5,g7,yn,hg,high.eq,wax0,wax1,wax2,wax3,q3,q6,f8]
       ·linarith only[y6,y3,y4,o7,o8,o5,g7,yn,q2,wax0,wax1,wax2,wax3,q1,q3,q5]
      ·linarith only[y6,y3,y9,y4,o7,o8,o5,um,ay,hg,high.eq,wax0,wax1,wax2,wax3,j9,f1]
   ·rcases step53 r (10) with q0|q0
    ·linarith only[y4,y5,o1,o7,o8,hg,high.eq,wax0,q0]
    ·rcases h.uCases with q1|⟨q1,q4,q9,j0,j6⟩
     ·rcases step53 w (21) with q3|q3
      ·rcases splitGap53 h.q.hp (by decide) (5) with q5|q5
       ·rcases step53 i (0) with q6|q6
        ·linarith only[y3,y4,o1,o7,hg,la,high.eq,wax0,q5,q6]
        ·linarith only[y6,y8,y3,y5,o6,o5,g7,yn,q2,wax0,wax1,wax2,q0,q1,q3,q6]
       ·rcases h.vCases with q6|⟨q6,f8,f9,g1,g2,g5⟩
        ·linarith only[y6,y8,y2,y9,o6,o5,g7,yn,q2,wax0,wax1,wax2,q1,q3,q5,q6]
        ·linarith only[y6,y8,y9,o6,o5,g7,yn,ie,high.eq,q2,wax0,wax1,wax2,q1,q5,q6,f8]
      ·rcases step53 k (9) with q5|q5
       ·linarith only[y4,y5,o7,o8,q3,q5]
       ·rcases splitGap53 h.q.hp (by decide) (5) with q6|q6
        ·linarith only[y3,wax0,q3,q5,q6]
        ·linarith only[y6,y8,y3,y4,o7,o8,o5,g7,ay,high.eq,q2,wax0,wax1,wax2,q1,q3,q6]
     ·linarith only[y6,y8,y3,y9,y4,o7,o8,o5,um,ay,hg,high.eq,wax0,wax1,wax2,q4,q9]
   ·rcases h.vCases with q0|⟨q0,j2,j7,j4,f3,j5⟩
    ·linarith only[y6,o2,y9,o1,o6,o5,ut,av,yn,lm,high.eq,high.w2,q2,wax0,wax1,wax2,q0]
    ·linarith only[y6,o2,y3,y9,o6,o5,g7,yn,high.eq,high.w2,q2,wax0,wax1,wax2,q0,j2,j5]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q0|⟨q0,j2,j7,j4,f3,j5⟩
     ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,q9,j0⟩|⟨q1,q4,q9,j0⟩|⟨q1,q4,q9,j0,j6⟩|⟨q1,q4,q9,j0,j6⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
       ·linarith only[y6,y8,o2,y2,y9,o6,o5,av,ay,lm,high.eq,q2,wax0,wax1,q0,q1,q3]
       ·linarith only[y6,y8,o2,y9,o1,o6,o5,av,yn,lm,high.eq,high.w2,q2,wax0,wax1,q0,q3]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q3|q3
       ·rcases step53 k (17) with q5|q5
        ·rcases step53 r (10) with q6|q6
         ·linarith only[y4,y5,o1,hg,lm,high.eq,q4,q6]
         ·linarith only[y6,y8,o2,o6,o5,ut,yn,high.eq,q2,wax0,wax1,q0,q1,q9,q3,q5,q6]
        ·linarith only[y6,y8,o2,y3,y9,o1,o6,o5,ut,yn,high.eq,q2,wax1,eq7,q0,q1,q5]
       ·linarith only[y6,y8,o2,y2,y9,o6,o5,ut,ay,high.eq,q2,wax0,wax1,q0,q1,q4,q3]
      ·rcases step53 k (17) with q3|q3
       ·linarith only[y3,lm,high.eq,q2,wax0,q0,q4,q3]
       ·linarith only[y6,y8,o2,y3,y9,o1,o6,o5,ut,yn,high.eq,q2,wax1,eq7,q0,q1,q3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
       ·linarith only[y4,ay,ie,lm,high.eq,q4,q3]
       ·rcases step53 p (231) with q5|q5
        ·rcases step53 w (22) with q6|q6
         ·linarith only[y2,y4,ya,hg,ie,high.eq,wax0,j0,q3,q5,q6]
         ·linarith only[y6,y8,o2,y2,y9,o6,o5,ut,ay,lm,high.eq,q2,wax0,wax1,q0,q1,q6]
        ·rcases step53 r (11) with q6|q6
         ·linarith only[y4,y5,ya,hg,ie,lm,q3,q6]
         ·linarith only[y6,y8,o2,y9,o6,o5,ut,lm,high.eq,q2,wax0,wax1,q0,q1,q4,q3,q6]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
       ·linarith only[y4,ay,ie,lm,high.eq,q4,q3]
       ·rcases step53 p (231) with q5|q5
        ·rcases step53 w (22) with q6|q6
         ·linarith only[y2,y4,ya,hg,ie,high.eq,wax0,j0,q3,q5,q6]
         ·linarith only[y6,y8,o2,y2,y9,o6,o5,ut,ay,lm,high.eq,q2,wax0,wax1,q0,q1,q6]
        ·rcases step53 r (11) with q6|q6
         ·linarith only[y4,y5,ya,hg,ie,lm,q3,q6]
         ·linarith only[y6,y8,o2,y9,o6,o5,ut,lm,high.eq,q2,wax0,wax1,q0,q1,q4,q3,q6]
     ·linarith only[y6,y8,o2,y3,y9,o6,o5,g7,yn,high.eq,high.w2,q2,wax0,wax1,q0,j2,j5]
    ·linarith only[y6,y8,o2,y3,y9,o6,o5,ut,uv,ay,lm,high.eq,high.w2,high.w5,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q0|⟨q0,j2,j7,j4,f3,j5⟩
   ·rcases hb2 q2 with q1|⟨q1,q4⟩|q1
    ·linarith only[y8,o2,y3,y4,o1,o7,o8,o5,ut,av,yn,la,high.eq,q2,j1,y,q1]
    ·linarith only[o2,y3,y4,o1,o7,o8,o5,ut,av,yn,la,high.eq,q2,j1,y,q1,q4]
    ·linarith only[y8,o2,y9,o1,o6,o5,ut,av,yn,lm,high.eq,high.w2,q2,j1,y,q0,q1]
   ·linarith only[y8,o2,y3,y9,o7,o8,o5,g7,yn,high.eq,high.w2,q2,j1,y,q0,j2,j5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q0|⟨q0,j2,j7,j4,f3,j5⟩
   ·rcases hb3 q2 with q1|⟨q1,q4,q9⟩|q1
    ·linarith only[y8,o2,y3,y4,o1,o7,o8,o5,ut,av,yn,la,high.eq,q2,j1,y,q1]
    ·linarith only[y9,o7,o8,o5,ut,av,yn,lm,la,high.w2,q2,j1,y,q0,q1,q4,q9]
    ·linarith only[y8,o2,y9,o1,o6,o5,ut,av,yn,lm,high.eq,high.w2,q2,j1,y,q0,q1]
   ·rcases hb3 q2 with q1|⟨q1,q4,q9⟩|q1
    ·linarith only[y8,o2,y3,y9,o7,o8,o5,g7,yn,high.eq,q2,j1,y,q0,j2,j5,q1]
    ·linarith only[y3,y9,o6,o5,g7,yn,high.eq,high.w2,q2,j1,y,q0,j2,j5,q1,q4,q9]
    ·linarith only[y8,o2,y3,y9,o6,o5,g7,yn,high.eq,high.w2,q2,j1,y,q0,j2,j5,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,o2,y3,y9,o7,o8,o5,ut,av,yn,cm,lm,la,high.eq,high.w2,j1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
theorem passP367 {x:ℕ→ℚ} {z back ee db dt du ix sl joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (fit:Fits60 x z) (b:Base53 x z ee db dt du ix sl back) (bound:du≤db) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .p ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .p 16 d → 0≤d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
  (cap:joint≤x 15-2*x 19):Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have row:=prices ⟨278412983,275743634,-282665429,100000200,118268338,-57475176,-71822490,5514864,17966444,50,0,17707885,-57733685,15812170,5450237,3166738,4405429⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payP367⟩
 norm_num[Line53.total,Line53.offset] at row
 have pp72:=prices ⟨5944339829,5944339829,-5395520094,1905129942,2625802761,-1413420126,-1290702487,227329968,333246026,5000,36952774,252056128,-1431196006,100,153868385,0,135954744⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71H16PassP367x217q0⟩
 norm_num[Line53.total,Line53.offset] at pp72
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  constructor
  ·linarith only[b.tn,sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,b.dn,b.un,b.ht,b.r0,b.r4,b.r6,gate.cross15,mn,fit.volume,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.n3,b.p10,b.cor,b.dn,b.tn,b.un,b.ixn,b.r6,gate.short41b,gate.cross13,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro h0 h1 h2 h3; left
   linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,fit.high,fit.area,fit.range,fit.volume,gate.cross15,mn,cap,band.cc,sig,fee,pp72]
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_⟩
   ·have pp:=prices ⟨5944339829,5944339829,-5395520094,1905129942,2625802761,-1413420126,-1290702487,227329968,333246026,5000,36952774,252056128,-1431196006,100,153868385,0,135954744⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71H16PassP367x217q0⟩
    norm_num[Line53.total,Line53.offset] at pp
    right;right;left;linarith only[b.n3,b.p8,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,fit.range,fit.volume,gate.short41b,gate.cross15,band.cap,band.cc,fee,h1,h4,h5,h7,pp]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,gate.cross3,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap]
 ·rw[max_eq_right sig] at fee
  constructor
  ·linarith only[b.tn,sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,gate.cross15,mn,fit.volume,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.n3,b.p8,b.p10,b.dn,b.tn,b.un,gate.short41b,gate.cross13,mn,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro h0 h1 h2 h3; left
   linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,fit.high,fit.area,fit.range,fit.volume,gate.cross15,mn,cap,band.cc,sig,fee,pp72]
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_⟩
   ·have pp:=prices ⟨5944339829,5944339829,-5395520094,1905129942,2625802761,-1413420126,-1290702487,227329968,333246026,5000,36952774,252056128,-1431196006,100,153868385,0,135954744⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71H16PassP367x217q0⟩
    norm_num[Line53.total,Line53.offset] at pp
    right;right;left;linarith only[b.n3,b.p14,b.p15,b.tn,b.un,b.sn,b.ha,b.hb,b.hm,b.ixn,fit.range,gate.short41b,gate.cross15,band.cap,band.cc,fee,mn,sig,h1,h4,h5,h6,h7,pp]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,gate.cross3,mn,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end ProofsH16PassP367

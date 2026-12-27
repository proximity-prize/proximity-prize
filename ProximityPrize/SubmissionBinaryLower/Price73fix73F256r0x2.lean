import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsPrice73fix73F256r0x2
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem fix73F256r0x2:Rules53 .f 256 ⟨60000003000,39260529316,-59999997000,13702469328,16297531072,-18851626681,-5115358502,0,5252170311,120,0,60000000200,-11951745491,10,799532126,0,291787240⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,ezr,erz,t0,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.neg hz with q0|⟨q0,q6⟩
   ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
    ·linarith only[h.q.hv.1,ez,kwz,tf,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ez,y0,q0,q1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,ez,tf,y0,q0,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.q.he.2;have y8:=h.q.hL;have y9:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j3,j1⟩|⟨j3,j1⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q1|q1
    ·linarith only[y8,y3,y9,h.bi,h.so,h.cz,un,ut,uv,av,cm,hg,j1,q0,q1]
    ·linarith only[y8,y3,y9,h.bi,h.so,h.cz,un,ut,uv,cm,hg,j3,j1,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[y8,y3,y9,h.bi,h.so,h.cz,un,ut,uv,av,cm,hg,j3,j1,q1]
    ·linarith only[y8,y3,y9,h.bi,h.so,h.cz,un,ut,uv,cm,hg,j3,j1,q1]
  ·linarith only[y8,y3,y9,h.bi,h.so,h.cz,un,ut,uv,cm,gr,her,j3,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.q.he.2;have y6:=h.q.hc;have y9:=h.q.hi;have o5:=h.cz;have o6:=h.bi;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,y9,o6,o8,o5,un,ut,uv,av,hg,hk,hL,wax0,wax1,q0]
    ·linarith only[y6,y3,y9,o6,o8,o5,un,ut,uv,hg,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,y9,o6,o8,o5,un,ut,uv,av,hg,hk,wax0,wax1,wax3,q0]
    ·linarith only[y6,y3,y9,o6,o8,o5,un,ut,uv,hg,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y3,y9,o6,o8,o5,un,ut,uv,av,hg,hk,wax0,wax1,wax3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (63) with q1|q1
     ·linarith only[y6,y3,h.q.hv.2,o6,o8,o5,un,ut,hg,hk,wax0,wax1,wax3,q0,q1]
     ·rcases step53 k (44) with q3|q3
      ·linarith only[y6,y9,o6,o8,o5,un,ut,ie,hk,q2,wax1,wax3,q1,q3]
      ·linarith only[y6,y3,y9,o6,o5,un,ut,uv,hk,q2,wax1,wax3,q1,q3]
   ·rcases h.vCases with q0|⟨q0,q6,q7,j6,f2,g1⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith only[y6,y9,h.q.hr,o6,o5,re,un,ut,hk,q2,wax0,wax2,q0,q1]
     ·linarith only[y6,y3,h.q.hv.1,h.b0,o6,o8,o5,un,ut,hs,q2,wax0,wax2,q1]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·linarith only[y3,vr,q1]
     ·rcases step53 k (2) with q3|q3
      ·linarith only[y9,ie,hk,q0,j6,q1,q3]
      ·linarith only[y6,y3,y9,o6,o5,h.pay.pole.1,hk,q2,wax0,wax2,q0,g1,q1,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[y3,y9,o6,o8,o5,un,ut,uv,av,cm,hs,rv,lmu,q2,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,q4⟩
    ·linarith only[y3,y9,o6,o8,o5,un,ut,uv,cm,hk,lmu,q2,y,q0,q1]
    ·rcases h.bucket hg with q3|⟨q3,j0⟩|⟨q3,j0⟩|⟨q3,j0⟩
     ·linarith only[q2,q3]
     ·linarith only[y3,y9,o6,o8,o5,re,un,ut,hk,rv,q2,y,q1,q4,j0]
     ·rcases h.vCases with q5|⟨q5,j2,j4,j9,g6,g2⟩
      ·rcases step53 w (0) with q8|q8
       ·linarith only[y9,h.q.hr,o6,o5,re,un,ut,hk,y,q1,q4,q3,j0,q5,q8]
       ·linarith only[y3,h.q.hv.1,h.b0,o6,o8,o5,un,ut,hs,y,q1,q4,q3,j0,q8]
      ·have vr:=hv q5
       rcases splitGap53 h.q.hp (by decide) (0) with q8|q8
       ·linarith only[y3,vr,q8]
       ·rcases step53 k (2) with q9|q9
        ·linarith only[y9,ie,hk,q5,j9,q8,q9]
        ·linarith only[y3,y9,o6,o5,h.pay.pole.1,hk,y,q1,q4,q3,j0,q5,g2,q8,q9]
     ·linarith only[y3,y9,o6,o8,o5,un,ut,ue,cm,hk,rv,y,q1,q4,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y3:=h.q.he.2;have y4:=h.q.hv.1;have y6:=h.q.hc;have y8:=h.q.hL;have y9:=h.q.hi;have o1:=h.q.ha;have o5:=h.cz;have o6:=h.bi;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q2|⟨q2,j5⟩|⟨q2,j5⟩|⟨q2,j5⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[y4,h.q.hv.2,o1,h.b0,o8,hg,hw,high.eq,wax0]
   ·linarith only[y4,h.q.hv.2,o1,h.b0,o8,hg,hw,high.eq,wax0]
   ·linarith only[y6,y3,y4,h.b0,o8,o5,un,ut,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (115) with q0|q0
    ·rcases h.vCases with q1|⟨q1,q4,f0,j7,f1,j8⟩
     ·rcases step53 r (230) with q3|q3
      ·linarith only[y6,y8,y3,y4,o1,h.b0,o5,un,ut,hg,la,high.eq,wax0,wax1,q3]
      ·linarith only[y6,y8,y3,y9,o6,o5,un,ut,hg,la,high.eq,wax0,wax1,q1,q3]
     ·linarith only[y3,hg,high.eq,wax0,q0,q4,j7]
    ·linarith only[y6,y8,y3,y9,o6,o8,o5,un,ut,uv,q2,wax0,wax1,q0]
   ·linarith only[y6,y3,y9,o6,o8,o5,un,ut,uv,av,hg,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (180) with q0|q0
    ·rcases h.vCases with q1|⟨q1,q4,f0,j7,f1,j8⟩
     ·linarith only[y6,y8,y3,y9,o1,o6,o5,un,ut,hg,la,high.eq,wax0,wax2,q1]
     ·linarith only[hg,high.eq,wax0,q0,q4,j7]
    ·rcases h.vCases with q1|⟨q1,q4,f0,j7,f1,j8⟩
     ·linarith only[y6,y8,y3,y9,o6,o8,o5,un,ut,q2,wax0,wax2,q0,q1]
     ·linarith only[y6,y8,y3,y9,o6,o5,g7,high.eq,q2,wax0,wax2,q0,q1,q4,j8]
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q7,j6⟩|⟨q0,q6,q7,j6⟩|⟨q0,q6,q7,j6,f2⟩|⟨q0,q6,q7,j6,f2⟩
    ·linarith only[y6,y3,y9,o6,o5,uv,lm,high.eq,high.w2,high.w5,q2,wax0,wax1,wax2,q0]
    ·rcases h.vCases with q1|⟨q1,q4,f0,j7,f1,j8⟩
     ·rcases step53 k (213) with q3|q3
      ·linarith only[y6,o1,o6,o5,g7,ut,lm,high.eq,q2,wax0,wax1,wax2,q7,q1,q3]
      ·linarith only[y6,y3,y9,o1,o6,o5,g7,ut,high.eq,q2,wax1,wax2,q7,q1,q3]
     ·rcases splitGap53 h.q.hp (by decide) (85) with q3|q3
      ·linarith only[y3,h.q.hv.2,hg,high.eq,high.w2,q1,q4,q3]
      ·linarith only[y6,y9,o6,o5,g7,ie,high.eq,q2,wax0,wax1,wax2,q1,q4,j8,q3]
    ·rcases h.vCases with q1|⟨q1,q4,f0,j7,f1,j8⟩
     ·rcases step53 k (213) with q3|q3
      ·linarith only[y3,lm,high.eq,q2,wax0,q6,q1,q3]
      ·linarith only[y6,y3,y9,o1,o6,o5,g7,ut,high.eq,q2,wax0,wax1,wax2,q1,q3]
     ·linarith only[y3,y9,high.w2,q7,q1,q4]
    ·linarith only[y6,y9,o6,o5,g7,ut,ie,lm,high.eq,q2,wax0,wax1,wax2,q6,q7]
    ·linarith only[y6,y9,o6,o5,g7,ut,ie,lm,high.eq,q2,wax0,wax1,wax2,q6,q7]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[y6,y8,y3,y9,o6,o5,un,ut,uv,high.w2,high.w5,q2,wax0,y7]
    ·linarith only[y6,y8,y3,y9,o6,o5,un,ut,uv,high.w2,high.w5,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,y3,y9,o6,o8,o5,un,ut,uv,av,high.eq,high.w2,q2,j5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,y3,y9,o6,o8,o5,un,ut,uv,av,high.eq,high.w2,q2,j5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,y3,y9,o6,o8,o5,un,ut,uv,av,high.eq,high.w2,q2,j5,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPrice73fix73F256r0x2
section ProofsPrice73bill73F606r0gen71
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem bill73F606r0gen71 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨40000003000,12558142535,-39999997000,9147287022,10852713378,-20000000000,-3410852713,0,3488372093,26976744306,0,40000000200,-7984495924,10,542635659,0,193798450⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y3:=h.q.he.2;have y6:=h.q.hc;have y8:=h.q.hL;have y9:=h.q.hi;have o5:=h.cz;have o6:=h.bi;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[y6,h.q.hs,h.b0,o6,o5,re,un,ut,ezr,erz,t0,l0,y0]
  ·linarith only[y6,y8,y9,h.q.hv.1,o6,o5,h.oddLimit,un,ut,yn,hmin,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   rcases splitMultiple53 hwke (by decide) (-1) with q0|q0
   ·linarith only[h.q.hv.1,ez,kwz,q0]
   ·rcases h.neg hz with q1|⟨q1,q4⟩
    ·rcases h.vCases with q3|⟨q3,j0,g3,g0,g5,f3⟩
     ·rcases h.zeros60 with ⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2,j4,j9⟩|⟨q5,j2,j4,j9⟩|⟨q5,j2,j4,j9⟩|⟨q5,j2,j4,j9⟩|⟨q5,j2,j4,j9⟩
      ·linarith only[y6,y8,y3,y9,o6,o8,o5,uk,hmin,tf,y0,q0,q3,q5]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
       ·rcases step53 e (0) with q9|q9
        ·linarith only[y6,y8,o6,o8,o5,g7,ut,hmin,tf,y0,q0,q1,q3,q9]
        ·linarith only[y6,y8,y9,o6,o5,g7,ut,ay,hmin,tf,y0,q0,q3,j2,q8,q9]
       ·rcases step53 w (0) with q9|q9
        ·linarith only[y6,y8,h.q.he.1,y9,o6,o5,g7,ut,hmin,tf,y0,q0,q3,q9]
        ·linarith only[y6,y8,y3,h.q.hv.1,o6,o8,o5,g7,ut,hmin,ez,tf,y0,q9]
      ·linarith only[y6,y8,y3,y9,o6,o8,o5,g7,ut,hmin,tf,y0,q3,j2,j4]
      ·linarith only[y6,y8,y3,y9,o6,o8,o5,g7,ut,hmin,tf,y0,q3,j2,j4]
      ·linarith only[y6,y8,y3,y9,o6,o8,o5,g7,ut,hmin,tf,y0,q3,j2,j4]
      ·linarith only[y6,y8,y3,y9,o6,o8,o5,g7,ut,hmin,tf,y0,q3,j2,j4]
      ·linarith only[y6,y8,y3,y9,o6,o8,o5,g7,ut,hmin,tf,y0,q3,j2,j4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      linarith only[y6,y8,y9,o6,o5,g7,hmin,tf,y0,q1,q3,g0,f3,ve]
    ·rcases h.vCases with q3|⟨q3,j0,g3,g0,g5,f3⟩
     ·linarith only[y6,y8,h.q.he.1,y9,o6,o5,un,ut,hmin,tf,y0,q0,q1,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      rcases splitMultiple53 hwke (by decide) (0) with q5|q5
      ·linarith only[q4,q3,ve,q5]
      ·linarith only[y6,y8,h.q.he.1,y9,o6,o5,g7,hmin,tf,y0,q1,q3,f3,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j3,j1⟩|⟨j3,j1⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,ie,j1,q0,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,ie,j3,j1,q1]
   ·rcases more (by omega) with q1|q1
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hmin,hg,ie,j3,j1,q1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,ie,j3,j1,q1]
  ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,ie,gr,her,j3,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.q.he.1;have y3:=h.q.he.2;have y5:=h.q.hv.2;have y6:=h.q.hc;have y9:=h.q.hi;have o5:=h.cz;have o6:=h.bi;have o8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q2|q2
  ·specialize eqn q2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[y6,y9,h.q.ha,o6,o8,o5,un,ut,av,hmin,hg,ie,hk,hL,wax0,wax1,q0]
    ·linarith only[y6,y5,o6,o8,o5,un,ut,uv,hmin,hg,ie,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y9,h.q.ha,o6,o8,o5,un,ut,av,hmin,hg,ie,hk,wax0,wax1,wax3,q0]
    ·linarith only[y6,y3,o6,o8,o5,un,ut,uv,hmin,hg,ie,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y9,h.q.ha,o6,o8,o5,un,ut,av,hmin,hg,ie,hk,lmu,wax0,wax3,q0]
    ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
     ·linarith only[y6,y3,y5,o6,o8,o5,un,ut,hmin,hg,hk,lmu,wax0,wax3,q0,q1]
     ·rcases splitMultiple53 h.hd (by decide) (8) with q3|q3
      ·linarith only[y6,y9,o6,o8,o5,un,ut,uv,ie,hk,q2,wax1,wax3,q1,q3]
      ·rcases splitGap53 h.q.hp (by decide) (35) with q5|q5
       ·linarith only[y6,y3,y5,o6,o8,o5,un,ut,hg,hk,lmu,wax0,wax3,q0,q3,q5]
       ·rcases splitMultiple53 h.hd (by decide) (9) with q8|q8
        ·linarith only[y6,y9,o6,o8,o5,un,ut,uv,ie,hk,q2,wax1,wax3,q5,q8]
        ·rcases splitGap53 h.q.hp (by decide) (39) with q9|q9
         ·linarith only[y6,y3,y5,o6,o8,o5,un,ut,hg,hk,lmu,wax0,wax3,q0,q8,q9]
         ·rcases splitMultiple53 h.hd (by decide) (10) with f4|f4
          ·linarith only[y6,y9,o6,o8,o5,un,ut,uv,ie,hk,q2,wax1,wax3,q9,f4]
          ·rcases splitGap53 h.q.hp (by decide) (43) with f5|f5
           ·linarith only[y6,y3,y5,o6,o8,o5,un,ut,hg,hk,lmu,wax0,wax3,q0,f4,f5]
           ·rcases splitMultiple53 h.hd (by decide) (11) with f6|f6
            ·linarith only[y6,y9,o6,o8,o5,un,ut,uv,ie,hk,q2,wax1,wax3,f5,f6]
            ·rcases splitGap53 h.q.hp (by decide) (47) with f7|f7
             ·linarith only[y6,y3,y5,o6,o8,o5,un,ut,hg,hk,lmu,wax0,wax3,q0,f6,f7]
             ·rcases splitMultiple53 h.hd (by decide) (12) with f8|f8
              ·linarith only[y6,y9,o6,o8,o5,un,ut,uv,ie,hk,q2,wax1,wax3,f7,f8]
              ·rcases splitGap53 h.q.hp (by decide) (51) with f9|f9
               ·linarith only[y6,y3,y5,o6,o8,o5,un,ut,hg,hk,lmu,wax0,wax3,q0,f8,f9]
               ·linarith only[y6,y5,o6,o8,o5,un,ut,uv,hg,ie,hk,lmu,wax0,wax3,q0,f9]
   ·linarith only[y6,y2,y9,h.q.hs,o6,o8,o5,un,ut,hmin,hk,rv,q2,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[y9,h.q.ha,o6,o8,o5,un,ut,av,cm,hmin,ie,hk,rv,lmu,q2,y,q0]
   ·rcases nearDiv53 nuq with q1|⟨q1,q4⟩
    ·linarith only[y3,o6,o8,o5,un,ut,uv,cm,hmin,ie,hk,lmu,q2,y,q0,q1]
    ·rcases h.bucket hg with q3|⟨q3,j0⟩|⟨q3,j0⟩|⟨q3,j0⟩
     ·linarith only[hmin,q2,q3]
     ·linarith only[y2,h.b0,o6,o8,o5,un,ut,hmin,ie,hk,rv,q2,y,q0,q1,j0]
     ·linarith only[y2,h.b0,o6,o8,o5,un,ut,cm,hmin,ie,hk,rv,y,q0,q1,q3]
     ·linarith only[y2,h.b0,o6,o8,o5,un,ut,cm,hmin,ie,hk,rv,y,q0,q1,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g7:=h.pay.pole.1;have y2:=h.q.he.1;have y6:=h.q.hc;have y8:=h.q.hL;have y9:=h.q.hi;have o5:=h.cz;have o6:=h.bi;have o8:=h.so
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
  rcases h.bucket hg with q2|⟨q2,j5⟩|⟨q2,j5⟩|⟨q2,j5⟩
  ·specialize one q2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,o8,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,o8,hmin,hg,hw,high.eq,wax0]
   ·linarith only[y6,h.q.he.2,h.q.hv.1,o8,o5,un,ut,hmin,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[y6,y8,y2,y9,o6,o8,o5,un,ut,av,hmin,hg,ie,high.eq,wax0,wax1]
   ·linarith only[y6,y2,y9,o6,o8,o5,un,ut,av,hmin,hg,ie,high.eq,wax0,wax1,wax3]
   ·linarith only[y6,y8,y2,y9,o6,o8,o5,un,ut,av,hmin,hg,ie,high.eq,wax0,wax2]
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,q7,j6⟩|⟨q0,q6,q7,j6⟩|⟨q0,q6,q7,j6,f2⟩|⟨q0,q6,q7,j6,f2⟩
    ·linarith only[y6,y9,o6,o5,uv,av,hmin,ie,lm,high.eq,high.w2,q2,wax0,wax1,wax2,q0]
    ·linarith only[y6,y2,y9,o6,o5,g7,ut,hmin,ie,high.eq,high.w2,q2,wax0,wax1,wax2,q6]
    ·rcases h.vCases with q1|⟨q1,q4,f0,j7,f1,j8⟩
     ·linarith only[y6,y9,h.q.ha,o6,o5,g7,ut,hmin,lm,high.eq,q2,wax0,wax1,wax2,q6,q1]
     ·linarith only[h.q.he.2,y9,high.w2,q7,q1,q4]
    ·linarith only[y6,y9,o6,o5,g7,ut,hmin,ie,lm,high.eq,q2,wax0,wax1,wax2,q6,q7]
    ·linarith only[y6,y9,o6,o5,g7,ut,hmin,ie,lm,high.eq,q2,wax0,wax1,wax2,q6,q7]
   ·rcases se q2 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[y6,y8,y9,o6,o5,un,ut,hmin,ie,lm,high.eq,high.w2,high.w5,q2,wax0,y7]
    ·linarith only[y6,y8,y9,o6,o5,un,ut,hmin,ie,lm,high.eq,high.w2,high.w5,q2,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,y9,o6,o8,o5,un,ut,av,hmin,ie,lm,high.eq,high.w2,q2,j5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,y2,y9,o6,o8,o5,un,ut,av,cm,hmin,ie,high.eq,high.w2,q2,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[y8,y9,o6,o5,un,ut,av,hmin,ie,lm,la,high.eq,high.w2,q2,j5,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPrice73bill73F606r0gen71

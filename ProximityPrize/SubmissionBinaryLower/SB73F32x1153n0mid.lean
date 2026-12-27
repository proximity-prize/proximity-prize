import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem SB73F32x1153n0mid:Rules53 .f 32 ⟨7936,7936,-22912,5516,5940,-11456,-2420,0,818,0,0,1760,-3838,0,358,272,53⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y6:=h.q.he.2;have o0:=h.q.hc;have o1:=h.q.hL;have o5:=h.q.hX;have t1:=h.b0;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[t0,erz,ezr,o0,h.pay.pole.1,un,l0,x0,y0]
  ·linarith only[erz,o0,ezr,h.pay.pole.1,un,o1,o5,y0,t0]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases splitGap53 h.q.hp (by decide) (3) with q0|q0
   ·linarith only[q0,h.q.hv.1,kwz,ez,tf]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with q3|q3
    ·linarith only[y6,ez,kwz,o0,h.q.hi,kz,ut,o1,o5,y0,q3]
    ·rcases h.vCases with q1|⟨q1,j1,f9,f2,g0,g1⟩
     ·rcases h.uCases with q5|⟨q5,j2,f3,j8,j9⟩
      ·rcases h.zeros60 with ⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9,j0,j3⟩|⟨q2,q9,j0,j3⟩|⟨q2,q9,j0,j3⟩|⟨q2,q9,j0,j3⟩|⟨q2,q9,j0,j3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
        ·linarith only[q6,q5,q2]
        ·linarith only[t2,q0,q1,o0,t1,q6,o1,o5,y0,y6,q3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
        ·rcases step53 r (8) with q8|q8
         ·linarith only[q8,q0,q1,o0,h.q.hK,ut,o1,o5,y0,tf]
         ·linarith only[ay,y6,q8,q9,o0,q1,h.q.hi,ut,o1,o5,y0,q6,q3]
        ·rcases step53 k (0) with q8|q8
         ·rcases step53 r (8) with j6|j6
          ·linarith only[q0,j6,o0,q1,ut,o1,o5,y0,kz,tf]
          ·rcases step53 e (0) with f0|f0
           ·linarith only[q1,t2,f0,j6,o0,t1,ut,o1,o5,y0,q3]
           ·linarith only[f0,t2,h.q.hv.1,j6,t1,q8,ez,q3]
         ·linarith only[h.q.hi,q0,o0,q8,q1,ut,o1,o5,y0,ez,tf]
       ·linarith only[y6,q9,o0,t1,j0,t2,ut,o1,o5,y0,q1,tf]
       ·linarith only[q9,t2,o0,t1,j0,y6,ut,o1,o5,y0,q1,tf]
       ·linarith only[y6,q9,o0,t1,j0,t2,ut,o1,o5,y0,q1,tf]
       ·linarith only[y6,t2,q9,o0,t1,j0,ut,o1,o5,y0,q1,tf]
       ·linarith only[y6,t2,q9,o0,t1,j0,ut,o1,o5,y0,q1,tf]
      ·linarith only[j2,y6,q0,o0,j9,q1,o1,o5,y0,um,tf]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases h.neg hz with q5|⟨q5,j2⟩
      ·linarith only[q5,kz,ve,o0,q1,h.q.hv.2,ut,o1,o5,y0,tf]
      ·rcases splitGap53 h.q.hp (by decide) (4) with q2|q2
       ·linarith only[q1,j2,q2,ve,tf]
       ·linarith only[ut,q2,h.q.hi,o0,q5,q1,o1,o5,y0,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨f4,j4⟩|⟨f4,j4⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hi,q0,h.q.he.2,h.q.hK,h.so,h.q.hc,h.b0,h.q.hv.2,ut,h.q.hL,h.q.hX,j4,hg]
   ·linarith only[h.q.he.2,q0,h.q.hK,h.so,h.q.hi,h.q.hc,h.b0,h.q.hv.2,av,h.pay.pole.1,un,h.q.hL,h.q.hX,j4,hg]
  ·rcases hf with q0|q0
   ·linarith only[h.so,f4,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.b0,q0,ut,h.q.hL,h.q.hX,j4,hg]
   ·linarith only[her,ef,h.q.he.2,h.q.hv.2,h.q.hi,h.q.hc,h.b0,av,q0,h.pay.pole.1,un,h.q.hL,h.q.hX,j4,hg]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y6:=h.q.he.2;have y8:=h.q.hv.1;have y9:=h.q.hv.2;have o0:=h.q.hc;have o2:=h.q.hi;have t1:=h.b0;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q4|q4
  ·specialize eqn q4
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[hk,y9,t2,q0,o0,t1,y6,av,y1,un,wax0,hX,wax1,lmu,hg]
    ·linarith only[t2,hk,y9,o2,q0,o0,t1,y6,ut,wax0,hX,wax1,lmu,hg]
   ·rcases nu with q0|q0
    ·linarith only[hk,y9,t2,q0,o0,t1,y6,av,y1,un,hg,wax0,wax3,xmu,wax1]
    ·linarith only[t2,hk,y9,o2,q0,o0,t1,y6,ut,hg,wax0,wax3,xmu,wax1]
   ·rcases nu with q0|q0
    ·linarith only[hk,y9,t2,wax0,o0,t1,y6,av,y1,un,hg,q0,xmu,lmu,wax3]
    ·rcases splitGap53 h.q.hp (by decide) (7) with q3|q3
     ·linarith only[t2,hk,y6,lmu,wax0,o0,t1,q3,ut,hg,q0,xmu,y9,wax3]
     ·linarith only[t2,hk,y9,o2,wax2,q4,t1,y6,ut,cm,wax1,q3,wax3]
   ·rcases nu with q0|q0
    ·linarith only[hk,y9,t2,rv,q0,o0,t1,y6,av,y1,un,hg,xmu,lmu,wax2]
    ·rcases nearDiv53 nuq with q3|⟨q3,q7⟩
     ·linarith only[t2,hk,y9,o2,q0,q4,t1,y6,ut,wax1,cm,wax0,q3,wax2]
     ·rcases h.vCases with q1|⟨q1,j1,f9,f2,g0,g1⟩
      ·rcases step53 k (-1) with q5|q5
       ·linarith only[y9,re,y8,ie,t1,t2,hk,q5]
       ·rcases step53 i (0) with q2|q2
        ·rcases step53 k (0) with q6|q6
         ·linarith only[re,t1,q2,y8,q4,hk,t2,q6,ut,wax1,cm,wax0,wax2]
         ·linarith only[hk,re,q1,y6,q4,o2,ut,wax1,cm,wax0,q6,wax2]
        ·linarith only[re,q5,ie,q4,y6,hk,ut,wax1,cm,wax0,q2,wax2]
      ·have vr:=hv q1
       rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
       ·linarith only[vr,y6,q5]
       ·rcases step53 k (2) with q2|q2
        ·linarith only[f2,q5,q2,o2,q1,ie,hk]
        ·linarith only[q5,y6,ut,q4,hk,q1,o2,wax1,cm,wax0,q2,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[hk,y9,t2,rv,q0,av,t1,y6,cm,y1,un,y,xmu,lmu,q4]
   ·rcases h.bucket hg with q3|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
    ·linarith only[q3,q4]
    ·rcases nearDiv53 nuq with q1|⟨q1,j1⟩
     ·linarith only[t2,hk,y9,o2,q0,y6,t1,q7,ut,y,q1,xmu,lmu,q4]
     ·rcases h.vCases with q5|⟨q5,j2,f3,j8,j9,g2⟩
      ·linarith only[q1,re,q5,hk,t1,t2,y6,ut,j1,q7,xmu,y,q4]
      ·have vr:=hv q5
       rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
       ·linarith only[vr,y6,q2]
       ·linarith only[q1,q2,ie,o2,y6,hk,t1,t2,ut,j1,q7,xmu,y,q4]
    ·rcases nearDiv53 nuq with q1|⟨q1,j1⟩
     ·linarith only[t2,q7,y9,o2,q0,hk,t1,y6,ut,y,q1,xmu,lmu,q3]
     ·rcases h.vCases with q5|⟨q5,j2,f3,j8,j9,g2⟩
      ·rcases step53 k (-1) with q2|q2
       ·linarith only[y9,re,y8,ie,t1,t2,hk,q2]
       ·rcases step53 i (0) with q6|q6
        ·rcases step53 k (0) with q8|q8
         ·linarith only[q1,re,t1,q6,y8,xmu,hk,t2,q8,ut,j1,q7,y,q3]
         ·linarith only[hk,q1,re,q5,y6,xmu,o2,ut,j1,q8,q7,y,q3]
        ·linarith only[q1,re,q2,ie,xmu,y6,hk,ut,j1,q6,q7,y,q3]
      ·have vr:=hv q5
       rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
       ·linarith only[vr,y6,q2]
       ·rcases step53 k (2) with q6|q6
        ·linarith only[j8,q2,q6,o2,q5,ie,hk]
        ·linarith only[q1,q2,y6,ut,xmu,hk,q5,o2,j1,q6,q7,y,q3]
    ·linarith only[t2,hk,y9,o2,q7,q0,t1,y6,ut,y,rv,xmu,lmu,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y6:=h.q.he.2;have y8:=h.q.hv.1;have y9:=h.q.hv.2;have o1:=h.q.hL;have o2:=h.q.hi;have o5:=h.q.hX;have t1:=h.b0;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q4|⟨q4,j5⟩|⟨q4,j5⟩|⟨q4,j5⟩
  ·specialize one q4
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[hw,high.eq,t1,y9,y8,t2,h.q.ha,wax0,hg]
   ·linarith only[y8,hw,y9,h.q.ha,t2,t1,wax0,high.eq,hg]
   ·linarith only[high.eq,t2,av,y9,y6,h.q.hc,t1,y1,hg,la,wax1,o5,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (14) with q0|q0
    ·rcases h.vCases with q3|⟨q3,q7,f5,j7,f6,f7⟩
     ·rcases splitGap53 h.q.hp (by decide) (13) with q1|q1
      ·linarith only[q1,high.eq,y9,y8,h.q.ha,t2,t1,y6,hg,wax0]
      ·rcases step53 k (17) with q5|q5
       ·rcases h.uCases with q2|⟨q2,q9,j0,j3,g5⟩
        ·rcases step53 i (0) with q6|q6
         ·linarith only[q5,y8,high.eq,q0,q6,t1,hg,la]
         ·rcases h.highCash64 high with ⟨q8,f1⟩|q8|⟨q8,f1,f8,g3⟩|⟨q8,f1,f8,g3⟩
          ·linarith only[q2,y9,q1,q6,t2,q4,q8,cm,y6,t1,o1,o5,wax1,wax0]
          ·linarith only[q1,high.eq,cm,q6,q4,ie,y6,ut,o1,o5,wax1,q8,wax0]
          ·linarith only[y8,high.eq,y9,f1,y6,t1,t2,hg,q0,wax0]
          ·linarith only[t1,y8,t2,high.eq,q0,f8,hg,y6,wax0]
        ·linarith only[t1,high.eq,q0,j0,y8,wax0,y6,hg,y9,t2]
       ·linarith only[high.eq,q3,q5,q1,h.q.hc,t1,y6,o2,la,ut,o1,o5,wax1,wax0]
     ·linarith only[high.eq,q7,j7,q0,hg,y6,wax0]
    ·rcases h.vCases with q3|⟨q3,q7,f5,j7,f6,f7⟩
     ·linarith only[q0,y6,wax0,q4,t1,q3,ut,o1,o5,wax1,t2,cm]
     ·linarith only[q3,high.eq,o2,ie,q0,q4,wax0,ut,o1,o5,wax1,q7,cm]
   ·linarith only[av,high.eq,t1,t2,y9,h.q.hc,y6,hg,y1,un,wax1,wax2,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (11) with q0|q0
    ·rcases h.vCases with q3|⟨q3,q7,f5,j7,f6,f7⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
      ·linarith only[y9,y8,q1,h.q.ha,high.eq,y6,t1,hg,t2,wax0]
      ·linarith only[cm,q3,y6,t2,q4,t1,q1,ut,o1,wax1,wax2,wax0]
     ·linarith only[q0,q7,high.eq,j7,y6,hg,wax0]
    ·linarith only[q0,t2,o2,y9,q4,t1,y6,cm,ut,o1,wax1,wax2,wax0]
   ·rcases h.vCases with q0|⟨q0,g4,g6,g7,g8,g9⟩
    ·linarith only[y9,lm,q0,high.eq,q4,av,cm,y6,y1,un,wax1,o5,wax2,wax0]
    ·linarith only[q0,o2,high.eq,q4,y6,cm,high.w2,ut,wax1,o5,wax2,g4,wax0]
   ·rcases se q4 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[o2,y9,y6,q4,high.w5,cm,high.w2,ut,o1,o5,y7,wax0]
    ·linarith only[ge8,y6,y9,o2,q4,high.w5,cm,high.w2,ut,o1,o5,wax1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,y9,j5,high.w2,t1,y6,t2,y1,un,o1,o5,y,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,j5,y9,high.w2,high.eq,t1,y6,t2,y1,un,o1,o5,y,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,y9,high.w2,j5,t1,y6,t2,y1,un,o1,o5,y,q4]

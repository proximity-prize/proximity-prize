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
theorem BillPJoin73h128p148:Rules53 .p 128 ⟨2244672,213056,-5381504,1341540,1349212,-2690752,-903132,0,132188,2031616,0,223040,-616184,0,15446,53734,65533⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.pole.1;have y8:=h.q.he.1;have y9:=h.q.he.2;have o0:=h.q.hv.1;have o1:=h.q.hv.2;have o2:=h.q.hc;have o3:=h.q.hL;have o4:=h.q.hi;have o7:=h.q.hX;have t1:=h.bi;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q3,q7,j5⟩|⟨q2,q3,q7,j5,j6⟩|⟨q2,q3⟩|⟨q2,q3,q7⟩|⟨q2,q3⟩|⟨q2,q3,q7⟩|⟨q2,q3,q7⟩|⟨q2,q3⟩
  ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j1,j8⟩|⟨q0,q8,j1,j8⟩|⟨q0,q8,j1,j8⟩|⟨q0,q8,j1,j8⟩|⟨q0,q8,j1,j8⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
    ·linarith only[o2,y9,h.q.hs,t1,t3,ez,ezr,q2,q3,q7,j5,q0,q4]
    ·rcases step53 k (-1) with q6|q6
     ·linarith only[o2,y8,o0,t3,re,ez,q2,q3,q7,j5,q4,q6]
     ·rcases h.vCases with q1|⟨q1,j3,f0,f4,f7,g0⟩
      ·rcases step53 r (0) with q5|q5
       ·linarith only[o2,t1,t3,re,un,ezr,q2,q3,q7,j5,q4,q6,q5]
       ·linarith only[o2,t1,t3,ez,erz,q2,q3,q7,j5,q4,q1,q5]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
       linarith only[un,q4,f7]
   ·rcases step53 k (-1) with q4|q4
    ·linarith only[o2,o0,o1,h.q.hs,t3,y3,re,ezr,q2,q3,q7,j5,q4]
    ·rcases h.vCases with q6|⟨q6,j2,j9,f1,f8,g1⟩
     ·rcases step53 r (0) with q1|q1
      ·linarith only[o2,t1,y3,un,ezr,erz,q2,q3,q7,j5,q4,q1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·linarith only[o2,t1,ut,ay,ez,erz,q2,q3,q7,j5,q8,q6,q1,q5]
       ·rcases step53 e (0) with j0|j0
        ·linarith only[o2,t1,t3,ut,q2,q3,q7,j5,q4,q6,q1,j0]
        ·linarith only[o2,o0,t1,ut,ez,erz,q2,q3,q7,j5,q1,j0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      linarith only[o2,o4,o1,t1,y3,ezr,q2,q3,q7,j5,q8,j2,ve,vr]
   ·linarith only[o2,t1,t3,y3,ut,av,ez,erz,q2,q3,q7,j5,q8,j1]
   ·linarith only[o2,y8,t1,t3,ut,ez,erz,q2,q3,q7,j5,q8,j1]
   ·linarith only[o2,o4,t1,t3,ut,ez,erz,q2,q3,q7,j5,q8,j1]
   ·linarith only[o2,o4,t1,t3,ut,ez,erz,q2,q3,q7,j5,q8,j1]
   ·linarith only[o2,t1,t3,y3,ut,ez,ezr,erz,q2,q3,q7,j5,q8,j1]
  ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j1,j8⟩|⟨q0,q8,j1,j8⟩|⟨q0,q8,j1,j8⟩|⟨q0,q8,j1,j8⟩|⟨q0,q8,j1,j8⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
    ·linarith only[o2,y9,h.q.hs,t1,t3,ez,ezr,q2,q3,q7,j6,q0,q4]
    ·rcases step53 k (-1) with q6|q6
     ·linarith only[o2,y8,o0,t3,re,ez,q2,q3,q7,j6,q4,q6]
     ·rcases h.vCases with q1|⟨q1,j3,f0,f4,f7,g0⟩
      ·rcases step53 r (0) with q5|q5
       ·linarith only[o2,t1,t3,re,un,ezr,q2,q3,q7,j6,q4,q6,q5]
       ·linarith only[o2,t1,t3,ez,erz,q2,q3,q7,j6,q4,q1,q5]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
       linarith only[un,q4,f7]
   ·rcases step53 k (-1) with q4|q4
    ·linarith only[o2,o0,o1,h.q.hs,t3,y3,re,ezr,q2,q3,q7,j6,q4]
    ·rcases h.vCases with q6|⟨q6,j2,j9,f1,f8,g1⟩
     ·rcases step53 r (0) with q1|q1
      ·linarith only[o2,t1,y3,un,ezr,erz,q2,q3,q7,j6,q4,q1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·linarith only[o2,t1,ut,ay,ez,erz,q2,q3,q7,j6,q8,q6,q1,q5]
       ·rcases step53 e (0) with j0|j0
        ·linarith only[o2,t1,t3,ut,q2,q3,q7,j6,q4,q6,q1,j0]
        ·linarith only[o2,o0,t1,ut,ez,erz,q2,q3,q7,j6,q1,j0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      linarith only[o2,o4,o1,t1,y3,ezr,q2,q3,q7,j6,q8,j2,ve,vr]
   ·linarith only[o2,t1,t3,y3,ut,av,ez,erz,q2,q3,q7,j6,q8,j1]
   ·linarith only[o2,y8,t1,t3,ut,ez,erz,q2,q3,q7,j6,q8,j1]
   ·linarith only[o2,o4,t1,t3,ut,ez,erz,q2,q3,q7,j6,q8,j1]
   ·linarith only[o2,o4,t1,t3,ut,ez,erz,q2,q3,q7,j6,q8,j1]
   ·linarith only[o2,o4,t1,t3,ut,ez,erz,q2,q3,q7,j6,q8,j1]
  ·linarith only[o2,o3,o7,o0,o1,t1,y3,re,ezr,erz,q2,q3]
  ·linarith only[o2,o3,o7,o1,h.q.hs,t1,re,ut,ez,erz,q2,q7]
  ·linarith only[o2,o3,o7,o1,t1,h.limit,re,ut,ez,erz,az,q2,q3]
  ·linarith only[o2,o3,y9,h.q.hs,t1,t3,ut,ez,kwz,q2,q3,q7]
  ·linarith only[o2,o3,o7,y9,h.q.hs,t1,t3,ut,ez,kwz,q2,q7]
  ·linarith only[o2,o3,o7,y9,h.q.hK,t1,t3,ut,ez,kwz,q2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.pole.1;have y9:=h.q.he.2;have o1:=h.q.hv.2;have o2:=h.q.hc;have o7:=h.q.hX;have t1:=h.bi;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q3⟩|⟨q2,q3,q7⟩|⟨q2,q3,q7⟩|⟨q2,q3⟩
  ·rcases hf with q0|q0
   ·linarith only[o2,h.q.hL,o7,y9,o1,h.q.hK,t1,t3,y3,ut,uv,hg,q3,q0]
   ·linarith only[o2,h.q.hL,o7,y9,o1,h.q.ha,h.q.hs,t1,t3,y3,av,hg,q2,q3,q0]
  ·linarith only[h.q.hL,o7,y9,h.q.hi,t1,t3,ut,cm,ie,gr,her,q3,q7]
  ·rcases hf with q0|q0
   ·linarith only[o2,o7,y9,o1,h.q.hs,t1,t3,ut,hg,q2,q3,q7,q0]
   ·rcases h.vCases with q4|⟨q4,j4,f5,f2,f6,f9⟩
    ·rcases h.bucket hg with q6|⟨q6,j2⟩|⟨q6,j2⟩|⟨q6,j2⟩
     ·rcases h.uCases with q1|⟨q1,j3,f0,f4,f7⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·rcases step53 b (0) with j0|j0
        ·linarith only[o7,h.q.he.1,t3,ut,cm,her,q2,q3,q7,q4,q6,j0]
        ·linarith only[o7,y9,t1,ut,cm,her,hw,q2,q3,q7,q4,q6,j0]
       ·rcases step53 b (0) with j0|j0
        ·linarith only[o2,o7,y9,ut,ya,hg,ie,ef,q2,q3,q7,q0,q4,q5,j0]
        ·linarith only[o7,y9,t1,ut,ya,cm,hw,q2,q3,q7,q0,q4,q6,q5,j0]
      ·linarith only[o2,o7,y9,t1,av,cm,ef,hw,q2,q3,q7,q0,q4,j3,f0]
     ·linarith only[o7,y9,o1,h.q.ha,h.q.hs,t1,t3,y3,av,q2,q3,q7,q0,q6,j2]
     ·linarith only[o7,y9,o1,h.q.ha,h.q.hs,t1,t3,y3,av,q2,q3,q7,q0,q6,j2]
     ·linarith only[o7,y9,o1,h.q.ha,h.q.hs,t1,t3,y3,av,q2,q3,q7,q0,q6,j2]
    ·rcases step53 r (129) with q6|q6
     ·linarith only[hg,q2,q0,j4,f2,q6]
     ·rcases h.bucket hg with q1|⟨q1,j3⟩|⟨q1,j3⟩|⟨q1,j3⟩
      ·rcases splitGap53 h.q.hp (by decide) (64) with q5|q5
       ·linarith only[y9,q6,q5]
       ·linarith only[o7,y9,h.q.hi,t1,t3,y3,av,cm,ie,q2,q3,q7,j4,q1,q5]
      ·linarith only[o7,y9,o1,h.q.hs,t1,t3,y3,av,q2,q3,q7,q0,j4,q1,j3]
      ·linarith only[o7,y9,o1,h.q.hs,t1,t3,y3,av,q2,q3,q7,q0,j4,q1,j3]
      ·linarith only[o7,y9,o1,h.q.hs,t1,t3,y3,av,q2,q3,q7,q0,j4,q1,j3]
  ·linarith only[h.q.hL,o7,y9,h.q.hi,o1,t1,t3,ut,cm,gr,hw,q2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.pole.1;have y9:=h.q.he.2;have o0:=h.q.hv.1;have o1:=h.q.hv.2;have o2:=h.q.hc;have o6:=h.q.ha;have t1:=h.bi;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q9|q9
  ·specialize eqn q9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o2,y9,o1,o6,h.q.hs,t1,t3,y3,av,hg,hs,lmu,xmu,wax0,wax1,q0]
    ·linarith only[o2,y9,o1,h.q.hs,t1,t3,ut,hg,hs,lmu,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o2,y9,o1,o6,h.q.hs,t1,t3,y3,av,hg,hs,xmu,wax0,wax1,wax3,q0]
    ·linarith only[o2,y9,o1,h.q.hs,t1,t3,ut,hg,hs,xmu,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o2,y9,o1,o6,h.q.hs,t1,t3,y3,av,hg,hs,lmu,xmu,wax0,wax3,q0]
    ·linarith only[o2,y9,o1,h.q.hs,t1,t3,ut,hg,hs,lmu,xmu,wax0,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o2,h.q.hi,o1,h.q.hr,o6,t1,t3,y3,re,av,cm,hs,lmu,xmu,wax2,q0]
    ·rcases h.vCases with q4|⟨q4,j4,f5,f2,f6,f9⟩
     ·rcases h.uCases with q6|⟨q6,j2,j9,f1,f8⟩
      ·rcases nearDiv53 nuq with q1|⟨q1,j3⟩
       ·linarith only[y9,o0,t1,t3,ut,cm,ie,hs,q9,wax0,wax1,wax2,q0,q1]
       ·rcases step53 k (-1) with q5|q5
        ·linarith only[y9,o0,h.q.hs,re,ie,hk,q5]
        ·rcases step53 b (0) with j0|j0
         ·linarith only[t1,t3,re,ut,cm,hk,q9,wax0,wax1,wax2,q4,q5,j0]
         ·linarith only[y9,t1,re,ut,cm,hk,q9,wax0,wax1,wax2,q4,q5,j0]
      ·linarith only[y9,t1,re,ut,uk,cm,ie,hk,q9,wax0,wax1,wax2,q4,q6]
     ·have vr:=hv q4
      rcases nearDiv53 nuq with q6|⟨q6,j2⟩
      ·linarith only[y9,o1,h.q.hs,t1,t3,y3,av,cm,hs,q9,wax0,wax1,wax2,q0,j4,q6]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
       ·linarith only[y9,vr,q1]
       ·linarith only[y9,h.q.hi,t1,t3,y3,av,cm,ie,hs,q9,wax1,wax2,j4,q6,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o2,y9,o0,o1,h.q.hr,o6,t1,t3,y3,av,hs,hL,hX,q9,y,q0]
   ·linarith only[y9,o0,o1,t1,t3,h.limit,y3,h.oddLimit,av,yn,cm,hs,lmu,xmu,q9,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.pole.1;have y9:=h.q.he.2;have o0:=h.q.hv.1;have o1:=h.q.hv.2;have o2:=h.q.hc;have o3:=h.q.hL;have o4:=h.q.hi;have o6:=h.q.ha;have o7:=h.q.hX;have t1:=h.bi;have t3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q9|⟨q9,j7⟩|⟨q9,j7⟩|⟨q9,j7⟩
  ·specialize one q9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[o0,o1,o6,h.q.hs,hg,hw,high.eq,wax0]
   ·linarith only[o2,o3,y9,o0,o1,o6,t1,t3,y3,um,hg,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
    ·linarith only[y9,o0,o1,o6,h.b0,hg,la,high.eq,wax0,q0]
    ·linarith only[o7,y9,o0,t3,ut,cm,ie,hw,q9,wax0,wax1,wax2,q0]
   ·linarith only[o2,o3,o7,y9,o0,o1,t1,t3,y3,av,hg,la,high.eq,wax0,wax1]
   ·rcases step53 r (102) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (50) with q4|q4
     ·linarith only[y9,o0,o1,o6,h.b0,hg,la,high.eq,wax0,q4]
     ·linarith only[o0,o6,h.b0,t3,hg,ie,high.eq,wax0,q0,q4]
    ·rcases h.vCases with q4|⟨q4,j4,f5,f2,f6,f9⟩
     ·rcases h.uCases with q6|⟨q6,j2,j9,f1,f8⟩
      ·rcases h.highCash64 high with ⟨q1,j3⟩|q1|⟨q1,j3,f0,f4⟩|⟨q1,j3,f0,f4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
        ·linarith only[q6,q1,q5]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
         ·linarith only[y9,t1,t3,ay,cm,high.eq,q9,wax0,wax1,wax2,wax3,q0,q4,q5,j0]
         ·rcases step53 k (76) with f3|f3
          ·linarith only[o2,y9,o0,t3,ya,ie,high.eq,wax0,wax1,wax2,wax3,q0,q5,j0,f3]
          ·linarith only[o2,y9,t1,t3,ya,cm,high.eq,wax0,wax1,wax2,wax3,q4,q5,j0,f3]
       ·linarith only[y9,t1,t3,ut,cm,high.eq,q9,wax0,wax1,wax2,wax3,q0,q4,q1]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
        ·linarith only[ay,j3,q5]
        ·rcases step53 k (76) with j0|j0
         ·linarith only[o2,y9,o0,t3,ut,hg,ie,high.eq,wax0,wax1,wax2,wax3,j3,j0]
         ·linarith only[o2,y9,o1,t1,t3,ut,ya,high.eq,wax0,wax1,wax2,wax3,q4,q5,j0]
       ·linarith only[o2,y9,o4,o1,t1,t3,y3,um,lm,wax0,wax1,wax2,wax3,q0,f0]
      ·rcases splitGap53 h.q.hp (by decide) (51) with q1|q1
       ·linarith only[o2,y9,o0,o1,t3,av,hg,high.eq,wax0,wax1,wax2,wax3,q6,j2,q1]
       ·linarith only[y9,t1,t3,uv,av,cm,ie,high.eq,wax0,wax1,wax2,wax3,q6,j2,q1]
     ·rcases splitGap53 h.q.hp (by decide) (51) with q6|q6
      ·linarith only[y9,hg,high.eq,wax0,j4,f2,q6]
      ·linarith only[y9,o4,t1,y3,av,cm,ie,high.eq,q9,wax0,wax1,wax2,wax3,j4,q6]
   ·rcases splitGap53 h.q.hp (by decide) (44) with q0|q0
    ·linarith only[o2,o3,y9,o0,t3,ut,hg,ie,la,high.eq,wax0,wax1,wax2,q0]
    ·linarith only[o2,o3,y9,t1,t3,ut,hg,ie,la,high.eq,wax0,wax1,wax2,q0]
   ·linarith only[o7,y9,o1,t1,t3,ut,cm,high.w2,high.w5,q9,wax0,wax1,wax2]
   ·rcases se q9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j1,j8⟩|⟨q0,q8,j1,j8⟩|⟨q0,q8,j1,j8,g2⟩|⟨q0,q8,j1,j8,g2⟩
     ·rcases h.vCases with q4|⟨q4,j4,f5,f2,f6,f9⟩
      ·linarith only[o3,o7,y9,o6,t1,av,cm,ie,lm,high.eq,q9,wax0,wax1,q0,q4]
      ·linarith only[q0,f6]
     ·linarith only[o3,o7,y9,o1,t1,ut,cm,high.eq,high.w2,q9,wax0,wax1,q8,j1]
     ·rcases h.vCases with q4|⟨q4,j4,f5,f2,f6,f9⟩
      ·linarith only[o3,o7,y9,o6,t1,ut,cm,lm,high.eq,q9,wax0,wax1,q8,q4]
      ·linarith only[o3,o7,y9,t1,y3,av,cm,high.eq,high.w2,q9,wax0,wax1,j1,q4,j4]
     ·linarith only[o3,o7,y9,t1,ut,cm,ie,lm,high.eq,q9,wax0,wax1,q8,j1]
     ·linarith only[o3,o7,y9,t1,ut,cm,ie,lm,high.eq,q9,wax0,wax1,q8,j1]
    ·linarith only[o3,o7,h.q.he.1,o4,o1,t1,h.limit,y3,av,cm,high.w2,high.w5,q9,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q9 with q0|⟨q0,q8⟩|q0
   ·linarith only[o3,o7,y9,o1,h.q.hs,t1,t3,y3,av,la,high.eq,q9,j7,y,q0]
   ·linarith only[o7,y9,o0,o1,t1,t3,y3,av,la,high.eq,q9,j7,y,q0,q8]
   ·linarith only[o3,o7,y9,o1,t1,t3,ut,high.w2,high.w5,q9,j7,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q9 with q0|⟨q0,q8,j1⟩|q0
   ·linarith only[o3,o7,y9,o0,o1,t1,t3,y3,av,la,high.eq,q9,j7,y,q0]
   ·rcases h.uCases with q4|⟨q4,j4,f5,f2,f6⟩
    ·rcases h.mains60 high with ⟨q6,j2⟩|⟨q6,j2,j9,f1⟩|⟨q6,j2,j9,f1⟩|⟨q6,j2,j9,f1,f8⟩|⟨q6,j2,j9,f1,f8⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
      ·linarith only[q4,q6,q1]
      ·rcases splitGap53 h.q.hp (by decide) (127) with q5|q5
       ·linarith only[y9,o0,o1,o6,lm,q9,q5]
       ·rcases h.vCases with j0|⟨j0,g5,g6,g7,g3,g8⟩
        ·linarith only[y9,t1,t3,cm,ie,lm,high.eq,q9,y,q8,j1,q1,q5,j0]
        ·linarith only[un,q1,g3]
     ·rcases splitGap53 h.q.hp (by decide) (127) with q1|q1
      ·linarith only[y9,o0,o1,o6,lm,q9,q1]
      ·rcases h.vCases with q5|⟨q5,g9,y0,g4,y1,y2⟩
       ·rcases step53 r (256) with j0|j0
        ·linarith only[t1,t3,ut,cm,ie,q9,y,q0,q8,j1,q1,q5,j0]
        ·linarith only[t1,ut,cm,high.eq,q9,y,q0,q8,j1,j2,j9,q1,q5,j0]
       ·rcases splitGap53 h.q.hp (by decide) (128) with j0|j0
        ·linarith only[y9,o1,t1,y3,um,cm,high.w2,q9,y,q0,q8,j1,q5,j0]
        ·linarith only[y9,o4,t1,y3,um,ie,q9,j7,y,q0,q8,j1,g4,j0]
     ·rcases h.vCases with q1|⟨q1,j3,f0,f4,f7,g0⟩
      ·rcases step53 w (512) with q5|q5
       ·rcases splitGap53 h.q.hp (by decide) (127) with j0|j0
        ·linarith only[y9,o6,lm,high.eq,high.w2,q9,j2,j0]
        ·linarith only[t1,t3,y3,cm,q9,y,q0,q8,j1,q4,j2,q1,q5,j0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
        ·linarith only[y9,o0,h.b0,t3,ay,high.eq,q9,q0,j2,q5,j0]
        ·rcases step53 b (0) with f3|f3
         ·linarith only[y9,t3,ut,cm,q9,y,q0,q8,j1,j2,q1,q5,f3]
         ·linarith only[y9,o1,t1,j2,f3]
      ·linarith only[y9,o4,o1,high.eq,q9,q0,j9,j3,f4]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
      ·linarith only[o0,ay,ie,lm,high.eq,j2,q1]
      ·rcases step53 k (255) with q5|q5
       ·linarith only[o0,o1,t3,y3,ya,ie,lm,q9,j7,y,q8,j1,q4,j2,q1,q5]
       ·linarith only[o1,t1,t3,y3,ie,high.eq,q9,j7,y,q0,q8,j1,q4,j2,q5]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
      ·linarith only[o0,ay,ie,lm,high.eq,j2,q1]
      ·rcases step53 k (255) with q5|q5
       ·linarith only[h.q.he.1,o0,o1,t3,ut,ya,lm,high.w5,j7,y,q0,q8,j1,q1,q5]
       ·linarith only[y9,t1,t3,ut,ie,high.eq,q9,j7,y,q0,q8,j1,j2,q5]
    ·rcases step53 r (257) with q6|q6
     ·linarith only[o0,o1,t3,av,lm,high.eq,q9,j7,y,q0,q8,j1,j4,f5,q6]
     ·linarith only[y9,o1,t1,t3,uv,lm,high.eq,q9,j7,y,q8,j1,q4,j4,q6]
   ·linarith only[o3,o7,h.q.he.1,o4,o1,t1,y3,av,lm,high.w2,high.w5,q9,j7,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o3,o7,y9,o1,t1,t3,y3,av,cm,la,high.eq,high.w2,high.w5,j7,y]

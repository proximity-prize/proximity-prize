import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AlignPay73
set_option Elab.async false
set_option linter.all false
section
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
theorem P128Price73x294m0:RulesB72 .p 128 ⟨38105312,38105312,-24986880,0,18236576,-18236576,-4504032,0,2407198,24986880,925248,0,-6981426,0,0,230308,1048417⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.floor;have y4:=h.pay.pos;have y5:=h.q.he.1;have y6:=h.q.he.2;have y8:=h.q.hv.1;have y9:=h.q.hv.2;have o0:=h.q.hc;have o2:=h.q.hi;have o5:=h.q.hX;have o7:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q3,j4,f7⟩|⟨q2,q3,j4,f7,g0⟩|⟨q2,q3⟩|⟨q2,q3,j4⟩|⟨q2,q3⟩|⟨q2,q3,j4⟩|⟨q2,q3,j4⟩|⟨q2,q3⟩
  ·linarith only[o0,o2,y4,re,un,ezr,erz,boost0,j4,f7]
  ·linarith only[o0,o2,y4,re,un,ezr,erz,boost0,j4,g0]
  ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
   ·linarith only[o0,o5,y8,y9,y4,ut,ez,az,hz.hw,boost0,boost1,q2,q3,q0]
   ·linarith only[o0,o5,h.q.ha,o7,y4,ez,ezr,erz,az,boost0,boost1,q2,q3,q8]
   ·rcases h.zeros60 with ⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩
    ·linarith only[o0,o5,h.q.ha,o7,y4,ez,ezr,erz,az,boost0,boost1,q2,q3,j0]
    ·linarith only[o0,o5,y6,o7,y4,y3,ezr,erz,boost0,q2,q3,q0,j0]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j5⟩|q1|q1|q1
     ·exfalso;linarith only[q4,q1]
     ·linarith only[o0,o5,y6,y9,o7,y3,ezr,erz,boost0,q2,q3,q0,q1]
     ·linarith only[o0,o5,o7,re,av,erz,az,boost0,q2,q3,j3,q7,q1]
     ·rcases step53 r (21) with q5|q5
      ·rcases splitGap53 h.q.hp (by decide) (10) with q9|q9
       ·linarith only[o0,o5,y5,o2,y8,o7,ut,erz,boost0,q2,q3,q4,q1,q9]
       ·exfalso;linarith only[y5,q5,q9]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (21) with q9|q9
       ·linarith only[o0,o5,y3,ut,ay,erz,az,boost0,q2,q3,q4,q7,q1,q5,q9]
       ·rcases step53 a (44) with j6|j6
        ·rcases step53 p (138) with f2|f2
         ·rcases step53 k (31) with f9|f9
          ·linarith only[o0,o5,y5,y8,ut,erz,boost0,q2,q3,q4,q1,q5,j6,f9]
          ·linarith only[o0,o5,y6,o2,y3,ut,erz,boost0,q2,q3,q4,q1,q5,f9]
         ·rcases step53 k (31) with f9|f9
          ·linarith only[o0,o5,y5,y8,ut,erz,boost0,q2,q3,q4,q5,f2,f9]
          ·linarith only[o0,o5,y8,y3,ut,ya,erz,boost0,q2,q3,q4,q1,q5,q9,f9]
        ·linarith only[o0,o5,y5,y8,y3,ut,ez,erz,boost0,q2,q3,q4,q5,j6]
     ·linarith only[o0,o5,y5,o2,y8,h.q.hr,o7,um,erz,boost0,q2,q3,j5]
     ·linarith only[o0,o5,y5,o7,y4,ut,erz,az,boost0,boost1,q2,q3,j3,q1]
     ·linarith only[o0,o5,y5,o7,y4,ut,erz,az,boost0,boost1,q2,q3,q7,q1]
     ·linarith only[o0,o5,y5,o7,ut,erz,az,boost0,boost1,q2,q3,j3,q7,q1]
    ·linarith only[o0,o5,y6,o7,h.oddLimit,yn,ez,ezr,erz,boost0,q2,q3,q0,q7]
    ·linarith only[o0,o5,y6,o7,y4,ut,erz,az,boost0,boost1,q2,q3,j3,q7]
    ·rcases h.vCases with q1|⟨q1,j5,f1,j9,f4,g1⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
      ·exfalso;linarith only[q4,q5]
      ·linarith only[o0,o5,y6,o7,y4,y3,ezr,erz,boost0,q2,q3,q0,q5]
      ·linarith only[o0,o5,o7,y4,uv,rb,erz,boost0,boost1,q2,q3,q0,q7,q5]
      ·linarith only[o0,o5,y5,o7,ut,ezr,erz,boost0,boost1,q2,q3,q0,q7,f0]
      ·linarith only[o0,o5,y5,o7,y4,ut,ur,erz,boost0,boost1,q2,q3,q7,q5]
      ·linarith only[o0,o5,y5,o7,y4,ut,av,erz,boost0,boost1,q2,q3,q7,q5]
      ·linarith only[o0,o5,y5,o7,y4,ut,av,erz,boost0,boost1,q2,q3,q7,q5]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[o0,o5,o2,y9,ezr,boost0,q2,q3,q0,q7,j5,ve,vr]
    ·rcases h.vCases with q1|⟨q1,j5,f1,j9,f4,g1⟩
     ·linarith only[o0,o5,y6,o7,ut,ez,ezr,boost0,q2,q3,q0,q4,q7,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[o0,o5,ue,rb,ez,ezr,erz,boost0,boost1,q2,q3,q7,j5,vr]
  ·linarith only[o0,o5,y6,o7,y4,y3,rb,ezr,erz,az,boost0,boost1,q2,j4]
  ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
   ·linarith only[o0,o5,y8,y9,o7,y4,ut,ez,az,boost0,boost1,q2,q3,q0]
   ·linarith only[o0,o5,o7,y4,re,rb,ezr,erz,az,boost0,boost1,q2,q3,q8]
   ·rcases h.zeros60 with ⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩
    ·linarith only[o0,o5,o7,y4,re,rb,ezr,erz,az,boost0,boost1,q2,q3,j0]
    ·linarith only[o0,o5,y6,h.b0,h.so,o7,y4,ez,ezr,boost0,q2,q3,q0,j0]
    ·linarith only[o0,o5,y6,o7,y4,y3,ut,erz,az,boost0,boost1,q2,q3,q7]
    ·linarith only[o0,o5,y6,h.q.ha,o7,rb,ezr,erz,boost0,boost1,q2,q3,q0,q7]
    ·linarith only[o0,o5,y6,h.q.hs,y4,ut,erz,az,boost0,boost1,q2,q3,j3,q7]
    ·linarith only[o0,o5,y6,o7,uv,rb,ez,ezr,boost0,boost1,q2,q3,q0,q7]
    ·linarith only[o0,o5,y6,o7,uv,ez,ezr,erz,boost0,q2,q3,q0,q7]
  ·linarith only[o0,y6,h.q.hs,h.b0,h.so,y4,y3,av,ezr,kwz,boost0,q2,q3,j4]
  ·linarith only[o0,o5,h.q.hs,h.b0,h.so,y4,y3,ut,av,ez,kwz,boost0,boost1,q2,j4]
  ·linarith only[o0,o5,y6,o2,y4,uv,uk,ez,kwz,boost0,q2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.floor;have y4:=h.pay.pos;have y5:=h.q.he.1;have o5:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q3⟩|⟨q2,q3,j4⟩|⟨q2,q3,j4⟩|⟨q2,q3⟩
  ·linarith only[h.q.hc,o5,y5,h.q.hK,h.b0,h.so,y4,y3,ut,uv,av,hg,gr,boost0,boost1,q3]
  ·linarith only[h.q.hc,o5,y5,h.b0,h.so,y4,y3,ut,uv,av,hg,gr,boost0,boost1,q3,j4]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,o5,y5,h.q.hs,h.b0,h.so,y4,y3,uv,av,hg,boost0,q2,j4,q0]
   ·linarith only[h.q.hc,o5,h.q.hi,h.q.ha,h.b0,h.so,y4,av,hg,ie,hw,boost0,q2,j4,q0]
  ·linarith only[o5,y5,h.q.ha,h.b0,y3,uv,cm,ie,ef,gr,her,hw,boost0,q2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.floor;have y4:=h.pay.pos;have y5:=h.q.he.1;have o0:=h.q.hc;have t0:=h.b0;have t1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o0,y5,h.q.ha,h.q.hs,t0,t1,y4,y3,av,hg,hs,boost0,xmu,wax0,wax1,q0]
    ·linarith only[o0,y5,t0,t1,y4,y3,ut,av,hg,hs,rv,boost0,boost1,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o0,y5,h.q.ha,h.q.hs,t0,t1,y4,y3,av,hg,hs,boost0,xmu,wax0,wax3,q0]
    ·linarith only[o0,y5,t0,t1,y4,y3,ut,av,hg,hs,rv,boost0,boost1,xmu,wax0,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o0,y5,h.q.ha,h.q.hs,t0,t1,y4,av,rb,hg,hs,boost0,boost1,xmu,wax0,wax3,q0]
    ·linarith only[o0,y5,t0,t1,y4,y3,ut,av,hg,hs,rv,boost0,boost1,xmu,wax0,wax3,q0]
   ·linarith only[y5,h.q.hi,y4,ur,cm,ie,hs,rv,boost0,q6,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[y5,h.q.ha,h.q.hs,t0,t1,y4,y3,av,cm,hs,hX,boost0,xmu,q6,y,q0]
   ·linarith only[y5,t0,t1,h.limit,y4,y3,av,cm,rb,hs,rv,boost0,boost1,xmu,q6,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.floor;have y4:=h.pay.pos;have y5:=h.q.he.1;have y6:=h.q.he.2;have y8:=h.q.hv.1;have o0:=h.q.hc;have o2:=h.q.hi;have o4:=h.q.ha;have o5:=h.q.hX;have t0:=h.b0;have t1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,j7⟩|⟨q6,j7⟩|⟨q6,j7⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[o0,y5,h.q.hs,t0,t1,y4,y3,av,hg,la,high.eq,boost0,wax0,wax2,wax3]
   ·linarith only[o0,y5,o4,h.q.hs,t0,t1,y4,y3,av,hg,high.eq,boost0,wax0,wax1,wax2]
   ·linarith only[o0,o5,y8,o4,t0,t1,y4,av,hg,ie,hw,high.eq,boost0,wax0,wax2]
   ·linarith only[o0,o5,y5,h.q.hs,t0,t1,y4,y3,av,hg,la,high.eq,boost0,wax0,wax1]
   ·rcases step53 r (102) with q0|q0
    ·linarith only[o0,y8,o4,t0,t1,y4,av,hg,ie,high.eq,boost0,wax0,wax2,wax3,q0]
    ·rcases h.vCases with q4|⟨q4,j0,j3,q7,f3,f6⟩
     ·rcases h.uCases with q1|⟨q1,j5,f1,j9,f4⟩
      ·rcases splitGap53 h.q.hp (by decide) (51) with q5|q5
       ·linarith only[o2,t0,t1,y4,cm,boost0,q6,wax0,wax2,wax3,q0,q4,q1,q5]
       ·linarith only[y5,o2,t0,t1,y4,cm,ie,boost0,q6,wax0,wax2,wax3,q1,q5]
      ·rcases step53 k (77) with q5|q5
       ·linarith only[o0,y8,t0,t1,y4,av,hg,ie,high.eq,boost0,wax0,wax2,wax3,f1,q5]
       ·linarith only[o0,y5,o2,y4,av,hg,high.eq,boost0,wax0,wax2,wax3,q4,f1,q5]
     ·rcases splitGap53 h.q.hp (by decide) (51) with q1|q1
      ·exfalso;linarith only[y6,hg,high.eq,wax0,j0,q7,q1]
      ·linarith only[y5,o2,y4,av,cm,ie,boost0,q6,wax0,wax2,wax3,j0,q7,q1]
   ·rcases step53 r (89) with q0|q0
    ·linarith only[o0,y5,y8,o4,t0,y4,av,hg,la,high.eq,boost0,wax0,wax1,wax2,q0]
    ·rcases h.vCases with q4|⟨q4,j0,j3,q7,f3,f6⟩
     ·rcases h.uCases with q1|⟨q1,j5,f1,j9,f4⟩
      ·rcases step53 k (83) with q5|q5
       ·linarith only[y5,y8,t0,t1,y4,cm,boost0,q6,wax0,wax1,wax2,q0,q1,q5]
       ·linarith only[o2,y4,cm,ie,boost0,q6,wax0,wax1,wax2,q0,q4,q1,q5]
      ·linarith only[o0,y5,o2,t0,t1,y4,av,hg,high.eq,boost0,wax0,wax1,wax2,q4,f1]
     ·linarith only[o0,o2,t0,t1,y4,un,av,hg,ie,high.eq,boost0,wax0,wax1,wax2,q7]
   ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j2,j1⟩|⟨q0,q8,j2,j1⟩|⟨q0,q8,j2,j1,j8⟩|⟨q0,q8,j2,j1,j8⟩
    ·linarith only[o5,y5,o4,y4,av,cm,lm,high.w2,high.w5,boost0,boost1,q6,wax0,wax2,q8]
    ·linarith only[o5,o2,y3,av,cm,high.eq,high.w2,high.w5,boost0,q6,wax0,wax2,q8,j1]
    ·linarith only[o5,y3,ut,cm,lm,lb,high.w2,high.w5,boost0,boost1,q6,wax0,wax2,q8,j1]
    ·linarith only[o5,y5,y4,av,cm,lm,high.w2,high.w5,boost0,q6,wax0,wax2,j1,j8]
    ·linarith only[o5,y5,y4,av,cm,lm,high.w2,high.w5,boost0,q6,wax0,wax2,j1,j8]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j2,j1⟩|⟨q0,q8,j2,j1⟩|⟨q0,q8,j2,j1,j8⟩|⟨q0,q8,j2,j1,j8⟩
     ·linarith only[o5,y5,o4,y4,av,cm,lm,high.w2,high.w5,boost0,boost1,q6,wax0,wax1,q8]
     ·rcases splitGap53 h.q.hp (by decide) (42) with q4|q4
      ·linarith only[o5,o4,av,cm,high.eq,high.w2,boost0,q6,wax0,wax1,q8,j2,j1,q4]
      ·rcases h.vCases with q1|⟨q1,j5,f1,j9,f4,g1⟩
       ·linarith only[o5,y5,o2,ut,cm,high.eq,boost0,q6,wax0,wax1,q0,q8,j1,q4,q1]
       ·linarith only[o5,o2,av,cm,ie,high.eq,high.w2,boost0,q6,wax0,wax1,j1,q1,j5]
     ·rcases h.vCases with q4|⟨q4,j0,j3,q7,f3,f6⟩
      ·rcases h.highCash64 high with ⟨q1,j5⟩|q1|⟨q1,j5,f1,j9⟩|⟨q1,j5,f1,j9⟩
       ·linarith only[o5,o4,y3,av,cm,lb,high.w2,high.w5,boost0,boost1,q6,wax0,wax1,q8,j5]
       ·rcases splitGap53 h.q.hp (by decide) (42) with q5|q5
        ·linarith only[o0,o5,y6,o4,av,lm,high.w2,high.w5,boost0,wax0,wax1,q8,j1,q5]
        ·linarith only[o5,o2,ut,cm,high.eq,high.w2,boost0,q6,wax0,wax1,q0,q8,j1,q1,q5]
       ·linarith only[o5,o2,ut,cm,high.eq,high.w2,boost0,q6,wax0,wax1,q0,q8,j5,f1,j9]
       ·rcases step53 e (0) with q5|q5
        ·exfalso;linarith only[o2,ie,q8,q5]
        ·rcases step53 p (1014) with q9|q9
         ·rcases step53 k (138) with j6|j6
          ·exfalso;linarith only[y6,h.q.hv.2,lm,high.eq,q6,wax0,q8,j6]
          ·rcases step53 a (3) with f2|f2
           ·linarith only[o5,y6,ut,cm,high.eq,boost0,q6,wax1,eq7,q0,q4,j9,q9,j6,f2]
           ·linarith only[o5,ut,cm,high.eq,high.w5,boost0,q6,wax0,wax1,q0,q8,q4,j9,q5,f2]
         ·rcases step53 a (2) with j6|j6
          ·linarith only[o5,y6,o2,ut,cm,lm,high.eq,boost0,q6,wax0,wax1,q0,q4,j9,j6]
          ·linarith only[o0,o5,o2,ut,cm,lm,high.eq,boost0,wax1,q0,q4,q5,q9,j6]
      ·linarith only[o5,y6,o2,av,cm,high.eq,high.w2,boost0,q6,wax0,wax1,j1,q4,j0]
     ·linarith only[o5,y5,o4,av,cm,ie,lm,high.w5,boost0,q6,wax0,wax1,j1,j8]
     ·linarith only[o5,y5,y8,h.q.hv.2,av,cm,high.w2,high.w5,boost0,q6,wax0,wax1,j1,j8]
    ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j2,j1⟩|⟨q0,q8,j2,j1⟩|⟨q0,q8,j2,j1,j8⟩|⟨q0,q8,j2,j1,j8⟩
     ·linarith only[o5,y5,o4,y4,av,cm,lm,high.w2,high.w5,boost0,boost1,q6,wax1,ge8,q8]
     ·linarith only[o5,o2,y3,av,cm,high.eq,high.w2,high.w5,boost0,q6,wax1,ge8,q8,j1]
     ·linarith only[o5,o2,y3,ut,cm,lm,high.w2,high.w5,boost0,boost1,q6,wax1,ge8,q8,j1]
     ·linarith only[o5,y5,y4,av,cm,lm,high.w2,high.w5,boost0,q6,wax1,ge8,j1,j8]
     ·linarith only[o5,y5,y4,av,cm,lm,high.w2,high.w5,boost0,q6,wax1,ge8,j1,j8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o5,y5,o4,t0,t1,y4,y3,av,high.eq,high.w2,high.w5,boost0,q6,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q6 with q0|⟨q0,q8,j2⟩|q0
   ·linarith only[o5,y5,o4,t0,t1,y4,y3,av,high.eq,high.w5,boost0,q6,j7,y,q0]
   ·linarith only[y5,o2,t0,t1,y4,av,lm,high.eq,high.w2,boost0,q6,j7,y,q0,j2]
   ·linarith only[o5,y5,t0,t1,y4,y3,av,lm,high.w2,high.w5,boost0,q6,j7,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o5,y5,t0,t1,y4,y3,av,cm,la,high.eq,high.w2,high.w5,boost0,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
theorem P256Price73x342m0:RulesB72 .p 256 ⟨34011568588247107126653562977125632,34011568588247107126653562977125632,-51382476219495947300932582589556480,0,38601095460492881271668481545608192,-38601095460492881271668481545608192,-8191853886757291884249182475465728,0,4260418553258822272613946179939394,0,1957116430684654393067891579589632,0,-16009594656826847957510876807162824,0,307277281711440230101097855982865,380838613072345607198063120251724,2272994948460675035918716003746032⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.floor;have y4:=h.pay.pos;have y5:=h.q.he.1;have y6:=h.q.he.2;have y8:=h.q.hv.1;have y9:=h.q.hv.2;have o0:=h.q.hc;have o1:=h.q.hL;have o2:=h.q.hi;have o5:=h.q.hX;have o7:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q3,j4,f7⟩|⟨q2,q3,j4,f7,g0⟩|⟨q2,q3⟩|⟨q2,q3,j4⟩|⟨q2,q3⟩|⟨q2,q3,j4⟩|⟨q2,q3,j4⟩|⟨q2,q3⟩
  ·linarith only[o0,o2,y4,re,un,ezr,erz,boost0,q3,j4,f7]
  ·linarith only[o0,o2,y4,re,un,ezr,erz,boost0,q3,j4,g0]
  ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
   ·linarith only[o0,o1,o5,y8,y9,y4,ut,ez,az,hz.hw,boost0,boost1,q2,q3,q0]
   ·linarith only[o0,o1,o5,y9,o7,y4,re,ut,ez,az,boost0,boost1,q2,q3,q8]
   ·rcases h.zeros60 with ⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩
    ·linarith only[o0,o1,o5,y9,o7,y4,re,ut,ez,az,boost0,boost1,q2,q3,j0]
    ·linarith only[o0,o1,o5,y5,y8,o7,y4,ez,ezr,boost0,q2,q3,q0,j0]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j5⟩|q1|q1|q1
     ·exfalso;linarith only[q4,q1]
     ·linarith only[o0,o1,o5,y6,y8,y9,o7,y3,ezr,boost0,q2,q3,q0,q1]
     ·linarith only[o0,o1,o5,y9,o7,re,av,erz,boost0,q2,q3,j3,q7,q1]
     ·rcases step53 a (87) with q5|q5
      ·rcases step53 r (42) with q9|q9
       ·linarith only[o0,o1,o5,y5,y8,y9,o7,ut,erz,boost0,q2,q3,q4,q1,q9]
       ·linarith only[o0,o1,o5,y5,y8,y9,ut,erz,boost0,q2,q3,q4,q1,q5,q9]
      ·linarith only[o0,o1,o5,y5,y8,o7,y3,ut,ez,erz,boost0,q2,q3,q4,q5]
     ·linarith only[o0,o1,o5,y9,o7,y4,re,ezr,boost0,q2,q3,j3,q7,q1]
     ·linarith only[o0,o1,o5,y5,y8,y9,h.q.hr,o7,ut,az,boost0,boost1,q2,q3,q1]
     ·linarith only[o0,o1,o5,y9,o7,y4,re,ut,erz,boost0,boost1,q2,q3,j3,q1]
     ·linarith only[o0,o1,o5,y5,y8,y9,o7,ut,erz,boost0,boost1,q2,q3,q7,q1]
    ·linarith only[o0,o1,o5,y5,o7,re,ut,ez,ezr,boost0,boost1,q2,q3,q0,q7]
    ·linarith only[o0,o1,o5,y5,y8,o7,ut,ez,az,boost0,boost1,q2,q3,j3,q7]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j5⟩|q1|q1|q1
     ·exfalso;linarith only[q4,q1]
     ·linarith only[o0,o1,o5,y6,y8,y9,h.b0,h.so,o7,ezr,boost0,q2,q3,q0,q1]
     ·linarith only[o0,o1,o5,y9,h.q.ha,h.q.hs,o7,ut,erz,boost0,boost1,q2,q3,q7,q1]
     ·linarith only[o0,o1,o5,y9,o7,re,ut,ezr,boost0,boost1,q2,q3,q7,q1,j5]
     ·linarith only[o0,o1,o5,y9,o7,re,ut,ezr,erz,boost0,boost1,q2,q3,q7,q1]
     ·linarith only[o0,o1,o5,y9,o7,re,ut,av,erz,boost0,boost1,q2,q3,q7,q1]
     ·linarith only[o0,o1,o5,y9,o7,re,ut,av,erz,boost0,boost1,q2,q3,q7,q1]
    ·linarith only[o0,o1,o5,y5,y8,h.q.hr,o7,ut,ez,boost0,q2,q3,q0,q4,q7]
  ·linarith only[o0,o1,o5,h.q.ha,o7,y4,ue,rb,ez,ezr,az,boost0,boost1,q2,j4]
  ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
   ·linarith only[o0,o1,o5,y8,y9,o7,y4,ut,ez,az,boost0,boost1,q2,q3,q0]
   ·linarith only[o0,o1,o5,y9,o7,y4,re,ut,ez,az,boost0,boost1,q2,q3,q8]
   ·rcases h.zeros60 with ⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩
    ·linarith only[o0,o1,o5,y9,o7,y4,re,ut,ez,az,boost0,boost1,q2,q3,j0]
    ·linarith only[o0,o1,o5,y5,y8,o7,y4,ez,ezr,boost0,q2,q3,q0,j0]
    ·linarith only[o0,o1,o5,y8,y9,o7,y4,ut,erz,hz.hw,boost0,boost1,q2,q3,q7]
    ·linarith only[o0,o1,o5,y5,h.q.ha,o7,ut,ez,ezr,boost0,boost1,q2,q3,q0,q7]
    ·linarith only[o0,o1,o5,y8,y9,y4,ut,erz,boost0,boost1,q2,q3,j3,q7]
    ·linarith only[o0,o1,o5,y5,y8,h.q.ha,o7,ut,ez,boost0,boost1,q2,q3,q0,q7]
    ·linarith only[o0,o1,o5,y5,y8,h.q.hr,o7,um,ez,boost0,q2,q3,q0,q7]
  ·linarith only[o0,o1,y6,o2,h.q.hK,y4,ez,ezr,kwz,boost0,q2,q3,j4]
  ·linarith only[o0,o1,o5,h.q.hs,y4,y3,av,ue,ez,ezr,kwz,boost0,q2,j4]
  ·rcases h.fix with q0|⟨q0,q8,j2⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with q4|q4
    ·linarith only[o0,o1,o5,y6,y4,ut,uk,ez,kwz,boost0,q2,q3,q0,q4]
    ·rcases h.neg hz with q1|⟨q1,j5⟩
     ·rcases h.vCases with q5|⟨q5,f0,g2,g3,g5,g7⟩
      ·linarith only[o0,o1,o5,y6,o2,h.b0,h.so,y4,ut,boost0,q3,q0,q4,q1,q5]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
       linarith only[o0,o1,o5,h.b0,h.so,y4,y3,av,boost0,q2,q3,q1,f0,g3,ve]
     ·rcases h.vCases with q5|⟨q5,f0,g2,g3,g5,g7⟩
      ·linarith only[o0,o1,o5,y6,o2,y4,ut,boost0,q3,q0,q4,q1,j5,q5]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
       linarith only[o0,o1,o5,o2,y4,y3,ut,av,kz,boost0,q2,q3,q0,j5,ve]
   ·rcases h.uCases with q4|⟨q4,j0,j3,q7,f3⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with q1|q1
     ·exfalso;linarith only[y8,ez,kwz,q2,q1]
     ·linarith only[o0,o1,o5,y6,o2,h.b0,h.so,y4,kwz,boost0,q3,q8,q4,q1]
    ·rcases h.cash67 with q1|⟨q1,j5⟩
     ·exfalso;linarith only[ut,q4,q1]
     ·linarith only[o0,o1,o5,y6,h.b0,h.so,uk,ez,kwz,boost0,boost1,q2,q3,q4,j3,j5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.floor;have y4:=h.pay.pos;have y6:=h.q.he.2;have y9:=h.q.hv.2;have o4:=h.q.ha;have o5:=h.q.hX;have t0:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q3⟩|⟨q2,q3,j4⟩|⟨q2,q3,j4⟩|⟨q2,q3⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,h.q.hL,o5,y6,y9,h.q.hK,y4,uv,hg,lf,boost0,boost1,q2,q3,q0]
   ·linarith only[h.q.hc,h.q.hL,o5,y6,y9,o4,t0,h.so,y4,y3,av,hg,boost0,q2,q3,q0]
  ·linarith only[h.q.hL,o5,y6,y9,o4,t0,h.so,y4,y3,uv,cm,gr,her,boost0,q3,j4]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,o5,y6,h.q.hi,h.q.hK,y4,ut,ie,her,boost0,boost1,q2,q3,j4,q0]
   ·rcases h.vCases with q4|⟨q4,j0,j3,q7,f3,f6⟩
    ·rcases h.uCases with q1|⟨q1,j5,f1,j9,f4⟩
     ·rcases h.bucket hg with q5|⟨q5,f0⟩|⟨q5,f0⟩|⟨q5,f0⟩
      ·rcases step53 k (128) with q9|q9
       ·linarith only[o5,o4,t0,y4,cm,ef,her,boost0,q2,q3,j4,q0,q4,q1,q5,q9]
       ·linarith only[o5,y6,h.q.hi,y4,cm,her,boost0,q2,q3,j4,q4,q1,q5,q9]
      ·linarith only[o5,y6,y9,o4,t0,y4,av,ef,lf,boost0,boost1,q2,q3,j4,q0,q5,f0]
      ·linarith only[o5,y6,y9,o4,t0,h.so,y4,y3,av,boost0,q2,q3,j4,q0,q5,f0]
      ·linarith only[o5,y6,y9,o4,t0,y4,y3,av,ef,boost0,q2,q3,j4,q0,q5,f0]
     ·rcases splitGap53 h.q.hp (by decide) (128) with q5|q5
      ·linarith only[h.q.hc,o5,y6,y9,t0,y4,av,hg,ef,boost0,q2,q3,j4,q0,f1,q5]
      ·linarith only[o5,y6,t0,h.so,y4,y3,ut,uv,cm,boost0,boost1,q2,q3,j4,q0,f1,q5]
    ·rcases step53 r (257) with q1|q1
     ·exfalso;linarith only[hg,q2,q0,j0,q7,q1]
     ·rcases h.bucket hg with q5|⟨q5,f0⟩|⟨q5,f0⟩|⟨q5,f0⟩
      ·rcases splitGap53 h.q.hp (by decide) (128) with q9|q9
       ·exfalso;linarith only[y6,q1,q9]
       ·linarith only[o5,y6,y9,t0,h.so,y4,y3,av,cm,boost0,q2,q3,j4,j0,q5,q9]
      ·linarith only[o5,y6,y9,t0,y4,av,ef,lf,boost0,boost1,q2,q3,j4,q0,j0,q5,f0]
      ·linarith only[o5,y6,y9,t0,h.so,y4,y3,av,boost0,q2,q3,j4,q0,j0,q5,f0]
      ·linarith only[o5,y6,y9,t0,y4,y3,av,ef,boost0,q2,q3,j4,q0,j0,q5,f0]
  ·linarith only[h.q.hL,o5,y6,y9,y4,y3,uv,av,cm,gr,her,hw,boost0,q2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.floor;have y4:=h.pay.pos;have y6:=h.q.he.2;have y9:=h.q.hv.2;have o0:=h.q.hc;have t0:=h.b0;have t1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o0,y6,y9,h.q.ha,t0,t1,y4,y3,av,hg,hs,boost0,lmu,xmu,wax0,wax1,q0]
    ·linarith only[o0,y6,y9,t0,t1,y4,y3,ut,av,hg,hs,boost0,boost1,lmu,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o0,y6,y9,h.q.ha,t0,t1,y4,y3,av,hg,hs,boost0,xmu,wax0,wax1,wax3,q0]
    ·linarith only[o0,y6,t0,t1,y4,y3,ut,av,hg,hs,rv,boost0,boost1,xmu,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o0,y6,y9,h.q.ha,t0,t1,y4,y3,av,hg,hs,boost0,lmu,xmu,wax0,wax3,q0]
    ·linarith only[o0,y6,h.q.hs,y4,y3,ut,av,hg,hs,rv,boost0,boost1,lmu,xmu,wax0,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[y6,y9,t0,t1,h.limit,y4,h.oddLimit,av,yn,cm,rb,hs,boost0,boost1,lmu,xmu,q6,wax2,q0]
    ·rcases h.vCases with q4|⟨q4,j0,j3,q7,f3,f6⟩
     ·rcases h.uCases with q1|⟨q1,j5,f1,j9,f4⟩
      ·rcases nearDiv53 nuq with q5|⟨q5,f0⟩
       ·linarith only[y6,h.q.hs,y4,y3,ut,av,cm,hs,rv,boost0,boost1,q6,wax0,wax1,wax2,q0,q5]
       ·rcases step53 k (0) with q9|q9
        ·linarith only[h.q.hs,t0,t1,y4,re,cm,ie,hk,boost0,q6,wax0,wax1,wax2,q1,q9]
        ·linarith only[y6,h.q.hi,y4,ue,cm,hk,boost0,q6,wax0,wax1,wax2,q4,q9]
      ·rcases nearDiv53 nuq with q5|⟨q5,f0⟩
       ·linarith only[y6,h.q.hs,y4,y3,ut,av,cm,hs,rv,boost0,boost1,q6,wax0,wax1,wax2,q0,q5]
       ·rcases h.cash67 with q9|⟨q9,f5⟩
        ·exfalso;linarith only[j5,q9]
        ·linarith only[y6,y9,y4,av,uk,cm,hk,boost0,boost1,q6,wax1,wax2,q4,j9,q5,f5]
     ·have vr:=hv q4
      rcases nearDiv53 nuq with q1|⟨q1,j5⟩
      ·linarith only[y6,t0,t1,y4,y3,av,cm,hs,rv,boost0,q6,wax0,wax1,wax2,q0,j0,q1]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
       ·exfalso;linarith only[y6,vr,q5]
       ·linarith only[y6,y9,t0,t1,y4,y3,av,cm,hk,boost0,q6,wax1,wax2,j0,q1,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[y6,h.q.hi,y9,h.q.hr,h.q.ha,y4,um,cm,hs,hL,hX,boost0,q6,y,q0]
   ·linarith only[y6,t0,t1,h.limit,y4,y3,ut,av,cm,hs,rv,boost0,boost1,lmu,xmu,q6,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.floor;have y4:=h.pay.pos;have y6:=h.q.he.2;have y8:=h.q.hv.1;have y9:=h.q.hv.2;have o0:=h.q.hc;have o1:=h.q.hL;have o2:=h.q.hi;have o4:=h.q.ha;have o5:=h.q.hX;have t0:=h.b0;have t1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,j7⟩|⟨q6,j7⟩|⟨q6,j7⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[o0,y6,y9,o4,h.q.hs,y4,av,hg,hw,high.eq,boost0,wax0,wax1,wax2,wax3]
   ·exfalso;linarith only[y8,y9,o4,t0,t1,hg,hw,high.eq,wax0]
   ·rcases step53 r (255) with q0|q0
    ·exfalso;linarith only[y8,y9,o4,t0,t1,hg,high.eq,wax0,q0]
    ·rcases h.uCases with q4|⟨q4,j0,j3,q7,f3⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with q1|q1
      ·exfalso;linarith only[y6,q0,q1]
      ·linarith only[o0,o5,y8,y9,t0,t1,y4,av,hg,hw,high.eq,boost0,wax0,wax1,wax2,q1]
     ·exfalso;linarith only[y8,y9,t0,t1,hg,hw,high.eq,wax0,j3]
   ·linarith only[o0,o1,o5,y6,y9,o4,t0,y4,av,hg,la,lb,high.eq,boost0,boost1,wax0,wax1]
   ·rcases splitGap53 h.q.hp (by decide) (101) with q0|q0
    ·exfalso;linarith only[y6,y8,y9,o4,t0,t1,hg,high.eq,wax0,q0]
    ·rcases h.vCases with q4|⟨q4,j0,j3,q7,f3,f6⟩
     ·rcases h.uCases with q1|⟨q1,j5,f1,j9,f4⟩
      ·linarith only[o0,y6,o2,o4,t0,y4,la,high.eq,boost0,wax0,wax1,wax2,wax3,q0,q4,q1]
      ·linarith only[o0,y6,y9,t0,t1,y4,y3,av,hg,high.eq,boost0,wax0,wax1,wax2,wax3,f1]
     ·rcases splitGap53 h.q.hp (by decide) (102) with q1|q1
      ·exfalso;linarith only[y6,hg,high.eq,wax0,j0,q7,q1]
      ·linarith only[y6,o2,y4,av,cm,ie,high.eq,boost0,q6,wax1,wax2,wax3,j0,q1]
   ·rcases step53 r (178) with q0|q0
    ·exfalso;linarith only[y8,y9,o4,t0,t1,hg,high.eq,wax0,q0]
    ·rcases h.vCases with q4|⟨q4,j0,j3,q7,f3,f6⟩
     ·rcases h.uCases with q1|⟨q1,j5,f1,j9,f4⟩
      ·rcases step53 i (0) with q5|q5
       ·rcases step53 r (179) with q9|q9
        ·linarith only[o0,o1,y8,o4,t0,y4,av,hg,la,high.eq,boost0,wax0,wax1,wax2,q5,q9]
        ·linarith only[o1,y6,o2,t0,t1,y4,cm,boost0,q6,wax0,wax1,wax2,q4,q1,q9]
       ·rcases step53 k (165) with q9|q9
        ·exfalso;linarith only[y8,y9,o4,t0,t1,hg,high.eq,wax0,q9]
        ·linarith only[o1,y6,y4,cm,boost0,q6,wax0,wax1,wax2,q0,q4,q1,q5,q9]
      ·linarith only[o0,o1,y6,t0,t1,y4,y3,av,hg,high.eq,boost0,wax0,wax1,wax2,q4,f1]
     ·rcases step53 r (180) with q1|q1
      ·exfalso;linarith only[hg,high.eq,wax0,j0,q7,q1]
      ·linarith only[o1,y6,o2,y9,y4,ut,cm,high.eq,boost0,q6,wax1,wax2,j0,f3,q1]
   ·linarith only[o5,y6,y8,y9,o4,y3,av,cm,lm,high.eq,boost0,q6,wax0,wax1,wax2]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j2,j1⟩|⟨q0,q8,j2,j1⟩|⟨q0,q8,j2,j1,j8⟩|⟨q0,q8,j2,j1,j8⟩
     ·linarith only[o1,o5,h.q.he.1,y8,y9,h.q.hr,um,cm,lm,high.eq,boost0,boost1,q6,wax0,wax1,q8]
     ·rcases splitGap53 h.q.hp (by decide) (84) with q4|q4
      ·linarith only[o0,o1,o5,y6,y9,o4,av,high.eq,high.w2,boost0,wax0,wax1,q8,j1,q4]
      ·rcases step53 p (2078) with q1|q1
       ·linarith only[o1,o5,y6,y8,ut,cm,ie,high.eq,boost0,q6,wax0,wax1,q0,j2,j1,q1]
       ·rcases h.vCases with q5|⟨q5,f0,g2,g3,g5,g7⟩
        ·rcases step53 a (0) with q9|q9
         ·linarith only[o1,o5,ut,cm,high.eq,boost0,q6,wax0,wax1,q0,q8,j1,q4,q1,q5,q9]
         ·rcases step53 k (277) with j6|j6
          ·linarith only[o0,o1,o5,y6,ut,cm,high.eq,boost0,wax0,wax1,q0,j2,q1,q5,q9,j6]
          ·linarith only[o0,o1,o5,y6,o2,ut,high.eq,boost0,wax1,eq7,q0,j1,q1,q5,q9,j6]
        ·linarith only[o1,o5,y6,ut,cm,ie,high.eq,boost0,q6,wax0,wax1,q0,j2,j1,q4,q5]
     ·rcases h.vCases with q4|⟨q4,j0,j3,q7,f3,f6⟩
      ·rcases h.highCash64 high with ⟨q1,j5⟩|q1|⟨q1,j5,f1,j9⟩|⟨q1,j5,f1,j9⟩
       ·linarith only[o1,o5,y6,y9,o4,av,cm,lm,high.w5,boost0,boost1,q6,wax0,wax1,q8,j5]
       ·rcases step53 b (0) with q5|q5
        ·rcases step53 i (0) with q9|q9
         ·linarith only[o1,o5,y6,ut,cm,lm,high.eq,boost0,q6,wax0,wax1,q0,j1,q4,q1,q9]
         ·exfalso;linarith only[y6,y9,q8,q9]
        ·exfalso;linarith only[y6,y9,h.bi,q8,q5]
       ·linarith only[o1,o5,y6,y9,ut,cm,high.eq,boost0,q6,wax0,wax1,q0,q8,j5,f1,j9]
       ·rcases step53 a (3) with q5|q5
        ·rcases splitGap53 h.q.hp (by decide) (85) with q9|q9
         ·linarith only[o0,o1,o5,y6,ut,lm,high.eq,boost0,q6,wax0,wax1,q0,q8,q4,j9,q9]
         ·linarith only[o1,o5,y6,o2,ut,cm,ie,high.eq,boost0,q6,wax0,wax1,q0,j9,q5,q9]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q9|q9
         ·exfalso;linarith only[ay,q5,q9]
         ·rcases step53 b (0) with j6|j6
          ·rcases step53 i (0) with f2|f2
           ·linarith only[o1,o5,y6,ut,ya,cm,high.eq,high.w5,boost0,q6,wax0,wax1,q0,q4,j9,q9,f2]
           ·exfalso;linarith only[y6,q8,q4,f2]
          ·exfalso;linarith only[y6,h.bi,q8,q4,j6]
      ·linarith only[o1,o5,y6,y9,ut,cm,high.eq,high.w2,boost0,q6,wax0,wax1,q0,j1,q4,j0]
     ·linarith only[o1,o5,y6,y8,o4,av,cm,ie,lm,high.w5,boost0,q6,wax0,wax1,j1]
     ·linarith only[o1,o5,y6,ut,cm,ie,lm,high.w2,high.w5,boost0,boost1,q6,wax0,wax1,j1,j8]
    ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j2,j1⟩|⟨q0,q8,j2,j1⟩|⟨q0,q8,j2,j1,j8⟩|⟨q0,q8,j2,j1,j8⟩
     ·linarith only[o1,o5,h.q.he.1,y8,y9,h.q.hr,um,cm,lm,high.eq,boost0,boost1,q6,wax1,ge8,q8]
     ·linarith only[o1,o5,y8,y9,o4,av,cm,high.eq,boost0,q6,wax1,ge8,q8,j2,j1]
     ·linarith only[o1,o5,y6,o2,y9,um,av,cm,lm,high.w5,boost0,q6,wax1,ge8,j1]
     ·linarith only[o1,o5,y6,y8,o4,av,cm,ie,lm,high.w5,boost0,q6,wax1,ge8,j1]
     ·linarith only[o1,o5,y6,ut,cm,ie,lm,high.w2,high.w5,boost0,boost1,q6,wax1,ge8,j1,j8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o1,o5,y6,o4,t0,y4,y3,av,la,high.eq,high.w2,high.w5,boost0,q6,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q6 with q0|⟨q0,q8,j2⟩|q0
   ·linarith only[o1,o5,y6,t0,t1,y4,av,la,high.eq,high.w2,boost0,q6,j7,y,q0]
   ·rcases h.vCases with q4|⟨q4,j0,j3,q7,f3,f6⟩
    ·rcases splitGap53 h.q.hp (by decide) (255) with q1|q1
     ·linarith only[y6,y9,o4,y4,av,lm,high.w5,boost0,q6,j7,y,q8,j2,q1]
     ·rcases h.uCases with q5|⟨q5,f0,g2,g3,g5⟩
      ·rcases h.highCash64 high with ⟨q9,f5⟩|q9|⟨q9,f5,g8,g9⟩|⟨q9,f5,g8,g9⟩
       ·rcases splitGap53 h.modT (by decide) (0) with j6|j6
        ·exfalso;linarith only[q5,q9,j6]
        ·linarith only[y6,t0,y4,un,av,la,high.eq,high.w2,boost1,j7,y,q0,q8,j2,q1,f5,j6]
       ·rcases h.mains60 high with ⟨j6,f8⟩|⟨j6,f8,g4,g6⟩|⟨j6,f8,g4,g6⟩|⟨j6,f8,g4,g6,y0⟩|⟨j6,f8,g4,g6,y0⟩
        ·rcases splitGap53 h.modT (by decide) (0) with f2|f2
         ·exfalso;linarith only[y8,av,q9,j6,f2]
         ·linarith only[y6,t0,y4,un,av,la,high.eq,high.w2,boost1,j7,y,q0,q8,j2,q1,f8,f2]
        ·rcases step53 r (512) with f2|f2
         ·linarith only[o2,o4,t0,t1,y4,cm,lm,boost0,y,q0,q8,j2,q4,q1,q5,f2]
         ·linarith only[o2,y4,cm,high.eq,boost0,q6,y,q8,j2,q4,q1,q5,g4,f2]
        ·rcases step53 k (512) with f2|f2
         ·linarith only[y6,t0,t1,y4,ut,boost0,q6,j7,y,q0,q8,j2,q1,j6,f8,f2]
         ·linarith only[y6,o2,y4,cm,boost0,q6,y,q0,q8,j2,q4,q1,q5,f2]
        ·exfalso;linarith only[y6,y8,t0,t1,ie,lm,q6,q0,q9,f8]
        ·linarith only[h.q.he.1,y9,t0,t1,y4,ut,lm,boost0,q6,j7,y,q0,q8,j2,q1,j6,f8]
       ·linarith only[y6,y4,y3,ut,high.eq,boost0,j7,y,q0,q8,j2,q4,q9,f5,g8,g9]
       ·linarith only[y6,o2,t0,t1,y4,ut,high.eq,boost0,q6,j7,y,q0,q8,j2,q4,q9,f5]
      ·rcases splitGap53 h.q.hp (by decide) (256) with q9|q9
       ·linarith only[y6,y9,y4,av,lm,high.w5,boost0,q6,j7,y,q8,j2,g2,q9]
       ·linarith only[y6,t0,t1,y4,y3,uv,high.w2,boost0,q6,j7,y,q0,q8,j2,g2,q9]
    ·rcases splitGap53 h.q.hp (by decide) (256) with q1|q1
     ·linarith only[y6,y4,av,high.eq,high.w2,boost0,q6,j7,y,q8,j2,q4,j0,q1]
     ·linarith only[y9,y4,y3,av,high.eq,high.w2,boost0,q6,j7,y,q0,q8,j2,j0,q1]
   ·linarith only[o1,o5,y6,y9,o4,y4,y3,av,lm,high.w5,boost0,q6,j7,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o1,o5,y6,o4,h.q.hs,y4,y3,av,cm,high.eq,high.w2,high.w5,boost0,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
theorem P512Price73x352m0:RulesB72 .p 512 ⟨27461692394263833887684802983152640,19059422861714085076456213544384512,-29282596235206324824694159578951680,4828002149899691636155149266345964,18535616933269201234833700438086676,-23363619083168892870988849704432640,-5189048313232681334246113886893076,0,27932710433035900303461979761602128,0,667328431001825995029379327559680,0,-8970891999464022994424227309795114,0,370399795973683835001675941359381,699615120046944930176589669786122,898407909238075477314625755833204⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y4:=h.pay.pos;have y5:=h.q.he.1;have y6:=h.q.he.2;have y8:=h.q.hv.1;have y9:=h.q.hv.2;have o0:=h.q.hc;have o1:=h.q.hL;have o3:=h.q.hr;have o4:=h.q.ha;have o5:=h.q.hX;have o7:=h.limit;have o9:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q3,j4,f7⟩|⟨q2,q3,j4,f7,g0⟩|⟨q2,q3⟩|⟨q2,q3,j4⟩|⟨q2,q3⟩|⟨q2,q3,j4⟩|⟨q2,q3,j4⟩|⟨q2,q3⟩
  ·linarith only[o0,h.q.hi,y8,o9,y4,re,ezr,erz,boost0,q2,q3,j4,f7]
  ·linarith only[o0,h.q.hi,y8,o9,y4,re,ezr,erz,boost0,q2,q3,j4,g0]
  ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
   ·linarith only[o0,o1,o5,y5,y8,h.so,o7,y4,ut,ez,az,boost0,boost1,q2,q3,q0]
   ·linarith only[o0,o1,o5,y5,y8,o4,o9,o7,ut,ez,az,boost0,boost1,q2,q3,q8]
   ·rcases h.zeros60 with ⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩
    ·linarith only[o0,o1,o5,y5,y8,o4,o9,o7,ut,ez,az,boost0,boost1,q2,q3,j0]
    ·linarith only[o0,o1,o5,o4,o9,o7,y4,ez,ezr,erz,boost0,q2,q3,q0,j0]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j5⟩|q1|q1|q1
     ·exfalso;linarith only[q4,q1]
     ·linarith only[o0,o1,o5,y6,o9,o7,y4,ez,ezr,erz,boost0,q2,q3,q7,q1]
     ·linarith only[o0,o1,o5,y5,y8,o9,re,ut,ez,erz,boost0,q2,q3,q4,q7,q1]
     ·linarith only[o0,o1,o5,y5,y8,y9,o9,o7,ut,erz,boost0,q2,q3,q4,q1]
     ·linarith only[o0,o1,o5,y5,y9,o9,o7,re,un,ezr,erz,boost0,q2,q3,q1]
     ·linarith only[o0,o1,o5,y9,o9,re,ut,erz,hz.hw,boost0,q2,q3,q4,j3,q7,q1]
     ·linarith only[o0,o1,o5,y5,y8,y9,o3,o9,o7,ut,erz,boost0,q2,q3,q4,q1]
     ·linarith only[o0,o1,o5,y9,o3,o9,o7,re,ut,erz,hz.hw,boost0,q2,q3,q4,q1]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j5⟩|q1|q1|q1
     ·exfalso;linarith only[q4,q1]
     ·linarith only[o0,o1,o5,y6,y8,y9,o9,o7,ezr,boost0,q2,q3,q0,q1]
     ·linarith only[o0,o1,o5,y5,o9,o7,re,un,ezr,az,boost0,q2,q3,q7,q1]
     ·linarith only[o0,o1,o5,y5,y8,o9,o7,ut,ez,erz,boost0,q2,q3,q4,q1]
     ·linarith only[o0,o1,o5,y5,y9,o9,o7,re,ezr,erz,boost0,q2,q3,q1,j5]
     ·linarith only[o0,o1,o5,y5,o3,o9,ez,ezr,erz,hz.hw,boost0,q2,q3,q7,q1]
     ·linarith only[o0,o1,o5,y5,y8,o3,o9,o7,ut,ez,erz,boost0,q2,q3,q4,q1]
     ·linarith only[o0,o1,o5,y5,y8,y9,o3,o9,o7,ut,erz,boost0,q2,q3,q4,q1]
    ·linarith only[o0,o1,o5,y5,y8,o9,ut,ez,ezr,erz,boost0,q2,q3,q4,j3,q7]
    ·rcases h.vCases with q1|⟨q1,j5,f1,j9,f4,g1⟩
     ·rcases h.alignedZero73 q4 j0 with ⟨q5,alignedPay⟩|⟨⟨q5,f0⟩,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩
      ·rcases alignedPay with q9|q9
       ·linarith only[o0,o1,o5,y5,o3,o9,ezr,erz,hz.hw,boost0,q2,q3,q7,q5,q9]
       ·linarith only[o0,o1,o5,y5,y8,y9,o9,o7,ut,erz,boost0,q2,q3,q4,q9]
      ·rcases alignedPay with q9|⟨q9,f5⟩
       ·linarith only[o0,o1,o5,y9,o3,o9,ezr,erz,boost0,q2,q3,q7,q5,f0,q9]
       ·linarith only[o0,o1,o5,y5,y8,y9,o9,o7,re,ut,erz,boost0,q2,q3,q4,f5]
      ·linarith only[o0,o1,o5,y9,o3,o9,re,ut,erz,hz.hw,boost0,q2,q3,q4,q7,q5]
      ·rcases alignedPay with q9|q9
       ·linarith only[o0,o1,o5,y9,o3,o9,re,ezr,erz,boost0,q2,q3,q7,q5,q9]
       ·linarith only[o0,o1,o5,y9,o3,o9,o7,re,ut,erz,hz.hw,boost0,q2,q3,q4,q9]
      ·rcases alignedPay with q9|q9
       ·linarith only[o0,o1,o5,y9,o3,o9,re,ezr,erz,boost0,q2,q3,q7,q5,q9]
       ·linarith only[o0,o1,o5,y9,o3,o9,o7,re,ut,erz,hz.hw,boost0,q2,q3,q4,q9]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases h.zero67 with q5|q5|q5|⟨q5,f0⟩|q5|q5|q5
      ·exfalso;linarith only[q4,q5]
      ·linarith only[o0,o1,o5,o9,h.so,o7,y4,av,ez,boost0,q2,q3,q0,j5,q5]
      ·linarith only[o0,o1,o5,y5,y9,o9,av,erz,boost0,q2,q3,q7,j5,vr,q5]
      ·linarith only[o0,o1,o5,y9,o9,av,erz,boost0,q2,q3,q7,j5,ve,vr,f0]
      ·linarith only[o0,o1,o5,y9,o9,av,erz,boost0,q2,q3,q7,j5,ve,vr,q5]
      ·linarith only[o0,o1,o5,y9,o9,av,erz,boost0,q2,q3,q7,j5,ve,vr,q5]
      ·linarith only[o0,o1,o5,y9,o9,av,erz,boost0,q2,q3,q7,j5,ve,vr,q5]
    ·rcases h.vCases with q1|⟨q1,j5,f1,j9,f4,g1⟩
     ·rcases h.alignedZero73 q4 j0 with ⟨q5,alignedPay⟩|⟨⟨q5,f0⟩,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩
      ·rcases alignedPay with q9|q9
       ·linarith only[o0,o1,o5,o3,o9,o7,ue,ezr,erz,boost0,q2,q3,q7,q5,q9]
       ·linarith only[o0,o1,o5,y5,y8,y9,o9,o7,ut,erz,boost0,q2,q3,q4,q9]
      ·rcases alignedPay with q9|⟨q9,f5⟩
       ·linarith only[o0,o1,o5,y5,o3,o9,ut,ez,erz,boost0,q2,q3,q4,q7,f0,q9]
       ·linarith only[o0,o1,o5,y5,y9,o9,o7,re,ezr,erz,boost0,q2,q3,q9,f5]
      ·linarith only[o0,o1,o5,y9,o3,o9,re,ut,erz,hz.hw,boost0,q2,q3,q4,q7,q5]
      ·rcases alignedPay with q9|q9
       ·linarith only[o0,o1,o5,y9,o3,o9,re,ezr,erz,boost0,q2,q3,q7,q5,q9]
       ·linarith only[o0,o1,o5,y9,o3,o9,o7,re,ut,erz,hz.hw,boost0,q2,q3,q4,q9]
      ·rcases alignedPay with q9|q9
       ·linarith only[o0,o1,o5,y9,o3,o9,re,ezr,erz,boost0,q2,q3,q7,q5,q9]
       ·linarith only[o0,o1,o5,y9,o3,o9,o7,re,ut,erz,hz.hw,boost0,q2,q3,q4,q9]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[o0,o1,o5,h.q.hi,y9,o9,ezr,boost0,q2,q3,q0,q7,j5,ve,vr]
  ·linarith only[o0,o1,o5,o4,o9,o7,y4,ut,rb,ez,ezr,az,boost0,boost1,q2,j4]
  ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
   ·linarith only[o0,o1,o5,y5,y8,h.so,o7,y4,ut,ez,az,boost0,boost1,q2,q3,q0]
   ·linarith only[o0,o1,o5,y5,o4,o9,o7,y4,ut,ez,az,boost0,boost1,q2,q3,q8]
   ·rcases h.zeros60 with ⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩|⟨q4,j0,j3,q7⟩
    ·linarith only[o0,o1,o5,y5,o4,o9,o7,y4,ut,ez,az,boost0,boost1,q2,q3,j0]
    ·linarith only[o0,o1,o5,o4,o9,o7,y4,ez,ezr,erz,boost0,q2,q3,q0,j0]
    ·linarith only[o0,o1,o5,y5,o9,o7,ut,ez,erz,az,boost0,boost1,q2,q3,q7]
    ·linarith only[o0,o1,o5,y6,h.q.hi,y9,o9,o7,re,ezr,az,boost0,q2,q3,q7]
    ·linarith only[o0,o1,o5,o9,o7,y4,ut,ez,erz,az,boost0,boost1,q2,q3,j3,q7]
    ·linarith only[o0,o1,o5,o9,o7,y4,rb,ez,ezr,erz,boost0,boost1,q2,q3,q0,q7]
    ·linarith only[o0,o1,o5,o9,o7,y4,rb,ez,ezr,erz,boost0,boost1,q2,q3,q0,q7]
  ·linarith only[o0,o1,h.q.hs,o9,h.so,y4,h.pay.floor,ut,av,ez,kwz,boost0,boost1,q2,q3,j4]
  ·linarith only[o0,o1,o5,y6,o9,h.so,y4,rb,ez,ezr,kwz,boost0,boost1,q2,j4]
  ·linarith only[o0,o1,o5,y6,o9,h.so,y4,ut,uv,ez,kwz,boost0,boost1,q2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.floor;have y4:=h.pay.pos;have y6:=h.q.he.2;have y9:=h.q.hv.2;have o0:=h.q.hc;have o5:=h.q.hX;have o9:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q3⟩|⟨q2,q3,j4⟩|⟨q2,q3,j4⟩|⟨q2,q3⟩
  ·rcases hf with q0|q0
   ·linarith only[o0,h.q.hL,o5,y6,y9,h.q.ha,h.q.hK,o9,y4,y3,uv,hg,boost0,q2,q3,q0]
   ·linarith only[o0,h.q.hL,o5,y6,h.q.ha,h.q.hs,o9,h.so,y4,av,hg,lf,boost0,boost1,q2,q3,q0]
  ·linarith only[o0,h.q.hL,o5,y6,o9,h.so,y4,y3,ut,uv,av,cm,her,boost0,boost1,q3,j4]
  ·rcases hf with q0|q0
   ·linarith only[o0,o5,y6,h.q.hv.1,y9,o9,h.so,h.limit,y3,av,hg,boost0,q2,q3,j4,q0]
   ·rcases h.vCases with q4|⟨q4,j0,j3,q7,f3,f6⟩
    ·rcases h.uCases with q1|⟨q1,j5,f1,j9,f4⟩
     ·rcases step53 k (256) with q5|q5
      ·linarith only[o0,o5,o9,y4,av,cm,ie,ef,her,boost0,q2,q3,j4,q0,q1,q5]
      ·linarith only[o0,o5,y6,h.q.hi,o9,y4,cm,her,boost0,q2,q3,j4,q4,q1,q5]
     ·rcases splitGap53 h.q.hp (by decide) (256) with q5|q5
      ·exfalso;linarith only[y6,hg,hw,q0,f1,q5]
      ·linarith only[o0,o5,y6,o9,h.so,y4,y3,ut,uv,av,cm,boost0,boost1,q2,q3,j4,q5]
    ·rcases step53 r (513) with q1|q1
     ·exfalso;linarith only[hg,q2,q0,j0,q7,q1]
     ·rcases splitGap53 h.q.hp (by decide) (256) with q5|q5
      ·exfalso;linarith only[y6,q1,q5]
      ·linarith only[o0,o5,y6,h.q.hi,y9,o9,h.so,y4,av,cm,boost0,q2,q3,j4,j0,q5]
  ·linarith only[o0,h.q.hL,o5,y6,y9,o9,y3,uv,av,cm,ef,her,hw,boost0,q2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.floor;have y4:=h.pay.pos;have y6:=h.q.he.2;have y8:=h.q.hv.1;have y9:=h.q.hv.2;have o0:=h.q.hc;have o4:=h.q.ha;have o9:=h.bi;have t1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o0,y6,o4,h.q.hs,o9,t1,y4,av,rb,hg,hs,boost0,boost1,lmu,xmu,wax0,wax1,q0]
    ·linarith only[o0,y6,y9,o9,t1,y4,y3,ut,av,hg,hs,boost0,boost1,lmu,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o0,y6,o4,h.q.hs,o9,t1,y4,av,rb,hg,hs,boost0,boost1,xmu,wax0,wax1,wax3,q0]
    ·linarith only[o0,y6,y8,y9,o9,t1,y3,ut,av,hg,hs,boost0,boost1,xmu,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o0,y6,h.q.hi,y9,o4,h.q.hs,o9,y4,av,hg,hs,boost0,lmu,xmu,wax0,wax3,q0]
    ·linarith only[o0,y6,h.q.hs,o9,h.limit,y4,uv,av,hg,hs,rv,boost0,lmu,xmu,wax0,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o0,y6,y8,y9,h.q.hs,o9,h.limit,y4,av,cm,rb,hs,boost0,boost1,lmu,xmu,wax2,q0]
    ·rcases h.vCases with q4|⟨q4,j0,j3,q7,f3,f6⟩
     ·rcases h.uCases with q1|⟨q1,j5,f1,j9,f4⟩
      ·rcases nearDiv53 nuq with q5|⟨q5,f0⟩
       ·linarith only[o0,y6,y8,o4,o9,t1,y3,cm,ie,hk,boost0,wax0,wax1,wax2,q0,q1,q5]
       ·rcases step53 k (0) with q9|q9
        ·rcases step53 i (0) with j6|j6
         ·linarith only[o0,y8,h.b0,t1,y4,re,uk,cm,hk,boost0,wax0,wax1,wax2,q9,j6]
         ·linarith only[o0,y6,y9,o9,t1,y4,re,cm,hk,boost0,wax0,wax1,wax2,q1,j6]
        ·linarith only[o0,y6,h.q.hi,o9,y4,ue,cm,hk,boost0,wax0,wax1,wax2,q4,q9]
      ·rcases nearDiv53 nuq with q5|⟨q5,f0⟩
       ·linarith only[o0,y6,y8,y9,o4,o9,t1,y3,uv,cm,hk,boost0,wax0,wax1,wax2,q0,q5]
       ·rcases h.cash67 with q9|⟨q9,f5⟩
        ·exfalso;linarith only[j5,q9]
        ·linarith only[o0,y6,o9,y4,av,uk,cm,hk,boost0,boost1,wax1,wax2,q4,q1,j9,q5,f5]
     ·have vr:=hv q4
      rcases nearDiv53 nuq with q1|⟨q1,j5⟩
      ·linarith only[o0,y6,o9,t1,y4,uv,cm,ie,hk,boost0,wax0,wax1,wax2,q0,q4,q1]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
       ·exfalso;linarith only[y6,vr,q5]
       ·linarith only[o0,y6,y9,o9,t1,y4,y3,av,cm,hs,boost0,wax0,wax1,wax2,j0,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[y6,h.q.hi,y9,h.q.hr,o4,h.q.hK,o9,y4,av,cm,hs,hL,hX,boost0,q6,y,q0]
   ·linarith only[h.q.hX,y6,y9,o9,t1,h.limit,y4,y3,av,cm,hs,hL,rv,boost0,q6,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y3:=h.pay.floor;have y4:=h.pay.pos;have y6:=h.q.he.2;have y8:=h.q.hv.1;have y9:=h.q.hv.2;have o0:=h.q.hc;have o1:=h.q.hL;have o4:=h.q.ha;have o5:=h.q.hX;have o9:=h.bi;have t1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,j7⟩|⟨q6,j7⟩|⟨q6,j7⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[o0,y6,o4,h.q.hs,t1,y4,av,hg,la,hw,high.eq,boost0,wax0,wax1,wax2,wax3]
   ·linarith only[o0,o1,y6,h.q.hi,y8,o4,t1,y4,av,hg,hw,high.eq,boost0,wax0,wax1,wax2]
   ·rcases h.uCases with q0|⟨q0,q8,j2,j1,j8⟩
    ·rcases step53 r (511) with q4|q4
     ·exfalso;linarith only[y8,y9,o4,h.b0,t1,hg,high.eq,wax0,q4]
     ·rcases splitGap53 h.q.hp (by decide) (255) with q1|q1
      ·exfalso;linarith only[y6,q4,q1]
      ·linarith only[o0,o5,y6,y8,h.b0,t1,y4,hw,boost0,q6,wax0,wax1,wax2,q0,q1]
    ·exfalso;linarith only[y8,y9,h.b0,t1,hg,hw,high.eq,wax0,j2]
   ·linarith only[o0,o1,o5,y6,y8,h.b0,t1,y4,y3,av,hg,la,high.eq,boost0,wax0,wax1]
   ·rcases h.uCases with q0|⟨q0,q8,j2,j1,j8⟩
    ·rcases splitGap53 h.q.hp (by decide) (204) with q4|q4
     ·linarith only[o0,y6,y8,h.b0,y4,av,hg,la,high.eq,boost0,wax0,wax1,wax2,wax3,q0,q4]
     ·linarith only[o0,y6,h.q.hi,y9,o9,t1,y4,cm,boost0,wax0,wax1,wax2,wax3,q0,q4]
    ·linarith only[o0,y6,y8,o9,t1,y4,y3,av,hg,high.eq,boost0,wax0,wax1,wax2,wax3,j2]
   ·rcases h.uCases with q0|⟨q0,q8,j2,j1,j8⟩
    ·rcases step53 r (358) with q4|q4
     ·rcases splitGap53 h.q.hp (by decide) (178) with q1|q1
      ·exfalso;linarith only[y6,y8,y9,o4,h.b0,hg,la,high.eq,wax0,q1]
      ·linarith only[o0,o1,o4,o9,t1,y4,y3,av,ie,high.eq,boost0,wax0,wax1,wax2,q4,q1]
     ·rcases h.vCases with q1|⟨q1,j5,f1,j9,f4,g1⟩
      ·linarith only[o0,o1,y6,h.q.hi,o9,t1,y4,cm,boost0,wax0,wax1,wax2,q0,q4,q1]
      ·rcases splitGap53 h.q.hp (by decide) (179) with q5|q5
       ·exfalso;linarith only[y6,hg,high.eq,wax0,j5,j9,q5]
       ·linarith only[o0,o1,y6,o9,y3,av,cm,ie,la,high.eq,boost0,wax0,wax1,wax2,j5,q5]
    ·linarith only[o0,o1,y6,y8,o9,t1,y4,y3,av,hg,high.eq,boost0,wax0,wax1,wax2,j2]
   ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j2,j1⟩|⟨q0,q8,j2,j1⟩|⟨q0,q8,j2,j1,j8⟩|⟨q0,q8,j2,j1,j8⟩
    ·linarith only[o5,y6,y9,o4,o9,y4,av,cm,lm,la,high.w5,boost0,boost1,wax0,wax1,wax2,q8]
    ·linarith only[o0,o5,y6,o4,o9,y4,av,cm,high.eq,high.w2,boost0,wax0,wax1,wax2,q8,j1]
    ·linarith only[o0,o5,y6,o9,y4,ut,cm,lm,high.w2,high.w5,boost0,boost1,wax0,wax1,wax2,q8,j1]
    ·linarith only[o5,y8,y9,o4,o9,y4,av,cm,lm,high.w5,boost0,wax0,wax1,wax2,j1,j8]
    ·linarith only[o5,y9,o4,o9,y4,re,av,cm,lm,high.w5,boost0,wax0,wax1,wax2,j1,j8]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j2,j1⟩|⟨q0,q8,j2,j1⟩|⟨q0,q8,j2,j1,j8⟩|⟨q0,q8,j2,j1,j8⟩
     ·linarith only[o1,o5,y6,y9,o4,o9,y4,av,cm,lm,high.w5,boost0,boost1,q6,wax0,wax1,q8]
     ·rcases step53 p (4213) with q4|q4
      ·linarith only[o1,o5,y8,y9,o9,av,cm,ie,high.eq,boost0,q6,wax0,wax1,j2,j1,q4]
      ·linarith only[o0,o1,o5,y6,o9,un,av,cm,lm,high.eq,high.w2,boost0,wax0,wax1,j2,q4]
     ·rcases h.vCases with q4|⟨q4,j0,j3,q7,f3,f6⟩
      ·linarith only[o0,o1,o5,y6,o9,ut,cm,lm,high.eq,boost0,wax0,wax1,q0,q8,j1,q4]
      ·linarith only[o0,o1,o5,y6,o9,av,cm,high.eq,high.w2,boost0,wax0,wax1,q8,j1,q4,j0]
     ·linarith only[o1,o5,y6,y8,o4,o9,av,cm,ie,lm,high.w5,boost0,q6,wax0,wax1,j1]
     ·linarith only[o1,o5,y6,y9,o9,av,cm,lm,high.w2,high.w5,boost0,q6,wax0,wax1,j1,j8]
    ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j2,j1⟩|⟨q0,q8,j2,j1⟩|⟨q0,q8,j2,j1,j8⟩|⟨q0,q8,j2,j1,j8⟩
     ·linarith only[o1,o5,y6,y9,o4,o9,y4,av,cm,lm,la,high.w5,boost0,boost1,wax1,ge8,q8]
     ·linarith only[o0,o1,o5,y6,y8,o9,y4,av,cm,high.eq,high.w2,boost0,wax1,ge8,q8,j1]
     ·linarith only[o0,o1,o5,y6,y9,o9,y4,ut,cm,lm,high.w2,high.w5,boost0,boost1,wax1,ge8,j1]
     ·linarith only[o1,o5,y9,o4,o9,y4,re,av,cm,lm,high.w5,boost0,wax1,ge8,j1,j8]
     ·linarith only[o0,o1,o5,y9,o4,o9,y4,av,cm,lm,high.w5,boost0,wax1,ge8,j1,j8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o1,o5,y6,o9,t1,y4,y3,av,la,high.eq,high.w2,high.w5,boost0,q6,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o1,o5,y6,o9,y4,y3,ut,av,lm,la,high.eq,high.w2,boost0,boost1,q6,j7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o1,o5,y6,o9,t1,y4,y3,av,cm,la,high.eq,high.w2,high.w5,boost0,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

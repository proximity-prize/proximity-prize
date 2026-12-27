import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G64Psi73skipex462a0n0sb:JRulesB72 .e .skip 64 ⟨369437556596666059878281693568,369437556596666059878281693568,-460826956189340233940339712000,44088569275154811848660108560,248868594648195593461989286640,-292957163923350405310649395200,-80998802382205764832298969840,0,33009870581009053289126816204,460826956189340233940339712000,8393489613299491431484515840,-83934896132994914314845158400,-99271612135282215753389430196,0,2224885728283645980706167904,7068509748854016798901943567,7685171108398397937095436431⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.floor;have y2:=h.pay.pos;have y4:=h.q.he.1;have y6:=h.q.hv.1;have y8:=h.q.hv.2;have y9:=h.q.hc;have o0:=h.q.hL;have o1:=h.q.hi;have o2:=h.q.hr;have o4:=h.q.hX;have o6:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q3,f2,g2⟩|⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3⟩
  ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
   ·linarith only[q2,erz,ezr,y9,o1,y2,q1,y6,q3,f2,g2,bzero]
   ·linarith only[q2,re,erz,ezr,y9,o1,y2,bone,un,q3,f2,g2,q1]
  ·rcases h.noGPay with q1|⟨q1,j0⟩|q1
   ·linarith only[y6,ez,az,hz.hw,y9,q1,y8,y2,um,bone,o0,o4,q3,bzero,q2]
   ·linarith only[j0,hz.hw,ez,az,o2,y9,erz,y8,bone,ezr,o0,o4,q3,y1,q2]
   ·rcases h.fix with q0|⟨q0,j2,j7⟩
    ·rcases h.zeros60 with ⟨q6,j3⟩|⟨q6,j3⟩|⟨q6,j3,j4,q9⟩|⟨q6,j3,j4,q9⟩|⟨q6,j3,j4,q9⟩|⟨q6,j3,j4,q9⟩|⟨q6,j3,j4,q9⟩
     ·exfalso;linarith only[q6,q0]
     ·linarith only[q1,o6,ez,ezr,q0,y9,j3,y4,o0,o4,q3,o1,bzero,q2]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j8⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q0]
      ·exfalso;linarith only[q4,j3]
      ·linarith only[q9,ezr,y4,erz,y9,hz.hw,j4,q0,un,o0,o4,q3,q4,bzero,q2]
      ·linarith only[q4,erz,y8,y9,hz.hw,y4,q0,ut,o0,o4,q3,o6,bzero,q2]
      ·linarith only[q4,un,y6,y9,ezr,o6,j8,q0,erz,o0,o4,q3,y4,bzero,q2]
      ·linarith only[q4,y8,y6,ezr,q0,y9,erz,y4,j4,ut,o0,o4,q3,bzero,q2]
      ·linarith only[q4,y8,y9,y4,erz,y6,ezr,q0,o0,o4,q3,o6,bzero,q2]
      ·linarith only[q4,q0,o6,erz,y6,y9,y4,y8,o0,o4,q3,ezr,bzero,q2]
     ·rcases h.zero66 with q4|q4|q4|q4
      ·exfalso;linarith only[q4,q0]
      ·exfalso;linarith only[j3,q4]
      ·rcases h.vCases with q7|⟨q7,f0,g3,f8,g4,g5⟩
       ·rcases h.alignedZero73 q6 j3 with ⟨q8,alignedPay⟩|⟨⟨q8,f3⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
        ·rcases alignedPay with j1|j1
         ·linarith only[q9,o2,y4,erz,y9,ezr,q8,q0,y6,o0,o4,q3,j1,bzero,q2]
         ·linarith only[j1,y6,y4,y9,erz,o6,q0,ut,o0,o4,q3,y8,bzero,q2]
        ·rcases alignedPay with j1|⟨j1,f9⟩
         ·linarith only[q9,f3,y4,o2,y9,ezr,erz,q0,y6,o0,o4,q3,j1,bzero,q2]
         ·linarith only[o6,f9,o2,y8,y9,y6,erz,q0,ut,o0,o4,q3,y4,bzero,q2]
        ·linarith only[q9,q8,y4,y9,ezr,o2,erz,q0,ut,o0,o4,q3,y8,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[q8,o2,y4,erz,y9,ezr,q9,q0,y6,o0,o4,q3,j1,bzero,q2]
         ·linarith only[j1,erz,y8,y9,y6,o6,y4,q0,ut,o0,o4,q3,o2,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[q8,o2,q9,y4,y9,ezr,erz,q0,y6,o0,o4,q3,j1,bzero,q2]
         ·linarith only[j1,y4,o6,erz,y9,y6,y8,q0,ut,o0,o4,q3,o2,bzero,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
        linarith only[q9,vr,ez,erz,y9,o1,ut,uv,q0,o0,o4,q3,f0,bzero,q2]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·exfalso;linarith only[q7,q0]
       ·exfalso;linarith only[j3,q7]
       ·linarith only[q9,erz,y6,o2,y9,q4,q7,q0,ut,o0,o4,q3,y4,bzero,q2]
       ·linarith only[q9,f0,q4,y6,o2,y9,y4,ezr,q0,o0,o4,q3,erz,bzero,q2]
       ·linarith only[q9,q7,q4,o2,y9,y6,y4,ezr,q0,o0,o4,q3,erz,bzero,q2]
       ·linarith only[q7,q4,y4,ezr,o2,y9,q9,q0,y6,o0,o4,q3,erz,bzero,q2]
       ·linarith only[q7,q4,o1,y4,j4,y9,ut,ezr,q0,o0,o4,q3,erz,bzero,q2]
     ·linarith only[q9,y8,y6,erz,y9,j4,ez,q0,ut,o0,o4,q3,o2,bzero,q2]
     ·rcases h.vCases with q4|⟨q4,j8,f4,f1,f7,g0⟩
      ·rcases h.neg hz with q7|⟨q7,f0⟩
       ·rcases h.alignedZero73 q6 j3 with ⟨q8,alignedPay⟩|⟨⟨q8,f3⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
        ·rcases alignedPay with j1|j1
         ·linarith only[q9,hz.hw,ut,y4,y9,q8,o2,q0,erz,o0,o4,q3,j1,bzero,q2]
         ·linarith only[j1,y6,y8,y9,y4,o6,q0,ut,o0,o4,q3,erz,bzero,q2]
        ·rcases alignedPay with j1|⟨j1,f9⟩
         ·linarith only[f3,o2,q8,y4,y9,ezr,erz,q0,y6,o0,o4,q3,j1,bzero,q2]
         ·linarith only[f9,o6,y4,y9,ezr,erz,q0,y6,o0,o4,q3,y8,bzero,q2]
        ·linarith only[q9,q8,y4,hz.hw,y9,erz,o2,q0,ut,o0,o4,q3,y8,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[q8,o2,y4,erz,y9,ezr,q9,q0,y6,o0,o4,q3,j1,bzero,q2]
         ·linarith only[j1,hz.hw,y4,y8,y9,erz,o6,q0,ut,o0,o4,q3,o2,bzero,q2]
        ·rcases alignedPay with j1|j1
         ·linarith only[q8,o2,y4,erz,y9,ezr,q9,q0,y6,o0,o4,q3,j1,bzero,q2]
         ·linarith only[j1,hz.hw,y4,y8,y9,erz,o6,q0,ut,o0,o4,q3,o2,bzero,q2]
       ·rcases h.zero67 with q8|q8|q8|⟨q8,f3⟩|q8|q8|q8
        ·exfalso;linarith only[q0,q8]
        ·exfalso;linarith only[q8,j3]
        ·linarith only[o6,q0,o1,re,ut,y9,q4,q8,o2,q7,o0,o4,q3,bzero,q2]
        ·linarith only[re,f3,y4,o6,y9,q7,o1,q4,q0,ut,o0,o4,q3,bzero,q2]
        ·linarith only[o2,q8,re,q7,y9,av,o1,q4,q0,un,o0,o4,q3,bzero,q2]
        ·linarith only[q8,re,o1,q7,y9,o6,o2,q4,q0,ut,o0,o4,q3,bzero,q2]
        ·linarith only[q8,re,o1,q7,y9,o6,o2,q4,q0,ut,o0,o4,q3,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
       linarith only[q9,q1,ez,y4,y9,o1,vr,uv,q0,o0,o4,q3,j8,bzero,q2]
     ·rcases h.vCases with q4|⟨q4,j8,f4,f1,f7,g0⟩
      ·rcases h.alignedZero73 q6 j3 with ⟨q7,alignedPay⟩|⟨⟨q7,f0⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
       ·rcases alignedPay with q8|q8
        ·linarith only[q9,erz,ut,o2,y9,q7,hz.hw,q0,y4,o0,o4,q3,q8,bzero,q2]
        ·linarith only[q8,y6,ez,y9,y4,o6,q0,ut,o0,o4,q3,erz,bzero,q2]
       ·rcases alignedPay with q8|⟨q8,f3⟩
        ·linarith only[q9,f0,o2,y4,y9,ezr,erz,q0,y6,o0,o4,q3,q8,bzero,q2]
        ·linarith only[f3,o6,y4,y9,ezr,erz,q0,y6,o0,o4,q3,y8,bzero,q2]
       ·linarith only[q9,q7,y4,hz.hw,y9,erz,y8,q0,ut,o0,o4,q3,o2,bzero,q2]
       ·rcases alignedPay with q8|q8
        ·linarith only[q7,erz,y4,o2,y9,ezr,q9,q0,y6,o0,o4,q3,q8,bzero,q2]
        ·linarith only[q8,y8,y4,hz.hw,y9,erz,o6,q0,ut,o0,o4,q3,o2,bzero,q2]
       ·rcases alignedPay with q8|q8
        ·linarith only[q7,erz,y4,o2,y9,ezr,q9,q0,y6,o0,o4,q3,q8,bzero,q2]
        ·linarith only[q8,y8,o2,hz.hw,y9,erz,o6,q0,ut,o0,o4,q3,y4,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
       linarith only[q9,q1,ez,y4,y9,o1,vr,uv,q0,o0,o4,q3,j8,bzero,q2]
    ·linarith only[j7,hz.hw,ez,az,o2,y9,erz,y8,bone,o0,o4,q3,ezr,q1,q2]
  ·rcases h.noGPay with q1|⟨q1,j0⟩|q1
   ·exfalso;linarith only[hz.hw,y4,az,q1,h.b0,y6,y8,h.so,q2]
   ·linarith only[j0,hz.hw,ez,az,o2,y9,erz,y8,bone,ezr,o0,o4,q3,y1,q2]
   ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,j5⟩|⟨q0,j2,j7,j5⟩|⟨q0,j2,j7,j5⟩|⟨q0,j2,j7,j5⟩|⟨q0,j2,j7,j5⟩
    ·linarith only[j2,hz.hw,ez,az,o2,y9,erz,y8,bone,o0,o4,q3,ezr,q1,q2]
    ·linarith only[q1,o6,ez,ezr,q0,y9,j2,y4,o0,o4,q3,o1,bzero,q2]
    ·linarith only[j5,erz,y6,y8,y9,hz.hw,o6,q0,ut,o0,o4,q3,bzero,q2]
    ·linarith only[j5,ezr,ez,erz,y9,o1,q0,un,h.q.he.2,o0,o4,q3,o6,bzero,q2]
    ·linarith only[j5,y8,y6,erz,y9,j7,ez,q0,ut,o0,o4,q3,o2,bzero,q2]
    ·linarith only[j5,q1,ez,o1,y9,ezr,q0,y4,o0,o4,q3,o6,bzero,q2]
    ·linarith only[j5,q1,ez,o1,y9,ezr,q0,y4,o0,o4,q3,o6,bzero,q2]
  ·rcases h.noGPay with q1|⟨q1,j0⟩|q1
   ·exfalso;linarith only[h.so,hz.hw,y4,az,q1,h.b0,y6,y8,q2]
   ·linarith only[j0,hz.hw,ez,az,o2,y9,erz,y8,bone,ezr,o0,o4,q3,y1,q2]
   ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,j5⟩|⟨q0,j2,j7,j5⟩|⟨q0,j2,j7,j5⟩|⟨q0,j2,j7,j5⟩|⟨q0,j2,j7,j5⟩
    ·linarith only[j2,hz.hw,ez,az,o2,y9,erz,y8,bone,o0,o4,q3,ezr,q1,q2]
    ·linarith only[q1,o6,ez,ezr,q0,y9,j2,y4,o0,o4,q3,o1,bzero,q2]
    ·linarith only[j5,erz,y6,y8,y9,hz.hw,o6,q0,ut,o0,o4,q3,bzero,q2]
    ·linarith only[j5,ezr,ez,erz,y9,o1,q0,un,h.q.he.2,o0,o4,q3,o6,bzero,q2]
    ·linarith only[j5,y8,y6,erz,y9,j7,ez,q0,ut,o0,o4,q3,o2,bzero,q2]
    ·linarith only[j5,q1,ez,o1,y9,ezr,q0,y4,o0,o4,q3,o6,bzero,q2]
    ·linarith only[j5,q1,ez,o1,y9,ezr,q0,y4,o0,o4,q3,o6,bzero,q2]
  ·linarith only[ez,kwz,y9,o1,uk,y2,uv,bone,o0,o4,q3,kz,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.floor;have y2:=h.pay.pos;have y5:=h.q.he.2;have o0:=h.q.hL;have o1:=h.q.hi;have o4:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3,f2⟩|⟨q2,q3,f2⟩|⟨q2,q3⟩
  ·rcases hf with q1|q1
   ·linarith only[o1,q1,ie,y5,y1,h.q.hc,av,uk,y2,bone,o0,o4,q3,uv,bzero,hg]
   ·linarith only[q2,q1,ie,h.so,o1,h.q.hc,h.b0,h.q.he.1,av,y2,bone,un,o0,o4,q3,bzero,hg]
  ·rcases h.far1 hg more q2 with q1|q1
   ·linarith only[h.so,q2,o1,her,gr,h.b0,ie,y2,uv,bone,o0,q1,q3,h.q.he.1,bzero,cm]
   ·linarith only[h.so,q2,o1,gr,ie,h.b0,cm,y2,uv,bone,o0,o4,q3,h.q.he.1,bzero,q1]
  ·rcases id hp with q1|⟨q1,j0⟩|q1
   ·exfalso;linarith only[q1,q2]
   ·linarith only[y2,h.so,ie,her,gr,h.b0,h.q.hc,cm,o1,bone,j0,o4,f2,um,bzero,q2]
   ·linarith only[hw,y1,ie,her,gr,av,cm,o1,uv,bone,o0,o4,f2,y5,bzero,q1]
  ·linarith only[hw,y1,ie,av,her,gr,bone,cm,uv,o1,o0,o4,f2,y5,bzero,q2]
  ·linarith only[q2,y1,ie,av,her,gr,uv,cm,o1,bone,o0,o4,q3,y5,bzero,hw]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y2:=h.pay.pos;have y4:=h.q.he.1;have y9:=h.q.hc;have o1:=h.q.hi;have o9:=h.b0;have t0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with q5|q5
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) q5 cost cost jetCost (by decide) (by decide) (by decide)
   simp only[JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q1|q1
    ·have q0:=q1
     linarith only[hk,y4,t0,h.q.ha,q1,y9,o9,ie,o1,y2,av,bone,wax0,hX,wax1,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with q0|⟨q0,j2⟩
     ·have q6:=q1
      linarith only[t0,hk,o1,q1,y9,o9,ie,y2,uv,bone,wax0,hX,wax1,lmu,y4,bzero,hg]
     ·have q6:=q1
      exfalso;linarith only[j2,wax0,hg]
   ·rcases nu with q1|q1
    ·have q0:=q1
     linarith only[hk,y4,t0,h.q.ha,q1,y9,o9,ie,o1,y2,av,bone,wax3,wax0,hg,xmu,bzero,wax1]
    ·rcases nearDiv53 nuq with q0|⟨q0,j2⟩
     ·linarith only[t0,hk,o1,q1,q5,o9,ie,y2,uv,bone,wax3,lmu,cm,y4,xmu,bzero,q0]
     ·have q6:=q1
      exfalso;linarith only[j2,wax0,hg]
   ·rcases nu with q1|q1
    ·linarith only[hk,re,t0,uk,h.q.hr,y9,o9,ie,o1,y2,av,bone,cm,q1,xmu,lmu,bzero,wax3]
    ·rcases nearDiv53 nuq with q0|⟨q0,j2⟩
     ·linarith only[t0,hk,o1,q0,q5,o9,ie,y2,uv,bone,cm,q1,xmu,y4,lmu,bzero,wax3]
     ·have q6:=q1
      exfalso;linarith only[j2,wax0,hg]
   ·rcases nu with q1|q1
    ·linarith only[hk,re,t0,uk,q1,y9,o9,ie,o1,y2,av,bone,h.q.hr,cm,xmu,lmu,bzero,wax2]
    ·have q0:=q1
     obtain ⟨q6,j3,j4⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with q4|q4
     ·rcases h.vCases with q7|⟨q7,f0,g3,f8,g4,g5⟩
      ·linarith only[h.q.hK,hk,y4,q7,q5,o1,y2,q4,cm,wax0,ur,wax1,bzero,wax2]
      ·have vr:=hv q7
       linarith only[t0,hk,uv,q5,o9,o1,ie,y2,q7,q4,cm,wax0,rv,wax1,bzero,wax2]
     ·linarith only[h.q.hK,hk,y4,q4,o1,q5,ie,y2,bone,un,cm,wax0,rv,wax1,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q1|q1
   ·rcases nu with q0|q0
    ·linarith only[hk,y4,t0,h.q.ha,q1,o1,o9,ie,cm,y2,av,bone,y,hX,xmu3,lmu3,q0,bzero,q5]
    ·linarith only[cm,hk,o1,q0,y4,q1,t0,o9,ie,rv,bone,y,ur,y2,xmu3,av,lmu3,bzero,q5]
   ·rcases nu with q0|q0
    ·linarith only[cm,hk,o1,q1,h.q.ha,q0,t0,o9,y4,ie,xmu3,bone,y2,lmu,y,av,xmu,bzero,q5]
    ·linarith only[t0,hk,o1,q1,ie,o9,cm,y2,uv,bone,y,rv,xmu3,lmu3,ur,q0,bzero,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.floor;have y2:=h.pay.pos;have y4:=h.q.he.1;have y5:=h.q.he.2;have y6:=h.q.hv.1;have y8:=h.q.hv.2;have y9:=h.q.hc;have o0:=h.q.hL;have o1:=h.q.hi;have o3:=h.q.ha;have o4:=h.q.hX;have o9:=h.b0;have t0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,f5⟩|⟨q5,f5⟩|⟨q5,f5⟩
  ·have extraJ:=mainJ q5
   simp only[Main,JSpec72,eSpec] at extraJ
   have extra:=mainY q5
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,o9,y8,y6,t0,o3,wax0,hg]
   ·exfalso;linarith only[y6,o3,y8,wax0,o9,hw,t0,high.eq,hg]
   ·linarith only[hw,y6,bone,av,ie,t0,y9,o9,o3,hg,high.eq,y2,wax1,o4,wax2,bzero,wax0]
   ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·rcases step53 r (57) with q0|q0
     ·linarith only[ie,high.eq,y6,o3,t0,y9,o9,q0,hg,y2,av,q1,o0,o4,wax1,bzero,wax0]
     ·rcases h.uCases with q6|⟨q6,j3,j4,q9,f6⟩
      ·rcases h.vCases with q4|⟨q4,j8,f4,f1,f7,g0⟩
       ·rcases step53 k (35) with q7|q7
        ·linarith only[y2,y6,t0,q6,q7,q0,q5,o9,ie,cm,q1,o0,o4,wax1,bzero,wax0]
        ·linarith only[cm,q0,o1,q1,y2,q5,q7,q4,wax0,q6,o0,o4,wax1,bzero,ie]
       ·linarith only[q4,t0,hg,q6,o1,y2,y9,o9,j8,wax0,high.eq,q1,o0,o4,wax1,bzero,ie]
      ·rcases step53 r (59) with q4|q4
       ·linarith only[y2,t0,q4,um,ie,y9,o9,wax0,j4,hg,high.eq,q1,o0,o4,wax1,y6,bzero]
       ·linarith only[y4,q4,q1,cm,uv,q5,o9,wax0,t0,o1,y6,o0,o4,wax1,y2,bzero]
    ·rcases step53 r (57) with q0|q0
     ·linarith only[q1,high.eq,bone,o3,t0,y9,o9,un,hg,y2,y6,ie,o0,o4,wax1,q0,wax0]
     ·rcases h.vCases with q6|⟨q6,j3,j4,q9,f6,g6⟩
      ·linarith only[cm,q0,o1,t0,y2,q1,q5,o9,un,q6,wax0,bone,o0,o4,wax1,ie]
      ·exfalso;linarith only[q1,un,f6]
   ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (25) with q0|q0
     ·linarith only[q0,high.eq,o3,o9,t0,y9,av,y2,hg,la,y6,q1,wax1,wax2,wax3,bzero,wax0]
     ·rcases h.uCases with q6|⟨q6,j3,j4,q9,f6⟩
      ·linarith only[q0,ie,t0,q5,o9,y2,q1,o1,cm,y4,wax1,wax2,wax3,q6,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (26) with q4|q4
       ·linarith only[t0,high.eq,hg,j4,o9,y9,o1,q4,y2,y6,q1,wax1,wax2,wax3,uv,bzero,wax0]
       ·linarith only[y4,q4,uv,t0,o1,q5,y6,cm,o9,q1,wax1,wax2,wax3,y2,bzero,wax0]
    ·linarith only[o9,high.eq,t0,y4,o1,y9,q1,y2,hg,bone,un,ie,wax1,wax2,wax3,av,wax0]
   ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
     ·rcases step53 r (44) with q6|q6
      ·exfalso;linarith only[y8,y6,t0,q6,o3,high.eq,o9,hg,wax0]
      ·rcases h.uCases with q4|⟨q4,j8,f4,f1,f7⟩
       ·rcases h.vCases with q7|⟨q7,f0,g3,f8,g4,g5⟩
        ·linarith only[q6,high.eq,y2,q4,la,y9,o9,q7,q0,hg,av,q1,o0,wax1,wax2,bzero,wax0]
        ·exfalso;linarith only[y5,high.eq,f0,f8,hg,q0,wax0]
       ·exfalso;linarith only[t0,high.eq,y5,y6,f4,o9,hg,y8,q0,wax0]
     ·rcases h.uCases with q6|⟨q6,j3,j4,q9,f6⟩
      ·linarith only[q0,q6,ie,q5,o9,y2,y4,o1,t0,q1,o0,wax1,wax2,cm,bzero,wax0]
      ·rcases step53 r (46) with q4|q4
       ·exfalso;linarith only[o9,high.eq,t0,j4,ie,q4,q0,y6,hg,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (23) with q7|q7
        ·linarith only[y2,y6,t0,q4,q5,uv,cm,o1,o9,q1,o0,wax1,wax2,q7,bzero,wax0]
        ·linarith only[q7,y6,uv,cm,q5,o1,y4,t0,o9,q1,o0,wax1,wax2,y2,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
     ·rcases step53 r (44) with q6|q6
      ·exfalso;linarith only[y8,y6,t0,o3,high.eq,hg,o9,q6,wax0]
      ·linarith only[la,high.eq,q6,bone,av,y9,o9,q1,hg,y2,un,y8,o0,wax1,wax2,q0,wax0]
     ·linarith only[q0,q1,q5,bone,o9,y2,un,o1,y4,ie,o0,wax1,wax2,t0,cm,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j9,j6⟩|⟨q1,j0,j9,j6⟩|⟨q1,j0,j9,j6,g1⟩|⟨q1,j0,j9,j6,g1⟩
     ·linarith only[j0,av,y4,high.w2,ie,q5,lm,cm,high.eq,bone,o1,o0,o4,y7,y1,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q0|q0
      ·rcases step53 r (42) with q6|q6
       ·exfalso;linarith only[lm,y8,j0,q6,y6,hg,high.eq,o3]
       ·rcases h.vCases with q4|⟨q4,j8,f4,f1,f7,g0⟩
        ·rcases step53 p (478) with q7|q7
         ·exfalso;linarith only[j6,j0,y8,high.eq,y6,q5,y5,q7,q0,wax0]
         ·rcases step53 k (69) with q8|q8
          ·linarith only[high.eq,q0,q8,y8,q6,q5,cm,j9,wax0,q1,ut,o0,o4,y7,bzero,q7]
          ·linarith only[j6,q0,o1,av,y5,hg,y9,q8,high.eq,eq7,q1,un,o0,o4,y7,bzero]
        ·exfalso;linarith only[y8,high.eq,j8,q4,hg,high.w2,q0,y5]
      ·rcases h.vCases with q6|⟨q6,j3,j4,q9,f6,g6⟩
       ·rcases h.highCash64 high with ⟨q4,j8⟩|q4|⟨q4,j8,f4,f1⟩|⟨q4,j8,f4,f1⟩
        ·exfalso;linarith only[q4,q1]
        ·linarith only[j6,y4,ie,o1,q5,cm,high.eq,q0,q1,ut,o0,o4,y7,q4,bzero,wax0]
        ·linarith only[f1,j0,q6,o1,y4,q5,cm,high.eq,q1,ut,o0,o4,y7,q0,bzero,wax0]
        ·linarith only[f1,q6,j0,o1,high.eq,q5,cm,q1,ut,o0,o4,y7,q0,bzero,wax0]
       ·linarith only[j6,o1,ie,q6,q5,cm,high.eq,q0,uv,q1,o0,o4,y7,j3,bzero,wax0]
     ·rcases h.vCases with q0|⟨q0,j2,j7,j5,g7,g8⟩
      ·rcases h.highCash64 high with ⟨q6,j3⟩|q6|⟨q6,j3,j4,q9⟩|⟨q6,j3,j4,q9⟩
       ·exfalso;linarith only[q6,q1]
       ·rcases step53 k (69) with q4|q4
        ·exfalso;linarith only[high.eq,q0,lm,q5,y5,j0,q4,wax0]
        ·linarith only[j6,q4,o1,q0,y9,high.eq,eq7,q1,ut,o0,o4,y7,bzero,cm]
       ·linarith only[q0,cm,high.eq,q9,j0,q5,o1,j4,q1,ut,o0,o4,y7,j3,bzero,wax0]
       ·rcases step53 k (69) with q4|q4
        ·exfalso;linarith only[lm,q0,q5,y5,j0,q4,high.eq,wax0]
        ·linarith only[q9,high.eq,cm,y9,q4,q0,q1,ut,o0,o4,y7,o1,bzero,eq7]
      ·exfalso;linarith only[o1,j9,high.w2,y5,q0,j2]
     ·linarith only[j6,y6,cm,high.eq,j0,q5,y4,lm,q1,ut,o0,o4,y7,ie,bzero,wax0]
     ·linarith only[j6,y4,cm,j0,high.eq,q5,y6,lm,q1,ut,o0,o4,y7,ie,bzero,wax0]
    ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j9,j6⟩|⟨q1,j0,j9,j6⟩|⟨q1,j0,j9,j6,g1⟩|⟨q1,j0,j9,j6,g1⟩
     ·linarith only[j0,av,y4,high.w2,ie,q5,cm,high.eq,lm,bone,o1,o0,o4,wax1,y1,ge8]
     ·linarith only[j6,high.eq,y6,j0,y4,q5,cm,o1,high.w2,q1,ut,o0,o4,wax1,bzero,ge8]
     ·linarith only[j6,ie,cm,high.w5,o1,q5,high.w2,y5,q1,ut,o0,o4,wax1,high.eq,bzero,ge8]
     ·linarith only[j6,lm,y4,high.eq,j0,q5,y6,cm,q1,ut,o0,o4,wax1,ie,bzero,ge8]
     ·linarith only[j6,y6,cm,j0,y4,q5,high.eq,lm,q1,ut,o0,o4,wax1,ie,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   linarith only[av,high.eq,y4,f5,high.w2,lm,o9,o1,t0,y2,bone,ie,o0,o4,y,bzero,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   rcases hb3 q5 with q1|⟨q1,j0,j9⟩|q1
   ·linarith only[av,f5,y4,q1,o1,high.eq,o9,ie,t0,y2,bone,un,o0,o4,y,bzero,q5]
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[y2,f5,o1,av,o3,high.eq,y4,o9,ie,q5,q0,t0,j0,j9,y,bzero,q1]
    ·linarith only[q0,f5,o1,av,y4,high.eq,high.w2,o9,bone,t0,un,y2,j0,j9,y,y6,q5]
   ·linarith only[q1,q5,o1,lm,ie,high.eq,y1,y4,cm,high.w2,av,bone,o0,o4,y,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   linarith only[av,high.eq,y4,high.w2,f5,lm,o9,o1,t0,y2,bone,ie,o0,o4,y,bzero,cm]

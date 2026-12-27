import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay72PriceProofA6463x266gen71br14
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
theorem pay72PriceProofA6463x266gen71br14 {P:ℤ} (hp0:64≤P):Rules53 .a P ⟨7169639453,3000,-13478694416,3074580926,3664768182,-3131466363,-357860259,495001128,2304739433,120,52339180,200,-3480388627,1106274938,178675377,0,184379155⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o0:=h.pay.pole.1;have o3:=h.pay.pos;have o4:=h.q.he.1;have o6:=h.q.hv.1;have o7:=h.q.hv.2;have o8:=h.q.hc;have o9:=h.q.hL;have t1:=h.q.hr;have t6:=h.cz;have t7:=h.bi;have t9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q4,q8,j1⟩|⟨q2,q4,q8,j1,j9⟩|⟨q2,q4⟩|⟨q2,q4,q8⟩|⟨q2,q4⟩|⟨q2,q4,q8⟩|⟨q2,q4,q8⟩|⟨q2,q4⟩
  ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,q9,j0⟩|⟨q0,q5,q9,j0⟩|⟨q0,q5,q9,j0⟩|⟨q0,q5,q9,j0⟩|⟨q0,q5,q9,j0⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
    ·linarith only[o8,o4,o7,t7,t9,t6,o3,uv,av,uk,ay,ezr,q4,j1,q0,q3]
    ·linarith only[o8,o4,o6,o7,t7,t9,t6,o3,un,yn,ezr,q2,q4,j1,q3]
   ·rcases step53 k (-1) with q3|q3
    ·linarith only[o8,o6,o7,t1,t9,t6,o3,ut,yn,ez,q2,q4,j1,q0,q3]
    ·rcases h.vCases with q1|⟨q1,j4,f4,f7,f8,f5⟩
     ·linarith only[o8,t1,t7,t6,o3,re,ut,ue,yn,q2,q4,j1,q0,q3,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[o8,h.q.hi,t7,t6,o3,o0,yn,q2,q4,j1,q5,q1,j4,f5,ve,vr]
   ·linarith only[o8,o7,t7,t9,t6,o3,o0,un,av,yn,ezr,q2,q4,j1,q5,q9]
   ·linarith only[o8,o4,o7,t7,t6,o3,o0,ut,av,yn,erz,q2,q4,j1,q5,q9]
   ·linarith only[o8,o4,o7,t7,t9,t6,o3,o0,un,yn,ezr,q2,q4,j1,q5,q9]
   ·linarith only[o8,o4,o7,t7,t6,ut,av,yn,erz,q2,q4,j1,q0,q5,q9,j0]
   ·linarith only[o8,o4,o7,t7,t9,t6,ut,yn,erz,q2,q4,j1,q0,q5,q9,j0]
  ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,q9,j0⟩|⟨q0,q5,q9,j0⟩|⟨q0,q5,q9,j0⟩|⟨q0,q5,q9,j0⟩|⟨q0,q5,q9,j0⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
    ·linarith only[o8,o4,o7,t7,t9,o3,uv,av,uk,ay,hmin,ezr,q4,j1,j9,q0,q3]
    ·linarith only[o8,o4,o6,o7,t7,t9,o3,un,yn,hmin,ezr,q2,q4,j1,j9,q3]
   ·rcases step53 k (-1) with q3|q3
    ·linarith only[o8,o6,o7,t1,t9,o3,ut,yn,hmin,ez,q2,q4,j1,j9,q0,q3]
    ·rcases h.vCases with q1|⟨q1,j4,f4,f7,f8,f5⟩
     ·linarith only[o8,t1,t7,o3,re,ut,ue,yn,hmin,q2,q4,j1,j9,q0,q3,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[o8,h.q.hi,t7,o3,o0,yn,hmin,q2,q4,j1,j9,q5,q1,j4,f5,ve,vr]
   ·linarith only[o8,o7,t7,t9,o3,o0,un,av,yn,hmin,ezr,q2,q4,j1,j9,q5,q9]
   ·linarith only[o8,o4,o7,t7,o3,o0,ut,av,yn,hmin,erz,q2,q4,j1,j9,q5,q9]
   ·linarith only[o8,o4,o7,t7,t9,o3,o0,un,yn,hmin,ezr,q2,q4,j1,j9,q5,q9]
   ·linarith only[o8,o4,o7,t7,ut,av,yn,hmin,erz,q2,q4,j1,j9,q0,q5,q9,j0]
   ·linarith only[o8,o4,o7,t7,t9,ut,yn,hmin,erz,q2,q4,j1,j9,q0,q5,q9,j0]
  ·rcases h.noGPay with q0|⟨q0,q5⟩|q0
   ·linarith only[o8,o9,o6,o7,t7,t6,o3,um,ut,ay,hmin,erz,az,hz.hw,q2,q4,q0]
   ·linarith only[o8,o9,o4,o7,t7,t6,un,av,yn,hmin,ezr,erz,hz.hw,q2,q4,q0,q5]
   ·rcases h.zeros60 with ⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7,j6,j3⟩|⟨q3,q7,j6,j3⟩|⟨q3,q7,j6,j3⟩|⟨q3,q7,j6,j3⟩|⟨q3,q7,j6,j3⟩
    ·linarith only[o8,o9,o4,o7,t7,t6,un,av,yn,hmin,ezr,erz,hz.hw,q2,q4,q3,q7]
    ·linarith only[o8,o9,o4,o7,t7,t6,h.limit,o0,un,uv,ay,hmin,ezr,q2,q4,q0,q7]
    ·linarith only[o8,o9,o4,o6,o7,t1,t7,t6,ut,yn,ay,hmin,erz,q2,q4,q3,j3]
    ·linarith only[o8,o9,o4,o7,t1,t7,t6,h.limit,o0,ut,ay,hmin,ezr,erz,q2,q4,j3]
    ·linarith only[o8,o9,o4,o7,t1,t7,t6,ut,yn,hmin,erz,hz.hw,q2,q4,q3,j6,j3]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j4⟩|q1|q1|q1
     ·exfalso;linarith only[q3,q1]
     ·exfalso;linarith only[q7,q1]
     ·linarith only[o8,o9,o4,o6,o7,t1,t7,t6,ut,ay,hmin,erz,q2,q4,q3,j3,q1]
     ·linarith only[o8,o9,o4,o7,t1,t7,t6,ut,ay,hmin,ezr,erz,q2,q4,q3,q1,j4]
     ·linarith only[o8,o9,o4,o7,t1,t7,t6,ut,ay,hmin,ezr,erz,q2,q4,q3,j3,q1]
     ·linarith only[o8,o9,o4,o7,t1,t7,t6,ut,ay,hmin,ezr,erz,q2,q4,q3,j3,q1]
     ·linarith only[o8,o9,o4,o7,t1,t7,t6,ut,ay,hmin,ezr,erz,q2,q4,q3,j3,q1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j4⟩|q1|q1|q1
     ·exfalso;linarith only[q3,q1]
     ·exfalso;linarith only[q7,q1]
     ·linarith only[o8,o9,o4,o6,o7,t1,t7,t6,ut,ay,hmin,erz,q2,q4,q3,j3,q1]
     ·linarith only[o8,o9,o4,o7,t1,t7,t6,ut,ay,hmin,ezr,erz,q2,q4,q3,q1,j4]
     ·linarith only[o8,o9,o4,o7,t1,t7,t6,ut,ay,hmin,ezr,erz,q2,q4,q3,j3,q1]
     ·linarith only[o8,o9,o4,o7,t1,t7,t6,ut,ay,hmin,ezr,erz,q2,q4,q3,j3,q1]
     ·linarith only[o8,o9,o4,o7,t7,t6,o0,un,ay,hmin,ezr,erz,hz.hw,q2,q4,j3,q1]
  ·linarith only[o8,o9,o4,o6,o7,t1,t7,ut,yn,rb,hmin,ezr,erz,q2,q4,q8]
  ·linarith only[o8,o9,o4,o7,t7,t6,o0,un,yn,rb,hmin,ezr,erz,hz.hw,q2,q4]
  ·rcases h.vCases with q0|⟨q0,q5,q9,j0,f6,f9⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with q3|q3
    ·exfalso;linarith only[o6,ez,kwz,q3]
    ·rcases h.uCases with q1|⟨q1,j4,f4,f7,f8⟩
     ·rcases h.zeros60 with ⟨j2,j7⟩|⟨j2,j7⟩|⟨j2,j7,f1,f2⟩|⟨j2,j7,f1,f2⟩|⟨j2,j7,f1,f2⟩|⟨j2,j7,f1,f2⟩|⟨j2,j7,f1,f2⟩
      ·rcases splitGap53 h.modT (by decide) (0) with j5|j5
       ·exfalso;linarith only[q1,j2,j5]
       ·linarith only[o8,o9,o4,o7,t7,t9,t6,o3,yn,hmin,q2,q8,q0,q3,q1,j5]
      ·rcases step53 k (-1) with j5|j5
       ·linarith only[o8,o9,o4,o6,o7,t9,t6,o3,o0,yn,hmin,q2,q8,q3,q1,j5]
       ·linarith only[o8,o9,o4,t7,t6,o3,o0,yn,hmin,kwz,q2,q8,q0,q3,q1,j5]
      ·linarith only[o8,o9,h.q.he.2,t7,t9,t6,o3,o0,ay,hmin,ez,q2,q8,q0,q1,j7,f1]
      ·linarith only[o8,o9,t7,t9,t6,o3,o0,ay,hmin,ez,q2,q8,q0,q1,j7,f1,f2]
      ·linarith only[o8,o9,h.q.he.2,t7,t9,t6,o3,o0,ay,hmin,ez,q2,q8,q0,q1,j7,f1]
      ·linarith only[o8,o9,o7,t7,t9,t6,o0,ay,hmin,ez,q2,q8,q0,q1,j7,f1,f2]
      ·linarith only[o8,o9,o7,t7,t9,t6,o0,ay,hmin,ez,q2,q8,q0,q1,j7,f1,f2]
     ·rcases h.cash67 with j2|⟨j2,j7⟩
      ·exfalso;linarith only[j4,j2]
      ·linarith only[o8,o9,o7,t7,t6,uk,ay,hmin,ez,q2,q8,q0,q3,q1,j4,f4,j7]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
    rcases h.neg hz with q3|⟨q3,q7⟩
    ·linarith only[o8,o9,h.q.hi,t7,t6,o3,o0,yn,hmin,q2,q8,q0,j0,f9,ve,q3]
    ·rcases splitMultiple53 hwke (by decide) (0) with q1|q1
     ·exfalso;linarith only[q0,ve,q7,q1]
     ·linarith only[o8,o9,o4,h.q.hi,t7,t6,o3,o0,yn,hmin,q2,q8,q0,f9,q3,q1]
  ·linarith only[o8,o9,o7,t7,o3,ut,uv,av,uk,ay,hmin,ez,kz,kwz,q2,q4,q8]
  ·linarith only[o8,o9,o7,t7,t6,o3,ut,uv,av,uk,ay,hmin,ez,kz,kwz,q2,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o0:=h.pay.pole.1;have o3:=h.pay.pos;have o5:=h.q.he.2;have o7:=h.q.hv.2;have o9:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q4⟩|⟨q2,q4,q8⟩|⟨q2,q4,q8⟩|⟨q2,q4⟩
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,o9,o5,h.q.hi,o7,h.bi,h.so,h.cz,o3,o0,ut,uk,yn,hmin,hg,q4,q0]
   ·linarith only[h.q.hc,o9,o5,h.q.hv.1,o7,h.q.ha,h.bi,h.so,h.cz,o3,o0,av,yn,hmin,hg,q2,q4,q0]
  ·rcases hf with q0|q0
   ·linarith only[h.q.hc,o9,o5,o7,h.bi,h.so,h.cz,o3,ut,uv,av,yn,ay,hmin,hg,q2,q8,q0]
   ·linarith only[h.q.hc,o9,o5,h.q.hv.1,o7,h.bi,h.so,h.cz,o3,o0,un,av,yn,hmin,hg,q4,q8,q0]
  ·linarith only[h.q.hi,o7,h.bi,h.so,h.cz,o3,ut,uv,av,ay,cm,hmin,ie,gr,her,q2,q4,q8]
  ·linarith only[o9,o5,h.q.hi,o7,h.bi,h.cz,h.pay.floor,ut,uv,av,ay,cm,hmin,gr,her,hw,q2,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o0:=h.pay.pole.1;have o3:=h.pay.pos;have o5:=h.q.he.2;have o6:=h.q.hv.1;have o7:=h.q.hv.2;have o8:=h.q.hc;have t6:=h.cz;have t7:=h.bi;have t9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o8,o5,o6,o7,h.q.ha,t7,t9,t6,o3,o0,av,yn,hmin,hg,hk,lmu,wax0,wax1,q0]
    ·linarith only[o8,o5,o7,t7,t9,t6,o3,ut,uv,av,yn,ay,hmin,hg,hk,lmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o8,o5,o6,o7,h.q.ha,t7,t9,t6,o3,o0,av,yn,hmin,hg,hk,wax0,wax1,wax3,q0]
    ·linarith only[o8,o5,o7,t7,t9,t6,o3,ut,uv,av,yn,ay,hmin,hg,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o8,o5,o6,o7,h.q.ha,t7,t9,t6,o3,o0,av,yn,hmin,hg,hk,lmu,wax0,wax3,q0]
    ·linarith only[o8,o5,o7,t7,t9,t6,o3,ut,uv,av,yn,ay,hmin,hg,hk,lmu,wax0,wax3,q0]
   ·rcases h.vCases with q0|⟨q0,q5,q9,j0,f6,f9⟩
    ·rcases h.uCases with q3|⟨q3,q7,j6,j3,y0⟩
     ·rcases step53 w (1) with q1|q1
      ·rcases step53 e (0) with j2|j2
       ·linarith only[o8,h.q.hr,h.q.hs,t7,t6,o3,o0,uk,yn,hmin,ie,q6,wax0,wax2,q0,q3,j2]
       ·linarith only[o8,t7,t9,t6,o3,o0,re,yn,hmin,hk,q6,wax0,wax2,q0,q3,q1,j2]
      ·linarith only[o8,o5,o6,o7,t7,t9,t6,o3,o0,yn,hmin,hk,q6,wax0,wax2,q3,q1]
     ·rcases h.cash67 with q1|⟨q1,j4⟩
      ·exfalso;linarith only[q7,q1]
      ·linarith only[o8,o5,o7,t7,t6,uk,ur,ay,hmin,hk,q6,wax0,wax2,q0,q3,q7,j6,j4]
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·exfalso;linarith only[o5,vr,q3]
     ·linarith only[o8,o7,t7,t9,t6,o3,o0,yn,hmin,ie,hk,q6,wax0,wax2,q0,f9,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o5,o7,t7,t9,t6,o3,o0,re,un,av,yn,cm,hmin,hk,rv,lmu,q6,y,q0]
   ·rcases nearDiv53 nuq with q3|⟨q3,q7⟩
    ·linarith only[o5,o7,t7,t9,t6,o3,ut,uv,av,yn,ay,cm,hmin,hk,lmu,q6,y,q0,q3]
    ·rcases h.bucket hg with q1|⟨q1,j4⟩|⟨q1,j4⟩|⟨q1,j4⟩
     ·exfalso;linarith only[hmin,q6,q1]
     ·linarith only[o5,o7,t7,t9,t6,o3,re,ut,av,ue,ay,hmin,hk,rv,q6,y,q3,q7,j4]
     ·rcases h.vCases with j2|⟨j2,j7,f1,f2,y6,y2⟩
      ·rcases h.uCases with j5|⟨j5,y1,y3,y8,y9⟩
       ·rcases step53 w (1) with j8|j8
        ·rcases step53 e (0) with f3|f3
         ·linarith only[h.q.hr,h.q.hs,t7,t6,o3,o0,uk,yn,cm,hmin,ie,y,q3,q7,q1,j2,j5,f3]
         ·linarith only[t7,t9,t6,o3,o0,re,yn,cm,hmin,hk,y,q3,q7,q1,j2,j5,j8,f3]
        ·linarith only[o5,o6,o7,t7,t9,t6,o3,o0,yn,cm,hmin,hk,y,q3,q7,q1,j5,j8]
       ·rcases h.cash67 with j8|⟨j8,y4⟩
        ·exfalso;linarith only[y1,j8]
        ·linarith only[o5,o7,t7,t6,uk,ur,ay,cm,hmin,hk,y,q3,q7,q1,j2,j5,y1,y3,y4]
      ·have vr:=hv j2
       rcases splitGap53 h.q.hp (by decide) (0) with j5|j5
       ·exfalso;linarith only[o5,vr,j5]
       ·linarith only[o7,t7,t9,t6,o3,o0,yn,cm,hmin,ie,hk,y,q3,q7,q1,j2,y2,j5]
     ·linarith only[o5,o7,t7,t9,t6,o3,re,ut,av,ue,ay,cm,hmin,hk,rv,y,q3,q7,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o0:=h.pay.pole.1;have o3:=h.pay.pos;have o5:=h.q.he.2;have o6:=h.q.hv.1;have o7:=h.q.hv.2;have o8:=h.q.hc;have o9:=h.q.hL;have t0:=h.q.hi;have t2:=h.q.ha;have t6:=h.cz;have t7:=h.bi;have t9:=h.so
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
  rcases h.bucket hg with q6|⟨q6,f0⟩|⟨q6,f0⟩|⟨q6,f0⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o6,o7,t2,h.b0,t9,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o6,o7,t2,h.b0,t9,hmin,hg,hw,high.eq,wax0]
   ·linarith only[o8,o5,o6,o7,t9,t6,o3,ut,av,yn,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[o8,o9,o5,o7,t7,t9,t6,o3,o0,ut,av,yn,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith only[o8,o5,t0,o7,t7,t9,t6,o3,ut,av,yn,hmin,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases splitMultiple53 hkpe (by decide) (11) with q0|q0
    ·rcases h.vCases with q3|⟨q3,q7,j6,j3,y0,y5⟩
     ·rcases h.uCases with q1|⟨q1,j4,f4,f7,f8⟩
      ·rcases splitMultiple53 htri (by decide) (2) with j2|j2
       ·linarith only[o8,o9,o5,o6,o7,t2,t6,o3,o0,yn,hmin,hg,la,high.eq,wax0,wax2,q1,j2]
       ·linarith only[o8,o9,o5,o7,t7,t9,t6,o3,o0,yn,la,q6,wax0,wax2,q0,q3,q1,j2]
      ·exfalso;linarith only[h.q.he.1,o6,h.b0,t9,hmin,hg,ie,high.eq,wax0,q0,f4]
     ·exfalso;linarith only[t0,hmin,hg,ie,high.eq,wax0,q0,q3,q7,j3]
    ·rcases splitMultiple53 h.hd (by decide) (4) with q3|q3
     ·linarith only[o8,o9,o5,t0,o7,t7,t9,t6,o3,ut,uv,ay,high.eq,q6,wax0,wax2,q0,q3]
     ·rcases splitMultiple53 htri (by decide) (5) with q1|q1
      ·linarith only[o8,o9,o5,o7,t7,t6,o3,o0,ut,av,yn,hg,la,high.eq,wax0,wax2,q3,q1]
      ·linarith only[o8,o9,o5,t0,o7,t7,t9,t6,o3,o0,ut,av,yn,hg,high.eq,wax0,wax2,q1]
   ·rcases h.mains60 high with ⟨q0,q5⟩|⟨q0,q5,q9,j0⟩|⟨q0,q5,q9,j0⟩|⟨q0,q5,q9,j0,f6⟩|⟨q0,q5,q9,j0,f6⟩
    ·linarith only[o8,o5,o7,t7,t6,uv,av,ay,hmin,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q0,q5]
    ·rcases splitMultiple53 hgap (by decide) (11) with q3|q3
     ·rcases h.vCases with q1|⟨q1,j4,f4,f7,f8,f5⟩
      ·linarith only[o8,t7,t6,ut,yn,hmin,ie,high.eq,q6,wax0,wax1,wax2,q0,q5,q9,j0,q3,q1]
      ·linarith only[o8,o5,o7,t7,t6,o0,yn,ay,hmin,high.eq,high.w2,q6,wax0,wax1,wax2,j0,q1,f5]
     ·rcases splitMultiple53 hkpe (by decide) (14) with q1|q1
      ·exfalso;linarith only[o5,t2,high.eq,q6,wax0,q5,q3,q1]
      ·rcases splitMultiple53 h.hd (by decide) (4) with j2|j2
       ·exfalso;linarith only[o5,wax0,q3,q1,j2]
       ·rcases step53 p (213) with j5|j5
        ·linarith only[o8,o6,o7,t7,t6,ut,yn,ie,high.eq,q6,wax0,wax1,wax2,q0,q9,j0,j2,j5]
        ·rcases splitMultiple53 h.hd (by decide) (5) with j8|j8
         ·linarith only[o8,o5,o6,o7,t7,t6,ut,yn,high.eq,high.w2,q6,wax0,wax1,wax2,q0,q9,j5,j8]
         ·linarith only[o8,o5,o6,o7,t7,t6,ut,yn,high.eq,high.w2,q6,wax0,wax1,wax2,q0,q9,j0,j8]
    ·rcases h.vCases with q3|⟨q3,q7,j6,j3,y0,y5⟩
     ·linarith only[o8,o5,t2,t7,t6,ut,yn,hmin,lm,high.eq,q6,wax0,wax1,wax2,q0,q5,j0,q3]
     ·exfalso;linarith only[o5,t0,high.w2,q9,q3,q7]
    ·linarith only[o8,o6,o7,t7,t6,ut,ay,hmin,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q5,j0]
    ·linarith only[o8,o6,o7,t7,t6,ut,ay,hmin,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q5,j0]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[o8,o9,o5,o6,o7,t7,t6,h.pay.floor,ut,av,yn,hmin,lm,high.eq,high.w2,q6,wax0,wax1]
    ·linarith only[o8,o9,o5,o6,o7,t7,t6,h.pay.floor,ut,av,yn,hmin,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o9,o5,o7,t7,t9,t6,o3,ut,av,yn,hmin,lm,la,high.eq,high.w2,q6,f0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o9,o5,o7,t7,t9,t6,o3,ut,av,yn,cm,hmin,lm,la,high.eq,high.w2,q6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o9,o5,o7,t7,t9,t6,o3,ut,av,yn,hmin,lm,la,high.eq,high.w2,q6,f0,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofA6463x266gen71br14
section ProofsLocalPay72PriceProofA6463x265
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
theorem pay72PriceProofA6463x265 {P:ℤ} (hp0:2048≤P):Rules53 .a P ⟨30000003000,3000,-29999997000,4154545576,18670232468,-22824762044,0,0,1608989591,30000005000,1054983481,1359852959,-13968809825,30000000100,1443237485,1838072189,178776621⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o0:=h.pay.pole.1;have o2:=h.pay.floor;have o3:=h.pay.pos;have o4:=h.q.he.1;have o6:=h.q.hv.1;have o7:=h.q.hv.2;have o8:=h.q.hc;have o9:=h.q.hL;have t1:=h.q.hr;have t2:=h.q.ha;have t3:=h.q.hX;have t5:=h.limit;have t6:=h.cz;have t7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q4,q8,j1⟩|⟨q2,q4,q8,j1,j9⟩|⟨q2,q4⟩|⟨q2,q4,q8⟩|⟨q2,q4⟩|⟨q2,q4,q8⟩|⟨q2,q4,q8⟩|⟨q2,q4⟩
  ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,q9,j0⟩|⟨q0,q5,q9,j0⟩|⟨q0,q5,q9,j0⟩|⟨q0,q5,q9,j0⟩|⟨q0,q5,q9,j0⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q3|q3
    ·linarith only[o8,o6,o7,t7,h.so,t6,o3,ez,ezr,q2,q4,q8,j1,q0,q3]
    ·linarith only[o8,o6,o7,t7,h.so,t6,o3,un,ez,ezr,q2,q4,q8,j1,q3]
   ·rcases step53 k (-1) with q3|q3
    ·linarith only[o8,o6,o7,t1,h.so,t6,o3,ut,ez,q2,q4,q8,j1,q0,q3]
    ·rcases step53 e (0) with q1|q1
     ·linarith only[o8,t1,t7,t6,o3,o0,un,ezr,kz,q4,q8,j1,q3,q1]
     ·linarith only[o8,h.q.hi,t7,t6,o3,re,ut,ez,erz,q2,q4,q8,j1,q0,q1]
   ·linarith only[o8,h.q.hi,t7,t6,o3,ut,ez,ezr,erz,q2,q4,q8,j1,q0,q5,q9]
   ·linarith only[o8,h.q.hi,t7,t6,o3,ut,ez,ezr,erz,q2,q4,q8,j1,q0,q5,q9]
   ·linarith only[o8,h.q.hi,t7,t6,o3,ut,ez,ezr,erz,q2,q4,q8,j1,q0,q5,q9]
   ·linarith only[o8,t7,h.so,t6,o3,ut,ez,erz,q2,q4,q8,j1,q0,q5,q9,j0]
   ·linarith only[o8,o6,t7,h.so,t6,o3,ut,ez,q2,q4,q8,j1,q0,q5,q9,j0]
  ·linarith only[o8,o7,t7,h.so,o3,o0,re,un,hmin,ez,ezr,q2,q4,q8,j1,j9]
  ·rcases h.noGPay with q0|⟨q0,q5⟩|q0
   ·exfalso;linarith only[o4,o6,o7,h.b0,h.so,hmin,az,hz.hw,q2,q0]
   ·rcases h.cash67 with q3|⟨q3,q7⟩
    ·exfalso;linarith only[q0,q3]
    ·rcases splitGap53 h.modT (by decide) (1026) with q1|q1
     ·linarith only[o8,o9,t3,o4,o6,o7,t7,t6,av,hmin,ezr,erz,az,q2,q4,q7,q1]
     ·rcases splitMultiple53 h.hd (by decide) (128) with j2|j2
      ·linarith only[o8,o9,t3,o4,o6,o7,t1,t2,t7,t6,o2,ezr,erz,q2,q4,q1,j2]
      ·rcases splitGap53 h.modT (by decide) (1034) with j5|j5
       ·linarith only[o8,o9,t3,o4,o6,o7,t7,t6,av,ezr,erz,az,q2,q4,q7,j2,j5]
       ·rcases splitMultiple53 h.hd (by decide) (129) with j8|j8
        ·linarith only[o8,o9,t3,o4,o6,o7,t1,t2,t7,t6,o2,ezr,erz,q2,q4,j5,j8]
        ·rcases splitGap53 h.modT (by decide) (1042) with f3|f3
         ·linarith only[o8,o9,t3,o4,o6,o7,t7,t6,av,ezr,erz,az,q2,q4,q7,j8,f3]
         ·rcases splitMultiple53 h.hd (by decide) (130) with g0|g0
          ·linarith only[o8,o9,t3,o4,o6,o7,t1,t2,t7,t6,o2,ezr,erz,q2,q4,f3,g0]
          ·rcases splitGap53 h.modT (by decide) (1050) with g1|g1
           ·linarith only[o8,o9,t3,o4,o6,o7,t7,t6,av,ezr,erz,az,q2,q4,q7,g0,g1]
           ·rcases splitMultiple53 h.hd (by decide) (131) with g2|g2
            ·linarith only[o8,o9,t3,o4,o6,o7,t1,t2,t7,t6,o2,ezr,erz,q2,q4,g1,g2]
            ·rcases splitGap53 h.modT (by decide) (1058) with g3|g3
             ·linarith only[o8,o9,t3,o4,o6,o7,t7,t6,av,ezr,erz,az,q2,q4,q7,g2,g3]
             ·rcases splitMultiple53 h.hd (by decide) (132) with g5|g5
              ·linarith only[o8,o9,t3,o4,o6,o7,t1,t2,t7,t6,o2,ezr,erz,q2,q4,g3,g5]
              ·rcases splitGap53 h.modT (by decide) (1066) with g6|g6
               ·linarith only[o8,o9,t3,o4,o6,o7,t7,t6,av,ezr,erz,az,q2,q4,q7,g5,g6]
               ·rcases splitMultiple53 h.hd (by decide) (133) with g7|g7
                ·linarith only[o8,o9,t3,o4,o6,o7,t1,t2,t7,t6,o2,ezr,erz,q2,q4,g6,g7]
                ·rcases splitGap53 h.modT (by decide) (1074) with g8|g8
                 ·linarith only[o8,o9,t3,o4,o6,o7,t7,t6,av,ezr,erz,az,q2,q4,q7,g7,g8]
                 ·rcases splitMultiple53 h.hd (by decide) (134) with g9|g9
                  ·linarith only[o8,o9,t3,o4,o6,o7,t1,t2,t7,t6,o2,ezr,erz,q2,q4,g8,g9]
                  ·linarith only[o8,o9,t3,o4,o6,o7,t1,t7,t6,o2,av,ezr,erz,q2,q4,q7,g9]
   ·rcases h.zeros60 with ⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7,j6,j3⟩|⟨q3,q7,j6,j3⟩|⟨q3,q7,j6,j3⟩|⟨q3,q7,j6,j3⟩|⟨q3,q7,j6,j3⟩
    ·rcases h.cash67 with q1|⟨q1,j4⟩
     ·exfalso;linarith only[q3,q1]
     ·linarith only[o8,o9,t3,o4,o6,o7,t7,t6,av,hmin,ezr,erz,az,q2,q4,q0,j4]
    ·linarith only[o8,o9,t3,o6,o7,t7,t6,t5,o0,ut,hmin,ez,ezr,q2,q4,q0,q7]
    ·linarith only[o8,o9,t3,o6,o7,t7,t6,t5,ut,hmin,ez,hz.hw,q2,q4,q0,q3,j3]
    ·linarith only[o8,o9,t3,o6,o7,t1,t7,t6,t5,ut,hmin,ez,q2,q4,q0,q3,j3]
    ·linarith only[o8,o9,t3,o6,o7,t1,t7,t6,ut,hmin,ez,erz,q2,q4,q3,j6,j3]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j4⟩|q1|q1|q1
     ·exfalso;linarith only[q3,q1]
     ·exfalso;linarith only[q7,q1]
     ·linarith only[o8,o9,t3,o4,o6,o7,t7,t6,t5,ut,hmin,erz,q2,q4,q3,j3,q1]
     ·linarith only[o8,o9,t3,o6,o7,t1,t7,t6,t5,ut,hmin,ez,q2,q4,q3,q1,j4]
     ·linarith only[o8,o9,t3,o4,o6,o7,t1,t7,t6,ut,hmin,erz,q2,q4,q3,j3,q1]
     ·linarith only[o8,o9,t3,o4,o6,o7,t1,t7,t6,t5,ut,hmin,erz,q2,q4,q3,q1]
     ·linarith only[o8,o9,t3,o4,o6,o7,t1,t7,t6,t5,ut,hmin,erz,q2,q4,q3,q1]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j4⟩|q1|q1|q1
     ·exfalso;linarith only[q3,q1]
     ·exfalso;linarith only[q7,q1]
     ·linarith only[o8,o9,t3,o4,o6,o7,t7,t6,t5,ut,hmin,erz,q2,q4,q3,j3,q1]
     ·linarith only[o8,o9,t3,o6,o7,t1,t7,t6,t5,ut,hmin,ez,q2,q4,q3,q1,j4]
     ·linarith only[o8,o9,t3,o4,o6,o7,t1,t7,t6,ut,hmin,erz,q2,q4,q3,j3,q1]
     ·linarith only[o8,o9,t3,o4,o6,o7,t1,t7,t6,t5,ut,hmin,erz,q2,q4,q3,q1]
     ·linarith only[o8,o9,t3,o4,o6,o7,t1,t7,t6,t5,ut,hmin,erz,q2,q4,q3,q1]
  ·linarith only[o8,o9,t3,o4,o6,t1,t2,t7,o2,rb,hmin,ez,ezr,erz,q2,q4,q8]
  ·linarith only[o8,o9,t3,o4,o6,o7,t1,t2,t7,t6,o2,rb,hmin,ezr,erz,q2,q4]
  ·linarith only[o8,o9,o7,t7,t6,o3,um,ut,uv,uk,hmin,ez,kwz,q2,q4,q8]
  ·linarith only[o8,o9,t3,o7,t7,o3,um,ut,uv,uk,hmin,ez,kwz,q2,q4,q8]
  ·linarith only[o8,o9,t3,o7,t7,t6,o3,um,ut,uv,uk,hmin,ez,kwz,q2,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.pos;have o8:=h.q.hc;have o9:=h.q.hL;have t3:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q4⟩|⟨q2,q4,q8⟩|⟨q2,q4,q8⟩|⟨q2,q4⟩
  ·rcases hf with q0|q0
   ·linarith only[o8,o9,t3,h.q.hv.2,h.bi,h.cz,o3,um,ut,uv,uk,hmin,hg,ie,q4,q0]
   ·linarith only[o8,o9,t3,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,o3,h.pay.pole.1,av,hmin,hg,ie,q2,q4,q0]
  ·rcases hf with q0|q0
   ·linarith only[o8,o9,t3,h.q.hv.2,h.bi,h.so,h.cz,o3,um,ut,uv,hmin,hg,ie,q2,q8,q0]
   ·linarith only[o8,o9,t3,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,o3,h.pay.pole.1,av,hmin,hg,ie,q4,q8,q0]
  ·linarith only[o8,t3,h.q.hi,h.bi,h.cz,o3,um,ut,uv,hmin,ie,ef,gr,her,q2,q4,q8]
  ·linarith only[o9,t3,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,ie,gr,her,hw,q2,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o0:=h.pay.pole.1;have o3:=h.pay.pos;have o5:=h.q.he.2;have o6:=h.q.hv.1;have o8:=h.q.hc;have t6:=h.cz;have t7:=h.bi;have t9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[o8,o5,o6,h.q.ha,t7,t9,t6,o3,o0,av,hmin,hg,ie,hk,hX,lmu,wax0,wax1,q0]
    ·linarith only[o8,o5,t7,t9,t6,o3,um,ut,uv,hmin,hg,ie,hk,lmu,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[o8,o6,h.q.hv.2,h.q.ha,t7,t9,t6,o3,o0,av,hmin,hg,ie,hk,xmu,wax0,wax1,wax3,q0]
    ·linarith only[o8,h.q.hv.2,t7,t9,t6,o3,um,ut,uv,hmin,hg,ie,hk,xmu,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[o8,o5,o6,h.q.ha,t7,t9,t6,o3,o0,av,hmin,hg,ie,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[o8,o5,t7,t9,t6,o3,um,ut,uv,hmin,hg,ie,hk,lmu,xmu,wax0,wax3,q0]
   ·linarith only[o8,t7,t6,o3,o0,re,ut,ur,hmin,ie,hk,hs,rv,q6,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[o5,o6,h.q.ha,t7,t9,t6,o3,o0,av,cm,hmin,ie,hk,hL,lmu,xmu,q6,y,q0]
   ·rcases nearDiv53 nuq with q3|⟨q3,q7⟩
    ·linarith only[h.q.hv.2,t7,t9,t6,o3,um,ut,uv,cm,hmin,ie,hk,lmu,xmu,q6,y,q0,q3]
    ·rcases h.bucket hg with q1|⟨q1,j4⟩|⟨q1,j4⟩|⟨q1,j4⟩
     ·exfalso;linarith only[hmin,q6,q1]
     ·linarith only[t7,t6,o3,re,ut,ur,hmin,ie,hk,hs,rv,xmu,q6,y,q0,q3,q7,j4]
     ·linarith only[t7,t6,o3,re,ut,ur,cm,hmin,ie,hk,hs,rv,xmu,y,q0,q3,q7,q1]
     ·linarith only[t7,t9,t6,o3,re,ut,ur,hmin,ie,hk,rv,xmu,y,q0,q3,q7,q1,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o0:=h.pay.pole.1;have o2:=h.pay.floor;have o3:=h.pay.pos;have o4:=h.q.he.1;have o6:=h.q.hv.1;have o7:=h.q.hv.2;have o8:=h.q.hc;have o9:=h.q.hL;have t2:=h.q.ha;have t3:=h.q.hX;have t6:=h.cz;have t7:=h.bi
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
  rcases h.bucket hg with q6|⟨q6,f0⟩|⟨q6,f0⟩|⟨q6,f0⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o6,o7,t2,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[o6,o7,t2,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[o8,t3,h.q.he.2,o6,h.so,t6,o3,ut,av,hmin,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[o8,o9,t3,o4,o6,t2,t7,t6,o3,o0,av,hmin,hg,ie,la,high.eq,wax0,wax1]
   ·linarith only[o8,o6,t2,t7,h.so,t6,o3,o0,av,hmin,hg,ie,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[o8,o9,o4,o6,t2,t7,t6,o3,o0,av,hmin,hg,ie,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨q0,q5⟩|⟨q0,q5,q9,j0⟩|⟨q0,q5,q9,j0⟩|⟨q0,q5,q9,j0,f6⟩|⟨q0,q5,q9,j0,f6⟩
    ·rcases h.cash67 with q3|⟨q3,q7⟩
     ·exfalso;linarith only[q0,q3]
     ·linarith only[o8,t3,o6,o7,t7,t6,o2,av,hmin,ie,lm,high.eq,high.w2,q6,wax0,wax1,wax2,q7]
    ·linarith only[o8,t3,h.q.he.2,o7,t2,t7,t6,ut,hmin,high.eq,q6,wax0,wax1,wax2,q0,q5,q9,j0]
    ·linarith only[o8,t3,h.q.he.2,t7,t6,ut,hmin,ie,lm,high.eq,high.w5,q6,wax0,wax1,wax2,q0,q5,j0]
    ·linarith only[o8,t3,o6,o7,t7,t6,ut,hmin,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q5,j0]
    ·linarith only[o8,t3,o6,o7,t7,t6,ut,hmin,ie,lm,high.eq,q6,wax0,wax1,wax2,q0,q5,j0]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[o8,o9,t3,o6,o7,t7,t6,o2,ut,av,hmin,ie,lm,high.eq,high.w2,q6,wax0,wax1]
    ·linarith only[o8,o9,t3,o6,o7,t7,t6,o0,o2,av,hmin,ie,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q6 with q0|⟨q0,q5⟩|q0
   ·linarith only[o9,t3,o4,o6,t2,t7,t6,o3,o0,av,hmin,ie,la,high.eq,q6,f0,y,q0]
   ·linarith only[t3,o4,o6,t2,t7,t6,o3,o0,av,hmin,ie,la,high.eq,q6,f0,y,q0,q5]
   ·linarith only[o9,t3,o6,o7,t7,t6,o2,ut,av,hmin,ie,lm,high.eq,high.w2,q6,f0,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o9,t3,o6,o7,t7,t6,o3,o0,ut,av,cm,hmin,ie,la,high.eq,high.w2,q6,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[o9,t3,o7,t7,t6,o3,o0,un,av,hmin,ie,lm,la,high.eq,high.w2,q6,f0,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofA6463x265

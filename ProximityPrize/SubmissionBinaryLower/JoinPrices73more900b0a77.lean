import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.ZeroJoin73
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
theorem G1024Pay73Mainx222a0n0:Rules53 .g 1024 ⟨157342055800228050187422318592,157342055800228050187422318592,-302225529968836953971723091968,-13062379834254186821135335824,242846172718786688900708041104,-229783792884532502079572705280,-13062379834254186821135335824,0,10577876933961377272133276743,-5614472067418659020800000,11667518102208095012941873152,17383253126266684910900391936,-131211549104811292095439555412,0,13129607050469806478058302328,8529079978857113355537686198,5900654049915956050569720834⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x8:=h.pay.floor;have u0:=h.q.he.1;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u7:=h.q.hr;have u9:=h.q.hX;have b2:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q5,q4,f5,g4⟩|⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4⟩
  ·linarith only[re,ezr,u4,q5,h.q.hi,h.pay.pos,h.pay.pole.1,un,q4,f5,g4]
  ·rcases h.noGPay with q2|⟨q2,q6⟩|q2
   ·exfalso;linarith only[h.so,hz.hw,az,q2,h.b0,u2,u3,u0,q5]
   ·rcases h.cash67 with q0|⟨q0,j1⟩
    ·exfalso;linarith only[q2,q0]
    ·linarith only[x8,hz.hw,u7,ezr,av,u4,erz,j1,u2,u3,u5,u9,q4,q5]
   ·rcases h.zeros60 with ⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩
    ·rcases h.cash67 with q1|⟨q1,j5⟩
     ·exfalso;linarith only[q0,q1]
     ·linarith only[q2,hz.hw,u3,az,u2,u4,j5,erz,ezr,av,u5,u9,q4,q5]
    ·linarith only[q2,b2,ez,u7,u3,u4,j1,q0,ut,u5,u9,q4,u2,q5]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j5⟩|q1|q1|q1
     ·exfalso;linarith only[q1,q0]
     ·exfalso;linarith only[q1,j1]
     ·linarith only[j4,ez,ezr,u3,u4,hz.hw,u2,h.pay.pole.1,ut,u5,u9,q4,q1,q5]
     ·rcases step53 a (343) with q3|q3
      ·rcases step53 r (170) with q7|q7
       ·linarith only[q1,erz,u3,u4,hz.hw,u0,q7,q0,ut,u5,u9,q4,b2,q5]
       ·linarith only[q1,erz,q3,u4,u2,u0,u3,q0,ut,u5,u9,q4,q7,q5]
      ·linarith only[erz,x8,ez,u0,u2,u4,q3,q0,ut,u5,u9,q4,b2,q5]
     ·linarith only[q1,u7,u3,u4,ezr,b2,j5,q0,ut,u5,u9,q4,u2,q5]
     ·linarith only[q1,u3,u7,u2,u4,f0,u0,q0,ut,u5,u9,q4,erz,q5]
     ·linarith only[q1,u3,b2,u7,u4,u0,erz,ezr,ut,u5,u9,q4,u2,q5]
     ·linarith only[q1,u7,b2,erz,u3,u4,u0,u2,ut,u5,u9,q4,ezr,q5]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j5⟩|q1|q1|q1
     ·exfalso;linarith only[q1,q0]
     ·exfalso;linarith only[j1,q1]
     ·linarith only[j4,u0,ez,b2,u4,u2,q1,erz,q0,ut,u5,u9,q4,q5]
     ·linarith only[b2,j5,u7,erz,u4,u2,u0,ez,q0,ut,u5,u9,q4,q5]
     ·linarith only[j4,q1,erz,u4,q0,u3,u0,u2,ut,u5,u9,q4,u7,q5]
     ·linarith only[q1,erz,u0,u2,u4,b2,ez,q0,ut,u5,u9,q4,u7,q5]
     ·linarith only[q1,erz,b2,u0,u4,q0,u3,u2,ut,u5,u9,q4,u7,q5]
    ·linarith only[j4,u3,ez,u2,u4,erz,f0,q0,ut,u5,u9,q4,u7,q5]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j5⟩|q1|q1|q1
     ·exfalso;linarith only[q1,q0]
     ·exfalso;linarith only[q1,j1]
     ·linarith only[j4,u2,u0,u4,u3,q1,erz,q0,ut,u5,u9,q4,b2,q5]
     ·linarith only[j5,u3,q1,u0,u4,u7,ezr,u2,ut,u5,u9,q4,b2,q5]
     ·linarith only[j4,q1,u0,u7,u4,erz,u3,hz.hw,q0,ut,u5,u9,q4,q5]
     ·linarith only[q1,u7,u2,u3,u4,erz,b2,hz.hw,q0,ut,u5,u9,q4,q5]
     ·linarith only[q1,u7,b2,u2,u4,erz,u3,hz.hw,q0,ut,u5,u9,q4,q5]
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j5⟩|q1|q1|q1
     ·exfalso;linarith only[q1,q0]
     ·exfalso;linarith only[q1,j1]
     ·linarith only[j4,u2,u0,u4,u3,q1,erz,q0,ut,u5,u9,q4,b2,q5]
     ·linarith only[b2,j5,u0,q1,u7,u4,ezr,u3,u2,ut,u5,u9,q4,q5]
     ·linarith only[j4,q1,hz.hw,u7,u4,erz,u3,q0,ut,u5,u9,q4,u0,q5]
     ·linarith only[q1,u3,hz.hw,u7,u4,erz,b2,q0,ut,u5,u9,q4,u2,q5]
     ·linarith only[q1,hz.hw,b2,u7,u4,erz,u3,q0,ut,u5,u9,q4,u2,q5]
  ·rcases h.noGPay with q2|⟨q2,q6⟩|q2
   ·exfalso;linarith only[h.so,hz.hw,az,q2,h.b0,u2,u3,u0,q5]
   ·rcases h.cash67 with q0|⟨q0,j1⟩
    ·exfalso;linarith only[q2,q0]
    ·linarith only[x8,hz.hw,u7,ezr,av,u4,erz,j1,u2,u3,u5,u9,q4,q5]
   ·rcases h.zeros60 with ⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩
    ·linarith only[j1,hz.hw,ez,az,u7,u4,u2,u3,q2,u5,u9,q4,ezr,q5]
    ·linarith only[q2,b2,ez,u7,u3,u4,j1,q0,ut,u5,u9,q4,u2,q5]
    ·linarith only[j4,erz,u2,u3,u4,hz.hw,b2,q0,ut,u5,u9,q4,q2,q5]
    ·linarith only[j4,ezr,ez,q2,u4,u7,u3,u2,ut,u5,u9,q4,b2,q5]
    ·linarith only[j4,u3,ez,u2,u4,erz,f0,q0,ut,u5,u9,q4,u7,q5]
    ·linarith only[j4,q2,ez,u2,u4,u7,u3,q0,ut,u5,u9,q4,b2,q5]
    ·linarith only[j4,q2,ez,u2,u4,u7,u3,q0,ut,u5,u9,q4,b2,q5]
  ·rcases h.noGPay with q2|⟨q2,q6⟩|q2
   ·exfalso;linarith only[h.so,hz.hw,az,q2,h.b0,u2,u3,u0,q5]
   ·rcases h.cash67 with q0|⟨q0,j1⟩
    ·exfalso;linarith only[q2,q0]
    ·linarith only[x8,hz.hw,u7,ezr,av,u4,erz,j1,u2,u3,u5,u9,q4,q5]
   ·linarith only[q2,u7,ez,az,hz.hw,u4,u2,u3,ut,u5,u9,q4,ezr,q5]
  ·linarith only[ez,kwz,u4,h.q.hi,h.pay.pos,uv,ut,u5,u9,q4,h.q.he.2,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x8:=h.pay.floor;have x9:=h.pay.pos;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u9:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4,f5⟩|⟨q5,q4,f5⟩|⟨q5,q4⟩
  ·rcases h.fix with q2|⟨q2,q6,q8⟩
   ·rcases hf with q0|q0
    ·rcases step53 p (40909) with q1|q1
     ·rcases step53 w (-10246) with q3|q3
      ·exfalso;linarith only[u2,h.q.ha,x8,q1,ie,u3,h.q.hK,q3]
      ·rcases splitMultiple53 hb0 (by decide) (-49) with q7|q7
       ·linarith only[cm,x8,u1,h.q.hK,ie,q0,av,u2,q3,uk,ut,u5,u9,q4,q7]
       ·linarith only[u2,q0,u1,h.q.hK,x8,u4,av,u3,q7,q2,ut,u5,u9,q4,hg]
     ·rcases h.bucket hg with q3|⟨q3,j7⟩|⟨q3,j7⟩|⟨q3,j7⟩
      ·rcases step53 w (-10246) with q7|q7
       ·rcases step53 p (40913) with q9|q9
        ·rcases step53 r (2047) with j2|j2
         ·exfalso;linarith only[h.q.hK,j2,lf,u3,u2,q7,uk,q9,q2]
         ·linarith only[h.q.ha,cm,x8,u1,ie,q3,av,j2,u2,uk,ut,u5,u9,q4,q9]
        ·rcases step53 w (-10247) with j2|j2
         ·rcases step53 p (40920) with j6|j6
          ·rcases splitMultiple53 hb0 (by decide) (-49) with j8|j8
           ·linarith only[j6,u3,h.q.hK,uk,u1,q3,u2,x8,cm,av,ut,u5,u9,q4,j8]
           ·exfalso;linarith only[u2,lf,ut,u3,j8,j2,q2,j6]
          ·rcases step53 w (-10248) with j8|j8
           ·rcases splitMultiple53 hb0 (by decide) (-49) with f2|f2
            ·linarith only[lf,u2,q2,u1,ie,q3,av,x8,cm,uk,ut,u5,u9,q4,f2]
            ·linarith only[u2,q0,u1,lf,ut,u3,u4,f2,hg,j8,q2,u5,u9,q4]
           ·rcases h.vCases with f2|⟨f2,w1,w3,w4,w6,w7⟩
            ·rcases splitMultiple53 hb0 (by decide) (-49) with f3|f3
             ·linarith only[j6,j8,h.q.hK,f2,u1,q3,u3,cm,uk,ut,u5,u9,q4,f3]
             ·linarith only[u2,q0,u1,lf,ut,u3,u4,f3,hg,j2,q2,u5,u9,q4]
            ·linarith only[q0,u1,lf,cm,u3,h.q.hK,f2,j2,uv,q2,u5,u9,q4,q3]
         ·rcases h.vCases with j6|⟨j6,o5,t2,t3,o7,t4⟩
          ·rcases splitMultiple53 hb0 (by decide) (-49) with j8|j8
           ·linarith only[q9,j2,h.q.hK,j6,u1,q3,u3,cm,uk,ut,u5,u9,q4,j8]
           ·linarith only[u2,q0,u1,lf,ut,u3,u4,j8,hg,q7,q2,u5,u9,q4]
          ·linarith only[h.q.hK,u1,lf,q0,u3,q3,j6,q7,uv,q2,u5,u9,q4,cm]
       ·rcases h.vCases with q9|⟨q9,f4,g2,g9,o8,w8⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j2|j2
         ·linarith only[q1,u3,q9,h.q.hK,u1,q3,q7,cm,uk,ut,u5,u9,q4,j2]
         ·linarith only[q0,u1,j2,q9,u4,u3,hg,q2,ut,u5,u9,q4,q1]
        ·linarith only[f4,q0,u1,q2,x8,u4,q9,u3,hg,uk,ut,u5,u9,q4,lf]
      ·linarith only[u2,j7,u1,h.q.hK,ie,q0,x8,av,q3,q2,ut,u5,u9,q4,lf]
      ·linarith only[u2,j7,u1,h.q.hK,ie,q0,x8,av,q3,q2,ut,u5,u9,q4,lf]
      ·linarith only[u2,u1,h.q.hK,ie,j7,q0,x8,av,q3,q2,ut,u5,u9,q4,lf]
    ·linarith only[q5,q0,u1,h.so,h.q.ha,u4,h.b0,u6,av,x9,h.pay.pole.1,un,u5,u9,q4,hg]
   ·rcases hf with q0|q0
    ·linarith only[u1,q0,q8,uk,u2,x8,u4,u3,x9,av,u5,u9,q4,um,hg]
    ·linarith only[u1,q0,h.so,q5,u2,q2,u4,h.b0,av,u6,x9,un,u5,u9,q4,hg]
  ·rcases hf with q2|q2
   ·linarith only[q5,u3,u6,u4,u1,q2,x9,uv,ut,u5,u9,q4,hg]
   ·linarith only[h.so,q5,u1,u2,u6,u4,h.b0,av,q2,x9,h.pay.pole.1,un,u5,u9,q4,hg]
  ·linarith only[x9,ie,u1,her,gr,cm,u6,uv,ut,u5,u9,f5,q5]
  ·linarith only[hw,x8,ie,av,u1,her,gr,ut,cm,uv,u5,u9,f5,u2,q5]
  ·linarith only[hw,x8,ie,av,u1,her,gr,uv,cm,ut,u5,u9,q4,u2,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x9:=h.pay.pos;have u1:=h.q.he.2;have u3:=h.q.hv.2;have u4:=h.q.hc;have u6:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with j0|j0
  ·specialize eqn j0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[hk,u6,h.so,h.q.ha,q2,u4,h.b0,u1,av,x9,x6,un,wax0,hX,wax1,lmu,hg]
    ·linarith only[hk,u3,u6,q2,u4,u1,x9,uv,ut,wax0,hX,wax1,lmu,hg]
   ·rcases nu with q2|q2
    ·linarith only[hk,u6,h.so,h.q.ha,q2,u4,h.b0,u1,av,x9,x6,un,wax3,wax0,hg,xmu,wax1]
    ·linarith only[hk,u3,u6,q2,u4,u1,x9,uv,ut,wax3,wax0,hg,xmu,wax1]
   ·rcases nu with q2|q2
    ·linarith only[hk,u6,h.so,h.q.ha,wax0,u4,h.b0,u1,av,x9,x6,un,hg,q2,xmu,lmu,wax3]
    ·linarith only[hk,u3,u6,wax0,u4,u1,x9,uv,ut,hg,q2,xmu,lmu,wax3]
   ·rcases nu with q2|q2
    ·linarith only[hk,u6,h.so,rv,q2,u4,h.b0,u1,av,x9,x6,un,re,hg,xmu,lmu,wax2]
    ·rcases h.vCases with q0|⟨q0,j1,f0,j4,y0,o0⟩
     ·rcases h.fix with q1|⟨q1,j5,f9⟩
      ·linarith only[hk,q1,q0,j0,u1,x9,ue,ut,wax1,cm,wax0,re,wax2]
      ·rcases h.cash67 with q3|⟨q3,j7⟩
       ·exfalso;linarith only[q1,q3]
       ·rcases h.uCases with q7|⟨q7,j9,f8,g0,g7⟩
        ·linarith only[hk,q0,u6,u1,j0,q1,x9,q7,wax1,cm,wax0,re,wax2]
        ·linarith only[ur,hk,u1,f8,u3,j0,uv,j7,x9,wax1,cm,wax0,uk,q7,wax2]
     ·have vr:=hv q0
      rcases nearDiv53 nuq with q1|⟨q1,j5⟩
      ·linarith only[hk,u3,q2,j0,u6,u1,x9,uv,ut,wax1,cm,wax0,q1,wax2]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
       ·exfalso;linarith only[vr,u1,q3]
       ·linarith only[q3,ie,u6,u1,j0,x9,uv,ut,wax1,cm,wax0,hk,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[hk,u6,h.so,h.q.ha,q2,av,h.b0,u1,cm,x9,x6,un,y,hX,xmu,lmu,j0]
   ·linarith only[hk,u6,q2,u1,cm,x9,uv,ut,y,rv,xmu,lmu,ue,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u5:=h.q.hL;have u6:=h.q.hi;have u8:=h.q.ha;have u9:=h.q.hX;have b5:=h.b0;have b6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f7⟩|⟨j0,f7⟩|⟨j0,f7⟩
  ·specialize one j0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,b5,u3,u2,b6,u8,wax0,hg]
   ·exfalso;linarith only[u2,u8,u3,wax0,b5,hw,b6,high.eq,hg]
   ·linarith only[av,un,x6,la,u1,h.q.hc,b5,u3,hg,high.eq,x9,wax1,u9,wax2,wax0]
   ·linarith only[u1,high.eq,av,b6,la,h.q.hc,b5,x9,hg,x6,un,u5,u9,wax1,wax0]
   ·linarith only[b5,high.eq,b6,la,h.q.hc,u1,x9,hg,av,x6,un,wax1,wax2,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (358) with q2|q2
    ·rcases h.vCases with q0|⟨q0,j1,f0,j4,y0,o0⟩
     ·rcases splitGap53 h.q.hp (by decide) (357) with q1|q1
      ·exfalso;linarith only[u3,u2,b6,u1,u8,high.eq,b5,hg,q1,wax0]
      ·linarith only[la,high.eq,hg,u8,q1,h.q.hc,b5,u1,ut,x9,av,q0,u5,wax1,wax2,wax0]
     ·exfalso;linarith only[j4,j1,high.eq,u1,hg,q2,wax0]
    ·linarith only[cm,j0,u1,q2,x9,uv,u6,u3,ut,u5,wax1,wax2,wax0]
   ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3,g8⟩|⟨q2,q6,q8,j3,g8⟩
    ·rcases h.cash67 with q0|⟨q0,j1⟩
     ·exfalso;linarith only[q2,q0]
     ·rcases splitGap53 h.q.hp (by decide) (340) with q1|q1
      ·exfalso;linarith only[hg,u8,u3,u2,q1,lm,u1]
      ·rcases h.uCases with q3|⟨q3,j7,g3,g5,y1⟩
       ·rcases h.vCases with q7|⟨q7,j9,f8,g0,g7,o2⟩
        ·rcases step53 T (1379) with q9|q9
         ·rcases step53 p (1295) with j2|j2
          ·rcases step53 k (852) with j6|j6
           ·exfalso;linarith only[ie,lm,j6,high.eq,j0,u2,u3,wax0]
           ·linarith only[j6,j2,q9,u1,high.eq,j0,j1,cm,x8,q3,wax1,u9,wax2,wax0,q7]
          ·rcases splitGap53 h.modT (by decide) (344) with j6|j6
           ·rcases step53 a (0) with j8|j8
            ·rcases splitGap53 h.modT (by decide) (343) with f2|f2
             ·rcases step53 r (682) with f3|f3
              ·exfalso;linarith only[ie,u2,hg,f3,u8,lm,q1]
              ·linarith only[f2,u6,q1,f3,j8,high.eq,j0,j1,cm,q7,av,wax1,u9,wax2,wax0]
             ·rcases step53 r (682) with f3|f3
              ·exfalso;linarith only[hg,q1,ie,u2,lm,f3,u8]
              ·linarith only[f3,f2,u1,cm,j8,high.eq,j0,av,j1,un,x8,wax1,u9,wax2,wax0]
            ·rcases step53 e (0) with f2|f2
             ·linarith only[x8,f2,ie,lm,high.eq,j0,j8,j1,cm,q7,q3,wax1,u9,wax2,wax0]
             ·rcases step53 i (0) with f3|f3
              ·linarith only[x8,f3,q7,lm,high.eq,j0,u1,j1,cm,j8,q3,wax1,u9,wax2,wax0]
              ·rcases step53 k (852) with f6|f6
               ·exfalso;linarith only[lm,ie,u2,f6,high.eq,j0,u3,wax0]
               ·linarith only[j0,q1,f6,wax0,high.eq,j6,u3,j1,f3,q3,wax1,u9,wax2,u1,cm]
           ·exfalso;linarith only[j6,q9,un]
         ·rcases step53 k (852) with j2|j2
          ·exfalso;linarith only[u2,ie,lm,high.eq,j0,j2,u3,wax0]
          ·rcases step53 i (0) with j6|j6
           ·linarith only[q3,q9,cm,q7,u8,high.eq,j6,q1,j0,x8,lm,wax1,u9,wax2,wax0]
           ·rcases step53 T (1383) with j8|j8
            ·rcases splitGap53 h.modT (by decide) (345) with f2|f2
             ·linarith only[j2,f2,cm,q1,high.eq,j0,q7,j1,j6,u1,wax1,u9,wax2,q3,wax0]
             ·exfalso;linarith only[un,j8,f2]
            ·linarith only[j2,u3,cm,q1,high.eq,j0,q7,j8,x8,u1,wax1,u9,wax2,q3,wax0]
        ·exfalso;linarith only[q2,g7]
       ·rcases splitGap53 h.q.hp (by decide) (341) with q7|q7
        ·exfalso;linarith only[u3,hg,g3,u2,q7,lm,u1]
        ·linarith only[x8,cm,uv,high.eq,j0,q7,j1,u1,u2,high.w5,wax1,u9,wax2,ie,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (340) with q0|q0
     ·exfalso;linarith only[u2,u3,u8,lm,hg,u1,q0]
     ·rcases step53 p (3358) with q1|q1
      ·linarith only[j3,u1,u3,u2,high.eq,j0,q6,cm,q2,ut,wax1,u9,wax2,q1,wax0]
      ·rcases h.vCases with q3|⟨q3,j7,g3,g5,y1,y9⟩
       ·rcases step53 a (0) with q7|q7
        ·linarith only[j3,high.eq,lm,av,q7,q0,j0,cm,ie,x6,un,wax1,u9,wax2,wax0]
        ·rcases step53 k (853) with q9|q9
         ·linarith only[u1,u3,q9,cm,q6,j0,q7,q1,q8,q2,ut,wax1,u9,wax2,wax0]
         ·linarith only[j3,high.eq,u3,q3,q9,cm,j0,q7,u1,q2,ut,wax1,u9,wax2,wax0]
       ·linarith only[j3,high.eq,cm,q3,high.w2,j0,u3,u1,uv,ut,wax1,u9,wax2,j7,wax0]
    ·rcases h.vCases with q0|⟨q0,j1,f0,j4,y0,o0⟩
     ·rcases h.highCash64 high with ⟨q1,j5⟩|q1|⟨q1,j5,f9,f1⟩|⟨q1,j5,f9,f1⟩
      ·exfalso;linarith only[q1,q2]
      ·rcases step53 i (0) with q3|q3
       ·linarith only[j3,q3,cm,lm,j0,q0,u1,high.eq,q2,ut,wax1,u9,wax2,q1,wax0]
       ·exfalso;linarith only[q0,u1,q6,q3]
      ·linarith only[q0,cm,f1,high.eq,q6,j0,u1,f9,q2,ut,wax1,u9,wax2,j5,wax0]
      ·linarith only[f1,cm,high.w5,lm,j0,u1,q6,q0,q2,ut,wax1,u9,wax2,high.eq,wax0]
     ·exfalso;linarith only[u6,q8,high.w2,u1,q0,j1]
    ·linarith only[j3,u2,u1,high.eq,lm,j0,q6,cm,q2,ut,wax1,u9,wax2,ie,wax0]
    ·linarith only[j3,u1,cm,q6,high.eq,j0,u2,lm,q2,ut,wax1,u9,wax2,ie,wax0]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3,g8⟩|⟨q2,q6,q8,j3,g8⟩
     ·rcases h.cash67 with q0|⟨q0,j1⟩
      ·exfalso;linarith only[q2,q0]
      ·linarith only[x8,cm,u2,ie,high.eq,j0,u1,j1,high.w2,av,lm,u5,u9,y7,wax0]
     ·linarith only[j3,high.eq,u3,q6,u8,q8,j0,cm,u1,q2,ut,u5,u9,y7,wax0]
     ·linarith only[j3,u3,cm,high.w5,high.w2,j0,u1,lm,q2,ut,u5,u9,y7,high.eq,wax0]
     ·linarith only[j3,u2,u1,high.eq,lm,j0,q6,cm,q2,ut,u5,u9,y7,ie,wax0]
     ·linarith only[j3,u2,cm,q6,u1,j0,high.eq,lm,q2,ut,u5,u9,y7,ie,wax0]
    ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3,g8⟩|⟨q2,q6,q8,j3,g8⟩
     ·rcases h.cash67 with q0|⟨q0,j1⟩
      ·exfalso;linarith only[q2,q0]
      ·linarith only[x8,cm,u2,ie,high.eq,j0,u1,j1,high.w2,av,lm,u5,u9,wax1,ge8]
     ·linarith only[j3,high.eq,u3,q6,u8,q8,j0,cm,u1,av,ut,u5,u9,wax1,ge8]
     ·linarith only[j3,u1,cm,high.w5,u3,j0,high.w2,lm,q2,ut,u5,u9,wax1,high.eq,ge8]
     ·linarith only[j3,lm,u1,high.eq,q6,j0,u2,cm,q2,ut,u5,u9,wax1,ie,ge8]
     ·linarith only[j3,u2,cm,q6,u1,j0,high.eq,lm,q2,ut,u5,u9,wax1,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 j0 with q2|⟨q2,q6⟩|q2
   ·linarith only[av,high.eq,la,f7,q2,b5,u1,b6,x9,x6,un,u5,u9,y,j0]
   ·linarith only[b6,av,f7,high.eq,la,b5,x9,j0,u1,x6,un,q6,u9,y,q2]
   ·rcases h.mains60 high with ⟨q0,j1⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4,y0⟩|⟨q0,j1,f0,j4,y0⟩
    ·rcases h.cash67 with q1|⟨q1,j5⟩
     ·exfalso;linarith only[q0,q1]
     ·rcases splitGap53 h.modT (by decide) (174) with q3|q3
      ·linarith only[x8,f7,q3,ie,high.eq,j0,u1,j5,high.w2,lm,av,u5,u9,y,q2]
      ·linarith only[high.eq,f7,u2,j0,u8,u3,u1,q2,q3,av,x8,u5,u9,y,lm]
    ·rcases step53 p (1653) with q1|q1
     ·linarith only[j4,u2,u3,f7,q1,high.eq,j1,j0,u1,q0,ut,u5,u9,y,q2]
     ·rcases h.vCases with q3|⟨q3,j7,g3,g5,y1,y9⟩
      ·rcases step53 k (1450) with q7|q7
       ·linarith only[u1,q3,f7,f0,q1,q7,j0,high.eq,x6,av,un,u5,u9,y,u3]
       ·linarith only[j4,q3,u3,f7,u8,q7,j0,u1,high.eq,q0,ut,u5,u9,y,lm]
      ·linarith only[j4,q3,j0,f7,high.w2,u1,high.eq,u3,uv,ut,u5,u9,y,j7,q2]
    ·rcases h.vCases with q1|⟨q1,j5,f9,f1,o1,o3⟩
     ·linarith only[j4,f7,j0,high.w5,lm,u1,j1,q1,q0,ut,u5,u9,y,high.eq,q2]
     ·exfalso;linarith only[f0,u6,high.w2,u1,q1,j5]
    ·linarith only[j4,u2,u1,high.eq,lm,j1,f7,j0,q0,ut,u5,u9,y,ie,q2]
    ·linarith only[j4,f7,j0,j1,high.eq,u1,u2,lm,q0,ut,u5,u9,y,ie,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 j0 with q2|⟨q2,q6,q8⟩|q2
   ·linarith only[av,f7,la,q2,high.eq,b5,u1,b6,x9,x6,un,u5,u9,y,j0]
   ·linarith only[x9,f7,av,la,high.eq,high.w2,b5,u1,j0,x6,un,q6,q8,y,q2]
   ·linarith only[q2,j0,u2,u3,u1,high.eq,x8,av,cm,high.w2,lm,ut,u5,u9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,x8,high.w2,f7,lm,u1,x6,x9,u6,un,u5,u9,y,j0]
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
theorem G1024Pay73auxx668a0n1M:MixRules62 .aux 1024 ⟨11345852942002396697302025785083904,7032060545561001744913655040103424,-11498592923003440257242857388360704,3183593467695078592076317240282480,6594029999350651833112608220957328,-9777623467045730425188925461239808,-105605463219297512090715010682512,0,17833074149581124610016717050437706,-71433899282840217907056640,299457717765728556337247263119360,447147467675479896865442168179200,-5808350800473412938374804344456575,888198827067544653508296506682154,463602114942103367450702487840490,619278437858085287103533266842680,8800456458839780721563216007820⟩ 134460194604729683202381619919737:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u7:=h.q.hr;have u9:=h.q.hX;have b2:=h.limit;have b3:=h.cz;have b4:=h.bi;have b6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q5,q4,f5,g4⟩|⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4⟩
  ·have mixZ:=pickZero73_0 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3,g8⟩
   ·linarith only[q5,re,erz,ezr,u4,b4,u6,x9,x6,u2,b3,q4,f5,g4,j3]
   ·linarith only[q5,re,erz,ezr,u4,b4,u6,x9,x6,u2,q4,f5,g4,g8,j3]
  ·have mixZ:=pickZero73_1 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,q6⟩|⟨q2,q6,q8⟩
   ·rcases h.noGPay with q0|⟨q0,j1⟩|q0
    ·exfalso;linarith only[b6,hz.hw,az,q0,h.b0,u2,u3,u0,q5]
    ·rcases h.cash67 with q1|⟨q1,j5⟩
     ·exfalso;linarith only[q0,q1]
     ·rcases splitGap53 h.modT (by decide) (514) with q3|q3
      ·rcases step53 k (255) with q7|q7
       ·linarith only[hz.hw,u7,ezr,av,u4,b4,erz,j5,q7,u2,q3,b3,u5,u9,q4,q6,q5]
       ·linarith only[x8,hz.hw,u2,ezr,u4,b4,av,j5,q7,erz,b3,u5,u9,q4,q6,un,q5]
      ·linarith only[un,u0,u2,u3,u4,b4,h.q.ha,q5,erz,x8,b3,u5,u9,q4,q6,ezr,q3]
    ·rcases h.zeros60 with ⟨q1,j5⟩|⟨q1,j5⟩|⟨q1,j5,f9,f1⟩|⟨q1,j5,f9,f1⟩|⟨q1,j5,f9,f1⟩|⟨q1,j5,f9,f1⟩|⟨q1,j5,f9,f1⟩
     ·rcases h.cash67 with q3|⟨q3,j7⟩
      ·exfalso;linarith only[q1,q3]
      ·linarith only[q0,hz.hw,u3,ezr,u2,u4,b4,j7,erz,u7,av,b3,u5,u9,q4,q6,q5]
     ·linarith only[q0,b2,ez,u7,u3,u4,b4,j5,q1,ut,b3,u5,u9,q4,q6,ezr,q5]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·exfalso;linarith only[q3,q1]
      ·exfalso;linarith only[q3,j5]
      ·linarith only[f1,ezr,u2,u3,u4,b4,hz.hw,f9,x6,un,b3,u5,u9,q4,q6,q3,q5]
      ·linarith only[q3,erz,u3,u4,b4,hz.hw,u7,u0,q1,ut,b3,u5,u9,q4,q6,b2,q5]
      ·linarith only[q3,u7,u3,u4,b4,ezr,b2,erz,x6,re,b3,u5,u9,q4,q6,un,q5]
      ·linarith only[q3,u3,u7,u2,u4,b4,f9,u0,q1,ut,b3,u5,u9,q4,q6,erz,q5]
      ·linarith only[q3,u3,b2,u7,u4,b4,u0,erz,ezr,ut,b3,u5,u9,q4,q6,u2,q5]
      ·linarith only[q3,u3,b2,erz,u2,u4,b4,u0,x6,u7,b3,u5,u9,q4,q6,ezr,q5]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·exfalso;linarith only[q3,q1]
      ·exfalso;linarith only[j5,q3]
      ·linarith only[f1,u7,u2,erz,u4,b4,ezr,u6,x6,un,b3,u5,u9,q4,q6,q3,q5]
      ·linarith only[q3,erz,ez,u7,u4,b4,u2,b2,q1,ut,b3,u5,u9,q4,q6,u0,q5]
      ·linarith only[b2,j7,u7,u0,u4,b4,u2,erz,q1,ut,b3,u5,u9,q4,q6,ez,q5]
      ·linarith only[q3,erz,f1,u4,b4,q1,u3,u0,u2,ut,b3,u5,u9,q4,q6,u7,q5]
      ·linarith only[q3,erz,u3,u4,b4,u2,b2,u0,ezr,ut,b3,u5,u9,q4,q6,u7,q5]
      ·linarith only[q3,erz,b2,u0,u4,b4,q1,u3,u2,ut,b3,u5,u9,q4,q6,u7,q5]
     ·linarith only[f1,u3,u2,f9,u4,b4,erz,ez,q1,ut,b3,u5,u9,q4,q6,u7,q5]
     ·rcases h.alignedZero73 q1 j5 with ⟨q3,alignedPay⟩|⟨⟨q3,j7⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
      ·rcases alignedPay with q7|q7
       ·linarith only[f1,u7,u0,u4,b4,hz.hw,q3,erz,ut,ezr,b3,u5,u9,q4,q6,q7,q5]
       ·linarith only[b2,q7,ez,erz,u4,b4,u2,u7,q1,ut,b3,u5,u9,q4,q6,u0,q5]
      ·rcases alignedPay with q7|⟨q7,j9⟩
       ·linarith only[j7,erz,q3,u0,u4,b4,u7,ezr,x6,un,b3,u5,u9,q4,q6,q7,q5]
       ·linarith only[j9,erz,u7,u0,u4,b4,b2,ezr,x6,u2,b3,u5,u9,q4,q6,u3,q5]
      ·linarith only[f1,q3,u2,u7,u4,b4,erz,u3,hz.hw,q1,ut,b3,u5,u9,q4,q6,q5]
      ·rcases alignedPay with q7|q7
       ·linarith only[q3,u7,u2,erz,u4,b4,ezr,f1,x6,un,b3,u5,u9,q4,q6,q7,q5]
       ·linarith only[q7,u7,u2,u3,u4,b4,erz,b2,hz.hw,q1,ut,b3,u5,u9,q4,q6,q5]
      ·rcases alignedPay with q7|q7
       ·linarith only[q3,u7,f1,u2,u4,b4,ezr,erz,x6,un,b3,u5,u9,q4,q6,q7,q5]
       ·linarith only[q7,u7,b2,u2,u4,b4,erz,u3,hz.hw,q1,ut,b3,u5,u9,q4,q6,q5]
     ·rcases h.alignedZero73 q1 j5 with ⟨q3,alignedPay⟩|⟨⟨q3,j7⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
      ·rcases alignedPay with q7|q7
       ·linarith only[f1,u7,un,u4,b4,re,q3,ezr,x6,erz,b3,u5,u9,q4,q6,q7,q5]
       ·linarith only[u7,q7,ez,erz,u4,b4,u2,b2,q1,ut,b3,u5,u9,q4,q6,u0,q5]
      ·rcases alignedPay with q7|⟨q7,j9⟩
       ·linarith only[f1,j7,re,u7,u4,b4,ezr,erz,x6,un,b3,u5,u9,q4,q6,q7,q5]
       ·linarith only[j9,u0,u7,b2,u4,b4,ezr,erz,x6,u2,b3,u5,u9,q4,q6,u3,q5]
      ·linarith only[f1,q3,hz.hw,u7,u4,b4,erz,u3,q1,ut,b3,u5,u9,q4,q6,u2,q5]
      ·rcases alignedPay with q7|q7
       ·linarith only[q3,erz,u2,u7,u4,b4,ezr,f1,x6,un,b3,u5,u9,q4,q6,q7,q5]
       ·linarith only[q7,u3,hz.hw,u7,u4,b4,erz,b2,q1,ut,b3,u5,u9,q4,q6,u2,q5]
      ·rcases alignedPay with q7|q7
       ·linarith only[q3,re,f1,u7,u4,b4,ezr,erz,x6,un,b3,u5,u9,q4,q6,q7,q5]
       ·linarith only[q7,hz.hw,b2,u7,u4,b4,erz,u3,q1,ut,b3,u5,u9,q4,q6,u2,q5]
   ·rcases h.noGPay with q0|⟨q0,j1⟩|q0
    ·exfalso;linarith only[hz.hw,az,q0,h.b0,u2,u3,b6,u0,q5]
    ·rcases h.cash67 with q1|⟨q1,j5⟩
     ·exfalso;linarith only[q0,q1]
     ·linarith only[q6,hz.hw,u7,ezr,av,u4,b4,erz,j5,u2,u3,x8,u5,u9,q4,q8,q5]
    ·linarith only[q6,u7,ez,az,hz.hw,u4,b4,u2,u3,ut,q0,u5,u9,q4,q8,ezr,q5]
  ·have mixZ:=pickZero73_2 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,q6⟩
   ·linarith only[rb,hz.hw,u7,az,x8,u4,b4,u2,u3,ezr,b3,u5,u9,q4,q6,ez,q5]
  ·have mixZ:=pickZero73_3 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,q6⟩
   ·linarith only[rb,hz.hw,u7,az,x8,u4,b4,u2,u3,ezr,b3,u5,u9,q4,q6,ez,q5]
  ·have mixZ:=pickZero73_4 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,q6,q8⟩|⟨q2,q6,q8⟩|⟨q2,q6⟩
   ·rcases h.fix with q0|⟨q0,j1,f0⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with q1|q1
     ·exfalso;linarith only[kwz,q1,u2,ez,q5]
     ·rcases h.neg hz with q3|⟨q3,j7⟩
      ·rcases h.vCases with q7|⟨q7,j9,f8,g0,g7,o2⟩
       ·rcases h.zeros60 with ⟨q9,f4⟩|⟨q9,f4⟩|⟨q9,f4,g2,g9⟩|⟨q9,f4,g2,g9⟩|⟨q9,f4,g2,g9⟩|⟨q9,f4,g2,g9⟩|⟨q9,f4,g2,g9⟩
        ·exfalso;linarith only[q9,q0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j2|j2
         ·linarith only[q0,ay,q1,q7,u4,b4,b6,u6,x9,f4,ut,b3,u5,q6,q4,q8,j2,q2]
         ·rcases step53 k (0) with j6|j6
          ·linarith only[b6,j6,u2,u4,b4,q1,u0,x9,q0,ut,b3,u5,q6,q4,q8,q2]
          ·linarith only[q7,ez,q1,u6,u4,b4,j6,x9,q0,ut,b3,u5,q6,q4,q8,q2]
        ·linarith only[ez,u2,b6,f4,u4,b4,g2,x8,q0,ut,b3,u5,q6,q4,q8,u1,q5]
        ·linarith only[g9,ez,b6,f4,u4,b4,g2,u6,q0,ut,b3,u5,q6,q4,q8,u1,q5]
        ·linarith only[ez,u2,b6,f4,u4,b4,g2,x8,q0,ut,b3,u5,q6,q4,q8,u1,q5]
        ·linarith only[u1,u2,b6,f4,u4,b4,g9,g2,q0,ut,b3,u5,q6,q4,q8,ez,q5]
        ·linarith only[u1,u2,b6,f4,u4,b4,g9,g2,q0,ut,b3,u5,q6,q4,q8,ez,q5]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
        linarith only[q3,q7,ut,u6,u4,h.b0,b6,x9,ez,b3,u5,q6,q4,q8,q0,q5]
      ·rcases h.vCases with q7|⟨q7,j9,f8,g0,g7,o2⟩
       ·linarith only[q3,q1,u4,b4,u6,ut,x9,q0,q7,b3,u5,q6,q4,q8,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
        linarith only[ut,q7,u6,u4,b4,kz,j7,x9,q0,ez,b3,u5,q6,q4,q8,q5]
    ·rcases h.cash67 with q1|⟨q1,j5⟩
     ·exfalso;linarith only[q1,q0]
     ·rcases h.uCases with q3|⟨q3,j7,g3,g5,y1⟩
      ·rcases splitGap53 h.q.hp (by decide) (127) with q7|q7
       ·exfalso;linarith only[kwz,u2,ez,q7,q5]
       ·linarith only[q0,q3,q7,j1,u4,b4,u6,x9,b6,b3,u5,q6,q4,q8,u1,q2]
      ·rcases splitGap53 h.q.hp (by decide) (127) with q7|q7
       ·exfalso;linarith only[kwz,u2,ez,q7,q5]
       ·rcases step53 T (10) with q9|q9
        ·linarith only[u1,j5,q7,u6,u4,b4,y1,q9,av,j1,b3,u5,q6,q4,q8,q3,q5]
        ·rcases splitGap53 h.modT (by decide) (2) with j2|j2
         ·exfalso;linarith only[q9,j2,um]
         ·linarith only[j2,u1,q7,um,u4,b4,y1,x9,j1,b3,u5,q6,q4,q8,u6,q2]
   ·rcases h.fix with q0|⟨q0,j1,f0⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with q1|q1
     ·exfalso;linarith only[kwz,q1,u2,ez,q5]
     ·rcases h.neg hz with q3|⟨q3,j7⟩
      ·rcases h.vCases with q7|⟨q7,j9,f8,g0,g7,o2⟩
       ·rcases h.zeros60 with ⟨q9,f4⟩|⟨q9,f4⟩|⟨q9,f4,g2,g9⟩|⟨q9,f4,g2,g9⟩|⟨q9,f4,g2,g9⟩|⟨q9,f4,g2,g9⟩|⟨q9,f4,g2,g9⟩
        ·exfalso;linarith only[q0,q9]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j2|j2
         ·linarith only[q6,q0,ay,q1,q7,u4,b4,b6,u6,x9,f4,ut,u5,u9,q4,q8,j2,q2]
         ·rcases step53 k (0) with j6|j6
          ·linarith only[q6,b6,j6,u2,u4,b4,q1,u0,x9,q0,ut,u5,u9,q4,q8,q2]
          ·linarith only[q6,ez,q1,u6,u4,b4,j6,x9,q0,ut,q7,u5,u9,q4,q8,q2]
        ·linarith only[q6,u2,b6,f4,u4,b4,g2,x8,q0,ut,ez,u5,u9,q4,q8,u1,q5]
        ·linarith only[q6,ez,b6,f4,u4,b4,g2,u6,q0,ut,g9,u5,u9,q4,q8,u1,q5]
        ·linarith only[q6,u2,b6,f4,u4,b4,g2,x8,q0,ut,ez,u5,u9,q4,q8,u1,q5]
        ·linarith only[q6,u2,b6,f4,u4,b4,g9,g2,q0,ut,u1,u5,u9,q4,q8,ez,q5]
        ·linarith only[q6,u2,b6,f4,u4,b4,g9,g2,q0,ut,u1,u5,u9,q4,q8,ez,q5]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
        linarith only[q6,q7,ut,u6,u4,h.b0,b6,x9,ez,q3,u5,u9,q4,q8,q0,q5]
      ·rcases h.vCases with q7|⟨q7,j9,f8,g0,g7,o2⟩
       ·linarith only[q6,q1,u4,b4,u6,ut,x9,q0,q7,q3,u5,u9,q4,q8,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
        linarith only[q6,ut,q7,u6,u4,b4,kz,j7,x9,q0,ez,u5,u9,q4,q8,q5]
    ·rcases h.cash67 with q1|⟨q1,j5⟩
     ·exfalso;linarith only[q1,q0]
     ·rcases h.uCases with q3|⟨q3,j7,g3,g5,y1⟩
      ·rcases splitGap53 h.q.hp (by decide) (127) with q7|q7
       ·exfalso;linarith only[kwz,u2,ez,q7,q5]
       ·linarith only[q6,q3,q7,j1,u4,b4,u6,x9,b6,q0,u5,u9,q4,q8,u1,q2]
      ·rcases splitGap53 h.q.hp (by decide) (127) with q7|q7
       ·exfalso;linarith only[kwz,u2,ez,q7,q5]
       ·rcases step53 T (10) with q9|q9
        ·linarith only[q6,j5,q7,u6,u4,b4,y1,q9,av,j1,u1,u5,u9,q4,q8,q3,q5]
        ·rcases splitGap53 h.modT (by decide) (2) with j2|j2
         ·exfalso;linarith only[j2,um,q9]
         ·linarith only[q6,u1,q7,um,u4,b4,y1,x9,j1,j2,u5,u9,q4,q8,u6,q2]
   ·linarith only[ez,kwz,u4,b4,u6,uk,x9,uv,ut,b3,u5,u9,q4,q6,u1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x8:=h.pay.floor;have x9:=h.pay.pos;have u1:=h.q.he.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u9:=h.q.hX;have b3:=h.cz;have b4:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4,f5⟩|⟨q5,q4,f5⟩|⟨q5,q4⟩
  ·obtain ⟨q2,q6⟩:=jointFarLeft73 mix q5
   rcases hf with q0|q0
   ·linarith only[uk,q0,u1,u6,x8,u4,b4,av,h.q.hv.2,x9,ut,b3,u5,u9,q4,q6,uv,hg]
   ·linarith only[q5,q0,u1,h.so,h.q.ha,u4,b4,u6,av,x9,h.pay.pole.1,h.q.hv.1,b3,u5,u9,q4,q6,hg]
  ·obtain ⟨q2,q6,q8⟩:=jointFarOne73 mix q5 (by decide)
   rcases hf with q0|q0
   ·linarith only[h.so,q5,h.q.hv.2,u4,b4,u1,q0,x9,uv,ut,b3,u5,u9,q4,q8,h.q.hv.1,hg]
   ·linarith only[h.so,q5,u1,h.q.hv.1,u6,u4,b4,av,q0,x9,h.pay.pole.1,un,b3,u5,u9,q4,q8,hg]
  ·rcases jointFarTwo73 mix q5 hp (by decide) with ⟨q2,q6,q8⟩|⟨q2,q6⟩
   ·linarith only[x9,h.so,ie,u1,her,u4,b4,cm,u6,uv,ut,b3,q6,u9,f5,q8,q5]
   ·linarith only[hw,x8,ie,u1,her,u4,b4,av,cm,u6,uv,ut,b3,u5,u9,f5,q6,q2]
  ·obtain ⟨q2,q6⟩:=jointFarRest73 mix q5 (by decide) (by decide)
   linarith only[hw,x8,ie,av,u1,her,u4,b4,ut,cm,uv,u6,b3,u5,u9,f5,q6,q5]
  ·obtain ⟨q2,q6⟩:=jointFarRest73 mix q5 (by decide) (by decide)
   linarith only[hw,x8,ie,av,u1,her,u4,b4,uv,cm,u6,ut,b3,u5,u9,q4,q6,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x9:=h.pay.pos;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u6:=h.q.hi;have u8:=h.q.ha;have b3:=h.cz;have b4:=h.bi;have b6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) j0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨q2,q6⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,u6,b6,u8,q0,u4,b4,u1,av,x9,x6,u2,b3,q2,hX,wax1,q6,lmu,hg]
    ·linarith only[b6,hk,u3,q0,u4,b4,u1,x9,uv,ut,b3,q2,hX,wax1,q6,lmu,u2,hg]
   ·obtain ⟨q2,q6,q8,j3⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,u6,b6,u8,q0,u4,b4,u1,av,x9,x6,u2,b3,wax3,q2,hg,j3,xmu,wax1]
    ·linarith only[b6,hk,u3,q0,u4,b4,u1,x9,uv,ut,b3,wax3,q2,hg,j3,xmu,u2,wax1]
   ·obtain ⟨q2,q6,q8,j3⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,u6,b6,u8,q2,u4,b4,u1,av,x9,x6,u2,b3,hg,q0,j3,xmu,lmu,wax3]
    ·have q1:=q0
     rcases h.cash67 with q3|⟨q3,j7⟩
     ·rcases splitGap53 h.q.hp (by decide) (255) with q7|q7
      ·linarith only[b6,hk,u1,lmu,wax0,u4,b4,q7,x9,q3,ut,b3,hg,q0,j3,xmu,u3,wax3]
      ·linarith only[b6,hk,u3,u6,wax2,u4,b4,u1,x9,uv,ut,b3,cm,j3,wax1,q7,wax3]
     ·rcases step53 T (2) with q7|q7
      ·rcases step53 k (169) with q9|q9
       ·exfalso;linarith only[hk,u3,q9,wax0,h.b0,u2,b6,hg,q1]
       ·rcases h.vCases with j2|⟨j2,o9,w9,m0,t5,m1⟩
        ·rcases step53 r (511) with j6|j6
         ·linarith only[j7,hk,u3,j6,lmu,wax0,u4,b4,u1,x9,av,q9,b3,hg,q0,j3,xmu,q7,wax3]
         ·rcases splitGap53 h.q.hp (by decide) (255) with j8|j8
          ·exfalso;linarith only[u1,j8,j6]
          ·linarith only[hk,j2,q3,u1,wax2,u4,b4,b6,u6,x9,b3,cm,j3,wax1,j8,um,wax3]
        ·have vr:=hv j2
         exfalso;linarith only[t5,q3]
      ·rcases step53 a (3) with q9|q9
       ·rcases step53 k (169) with j2|j2
        ·exfalso;linarith only[b6,hk,u3,j2,wax0,h.b0,u2,hg,q1]
        ·rcases h.vCases with j6|⟨j6,o5,t2,t3,o7,t4⟩
         ·rcases step53 r (511) with j8|j8
          ·rcases step53 T (7) with f2|f2
           ·rcases h.uCases with f3|⟨f3,o4,o6,t0,t1⟩
            ·linarith only[hk,u3,j8,lmu,wax0,u4,b4,u1,x9,f3,b3,hg,q0,j3,xmu,q7,j2,wax3]
            ·rcases splitGap53 h.modT (by decide) (1) with f6|f6
             ·linarith only[j7,hk,lmu,j8,wax0,u4,b4,j2,ie,o6,u1,b3,hg,q0,j3,xmu,f6,um,wax3]
             ·exfalso;linarith only[f3,f6,f2]
           ·rcases splitGap53 h.modT (by decide) (1) with f3|f3
            ·exfalso;linarith only[f3,f2,um]
            ·linarith only[j2,hk,u3,j8,lmu,wax0,u4,b4,u1,x9,f3,b3,hg,q0,j3,xmu,um,wax3]
          ·rcases splitGap53 h.q.hp (by decide) (255) with f2|f2
           ·exfalso;linarith only[u1,f2,j8]
           ·linarith only[b6,hk,j6,q7,u1,wax2,u4,b4,u6,x9,b3,cm,j3,wax1,f2,um,wax3]
         ·have vr:=hv j6
          exfalso;linarith only[q7,o7]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j2|j2
        ·exfalso;linarith only[q9,ay,j2]
        ·rcases splitGap53 h.modT (by decide) (0) with j6|j6
         ·exfalso;linarith only[j6,um,q7]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with j8|j8
          ·rcases step53 k (169) with f2|f2
           ·exfalso;linarith only[b6,hk,u3,f2,wax0,h.b0,u2,hg,q1]
           ·rcases h.vCases with f3|⟨f3,o4,o6,t0,t1,t6⟩
            ·rcases step53 r (511) with f6|f6
             ·rcases splitGap53 h.modT (by decide) (1) with g1|g1
              ·linarith only[j7,hk,lmu,f6,wax0,u4,b4,f2,ie,um,u1,b3,hg,q0,j3,xmu,q9,g1,wax3]
              ·linarith only[f2,hk,u3,f6,wax0,u4,b4,u1,x9,um,b3,hg,q0,j3,xmu,g1,lmu,wax3]
             ·rcases splitGap53 h.q.hp (by decide) (255) with g1|g1
              ·exfalso;linarith only[u1,g1,f6]
              ·linarith only[b6,hk,f3,wax2,u4,b4,u1,u6,x9,um,b3,cm,j3,wax1,g1,j6,wax3]
            ·have vr:=hv f3
             exfalso;linarith only[q9,o4]
          ·rcases step53 k (169) with f2|f2
           ·exfalso;linarith only[hk,u3,f2,wax0,h.b0,u2,hg,b6,q1]
           ·rcases h.vCases with f3|⟨f3,o4,o6,t0,t1,t6⟩
            ·rcases step53 r (511) with f6|f6
             ·linarith only[j7,hk,lmu,f6,wax0,u4,b4,f2,ie,x9,ya,u1,b3,hg,q0,j3,xmu,j8,um,wax3]
             ·rcases splitGap53 h.q.hp (by decide) (255) with g1|g1
              ·exfalso;linarith only[u1,g1,f6]
              ·linarith only[hk,f3,b6,j6,wax2,u4,b4,u1,u6,x9,b3,cm,j3,wax1,g1,um,wax3]
            ·have vr:=hv f3
             exfalso;linarith only[j8,ya,o4]
   ·obtain ⟨q2,q6,q8⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,u6,b6,u8,q0,u4,b4,u1,av,x9,x6,u2,b3,re,hg,xmu,wax2,lmu,q8]
    ·have q1:=q0
     rcases h.vCases with q3|⟨q3,j7,g3,g5,y1,y9⟩
     ·rcases h.uCases with q7|⟨q7,j9,f8,g0,g7⟩
      ·rcases nearDiv53 nuq with q9|⟨q9,f4⟩
       ·linarith only[b6,hk,u3,q3,q0,u4,b4,u1,x9,q7,ut,b3,wax1,cm,wax0,wax2,q9,q8]
       ·have j2:=q9
        have o9:=f4
        rcases step53 k (0) with j6|j6
        ·linarith only[ue,re,u2,hk,u4,b4,b6,q7,x9,ut,b3,wax1,cm,wax0,wax2,j6,q8]
        ·linarith only[hk,re,q3,u4,b4,u6,x9,u1,ut,b3,wax1,cm,wax0,wax2,j6,ue,q8]
      ·rcases nearDiv53 nuq with q9|⟨q9,f4⟩
       ·linarith only[b6,hk,u3,j9,q0,u4,b4,uv,u1,x9,b3,wax1,cm,wax0,wax2,q9,u2,q8]
       ·have j2:=q9
        have o9:=f4
        rcases h.cash67 with j6|⟨j6,o5⟩
        ·exfalso;linarith only[j9,j6]
        ·linarith only[q7,u1,g7,ur,u4,b4,uv,u3,x9,o5,b3,wax1,cm,wax0,wax2,f8,hk,q8]
     ·have vr:=hv q3
      rcases nearDiv53 nuq with q7|⟨q7,j9⟩
      ·linarith only[b6,hk,u3,q0,u4,b4,u1,x9,uv,ut,b3,wax1,cm,wax0,wax2,q7,q3,q8]
      ·have q9:=q7
       have f4:=j9
       rcases splitGap53 h.q.hp (by decide) (0) with j2|j2
       ·exfalso;linarith only[vr,u1,j2]
       ·linarith only[j2,ie,u6,u4,b4,b6,x9,uv,ut,b3,wax1,cm,wax0,wax2,hk,u1,q8]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·rcases nu with q0|q0
    ·linarith only[hk,u6,b6,u8,q2,av,b4,u1,cm,x9,x6,u2,b3,y,hX,xmu2,y2,lmu2,q0,j0]
    ·linarith only[cm,hk,q0,u2,q2,b6,b4,x6,u1,u6,un,b3,y,x9,xmu,lmu2,xmu2,y2,av,j0]
   ·rcases nu with q0|q0
    ·linarith only[cm,hk,q2,u2,q0,b6,b4,x6,u1,u6,un,b3,xmu2,y2,lmu,x9,y,xmu,av,j0]
    ·linarith only[b6,hk,u3,q2,u1,b4,cm,x9,uv,ut,b3,y,y2,xmu2,rv,lmu2,q0,ue,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u8:=h.q.ha;have u9:=h.q.hX;have b3:=h.cz;have b4:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f7⟩|⟨j0,f7⟩|⟨j0,f7⟩
  ·have paired:=mainBands73 (by decide) (one j0) (mainY j0) (mainY j0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,u3,u2,h.so,u8,wax0,hg]
   ·exfalso;linarith only[u2,u8,u3,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨q2,q6,q8⟩:=mixCell
    linarith only[hw,u2,ut,av,la,u1,u4,h.b0,h.so,hg,high.eq,x9,b3,wax1,u9,wax2,q8,wax0]
   ·obtain ⟨q2,q6⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (460) with q0|q0
    ·linarith only[q0,high.eq,u1,u2,u8,u4,h.b0,x9,hg,la,av,ut,b3,u5,u9,wax1,q6,wax0]
    ·linarith only[x9,h.so,high.eq,u6,u1,la,u4,h.b0,wax0,av,hg,q0,ut,b3,u5,u9,wax1,q6]
   ·obtain ⟨q2,q6,q8,j3⟩:=mixCell
    linarith only[h.b0,high.eq,u8,la,u6,u4,u1,x9,j3,av,u2,ut,b3,wax1,wax2,wax3,hg,wax0]
   ·obtain ⟨q2,q6,q8⟩:=mixCell
    linarith only[u8,u6,av,la,high.eq,u4,h.b0,x9,hg,u1,u2,ut,b3,u5,wax1,wax2,q8,wax0]
   ·obtain ⟨q2,q6,q8,_⟩:=mixCell
    rcases h.mains60 high with ⟨q0,j1⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4,y0⟩|⟨q0,j1,f0,j4,y0⟩
    ·rcases h.cash67 with q1|⟨q1,j5⟩
     ·exfalso;linarith only[q0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (340) with q3|q3
      ·exfalso;linarith only[hg,u8,u3,u2,q3,lm,u1]
      ·rcases h.vCases with q7|⟨q7,j9,f8,g0,g7,o2⟩
       ·rcases h.uCases with q9|⟨q9,f4,g2,g9,o8⟩
        ·rcases step53 T (1379) with j2|j2
         ·rcases step53 p (1295) with j6|j6
          ·rcases step53 k (852) with j8|j8
           ·exfalso;linarith only[ie,lm,j8,high.eq,j0,u2,u3,wax0]
           ·linarith only[j8,j6,j2,u1,high.eq,u4,b4,j5,cm,x8,q9,b3,wax1,u9,wax2,q8,wax0,q7]
          ·rcases splitGap53 h.modT (by decide) (344) with j8|j8
           ·rcases step53 a (0) with f2|f2
            ·rcases splitGap53 h.modT (by decide) (343) with f3|f3
             ·linarith only[x8,f3,q3,q7,high.eq,j0,b4,lm,j5,cm,q9,av,b3,wax1,u9,wax2,q8,wax0]
             ·linarith only[av,f3,q3,ie,f2,high.eq,u4,b4,cm,lm,un,x8,b3,wax1,u9,wax2,q8,wax0]
            ·rcases step53 b (0) with f3|f3
             ·linarith only[x8,f3,u1,lm,high.eq,u4,j8,f2,j5,cm,q7,q9,b3,wax1,u9,wax2,q8,wax0]
             ·rcases step53 k (852) with f6|f6
              ·exfalso;linarith only[lm,ie,u2,f6,high.eq,j0,u3,wax0]
              ·linarith only[u1,f2,f3,f6,wax0,q7,cm,b4,u4,j5,high.eq,j8,q9,b3,wax1,u9,wax2,q8]
           ·exfalso;linarith only[j8,j2,un]
         ·rcases step53 k (852) with j6|j6
          ·exfalso;linarith only[u2,ie,lm,high.eq,j0,j6,u3,wax0]
          ·rcases step53 b (0) with j8|j8
           ·linarith only[j6,cm,q3,high.eq,u4,j8,q7,lm,j2,x8,u1,b3,wax1,u9,wax2,q8,q9,wax0]
           ·linarith only[j6,u3,cm,q3,high.eq,j8,u4,b4,j5,wax0,x8,u1,b3,wax1,u9,wax2,q8,q9]
        ·rcases splitGap53 h.q.hp (by decide) (341) with j2|j2
         ·exfalso;linarith only[u3,hg,g2,j2,lm,u1,u2]
         ·linarith only[x8,cm,q7,high.eq,u4,b4,ie,j5,u1,um,high.w5,b3,wax1,u9,wax2,q8,j2,wax0]
       ·exfalso;linarith only[q0,g7]
    ·rcases splitGap53 h.q.hp (by decide) (340) with q1|q1
     ·exfalso;linarith only[u2,u3,u8,lm,hg,u1,q1]
     ·rcases h.vCases with q3|⟨q3,j7,g3,g5,y1,y9⟩
      ·rcases step53 p (3358) with q7|q7
       ·linarith only[j4,u1,u2,u3,high.eq,j0,b4,j1,cm,q0,ut,b3,wax1,u9,wax2,q8,q7,wax0]
       ·rcases step53 a (0) with q9|q9
        ·linarith only[j4,high.eq,lm,av,q9,q1,j0,b4,cm,ie,x6,un,b3,wax1,u9,wax2,q8,wax0]
        ·linarith only[u3,high.eq,f0,q3,cm,u4,b4,q9,q7,u1,q0,ut,b3,wax1,u9,wax2,q8,wax0]
      ·linarith only[j4,u1,high.w2,q3,high.eq,u4,b4,u3,cm,uv,ut,b3,wax1,u9,wax2,q8,j7,wax0]
    ·rcases h.vCases with q1|⟨q1,j5,f9,f1,o1,o3⟩
     ·rcases step53 b (0) with q3|q3
      ·linarith only[j4,cm,u8,lm,u4,q3,u1,j1,q1,q0,ut,b3,wax1,u9,wax2,q8,high.eq,wax0]
      ·exfalso;linarith only[b4,q1,u1,j1,q3]
     ·exfalso;linarith only[u6,f0,high.w2,u1,q1,j5]
    ·linarith only[j4,u2,u1,high.eq,lm,j0,b4,j1,cm,q0,ut,b3,wax1,u9,wax2,q8,ie,wax0]
    ·linarith only[j4,u1,cm,j1,high.eq,j0,b4,u2,lm,q0,ut,b3,wax1,u9,wax2,q8,ie,wax0]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q2,q6⟩:=mixCell
     linarith only[x8,u2,lm,u1,ut,u4,b4,av,cm,high.w2,high.eq,u3,b3,u5,u9,y7,q6,wax0]
    ·obtain ⟨q2,q6⟩:=mixCell
     linarith only[ge8,x8,lm,u3,u2,high.eq,u4,b4,u1,cm,high.w2,av,ut,b3,u5,u9,wax1,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,high.eq,la,f7,high.w2,lm,b4,u1,x6,x9,u6,ut,b3,u5,u9,y,y2,j0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,f7,la,high.w2,lm,high.eq,b4,u1,x6,x9,u6,ut,b3,u5,u9,y,y2,j0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,high.eq,la,high.w2,f7,lm,b4,u1,x6,x9,u6,ut,b3,u5,u9,y,y2,j0]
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
theorem G2048Pay73skipx1241a0n1M:MixRules62 .skip 2048 ⟨1141665067253812704673374555884482717559751072,1141665067253812704673374555884482717559751072,-1183505341049283811400198831726836908552484464,221902214951127286386605159169664068267676904,684699094288881606645186840745916167082472880,-906601291563731821971301487830868589019429784,-281935195915677535066940426940126317567740696,-8838138535530245256042355823165360000,2041060710323006637727020763986589061205472729,-44185327816960285122994445176656718704148480,16794580362226827381784852870326346194513920,113378360492500000937006308010083659072179154,-256684962814274026375129742065605279881502211,0,1106202539549807730552057539877922482213,36800059942528572806479051438527386227501831,16255770338180914873776732405699724880277514⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  have high73:2048≤H:=lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u9:=h.q.hX;have b1:=h.oddLimit;have b2:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q5,q4,f5,g4⟩|⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4⟩
  ·linarith only[q5,re,erz,ezr,u4,u6,h.pay.pos,x6,u2,q4,f5,g4,b1]
  ·rcases h.noGPay with q2|⟨q2,q6⟩|q2
   ·exfalso;linarith only[h.so,hz.hw,az,q2,h.b0,u2,u3,q5,h.q.he.1,high73]
   ·linarith only[q6,hz.hw,u2,az,h.q.hr,u4,erz,u3,x8,ezr,u5,u9,q4,q5,ya,high73]
   ·rcases h.zeros60 with ⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩
    ·linarith only[j1,hz.hw,ez,az,h.q.hr,u4,erz,u2,q2,ya,u5,u9,q4,q5,ezr,high73]
    ·linarith only[q2,b2,ez,ezr,u3,u4,b1,j1,x6,un,u5,u9,q4,q5,u6,high73]
    ·linarith only[j4,erz,u2,b1,h.q.hr,u4,hz.hw,b2,q0,ut,u5,u9,q4,q5,u6,high73]
    ·linarith only[j4,ezr,u2,erz,b1,u4,u6,u1,x6,un,u5,u9,q4,q5,b2,high73]
    ·linarith only[j4,q0,u6,re,erz,u4,f0,u2,ut,u5,u9,q4,q5,b1,high73]
    ·rcases h.vCases with q1|⟨q1,j5,f9,f1,o1,o3⟩
     ·linarith only[j4,u6,q1,b1,u4,re,u1,q0,ut,u5,u9,q4,q5,b2,high73]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[j4,ez,u6,ya,u4,vr,u3,uv,ut,u5,u9,q4,q5,j5,high73]
    ·linarith only[j4,erz,ez,b1,u6,u4,ezr,u1,x6,un,u5,u9,q4,q5,b2,high73]
  ·linarith only[rb,hz.hw,ya,az,x8,u4,erz,u2,um,ezr,u5,u9,q4,q5,ez,high73]
  ·linarith only[rb,hz.hw,ya,az,x8,u4,erz,u2,um,ezr,u5,u9,q4,q5,ez,high73]
  ·linarith only[u1,ez,kwz,ya,u4,u6,kz,h.pay.pos,uk,ut,u5,u9,q4,q5,x8,high73]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  have high73:2048≤H:=lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x8:=h.pay.floor;have x9:=h.pay.pos;have u1:=h.q.he.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u9:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4,f5⟩|⟨q5,q4,f5⟩|⟨q5,q4⟩
  ·rcases hf with q2|q2
   ·linarith only[u6,q2,u1,h.q.hK,h.so,u4,h.b0,x8,h.q.hv.2,x9,uv,ut,u5,u9,q4,hg,ya,high73]
   ·linarith only[q5,q2,u1,h.so,h.q.hv.1,u4,h.b0,u6,av,x9,h.pay.pole.1,un,u5,u9,q4,hg,ya,high73]
  ·linarith only[h.so,q5,h.q.hv.2,u6,her,u4,h.b0,x8,u1,x9,uv,ut,u5,u9,q4,cm,ya,high73]
  ·linarith only[x9,h.so,ie,u1,her,u4,h.b0,x8,cm,u6,uv,ut,u5,u9,f5,q5,ya,high73]
  ·linarith only[hw,x8,ie,av,u1,her,u4,ut,cm,uv,u6,u5,u9,f5,q5,ya,high73]
  ·linarith only[hw,x8,ie,av,u1,her,u4,uv,cm,u6,ut,u5,u9,q4,q5,ya,high73]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  have high73:2048≤H:=lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u6:=h.q.hi;have b1:=h.oddLimit;have b5:=h.b0;have b6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with j0|j0
  ·specialize eqn j0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[hk,u6,b6,u2,q2,u4,b5,u1,av,x9,x6,un,wax0,hX,wax1,lmu,hg,ya,high73]
    ·linarith only[b6,hk,u3,u6,q2,u4,b5,x8,u1,x9,uv,ut,wax0,hX,wax1,lmu,hg,ya,high73]
   ·rcases nu with q2|q2
    ·linarith only[hk,u6,b6,u2,q2,u4,b5,u1,av,x9,x6,un,wax3,wax0,hg,xmu,wax1,ya,high73]
    ·linarith only[b6,hk,u3,u6,q2,u4,b5,x8,u1,x9,uv,ut,wax3,wax0,hg,xmu,wax1,ya,high73]
   ·rcases nu with q2|q2
    ·linarith only[hk,u6,b6,u2,wax0,u4,b5,u1,av,x9,x6,un,hg,q2,xmu,lmu,wax3,ya,high73]
    ·linarith only[b6,hk,u3,u6,wax0,u4,b5,x8,u1,x9,uv,ut,hg,q2,xmu,lmu,wax3,ya,high73]
   ·rcases nu with q2|q2
    ·linarith only[hk,u6,b6,rv,q2,u4,b5,u1,av,x9,x6,un,re,hg,xmu,lmu,wax2,ya,high73]
    ·rcases h.vCases with q0|⟨q0,j1,f0,j4,y0,o0⟩
     ·rcases nearDiv53 nuq with q1|⟨q1,j5⟩
      ·linarith only[x8,hk,u6,q0,q2,u4,b5,b6,u1,x9,ya,ut,wax1,cm,wax0,q1,wax2,um,high73]
      ·rcases step53 k (0) with q3|q3
       ·rcases h.uCases with q7|⟨q7,j9,f8,g0,g7⟩
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q9|q9
         ·rcases step53 i (0) with j2|j2
          ·linarith only[re,q3,u2,hk,u4,j2,b6,b5,x9,uk,ut,wax1,cm,wax0,wax2,b1,high73]
          ·linarith only[b6,re,q7,ie,u4,b5,u1,hk,x9,q9,ut,wax1,cm,wax0,j2,wax2,high73]
         ·linarith only[q3,b6,hk,u4,b5,q0,u1,x9,q7,ut,wax1,cm,wax0,q9,wax2,b1,high73]
        ·linarith only[um,g7,j9,ya,u4,u1,ie,x9,g0,q3,wax1,cm,wax0,h.limit,wax2,hk,high73]
       ·linarith only[hk,re,q0,u1,u4,b1,u6,x9,ue,ut,wax1,cm,wax0,q3,wax2,high73]
     ·have vr:=hv q0
      rcases nearDiv53 nuq with q1|⟨q1,j5⟩
      ·linarith only[b6,hk,u3,j1,q2,u4,b5,u6,u1,x9,uv,ut,wax1,cm,wax0,q1,wax2,ya,high73]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
       ·exfalso;linarith only[vr,u1,q3]
       ·linarith only[q3,ie,u6,u1,u4,b5,j1,b6,x9,uv,ut,wax1,cm,wax0,hk,wax2,ya,high73]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[hk,u6,b6,u2,q2,av,b5,u1,cm,x9,x6,un,y,re,xmu,lmu,j0,ya,high73]
   ·linarith only[b6,hk,b1,u6,q2,u1,b5,cm,x9,ue,ut,y,rv,xmu,lmu,j0,uv,high73]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  have high73:2048≤H:=lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u8:=h.q.ha;have u9:=h.q.hX;have b5:=h.b0;have b6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f7⟩|⟨j0,f7⟩|⟨j0,f7⟩
  ·have extra:=mainY j0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one j0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,b5,u3,u2,b6,u8,wax0,hg,high73]
   ·exfalso;linarith only[u2,u8,u3,wax0,b5,hw,b6,high.eq,hg,high73]
   ·linarith only[hw,u2,ut,av,la,u1,u4,b5,u8,hg,high.eq,x9,wax1,u9,wax2,wax0,ya,high73]
   ·rcases step53 r (1843) with q2|q2
    ·linarith only[u8,high.eq,av,ut,q2,u4,b5,x9,hg,la,u2,u1,u5,u9,wax1,wax0,ya,high73]
    ·rcases splitGap53 h.q.hp (by decide) (921) with q0|q0
     ·exfalso;linarith only[q2,u1,q0]
     ·rcases step53 w (2254) with q1|q1
      ·linarith only[q0,wax0,la,high.eq,u6,u4,b5,av,hg,x9,q1,ut,u5,u9,wax1,u1,ya,x6]
      ·rcases step53 r (1845) with q3|q3
       ·linarith only[av,high.eq,q3,la,ya,q1,u4,b5,u2,x9,u8,ut,u5,u9,wax1,u1,hg,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (922) with q7|q7
        ·exfalso;linarith only[q3,q7,u1]
        ·linarith only[la,high.eq,ut,av,u6,u4,b5,q7,u1,x9,u2,ya,u5,u9,wax1,u8,hg,wax0]
   ·rcases step53 r (1638) with q2|q2
    ·linarith only[u1,high.eq,ut,b5,q2,u8,u4,la,x9,hg,av,u2,wax1,wax2,wax3,wax0,ya,high73]
    ·rcases step53 k (1229) with q0|q0
     ·linarith only[b6,wax0,high.eq,ut,hg,av,u4,b5,u1,q0,x9,la,wax1,wax2,wax3,q2,ya,u2]
     ·rcases splitGap53 h.q.hp (by decide) (819) with q1|q1
      ·linarith only[high73,wax0,u1,un,q0,x6,u4,u6,x9,hg,av,wax1,wax2,wax3,q1,ya,high.eq]
      ·linarith only[x9,wax0,ut,u1,u2,u4,b5,av,u8,u6,hg,q1,wax1,wax2,wax3,la,ya,high.eq]
   ·rcases splitGap53 h.q.hp (by decide) (716) with q2|q2
    ·linarith only[la,u2,u1,u8,high.eq,u4,b5,x9,hg,q2,av,ut,u5,wax1,wax2,wax0,ya,high73]
    ·rcases step53 w (2664) with q0|q0
     ·rcases h.vCases with q1|⟨q1,j5,f9,f1,o1,o3⟩
      ·linarith only[q1,q2,cm,q0,x9,ya,u4,u1,high.eq,u6,b5,av,ut,u5,wax1,wax2,wax0,b6]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
       ·linarith only[x9,b6,hg,b5,j5,u1,u4,u6,high.eq,high73,av,q1,ut,u5,wax1,wax2,wax0,q3]
       ·exfalso;linarith only[j5,q3,ya]
     ·rcases step53 r (1435) with q1|q1
      ·rcases step53 k (1332) with q3|q3
       ·linarith only[b6,high.eq,u2,q2,b5,hg,u4,q3,la,wax0,x9,av,ut,u5,wax1,wax2,ya,u1]
       ·exfalso;linarith only[high.eq,q0,hg,wax0,u8,q3,q1]
      ·rcases splitGap53 h.q.hp (by decide) (717) with q3|q3
       ·exfalso;linarith only[q1,u1,q3]
       ·rcases step53 k (1334) with q7|q7
        ·rcases h.uCases with q9|⟨q9,f4,g2,g9,o8⟩
         ·linarith only[u2,high.eq,q3,la,q9,u4,hg,u1,wax0,x9,av,ut,u5,wax1,wax2,ya,b5,q7]
         ·linarith only[q3,high.eq,av,f4,hg,u4,ya,u1,wax0,x9,u6,u2,u5,wax1,wax2,b6,b5,q9]
        ·rcases step53 r (1437) with q9|q9
         ·linarith only[q9,high.eq,u6,un,u1,av,u4,wax0,x9,x6,q7,u5,wax1,wax2,u3,ya,hg]
         ·rcases splitGap53 h.q.hp (by decide) (718) with j2|j2
          ·exfalso;linarith only[q9,u1,j2]
          ·rcases step53 k (1336) with j6|j6
           ·rcases h.uCases with j8|⟨j8,t7,m2,m3,m4⟩
            ·linarith only[ut,high.eq,u2,ya,j8,u4,b5,j2,wax0,x9,la,u1,u5,wax1,wax2,j6,av,hg]
            ·linarith only[u2,high.eq,t7,av,ya,u4,b6,j2,wax0,x9,u6,u1,u5,wax1,wax2,j8,b5,hg]
           ·rcases step53 r (1439) with j8|j8
            ·linarith only[high.eq,u6,un,u1,av,u4,j6,wax0,x9,x6,u3,u5,wax1,wax2,j8,ya,hg]
            ·rcases splitGap53 h.q.hp (by decide) (719) with f2|f2
             ·exfalso;linarith only[j8,u1,f2]
             ·rcases step53 w (2675) with f3|f3
              ·rcases h.vCases with f6|⟨f6,t8,m5,m6,m7,m8⟩
               ·linarith only[high.eq,av,u1,ut,u6,u4,b5,f2,wax0,x9,ya,f6,u5,wax1,wax2,f3,b6,cm]
               ·linarith only[high.eq,av,u1,u6,hg,u4,t8,b6,wax0,x9,f6,ut,u5,wax1,wax2,f2,ya,b5]
              ·rcases step53 k (1338) with f6|f6
               ·rcases h.uCases with g1|⟨g1,t9,w0,m9,x0⟩
                ·linarith only[f2,high.eq,f6,ya,u1,u4,g1,la,wax0,x9,av,ut,u5,wax1,wax2,u2,b5,hg]
                ·linarith only[b6,high.eq,f6,t9,b5,u1,u4,ya,wax0,x9,u6,w0,u5,wax1,wax2,um,f3,hg]
               ·rcases splitGap53 h.q.hp (by decide) (720) with g1|g1
                ·exfalso;linarith only[high.eq,g1,u1,f6,wax0,u8,f3,hg]
                ·rcases step53 w (2679) with y3|y3
                 ·rcases h.vCases with g6|⟨g6,x1,x2,x3,x4,x5⟩
                  ·linarith only[high.eq,b5,u1,g1,ya,u4,u6,y3,wax0,x9,av,ut,u5,wax1,wax2,g6,b6,cm]
                  ·linarith only[x6,high.eq,b5,u6,g1,ut,u4,u1,av,wax0,x9,g6,la,u5,wax1,wax2,ya,hg]
                 ·rcases step53 k (1340) with g6|g6
                  ·linarith only[u2,high.eq,u6,ya,u1,u4,y3,la,wax0,x9,av,ut,u5,wax1,wax2,g6,b5,hg]
                  ·rcases splitGap53 h.q.hp (by decide) (721) with y4|y4
                   ·exfalso;linarith only[high.eq,y4,g6,u1,y3,wax0,u8,hg]
                   ·linarith only[high.eq,ya,u6,y4,u1,u4,ut,av,wax0,x9,u2,u8,u5,wax1,wax2,la,b5,hg]
   ·clear * - wax0 extra high73
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3,g8⟩|⟨q2,q6,q8,j3,g8⟩
     ·rcases h.vCases with q0|⟨q0,j1,f0,j4,y0,o0⟩
      ·rcases step53 T (1519) with q1|q1
       ·linarith only[q6,q0,q1,u8,ie,u4,lm,cm,high.eq,ya,av,u5,u9,y7,wax0,u1,high73]
       ·rcases step53 r (1365) with q3|q3
        ·linarith only[high.eq,lm,high.w2,u2,u3,u4,u1,q1,cm,x8,av,u5,u9,y7,wax0,ya,q3]
        ·rcases splitGap53 h.q.hp (by decide) (682) with q7|q7
         ·exfalso;linarith only[u1,q7,q3]
         ·rcases splitGap53 h.modT (by decide) (380) with q9|q9
          ·linarith only[q6,high.eq,q7,cm,ya,x8,u4,q0,q9,lm,av,u5,u9,y7,wax0,u1,ie]
          ·rcases step53 w (2739) with j2|j2
           ·linarith only[lm,high.eq,j2,q0,x8,u4,av,q9,un,u3,cm,u5,u9,y7,wax0,ya,u1]
           ·rcases step53 r (1369) with j6|j6
            ·exfalso;linarith only[j6,u8,u3,j2,high.eq,lm,u2,ie]
            ·rcases splitGap53 h.q.hp (by decide) (684) with j8|j8
             ·exfalso;linarith only[u1,j6,j8]
             ·rcases splitGap53 h.modT (by decide) (381) with f2|f2
              ·linarith only[f2,q6,j8,ya,lm,u4,q0,wax0,av,high.eq,cm,u5,u9,y7,ie,u1,x8]
              ·rcases step53 w (2746) with f3|f3
               ·linarith only[f2,lm,f3,q0,u3,u4,av,wax0,un,high.eq,cm,u5,u9,y7,u1,ya,x8]
               ·rcases step53 T (1528) with f6|f6
                ·linarith only[f6,q6,lm,cm,f2,u3,u4,q0,wax0,high.eq,f3,u5,u9,y7,u1,ya,u8]
                ·rcases splitGap53 h.q.hp (by decide) (686) with g1|g1
                 ·linarith only[f6,av,cm,lm,u3,u4,un,wax0,u1,high.eq,g1,u5,u9,y7,f3,ya,x8]
                 ·rcases step53 T (1530) with y3|y3
                  ·linarith only[u1,high.eq,cm,y3,q6,u4,q0,wax0,av,g1,lm,u5,u9,y7,ie,ya,x8]
                  ·rcases step53 r (1375) with g6|g6
                   ·linarith only[y3,high.eq,u3,u1,q0,lm,u4,un,wax0,av,g6,cm,u5,u9,y7,ya,x8]
                   ·rcases splitGap53 h.q.hp (by decide) (687) with y4|y4
                    ·exfalso;linarith only[u1,g6,y4]
                    ·rcases step53 k (2237) with y5|y5
                     ·linarith only[ya,high.eq,y4,cm,y5,q6,u4,q0,wax0,av,lm,u5,u9,y7,ie,u1,x8]
                     ·rcases step53 G (2066) with y6|y6
                      ·linarith only[wax0,av,u1,q0,x8,u4,y6,y5,cm,high.eq,un,u5,u9,y7,q6,ya,lm]
                      ·rcases step53 T (1533) with y8|y8
                       ·linarith only[wax0,ie,y6,u8,q6,u4,high.eq,y8,av,ya,cm,u5,u9,y7,q0,u1,lm]
                       ·linarith only[wax0,u1,u3,high.w2,q6,u4,high.eq,lm,av,x8,cm,u5,u9,y7,q0,ya,y8]
      ·exfalso;linarith only[q2,y0]
     ·rcases step53 p (17013) with q0|q0
      ·linarith only[j3,high.eq,ya,u1,u2,q8,j0,cm,ie,q2,ut,u5,u9,y7,wax0,q0,high73]
      ·rcases step53 w (2731) with q1|q1
       ·rcases h.vCases with q3|⟨q3,j7,g3,g5,y1,y9⟩
        ·rcases step53 k (2218) with q7|q7
         ·linarith only[high.w2,lm,q7,u8,high.eq,u4,u1,cm,high73,av,ut,u5,u9,y7,wax0,ya,q0]
         ·linarith only[q1,u1,q8,q7,u8,q3,u4,cm,wax0,high.eq,av,ut,u5,u9,y7,j3,ya]
        ·linarith only[j3,ya,u6,q3,high.w2,u1,u4,high.eq,cm,high73,uv,ut,u5,u9,y7,wax0,j7]
       ·rcases step53 r (1365) with q3|q3
        ·exfalso;linarith only[u8,u1,q6,q3,q1]
        ·rcases splitGap53 h.q.hp (by decide) (682) with q7|q7
         ·exfalso;linarith only[q7,q3,u1]
         ·rcases step53 p (17038) with q9|q9
          ·linarith only[high.eq,cm,u1,q7,q6,j0,q9,wax0,q8,q2,ut,u5,u9,y7,j3,ie,ya]
          ·rcases step53 k (2221) with j2|j2
           ·linarith only[high.eq,cm,q8,j3,q7,q6,u4,high.w2,wax0,ya,q2,ut,u5,u9,y7,j2,q9]
           ·rcases step53 r (1367) with j6|j6
            ·exfalso;linarith only[eq7,j6,high.eq,u8,j2,q1,hg]
            ·rcases splitGap53 h.q.hp (by decide) (683) with j8|j8
             ·exfalso;linarith only[j8,u1,j6]
             ·rcases step53 k (2224) with f2|f2
              ·linarith only[wax0,high.eq,j8,f2,q8,j3,u4,ie,high.w2,q6,q2,ut,u5,u9,y7,cm,ya]
              ·rcases step53 G (2054) with f3|f3
               ·linarith only[wax0,high.eq,av,high.w2,j3,u4,q8,f2,u1,x6,un,u5,u9,y7,ya,cm,f3]
               ·rcases step53 k (2225) with f6|f6
                ·exfalso;linarith only[wax0,high.eq,u8,u1,j0,q6,f3,f6]
                ·rcases splitGap53 h.q.hp (by decide) (684) with g1|g1
                 ·exfalso;linarith only[eq7,u8,g1,f3,hg,u1,f6,high.eq]
                 ·rcases step53 p (17088) with y3|y3
                  ·linarith only[wax0,high.eq,j3,q8,ya,y3,j0,cm,q6,q2,ut,u5,u9,y7,u1,ie,g1]
                  ·rcases step53 k (2227) with g6|g6
                   ·linarith only[wax0,g1,q8,cm,j3,g6,u4,ya,q6,high.eq,q2,ut,u5,u9,y7,high.w2,y3]
                   ·rcases step53 p (17090) with y4|y4
                    ·linarith only[wax0,j3,u1,high.eq,cm,j0,u3,g6,q6,q2,ut,u5,u9,y7,u2,ya,y4]
                    ·rcases step53 w (2743) with y5|y5
                     ·linarith only[wax0,j3,cm,u1,high.eq,u4,av,g6,y5,x6,un,u5,u9,y7,q8,ya,high.w2]
                     ·rcases step53 r (1371) with y6|y6
                      ·exfalso;linarith only[u1,u8,q6,y6,y5]
                      ·rcases splitGap53 h.q.hp (by decide) (685) with y8|y8
                       ·exfalso;linarith only[y6,u1,y8]
                       ·linarith only[wax0,high.eq,cm,q8,u2,u4,av,u1,y8,x6,un,u5,u9,y7,j3,ie,ya]
     ·rcases h.vCases with q0|⟨q0,j1,f0,j4,y0,o0⟩
      ·rcases step53 k (2218) with q1|q1
       ·exfalso;linarith only[lm,q0,j0,u1,q6,q1,wax0,high.eq,high73]
       ·rcases step53 r (1365) with q3|q3
        ·exfalso;linarith only[u8,q3,high.eq,high73,eq7,hg,q1]
        ·rcases splitGap53 h.q.hp (by decide) (682) with q7|q7
         ·exfalso;linarith only[q3,u1,q7]
         ·rcases step53 w (2733) with q9|q9
          ·linarith only[j3,u1,q7,q9,u4,high.eq,lm,q2,ya,wax0,ut,u5,u9,y7,q0,cm,u6]
          ·rcases step53 G (2050) with j2|j2
           ·linarith only[wax0,high.eq,q9,j2,ya,j3,u4,u1,q0,lm,q2,ut,u5,u9,y7,q6,cm]
           ·rcases step53 i (0) with j6|j6
            ·rcases step53 r (1367) with j8|j8
             ·exfalso;linarith only[j6,j8,high.w2,j2,u8,q6,lm,high.eq]
             ·rcases splitGap53 h.q.hp (by decide) (683) with f2|f2
              ·exfalso;linarith only[j8,u1,f2]
              ·rcases step53 w (2737) with f3|f3
               ·linarith only[f2,f3,lm,cm,j3,u4,high.eq,q0,u6,q2,ut,u5,u9,y7,u1,wax0,ya]
               ·rcases step53 G (2053) with f6|f6
                ·linarith only[wax0,j6,f3,f6,ya,j3,u4,q0,lm,q2,ut,u5,u9,y7,u1,cm,high.eq]
                ·rcases step53 k (2225) with g1|g1
                 ·exfalso;linarith only[wax0,j6,j0,q0,g1,lm,q6,f6,high.eq]
                 ·rcases splitGap53 h.q.hp (by decide) (684) with y3|y3
                  ·exfalso;linarith only[eq7,hg,high.eq,g1,f6,u8,u1,y3]
                  ·rcases step53 w (2741) with g6|g6
                   ·linarith only[y3,g6,lm,cm,ya,j3,u4,high.eq,q0,u6,q2,ut,u5,u9,y7,u1,wax0]
                   ·rcases step53 G (2056) with y4|y4
                    ·linarith only[wax0,j6,lm,y4,ya,j3,u4,q0,g6,q2,ut,u5,u9,y7,u1,cm,high.eq]
                    ·rcases step53 r (1371) with y5|y5
                     ·exfalso;linarith only[j6,y5,y4,high.w2,u8,q6,lm,high.eq]
                     ·rcases splitGap53 h.q.hp (by decide) (685) with y6|y6
                      ·exfalso;linarith only[y5,u1,y6]
                      ·rcases step53 w (2745) with y8|y8
                       ·linarith only[y6,y8,lm,cm,j3,u4,high.eq,q0,u6,q2,ut,u5,u9,y7,u1,wax0,ya]
                       ·linarith only[wax0,j6,cm,ya,u8,j3,u4,q0,lm,q2,ut,u5,u9,y7,u1,y8,high.eq]
            ·exfalso;linarith only[j6,q6,q0,u1]
      ·exfalso;linarith only[u6,q8,high.w2,u1,q0,j1]
     ·linarith only[j3,q8,u1,high.eq,ya,lm,u4,q6,cm,q2,ut,u5,u9,y7,wax0,ie,high73]
     ·linarith only[j3,q8,cm,q6,ya,u1,u4,high.eq,lm,q2,ut,u5,u9,y7,wax0,ie,high73]
    ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3,g8⟩|⟨q2,q6,q8,j3,g8⟩
     ·linarith only[q6,av,u3,high.w2,u1,u4,cm,high.eq,lm,x8,ya,u5,u9,wax1,ge8,uv,high73]
     ·linarith only[j3,high.eq,high.w2,q6,u1,q8,u4,cm,u2,ya,av,ut,u5,u9,wax1,ge8,high73]
     ·linarith only[j3,u1,cm,high.w5,ya,u3,u4,high.w2,u6,uv,ut,u5,u9,wax1,ge8,high.eq,high73]
     ·linarith only[j3,lm,u1,high.eq,ya,q6,u4,q8,cm,q2,ut,u5,u9,wax1,ge8,ie,high73]
     ·linarith only[j3,q8,cm,q6,ya,u1,u4,high.eq,lm,q2,ut,u5,u9,wax1,ge8,ie,high73]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,la,f7,high.w2,lm,b5,u1,x6,x9,u6,ut,u5,u9,y,j0,ya,high73]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,f7,la,high.w2,lm,high.eq,b5,u1,x6,x9,u6,ut,u5,u9,y,j0,ya,high73]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,la,high.w2,f7,lm,b5,u1,x6,x9,u6,ut,u5,u9,y,cm,ya,high73]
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
theorem G256Pay73auxx589a0n1M:MixRules62 .aux 256 ⟨1274143165875716241897211328318789488698981726208,1274143165875716241897211328318789488698981726208,-4265196694009186284983336380302011823406233903104,656428261200798310581081821796721962334426317840,1476170085803794831910586368354283949368690633712,-2132598347004593142491668190151005911703116951552,-6423320897115200384140037985431215980367356912,0,297988373568568793144666034815220549097436543261,5269161013738823471952116864054944071459153255936,73487338245333981576322316518442636669416163840,132277208841601166837380169733196746004949094912,-1297500257561420015493455576377118000612155757080,201333377192061601663721145148560655875524220986,100134730036994817465331099099059557805747547540,141174735077675552266931344473663668688930731482,2471924035835413150601515722017928824769133466⟩ 30079321057193024698394900337448493593296744752:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u7:=h.q.hr;have u9:=h.q.hX;have b2:=h.limit;have b3:=h.cz;have b5:=h.b0;have b6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q5,q4,f5,g4⟩|⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4⟩
  ·have mixZ:=pickZero73_0 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3,g8⟩
   ·linarith only[u6,q5,erz,ezr,u4,x9,x6,un,b3,q4,f5,g4,j3]
   ·linarith only[u6,q5,erz,ezr,u4,x9,x6,un,q4,f5,g4,g8,j3]
  ·have mixZ:=pickZero73_1 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,q6⟩|⟨q2,q6,q8⟩
   ·rcases h.noGPay with q0|⟨q0,j1⟩|q0
    ·exfalso;linarith only[b6,hz.hw,u0,az,q0,b5,u2,u3,q5]
    ·rcases h.cash67 with q1|⟨q1,j5⟩
     ·exfalso;linarith only[q0,q1]
     ·linarith only[x8,hz.hw,u7,ezr,u3,u4,erz,j5,u2,av,b3,u5,u9,q4,q6,q5]
    ·rcases h.zeros60 with ⟨q1,j5⟩|⟨q1,j5⟩|⟨q1,j5,f9,f1⟩|⟨q1,j5,f9,f1⟩|⟨q1,j5,f9,f1⟩|⟨q1,j5,f9,f1⟩|⟨q1,j5,f9,f1⟩
     ·rcases h.cash67 with q3|⟨q3,j7⟩
      ·exfalso;linarith only[q1,q3]
      ·linarith only[q0,hz.hw,az,av,u4,j7,erz,u3,ezr,b3,u5,u9,q4,q6,u2,q5]
     ·linarith only[q0,b2,ez,ezr,u3,u4,j5,x6,b3,u5,u9,q4,q6,u6,q5]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j7⟩|q3|q3|q3
      ·exfalso;linarith only[q3,q1]
      ·exfalso;linarith only[q3,j5]
      ·linarith only[f1,ezr,u0,u3,u4,hz.hw,f9,x6,un,b3,u5,u9,q4,q6,q3,q5]
      ·linarith only[q3,erz,u3,u4,hz.hw,u0,q1,ut,b3,u5,u9,q4,q6,b2,q5]
      ·linarith only[q3,erz,u3,u4,ezr,b2,j7,x6,un,b3,u5,u9,q4,q6,u0,q5]
      ·linarith only[q3,u3,u2,ezr,f9,u4,erz,u0,q1,ut,b3,u5,u9,q4,q6,q5]
      ·linarith only[q3,u3,b2,u7,u4,u0,erz,ezr,ut,b3,u5,u9,q4,q6,u2,q5]
      ·linarith only[q3,u3,b2,erz,u2,u4,u0,x6,b3,u5,u9,q4,q6,ezr,q5]
     ·rcases h.vCases with q3|⟨q3,j7,g3,g5,y1,y9⟩
      ·rcases h.alignedZero73 q1 j5 with ⟨q7,alignedPay⟩|⟨⟨q7,j9⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
       ·rcases alignedPay with q9|q9
        ·linarith only[f1,u7,u0,u3,u4,ezr,q7,x6,un,b3,u5,u9,q4,q6,q9,q5]
        ·linarith only[q9,u2,u3,u4,erz,b2,q1,ut,b3,u5,u9,q4,q6,u0,q5]
       ·rcases alignedPay with q9|⟨q9,f4⟩
        ·linarith only[f1,j9,u0,u7,u4,ezr,u3,x6,un,b3,u5,u9,q4,q6,q9,q5]
        ·linarith only[q9,f4,b2,u7,u4,q3,u3,q1,ut,b3,u5,u9,q4,q6,re,q5]
       ·linarith only[f1,q7,u0,u4,ezr,u7,erz,x6,u2,b3,u5,u9,q4,q6,u3,q5]
       ·rcases alignedPay with q9|q9
        ·linarith only[q7,u7,u0,u3,u4,ezr,f1,x6,un,b3,u5,u9,q4,q6,q9,q5]
        ·linarith only[q9,erz,u3,u4,u2,b2,u0,q1,ut,b3,u5,u9,q4,q6,u7,q5]
       ·rcases alignedPay with q9|q9
        ·linarith only[q7,u7,f1,u0,u4,ezr,u3,x6,un,b3,u5,u9,q4,q6,q9,q5]
        ·linarith only[q9,erz,b2,u0,u4,u2,u3,q1,ut,b3,u5,u9,q4,q6,u7,q5]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       linarith only[f1,vr,ez,q0,u4,u6,u3,uv,ut,b3,u5,u9,q4,q6,j7,q5]
     ·linarith only[f1,u3,q1,f9,u4,erz,ez,u2,ut,b3,u5,u9,q4,q6,u7,q5]
     ·rcases h.vCases with q3|⟨q3,j7,g3,g5,y1,y9⟩
      ·rcases h.alignedZero73 q1 j5 with ⟨q7,alignedPay⟩|⟨⟨q7,j9⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
       ·rcases alignedPay with q9|q9
        ·linarith only[f1,u7,u0,u4,ezr,q7,erz,un,x6,b3,u5,u9,q4,q6,q9,q5]
        ·linarith only[q9,u0,u2,u4,u3,b2,q1,ut,b3,u5,u9,q4,q6,erz,q5]
       ·rcases alignedPay with q9|⟨q9,f4⟩
        ·linarith only[j9,u3,q7,u0,u4,u7,ezr,x6,un,b3,u5,u9,q4,q6,q9,q5]
        ·linarith only[f4,u3,q9,u0,u4,erz,ezr,x6,un,b3,u5,u9,q4,q6,b2,q5]
       ·linarith only[f1,q7,u0,u7,u4,erz,u3,hz.hw,q1,ut,b3,u5,u9,q4,q6,q5]
       ·rcases alignedPay with q9|q9
        ·linarith only[q7,u7,u0,u3,u4,ezr,f1,x6,un,b3,u5,u9,q4,q6,q9,q5]
        ·linarith only[q9,u7,u0,u3,u4,erz,b2,hz.hw,q1,ut,b3,u5,u9,q4,q6,q5]
       ·rcases alignedPay with q9|q9
        ·linarith only[q7,u7,u0,ezr,u4,f1,u3,x6,un,b3,u5,u9,q4,q6,q9,q5]
        ·linarith only[q9,u7,b2,u0,u4,erz,u3,hz.hw,q1,ut,b3,u5,u9,q4,q6,q5]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       rcases h.zero67 with q7|q7|q7|⟨q7,j9⟩|q7|q7|q7
       ·exfalso;linarith only[q7,q1]
       ·exfalso;linarith only[q7,j5]
       ·linarith only[f1,u6,q3,ezr,u4,vr,q7,un,x6,b3,u5,u9,q4,q6,j7,q5]
       ·linarith only[f1,j9,vr,ez,u4,u6,u0,uv,ut,b3,u5,u9,q4,q6,j7,q5]
       ·linarith only[f1,q7,ez,vr,u4,u6,u3,uv,ut,b3,u5,u9,q4,q6,j7,q5]
       ·linarith only[q7,vr,ez,u3,u4,u6,f1,uv,ut,b3,u5,u9,q4,q6,j7,q5]
       ·linarith only[q7,vr,ez,u6,u4,f1,u3,uv,ut,b3,u5,u9,q4,q6,j7,q5]
     ·rcases h.vCases with q3|⟨q3,j7,g3,g5,y1,y9⟩
      ·rcases h.alignedZero73 q1 j5 with ⟨q7,alignedPay⟩|⟨⟨q7,j9⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
       ·rcases alignedPay with q9|q9
        ·linarith only[f1,u7,u0,u4,erz,q7,un,x6,ezr,b3,u5,u9,q4,q6,q9,q5]
        ·linarith only[q9,u0,u2,u4,u3,b2,q1,ut,b3,u5,u9,q4,q6,erz,q5]
       ·rcases alignedPay with q9|⟨q9,f4⟩
        ·linarith only[f1,j9,u0,u7,u4,ezr,u3,x6,un,b3,u5,u9,q4,q6,q9,q5]
        ·linarith only[f4,u0,q9,erz,u4,ezr,u3,x6,un,b3,u5,u9,q4,q6,b2,q5]
       ·linarith only[f1,q7,hz.hw,u7,u4,erz,u3,q1,ut,b3,u5,u9,q4,q6,u0,q5]
       ·rcases alignedPay with q9|q9
        ·linarith only[q7,u3,u0,u7,u4,ezr,f1,x6,un,b3,u5,u9,q4,q6,q9,q5]
        ·linarith only[q9,u3,hz.hw,u7,u4,erz,b2,q1,ut,b3,u5,u9,q4,q6,u0,q5]
       ·rcases alignedPay with q9|q9
        ·linarith only[q7,ezr,u0,u7,u4,f1,u3,x6,un,b3,u5,u9,q4,q6,q9,q5]
        ·linarith only[q9,erz,u0,u7,u4,b2,u3,q1,ut,b3,u5,u9,q4,q6,hz.hw,q5]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
       rcases h.zero67 with q7|q7|q7|⟨q7,j9⟩|q7|q7|q7
       ·exfalso;linarith only[q7,q1]
       ·exfalso;linarith only[q7,j5]
       ·linarith only[f1,u6,u0,ezr,u4,vr,q7,un,x6,b3,u5,u9,q4,q6,j7,q5]
       ·linarith only[f1,j9,vr,ez,u4,u6,u0,uv,ut,b3,u5,u9,q4,q6,j7,q5]
       ·linarith only[f1,q7,ez,vr,u4,u6,u3,uv,ut,b3,u5,u9,q4,q6,j7,q5]
       ·linarith only[q7,u3,ez,vr,u4,u6,f1,uv,ut,b3,u5,u9,q4,q6,j7,q5]
       ·linarith only[q7,u6,ez,vr,u4,f1,u3,uv,ut,b3,u5,u9,q4,q6,j7,q5]
   ·rcases h.noGPay with q0|⟨q0,j1⟩|q0
    ·exfalso;linarith only[hz.hw,u0,az,q0,b5,u2,u3,b6,q5]
    ·rcases h.cash67 with q1|⟨q1,j5⟩
     ·exfalso;linarith only[q0,q1]
     ·linarith only[q6,hz.hw,u7,ezr,u3,u4,erz,j5,u2,av,x8,u5,u9,q4,q8,q5]
    ·linarith only[q6,u7,ez,az,hz.hw,u4,u2,u3,ut,q0,u5,u9,q4,q8,ezr,q5]
  ·have mixZ:=pickZero73_2 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,q6⟩
   ·linarith only[rb,hz.hw,u7,az,x8,u4,u2,u3,ezr,b3,u5,u9,q4,q6,ez,q5]
  ·have mixZ:=pickZero73_3 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,q6⟩
   ·linarith only[rb,hz.hw,u7,az,x8,u4,u2,u3,ezr,b3,u5,u9,q4,q6,ez,q5]
  ·have mixZ:=pickZero73_4 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,q6,q8⟩|⟨q2,q6,q8⟩|⟨q2,q6⟩
   ·rcases h.vCases with q0|⟨q0,j1,f0,j4,y0,o0⟩
    ·rcases h.fix with q1|⟨q1,j5,f9⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with q3|q3
      ·exfalso;linarith only[kwz,q3,u2,ez,q5]
      ·rcases h.zeros60 with ⟨q7,j9⟩|⟨q7,j9⟩|⟨q7,j9,f8,g0⟩|⟨q7,j9,f8,g0⟩|⟨q7,j9,f8,g0⟩|⟨q7,j9,f8,g0⟩|⟨q7,j9,f8,g0⟩
       ·exfalso;linarith only[q7,q1]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
        ·rcases step53 r (64) with j2|j2
         ·linarith only[q1,j2,q3,q0,u4,h.q.hK,kwz,u6,x9,ut,b3,u5,q6,q4,q8]
         ·linarith only[q0,u1,j2,ay,u4,j9,u6,x9,q1,ut,b3,u5,q6,q4,q8,q9,q2]
        ·rcases step53 k (0) with j2|j2
         ·rcases step53 r (64) with j6|j6
          ·linarith only[q0,q3,j6,u4,q1,u6,x9,uk,ut,b3,u5,q6,q4,q8,kwz]
          ·linarith only[j2,b6,ez,j6,u2,u4,b5,x9,q1,ut,b3,u5,q6,q4,q8,q2]
         ·linarith only[q0,ez,q3,u6,u4,j2,x9,q1,ut,b3,u5,q6,q4,q8,q2]
       ·linarith only[ez,u2,b6,j9,u4,b5,f8,x8,q1,ut,b3,u5,q6,q4,q8,u3,q5]
       ·linarith only[g0,ez,b6,j9,u4,b5,f8,q0,q1,ut,b3,u5,q6,q4,q8,u1,q5]
       ·linarith only[ez,u2,b6,j9,u4,b5,f8,x8,q1,ut,b3,u5,q6,q4,q8,u3,q5]
       ·linarith only[u1,q0,b6,j9,u4,b5,g0,f8,q1,ut,b3,u5,q6,q4,q8,ez,q5]
       ·linarith only[u0,u2,b6,j9,u4,b5,g0,f8,q1,ut,b3,u5,q6,q4,q8,ez,q5]
     ·rcases h.cash67 with q3|⟨q3,j7⟩
      ·exfalso;linarith only[q3,q1]
      ·rcases h.uCases with q7|⟨q7,j9,f8,g0,g7⟩
       ·rcases splitGap53 h.q.hp (by decide) (31) with q9|q9
        ·exfalso;linarith only[kwz,u2,ez,q9,q5]
        ·rcases splitGap53 h.modT (by decide) (0) with j2|j2
         ·exfalso;linarith only[q1,q7,j2]
         ·linarith only[j2,q7,q9,q0,u4,b5,b6,u6,x9,b3,u5,q6,q4,q8,u1,q2]
       ·rcases splitGap53 h.q.hp (by decide) (31) with q9|q9
        ·exfalso;linarith only[kwz,u2,ez,q9,q5]
        ·rcases step53 T (10) with j2|j2
         ·linarith only[u1,j7,j2,ez,u4,g7,av,q0,b3,u5,q6,q4,q8,q7,q5]
         ·rcases splitGap53 h.modT (by decide) (2) with j6|j6
          ·exfalso;linarith only[j2,j6,um]
          ·linarith only[j6,u1,q9,um,u4,g7,x9,q0,b3,u5,q6,q4,q8,u6,q2]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases h.neg hz with q1|⟨q1,j5⟩
     ·linarith only[q1,ez,ut,u6,u4,b5,b6,x9,q0,b3,u5,q6,q4,q8,uv,q5]
     ·rcases splitGap53 h.q.hp (by decide) (32) with q3|q3
      ·exfalso;linarith only[q0,q3,j5,ve,q5]
      ·linarith only[ut,q3,u6,u4,q1,q0,x9,uv,b3,u5,q6,q4,q8,q2]
   ·rcases h.vCases with q0|⟨q0,j1,f0,j4,y0,o0⟩
    ·rcases h.fix with q1|⟨q1,j5,f9⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with q3|q3
      ·exfalso;linarith only[kwz,q3,u2,ez,q5]
      ·rcases h.zeros60 with ⟨q7,j9⟩|⟨q7,j9⟩|⟨q7,j9,f8,g0⟩|⟨q7,j9,f8,g0⟩|⟨q7,j9,f8,g0⟩|⟨q7,j9,f8,g0⟩|⟨q7,j9,f8,g0⟩
       ·exfalso;linarith only[q1,q7]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
        ·rcases step53 r (64) with j2|j2
         ·linarith only[q6,q1,j2,q3,q0,u4,h.q.hK,kwz,u6,x9,ut,u5,u9,q4,q8]
         ·linarith only[q6,u1,j2,ay,u4,j9,u6,x9,q1,ut,q0,u5,u9,q4,q8,q9,q2]
        ·rcases step53 k (0) with j2|j2
         ·rcases step53 r (64) with j6|j6
          ·linarith only[q6,q0,q3,j6,u4,q1,u6,x9,uk,ut,u5,u9,q4,q8,kwz]
          ·linarith only[q6,b6,ez,j6,u2,u4,b5,x9,q1,ut,j2,u5,u9,q4,q8,q2]
         ·linarith only[q6,ez,q3,u6,u4,j2,x9,q1,ut,q0,u5,u9,q4,q8,q2]
       ·linarith only[q6,u2,b6,j9,u4,b5,f8,x8,q1,ut,ez,u5,u9,q4,q8,u3,q5]
       ·linarith only[q6,ez,b6,j9,u4,b5,f8,q0,q1,ut,g0,u5,u9,q4,q8,u1,q5]
       ·linarith only[q6,u2,b6,j9,u4,b5,f8,x8,q1,ut,ez,u5,u9,q4,q8,u3,q5]
       ·linarith only[q6,q0,b6,j9,u4,b5,g0,f8,q1,ut,u1,u5,u9,q4,q8,ez,q5]
       ·linarith only[q6,u2,b6,j9,u4,b5,g0,f8,q1,ut,u0,u5,u9,q4,q8,ez,q5]
     ·rcases h.cash67 with q3|⟨q3,j7⟩
      ·exfalso;linarith only[q3,q1]
      ·rcases h.uCases with q7|⟨q7,j9,f8,g0,g7⟩
       ·rcases splitGap53 h.q.hp (by decide) (31) with q9|q9
        ·exfalso;linarith only[kwz,u2,ez,q9,q5]
        ·rcases splitGap53 h.modT (by decide) (0) with j2|j2
         ·exfalso;linarith only[q7,j2,q1]
         ·linarith only[q6,q7,q9,q0,u4,b5,b6,u6,x9,j2,u5,u9,q4,q8,u1,q2]
       ·rcases splitGap53 h.q.hp (by decide) (31) with q9|q9
        ·exfalso;linarith only[kwz,u2,ez,q9,q5]
        ·rcases step53 T (10) with j2|j2
         ·linarith only[q6,j7,j2,ez,u4,g7,av,q0,u1,u5,u9,q4,q8,q7,q5]
         ·rcases splitGap53 h.modT (by decide) (2) with j6|j6
          ·exfalso;linarith only[j6,um,j2]
          ·linarith only[q6,u1,q9,um,u4,g7,x9,q0,j6,u5,u9,q4,q8,u6,q2]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases h.neg hz with q1|⟨q1,j5⟩
     ·linarith only[q6,ez,ut,u6,u4,b5,b6,x9,q0,q1,u5,u9,q4,q8,uv,q5]
     ·rcases splitGap53 h.q.hp (by decide) (32) with q3|q3
      ·exfalso;linarith only[q0,q3,j5,ve,q5]
      ·linarith only[q6,ut,q3,u6,u4,q1,q0,x9,uv,u5,u9,q4,q8,q2]
   ·linarith only[ez,kwz,u4,u6,kz,x9,uv,ut,b3,u5,u9,q4,q6,uk,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u9:=h.q.hX;have b3:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4,f5⟩|⟨q5,q4,f5⟩|⟨q5,q4⟩
  ·obtain ⟨q2,q6⟩:=jointFarLeft73 mix q5
   rcases hf with q0|q0
   ·linarith only[u6,q0,ie,h.q.he.2,x8,u4,av,x9,uk,ut,b3,u5,u9,q4,q6,uv,hg]
   ·linarith only[q5,q0,ie,h.so,h.q.ha,u4,h.b0,u0,u6,x9,av,ut,b3,u5,u9,q4,q6,hg]
  ·obtain ⟨q2,q6,q8⟩:=jointFarOne73 mix q5 (by decide)
   rcases hf with q0|q0
   ·linarith only[h.so,q5,u6,u4,h.b0,ie,q0,x9,uv,ut,b3,u5,u9,q4,q8,u0,hg]
   ·linarith only[h.so,q5,ie,u0,u6,u4,h.b0,av,q0,x9,h.pay.pole.1,un,b3,u5,u9,q4,q8,hg]
  ·rcases jointFarTwo73 mix q5 hp (by decide) with ⟨q2,q6,q8⟩|⟨q2,q6⟩
   ·linarith only[x9,h.so,ie,her,gr,h.b0,u4,u0,u6,ut,b3,q6,u9,f5,q8,um,q5]
   ·linarith only[hw,x8,ie,u0,gr,av,cm,u6,uv,ut,b3,u5,u9,f5,q6,u4,q2]
  ·obtain ⟨q2,q6⟩:=jointFarRest73 mix q5 (by decide) (by decide)
   linarith only[hw,x8,ie,av,u0,gr,ut,cm,uv,u6,b3,u5,u9,f5,q6,u4,q5]
  ·obtain ⟨q2,q6⟩:=jointFarRest73 mix q5 (by decide) (by decide)
   linarith only[hw,x8,ie,av,u0,gr,uv,cm,u6,ut,b3,u5,u9,q4,q6,u4,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pos;have u0:=h.q.he.1;have u4:=h.q.hc;have u6:=h.q.hi;have u8:=h.q.ha;have b3:=h.cz;have b5:=h.b0;have b6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) j0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨q2,q6⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,u0,b6,u8,q0,u4,b5,ie,u6,x9,av,ut,b3,q2,hX,wax1,q6,lmu,hg]
    ·linarith only[b6,hk,u6,q0,u4,b5,ie,x9,uv,ut,b3,q2,hX,wax1,q6,lmu,u0,hg]
   ·obtain ⟨q2,q6,q8,j3⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,u0,b6,u8,q0,u4,b5,ie,u6,x9,av,ut,b3,wax3,q2,hg,j3,xmu,wax1]
    ·linarith only[b6,hk,u6,q0,u4,b5,ie,x9,uv,ut,b3,wax3,q2,hg,j3,xmu,u0,wax1]
   ·obtain ⟨q2,q6,q8,j3⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,u0,b6,u8,q2,u4,b5,ie,u6,x9,av,ut,b3,hg,q0,j3,xmu,lmu,wax3]
    ·have q1:=q0
     rcases step53 k (42) with q3|q3
     ·linarith only[hk,ie,b6,wax0,u4,b5,lmu,q3,x9,um,ut,b3,hg,q0,j3,xmu,h.q.hv.1,wax3]
     ·rcases h.fix with q7|⟨q7,j9,f8⟩
      ·linarith only[b6,hk,u6,wax0,u4,b5,ie,x9,uv,ut,b3,hg,q0,j3,xmu,lmu,q7,wax3]
      ·rcases h.cash67 with q9|⟨q9,f4⟩
       ·exfalso;linarith only[q7,q9]
       ·rcases splitGap53 h.modT (by decide) (0) with j2|j2
        ·linarith only[f8,hk,u0,q7,wax2,j0,uv,u6,j2,av,b3,cm,j3,wax1,q3,wax3]
        ·linarith only[hk,j9,j2,ie,wax0,u4,q3,u6,x9,b3,hg,q0,j3,xmu,lmu,um,wax3]
   ·obtain ⟨q2,q6,q8⟩:=mixCell
    linarith only[u6,ur,re,u0,ie,j0,h.q.hs,x9,uk,ut,b3,wax1,cm,wax0,wax2,q8]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·rcases nu with q0|q0
    ·linarith only[hk,u0,b6,u8,q2,u6,b5,ie,cm,x9,av,ut,b3,y,hX,xmu2,y2,lmu2,q0,j0]
    ·linarith only[cm,hk,q0,u8,q2,b6,b5,u0,ie,u6,ut,b3,y,x9,xmu,lmu2,xmu2,y2,av,j0]
   ·rcases nu with q0|q0
    ·linarith only[cm,hk,q2,u8,q0,b6,b5,u0,ie,u6,ut,b3,xmu2,y2,lmu,x9,y,xmu,av,j0]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,j5⟩
     ·linarith only[b6,hk,u6,q2,ie,b5,cm,x9,uv,ut,b3,y,y2,xmu2,q1,lmu2,q0,u0,j0]
     ·rcases h.bucket hg with q3|⟨q3,j7⟩|⟨q3,j7⟩|⟨q3,j7⟩
      ·exfalso;linarith only[q3,j0]
      ·linarith only[h.q.hK,q1,u6,y2,h.q.hs,u0,ie,x9,ur,ut,b3,j5,j7,rv,xmu2,y,q0,j0]
      ·linarith only[h.q.hK,q1,u6,j7,y2,u0,ie,x9,ur,ut,b3,j5,h.q.hs,rv,xmu2,y,q0,q3]
      ·linarith only[h.q.hK,q1,u6,j7,y2,u0,ie,x9,ur,ut,b3,j5,h.q.hs,rv,xmu2,y,q0,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u8:=h.q.ha;have u9:=h.q.hX;have b3:=h.cz;have b5:=h.b0;have b6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f7⟩|⟨j0,f7⟩|⟨j0,f7⟩
  ·have paired:=mainBands73 (by decide) (one j0) (mainY j0) (mainY j0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[hw,high.eq,b5,u3,u2,b6,u8,wax0,hg]
   ·exfalso;linarith only[u2,u8,u3,wax0,b5,hw,b6,high.eq,hg]
   ·obtain ⟨q2,q6,q8⟩:=mixCell
    linarith only[hw,u2,ut,av,ie,b6,u4,b5,u8,hg,high.eq,x9,b3,wax1,u9,wax2,q8,wax0]
   ·obtain ⟨q2,q6⟩:=mixCell
    rcases step53 r (230) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (114) with q1|q1
     ·exfalso;linarith only[q1,high.eq,u1,u2,u8,b6,b5,hg,u3,wax0]
     ·exfalso;linarith only[q1,high.eq,b6,u8,q0,b5,wax0,hg,u2,ie]
    ·rcases h.uCases with q1|⟨q1,j5,f9,f1,o1⟩
     ·rcases h.vCases with q3|⟨q3,j7,g3,g5,y1,y9⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with q7|q7
       ·linarith only[q7,x9,q1,q0,la,j0,b5,q3,b6,cm,high.eq,ut,b3,u5,u9,wax1,q6,wax0]
       ·rcases step53 k (141) with q9|q9
        ·linarith only[q7,cm,x9,q1,q9,ie,j0,b5,b6,ut,b3,u5,u9,wax1,q6,u2,wax0]
        ·linarith only[u0,q7,wax0,x9,u6,j0,q3,q1,cm,ut,b3,u5,u9,wax1,q6,q9]
      ·rcases splitGap53 h.q.hp (by decide) (115) with q7|q7
       ·exfalso;linarith only[q7,wax0,u1,g5,j7,hg,high.eq]
       ·linarith only[q7,x8,wax0,uv,q3,u6,j0,cm,high.eq,ut,b3,u5,u9,wax1,q6,j7,ie]
     ·rcases step53 k (141) with q3|q3
      ·rcases step53 e (0) with q7|q7
       ·exfalso;linarith only[b6,u2,ie,q3,b5,hg,f9,high.eq,q7,wax0]
       ·linarith only[hg,uv,j5,u3,b6,u4,b5,q7,f9,high.eq,q1,b3,u5,u9,wax1,q6,x9,wax0]
      ·rcases h.fix with q7|⟨q7,j9,f8⟩
       ·exfalso;linarith only[j5,q7]
       ·rcases h.cash67 with q9|⟨q9,f4⟩
        ·exfalso;linarith only[q9,j5]
        ·linarith only[x9,u0,cm,av,q3,u6,j0,uv,f4,high.eq,b3,u5,u9,wax1,q6,q1,wax0]
   ·obtain ⟨q2,q6,q8,j3⟩:=mixCell
    linarith only[b5,high.eq,b6,u0,u6,u4,ie,x9,j3,av,h.pay.pole.1,un,b3,wax1,wax2,wax3,hg,wax0]
   ·obtain ⟨q2,q6,q8⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
    ·linarith only[ie,b5,av,b6,high.eq,u4,u8,x9,hg,q0,u2,ut,b3,u5,wax1,wax2,q8,wax0]
    ·rcases h.uCases with q1|⟨q1,j5,f9,f1,o1⟩
     ·rcases h.highCash64 high with ⟨q3,j7⟩|q3|⟨q3,j7,g3,g5⟩|⟨q3,j7,g3,g5⟩
      ·linarith only[q0,b5,q1,j0,q3,u0,u6,x9,cm,b6,b3,u5,wax1,wax2,q8,ie,wax0]
      ·linarith only[ie,high.eq,q0,x9,u0,cm,j0,q1,u6,ut,b3,u5,wax1,wax2,q8,q3,wax0]
      ·linarith only[ut,high.eq,q1,b6,ie,u4,b5,hg,x9,u6,j7,b3,u5,wax1,wax2,q8,u0,wax0]
      ·linarith only[x8,u1,high.eq,b6,u3,u4,b5,g3,hg,q1,ut,b3,u5,wax1,wax2,q8,u2,wax0]
     ·linarith only[b5,high.eq,b6,x9,f9,ie,u4,u0,hg,j5,q1,b3,u5,wax1,wax2,q8,uv,wax0]
   ·obtain ⟨q2,q6,q8,_⟩:=mixCell
    rcases h.mains60 high with ⟨q0,j1⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4,y0⟩|⟨q0,j1,f0,j4,y0⟩
    ·rcases h.cash67 with q1|⟨q1,j5⟩
     ·exfalso;linarith only[q0,q1]
     ·linarith only[x8,cm,high.eq,ie,u6,j0,lm,j5,high.w2,u0,av,b3,wax1,u9,wax2,q8,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
     ·rcases step53 r (170) with q3|q3
      ·exfalso;linarith only[u2,u3,j1,q3,lm,hg,high.eq,u8]
      ·rcases h.vCases with q7|⟨q7,j9,f8,g0,g7,o2⟩
       ·rcases step53 p (798) with q9|q9
        ·exfalso;linarith only[j4,high.eq,u3,u2,j0,j1,u1,q9,q1,wax0]
        ·rcases step53 k (213) with j2|j2
         ·linarith only[high.eq,q1,j2,u3,q3,j0,cm,q9,f0,q0,ut,b3,wax1,u9,wax2,q8,wax0]
         ·linarith only[j4,q1,u3,av,u1,hg,u4,j2,high.eq,h.pay.pole.1,un,b3,wax1,u9,wax2,q8,wax0]
       ·exfalso;linarith only[high.eq,q7,j9,high.w2,hg,u3,q1,u1]
     ·rcases h.vCases with q3|⟨q3,j7,g3,g5,y1,y9⟩
      ·rcases h.highCash64 high with ⟨q7,j9⟩|q7|⟨q7,j9,f8,g0⟩|⟨q7,j9,f8,g0⟩
       ·exfalso;linarith only[q0,q7]
       ·linarith only[j4,high.eq,u0,u6,ie,j0,cm,q1,q0,ut,b3,wax1,u9,wax2,q8,q7,wax0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
        ·exfalso;linarith only[j9,ay,q9]
        ·rcases step53 p (829) with j2|j2
         ·linarith only[g0,high.eq,q3,q1,ie,j2,j0,j1,cm,q0,ut,b3,wax1,u9,wax2,q8,wax0]
         ·linarith only[j1,high.eq,q3,u0,j0,j9,j2,u6,q0,ut,b3,wax1,u9,wax2,q8,cm,wax0]
       ·linarith only[g0,q3,j1,u6,high.eq,j0,cm,f8,q0,ut,b3,wax1,u9,wax2,q8,q1,wax0]
      ·linarith only[j4,ie,q3,high.eq,j0,u6,cm,q1,uv,ut,b3,wax1,u9,wax2,q8,j7,wax0]
    ·rcases h.vCases with q1|⟨q1,j5,f9,f1,o1,o3⟩
     ·rcases h.highCash64 high with ⟨q3,j7⟩|q3|⟨q3,j7,g3,g5⟩|⟨q3,j7,g3,g5⟩
      ·exfalso;linarith only[q3,q0]
      ·rcases step53 i (0) with q7|q7
       ·linarith only[j4,cm,q1,lm,j0,q7,j1,high.eq,q0,ut,b3,wax1,u9,wax2,q8,wax0]
       ·exfalso;linarith only[q1,u1,j1,q7]
      ·linarith only[q1,cm,g5,high.eq,j1,j0,u6,g3,q0,ut,b3,wax1,u9,wax2,q8,j7,wax0]
      ·linarith only[g5,cm,lm,j0,u1,j1,q1,q0,ut,b3,wax1,u9,wax2,q8,high.eq,wax0]
     ·exfalso;linarith only[u6,f0,high.w2,u1,q1,j5]
    ·linarith only[j4,u2,u0,high.eq,lm,j0,j1,cm,q0,ut,b3,wax1,u9,wax2,q8,ie,wax0]
    ·linarith only[j4,u0,cm,j1,high.eq,j0,u2,lm,q0,ut,b3,wax1,u9,wax2,q8,ie,wax0]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q2,q6⟩:=mixCell
     linarith only[x8,u2,lm,ie,high.eq,j0,u0,cm,high.w2,av,ut,b3,u5,u9,y7,q6,wax0]
    ·obtain ⟨q2,q6⟩:=mixCell
     linarith only[ge8,x8,lm,ut,u2,av,j0,ie,cm,high.w2,u0,high.eq,b3,u5,u9,wax1,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[u6,high.eq,u0,f7,u8,lm,b5,ie,b6,x9,av,ut,b3,u5,u9,y,y2,j0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[u6,f7,u0,u8,lm,high.eq,b5,ie,b6,x9,av,ut,b3,u5,u9,y,y2,j0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[u6,high.eq,u0,u8,f7,lm,b5,ie,b6,x9,av,ut,b3,u5,u9,y,y2,j0]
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
theorem G512Pay73Mainx188a0n0:Rules53 .g 512 ⟨6158175166527164904701601945538541568,0,-235676789234520096494447436333004107776,-2488442724890581216945764709466456696,120326837342150629464169482875968510584,-117838394617260048247223718166502053888,-8646617891417746121647366655004998264,0,334051747177041949322399329332628364340,380861074520472844839726187420256673792,5584010972536644167126105811048175616,8351667573750300651123201859838041728,-65171302114368609786737373650856048514,0,6562826903944971392215716642412581232,3927375259594416398332891687184303393,3015318746645052780319536891072534823⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u7:=h.q.hr;have u9:=h.q.hX;have b2:=h.limit;have b4:=h.bi;have b6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q5,q4,f5,g4⟩|⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4⟩
  ·rcases h.zeros60 with ⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3⟩
   ·linarith only[q5,ez,u2,ezr,u4,b4,b6,x9,un,q4,f5,g4,q2]
   ·rcases step53 k (-1) with q0|q0
    ·linarith only[h.q.hs,u7,re,u4,b6,u3,q5,x9,uk,ut,q4,f5,g4,q0]
    ·rcases h.vCases with q1|⟨q1,j5,f9,f1,o1,o3⟩
     ·rcases step53 r (0) with q3|q3
      ·linarith only[q5,ezr,u4,b4,q3,q0,x9,x6,un,q4,f5,g4]
      ·linarith only[q5,ezr,q1,u4,b4,ez,x9,ue,ut,q4,f5,g4,erz,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[q5,q6,ez,vr,u3,u4,b4,u6,x9,uv,ut,q4,f5,g4,j5]
   ·linarith only[b6,ezr,ez,q5,u4,b4,u6,q8,x9,x6,un,q4,f5,g4,q6]
   ·linarith only[q8,ez,q5,u3,u4,h.b0,av,u6,x9,x6,b6,q4,f5,g4,q6]
   ·linarith only[q8,ez,q5,u3,u4,h.b0,av,u6,x9,x6,b6,q4,f5,g4,q6]
   ·linarith only[j3,q8,ez,q5,u4,h.b0,u3,x9,q2,ut,q4,f5,g4,b6,q6]
   ·linarith only[j3,q8,ez,q5,u4,h.b0,b6,u3,x9,q2,ut,q4,f5,g4,q6]
  ·rcases h.noGPay with q2|⟨q2,q6⟩|q2
   ·exfalso;linarith only[b6,hz.hw,az,q2,h.b0,u2,u3,u0,q5]
   ·rcases h.cash67 with q0|⟨q0,j1⟩
    ·exfalso;linarith only[q2,q0]
    ·linarith only[u3,hz.hw,u7,ezr,av,u4,b4,erz,j1,u2,x8,u5,u9,q4,q5]
   ·rcases h.zeros60 with ⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩
    ·rcases h.cash67 with q1|⟨q1,j5⟩
     ·exfalso;linarith only[q0,q1]
     ·linarith only[u3,hz.hw,q2,az,u2,u4,b4,j5,erz,ezr,av,u5,u9,q4,q5]
    ·linarith only[q2,b2,ez,u7,u3,u4,b4,j1,q0,ut,u5,u9,q4,u2,q5]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j5⟩|q1|q1|q1
     ·exfalso;linarith only[q1,q0]
     ·exfalso;linarith only[q1,j1]
     ·linarith only[j4,ez,ezr,u3,u4,b4,hz.hw,f0,x6,un,u5,u9,q4,q1,q5]
     ·linarith only[q1,erz,u3,u4,b4,hz.hw,u0,q0,ut,u5,u9,q4,b2,q5]
     ·linarith only[q1,u7,u3,u4,b4,ezr,b2,j5,q0,ut,u5,u9,q4,u2,q5]
     ·linarith only[q1,u3,u7,u2,u4,b4,f0,u0,q0,ut,u5,u9,q4,erz,q5]
     ·linarith only[q1,u3,b2,u7,u4,b4,u0,erz,ezr,ut,u5,u9,q4,u2,q5]
     ·linarith only[q1,u3,b2,erz,u7,u4,b4,u0,u2,ut,u5,u9,q4,ezr,q5]
    ·rcases h.alignedZero73 q0 j1 with ⟨q1,alignedPay⟩|⟨⟨q1,j5⟩,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩
     ·rcases alignedPay with q3|q3
      ·linarith only[j4,u7,u0,u3,u4,b4,ezr,q1,x6,un,u5,u9,q4,q3,q5]
      ·linarith only[q3,erz,u0,u4,b4,u3,b2,q0,ut,u5,u9,q4,u2,q5]
     ·rcases alignedPay with q3|⟨q3,j7⟩
      ·linarith only[j4,j5,u2,u7,u4,b4,ezr,u3,x6,un,u5,u9,q4,q3,q5]
      ·linarith only[b2,j7,u7,u2,u4,b4,u3,erz,q0,ut,u5,u9,q4,u0,q5]
     ·linarith only[j4,q1,erz,u4,b4,q0,u3,u0,u2,ut,u5,u9,q4,u7,q5]
     ·rcases alignedPay with q3|q3
      ·linarith only[q1,u7,u2,u3,u4,b4,ezr,j4,x6,un,u5,u9,q4,q3,q5]
      ·linarith only[q3,erz,u3,u4,b4,u2,b2,u0,q0,ut,u5,u9,q4,u7,q5]
     ·rcases alignedPay with q3|q3
      ·linarith only[q1,u7,j4,u2,u4,b4,ezr,u3,x6,un,u5,u9,q4,q3,q5]
      ·linarith only[q3,erz,b2,u0,u4,b4,q0,u3,u2,ut,u5,u9,q4,u7,q5]
    ·linarith only[j4,u3,ez,u2,u4,b4,erz,f0,q0,ut,u5,u9,q4,u7,q5]
    ·rcases h.alignedZero73 q0 j1 with ⟨q1,alignedPay⟩|⟨⟨q1,j5⟩,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩
     ·rcases alignedPay with q3|q3
      ·linarith only[j4,u7,u0,u4,b4,ezr,q1,u3,un,x6,u5,u9,q4,q3,q5]
      ·linarith only[q3,u0,erz,u4,b4,u3,b2,q0,ut,u5,u9,q4,u2,q5]
     ·rcases alignedPay with q3|⟨q3,j7⟩
      ·linarith only[j5,u3,q1,u0,u4,b4,u7,ezr,x6,un,u5,u9,q4,q3,q5]
      ·linarith only[j7,u3,q3,u0,u4,b4,u7,ezr,x6,u2,u5,u9,q4,b2,q5]
     ·linarith only[j4,q1,u0,u7,u4,b4,erz,u3,hz.hw,q0,ut,u5,u9,q4,q5]
     ·rcases alignedPay with q3|q3
      ·linarith only[q1,u7,u0,u3,u4,b4,ezr,j4,x6,un,u5,u9,q4,q3,q5]
      ·linarith only[q3,u7,u2,u3,u4,b4,erz,b2,hz.hw,q0,ut,u5,u9,q4,q5]
     ·rcases alignedPay with q3|q3
      ·linarith only[q1,u7,j4,u0,u4,b4,ezr,u3,x6,un,u5,u9,q4,q3,q5]
      ·linarith only[q3,u7,b2,u2,u4,b4,erz,u3,hz.hw,q0,ut,u5,u9,q4,q5]
    ·rcases h.alignedZero73 q0 j1 with ⟨q1,alignedPay⟩|⟨⟨q1,j5⟩,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩
     ·rcases alignedPay with q3|q3
      ·linarith only[j4,u7,u0,u4,b4,x6,q1,ezr,un,u3,u5,u9,q4,q3,q5]
      ·linarith only[q3,u0,erz,u4,b4,u3,b2,q0,ut,u5,u9,q4,u2,q5]
     ·rcases alignedPay with q3|⟨q3,j7⟩
      ·linarith only[j4,j5,re,u7,u4,b4,ezr,u3,x6,un,u5,u9,q4,q3,q5]
      ·linarith only[j7,u0,q3,u7,u4,b4,ezr,u3,x6,u2,u5,u9,q4,b2,q5]
     ·linarith only[j4,q1,hz.hw,u7,u4,b4,erz,u3,q0,ut,u5,u9,q4,u2,q5]
     ·rcases alignedPay with q3|q3
      ·linarith only[q1,u3,u0,u7,u4,b4,ezr,j4,x6,un,u5,u9,q4,q3,q5]
      ·linarith only[q3,u3,hz.hw,u7,u4,b4,erz,b2,q0,ut,u5,u9,q4,u2,q5]
     ·rcases alignedPay with q3|q3
      ·linarith only[q1,u0,j4,u7,u4,b4,ezr,u3,x6,un,u5,u9,q4,q3,q5]
      ·linarith only[q3,hz.hw,b2,u7,u4,b4,erz,u3,q0,ut,u5,u9,q4,u2,q5]
  ·rcases h.noGPay with q2|⟨q2,q6⟩|q2
   ·exfalso;linarith only[b6,hz.hw,az,q2,h.b0,u2,u3,u0,q5]
   ·rcases h.cash67 with q0|⟨q0,j1⟩
    ·exfalso;linarith only[q2,q0]
    ·linarith only[u3,hz.hw,u7,ezr,av,u4,b4,erz,j1,u2,x8,u5,u9,q4,q5]
   ·rcases h.zeros60 with ⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩|⟨q0,j1,f0,j4⟩
    ·linarith only[j1,hz.hw,ez,az,u7,u4,b4,u2,u3,q2,u5,u9,q4,ezr,q5]
    ·linarith only[q2,b2,ez,u7,u3,u4,b4,j1,q0,ut,u5,u9,q4,u2,q5]
    ·linarith only[j4,erz,u2,u3,u4,b4,hz.hw,b2,q0,ut,u5,u9,q4,q5]
    ·linarith only[j4,ezr,ez,q2,u4,b4,u2,u3,x6,u7,u5,u9,q4,b2,q5]
    ·linarith only[j4,u3,ez,u2,u4,b4,erz,f0,q0,ut,u5,u9,q4,u7,q5]
    ·linarith only[j4,q2,ez,ezr,u4,b4,u7,u3,q0,ut,u5,u9,q4,b2,q5]
    ·linarith only[j4,q2,ez,ezr,u4,b4,u7,u3,q0,ut,u5,u9,q4,b2,q5]
  ·rcases h.noGPay with q2|⟨q2,q6⟩|q2
   ·exfalso;linarith only[b6,hz.hw,az,q2,h.b0,u2,u3,u0,q5]
   ·rcases h.cash67 with q0|⟨q0,j1⟩
    ·exfalso;linarith only[q2,q0]
    ·linarith only[u3,hz.hw,u7,ezr,av,u4,b4,erz,j1,u2,x8,u5,u9,q4,q5]
   ·linarith only[q2,u7,ez,az,hz.hw,u4,b4,u2,u3,ut,u5,u9,q4,ezr,q5]
  ·linarith only[ez,kwz,u3,u4,b4,u6,kz,x9,uv,ut,u5,u9,q4,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u9:=h.q.hX;have b4:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4,f5⟩|⟨q5,q4,f5⟩|⟨q5,q4⟩
  ·rcases h.fix with q2|⟨q2,q6,q8⟩
   ·rcases hf with q0|q0
    ·rcases step53 p (20429) with q1|q1
     ·rcases step53 w (-5126) with q3|q3
      ·exfalso;linarith only[u2,h.q.ha,x8,q1,ie,u3,h.q.hK,q3]
      ·rcases splitMultiple53 hb0 (by decide) (-49) with q7|q7
       ·linarith only[cm,x8,u1,h.q.hK,ie,u4,b4,av,u2,q3,uk,ut,u5,u9,q4,q7]
       ·linarith only[q2,q0,ie,x8,h.q.hK,u4,b4,u2,u1,q7,av,ut,u5,u9,q4,hg]
     ·rcases step53 w (-5126) with q3|q3
      ·rcases step53 p (20433) with q7|q7
       ·rcases splitMultiple53 hb0 (by decide) (-49) with q9|q9
        ·linarith only[q7,u3,h.q.hK,uk,ie,u4,b4,u2,x8,cm,av,ut,u5,u9,q4,q9]
        ·exfalso;linarith only[u2,lf,ut,u3,q9,q3,q2,q7]
       ·rcases splitMultiple53 hb0 (by decide) (-49) with q9|q9
        ·linarith only[lf,u1,q2,uk,ie,u4,b4,u2,cm,ut,u5,u9,q4,q9]
        ·linarith only[u2,q0,ie,lf,ut,u3,u4,b4,q9,hg,q3,q2,u5,u9,q4]
      ·rcases splitGap53 h.q.hp (by decide) (511) with q7|q7
       ·rcases splitMultiple53 hb0 (by decide) (-49) with q9|q9
        ·exfalso;linarith only[q3,u1,u2,u3,q7,h.q.hK,q9]
        ·linarith only[h.q.hK,q0,ie,q9,q2,u4,b4,u1,q7,hg,ut,u5,u9,q4,q1]
       ·linarith only[u2,cm,u0,q2,ie,u4,b4,x8,av,q7,h.q.hK,ut,u5,u9,q4,lf]
    ·linarith only[q5,q0,ie,h.so,h.q.ha,u4,h.b0,u0,u6,x9,av,ut,u5,u9,q4,hg]
   ·rcases hf with q0|q0
    ·linarith only[ie,q0,q8,h.q.ha,x8,u4,b4,u2,u1,x9,av,u5,u9,q4,uk,hg]
    ·linarith only[u0,q0,h.so,q5,ie,q2,u4,h.b0,av,x9,un,u5,u9,q4,hg]
  ·rcases hf with q2|q2
   ·linarith only[h.so,q5,u0,u6,u4,b4,ie,q2,x9,ut,u5,u9,q4,um,hg]
   ·linarith only[h.so,q5,ie,u0,u4,h.b0,av,q2,x9,h.pay.pole.1,un,u5,u9,q4,hg]
  ·linarith only[x9,h.so,ie,her,u4,b4,u0,cm,u6,ut,u5,u9,f5,um,q5]
  ·linarith only[hw,x8,ie,u0,her,u4,b4,ut,cm,av,u6,u5,u9,f5,um,q5]
  ·linarith only[hw,x8,ie,u0,her,u4,b4,av,cm,u6,ut,u5,u9,q4,um,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pos;have u0:=h.q.he.1;have u4:=h.q.hc;have u6:=h.q.hi;have b6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with j0|j0
  ·specialize eqn j0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·linarith only[hk,u0,b6,h.q.ha,q2,u4,h.b0,ie,u6,x9,av,ut,wax0,hX,wax1,lmu,hg]
    ·linarith only[b6,hk,u0,q2,u4,h.bi,u6,ie,x9,ut,wax0,hX,wax1,lmu,um,hg]
   ·rcases nu with q2|q2
    ·linarith only[hk,u0,b6,h.q.ha,q2,u4,h.b0,ie,u6,x9,av,ut,wax3,wax0,hg,xmu,wax1]
    ·linarith only[b6,hk,u0,q2,u4,h.bi,u6,ie,x9,ut,wax3,wax0,hg,xmu,um,wax1]
   ·rcases nu with q2|q2
    ·linarith only[hk,u0,b6,h.q.ha,wax0,u4,h.b0,ie,u6,x9,av,ut,hg,q2,xmu,lmu,wax3]
    ·linarith only[b6,hk,u0,wax0,u4,h.bi,u6,ie,x9,ut,hg,q2,xmu,lmu,um,wax3]
   ·linarith only[u6,h.q.hr,u0,ur,ie,u4,h.bi,b6,x9,hk,ut,wax1,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·linarith only[hk,u0,b6,h.q.ha,q2,u6,h.b0,ie,cm,x9,av,ut,y,hX,xmu,lmu,j0]
   ·linarith only[h.q.hK,hk,u0,q2,ie,h.bi,u6,cm,x9,h.q.hr,ut,y,ur,xmu,lmu,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u8:=h.q.ha;have u9:=h.q.hX;have b4:=h.bi;have b5:=h.b0;have b6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f7⟩|⟨j0,f7⟩|⟨j0,f7⟩
  ·specialize one j0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,b5,u3,u2,b6,u8,wax0,hg]
   ·exfalso;linarith only[u2,u8,u3,wax0,b5,hw,b6,high.eq,hg]
   ·linarith only[hw,u2,ut,av,ie,b6,u4,b5,u8,hg,high.eq,x9,wax1,u9,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (230) with q2|q2
    ·rcases step53 r (460) with q0|q0
     ·exfalso;linarith only[b6,high.eq,u3,u2,u8,q0,b5,hg,wax0]
     ·linarith only[q2,x9,x6,av,u3,u4,b5,wax0,la,hg,high.eq,un,u5,u9,wax1,q0]
    ·rcases h.uCases with q0|⟨q0,j1,f0,j4,y0⟩
     ·linarith only[ie,q2,u6,u0,cm,u4,b4,wax0,x9,q0,ut,u5,u9,wax1,b6]
     ·rcases step53 r (462) with q1|q1
      ·exfalso;linarith only[q1,b6,high.eq,q2,f0,u2,b5,wax0,hg,ie]
      ·linarith only[cm,q1,uv,j1,u0,x9,u4,b4,wax0,b6,ie,q0,u5,u9,wax1]
   ·linarith only[b5,high.eq,b6,u0,u4,ie,x9,hg,av,x6,un,wax1,wax2,wax3,wax0]
   ·rcases step53 r (358) with q2|q2
    ·rcases splitGap53 h.q.hp (by decide) (178) with q0|q0
     ·exfalso;linarith only[u3,u2,b6,u1,u8,high.eq,b5,hg,q0,wax0]
     ·exfalso;linarith only[u2,high.eq,q0,hg,u8,b6,q2,ie,b5,wax0]
    ·rcases h.uCases with q0|⟨q0,j1,f0,j4,y0⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with q1|q1
      ·linarith only[q2,high.eq,u3,q1,av,u4,b5,la,hg,x9,x6,un,u5,wax1,wax2,wax0]
      ·rcases step53 k (333) with q3|q3
       ·linarith only[q3,q0,x9,ie,u4,b5,q1,b6,cm,ut,u5,wax1,wax2,u2,wax0]
       ·linarith only[ie,q1,q0,x9,u0,u4,b4,cm,u6,ut,u5,wax1,wax2,q3,wax0]
     ·rcases step53 k (333) with q1|q1
      ·rcases step53 e (0) with q3|q3
       ·exfalso;linarith only[high.eq,q3,u2,q1,b6,b5,f0,ie,hg,wax0]
       ·linarith only[high.eq,q3,x9,b5,uv,u3,u4,b6,f0,j1,u2,u5,wax1,wax2,hg,wax0]
      ·rcases h.fix with q3|⟨q3,j7,g3⟩
       ·exfalso;linarith only[j1,q3]
       ·rcases h.cash67 with q7|⟨q7,j9⟩
        ·exfalso;linarith only[q7,j1]
        ·linarith only[x9,q0,u6,u0,high.eq,q1,u4,uv,j9,av,b4,u5,wax1,wax2,hg,wax0]
   ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3,g8⟩|⟨q2,q6,q8,j3,g8⟩
    ·rcases h.cash67 with q0|⟨q0,j1⟩
     ·exfalso;linarith only[q2,q0]
     ·rcases splitGap53 h.q.hp (by decide) (170) with q1|q1
      ·linarith only[u3,u8,hg,high.w2,q1,u4,b4,x8,j1,lm,u2,av,wax1,u9,wax2,wax0]
      ·rcases h.uCases with q3|⟨q3,j7,g3,g5,y1⟩
       ·rcases splitGap53 h.modT (by decide) (170) with q7|q7
        ·rcases step53 k (426) with q9|q9
         ·linarith only[u2,cm,q7,q9,ie,high.eq,j0,b4,q1,j1,lm,q3,wax1,u9,wax2,wax0]
         ·linarith only[q7,wax0,q1,high.eq,u4,b4,q9,j1,u0,ie,q3,wax1,u9,wax2,u6,cm]
        ·rcases step53 k (426) with q9|q9
         ·linarith only[cm,u2,q1,lm,j0,b4,ie,j1,q9,q3,x8,wax1,u9,wax2,high.eq,wax0]
         ·rcases step53 T (686) with j2|j2
          ·rcases splitGap53 h.modT (by decide) (171) with j6|j6
           ·linarith only[q9,j6,cm,u6,q1,u0,u4,b4,high.eq,j1,q3,wax1,u9,wax2,ie,wax0]
           ·exfalso;linarith only[j2,j6,un]
          ·rcases splitGap53 h.modT (by decide) (171) with j6|j6
           ·exfalso;linarith only[j2,q3,j6]
           ·linarith only[u6,q3,cm,q9,u0,j6,u4,b4,high.eq,x8,q1,wax1,u9,wax2,ie,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (171) with q7|q7
        ·rcases step53 T (692) with q9|q9
         ·linarith only[high.eq,cm,g3,ie,q7,u4,b4,q9,j1,lm,u2,wax1,u9,wax2,uv,wax0]
         ·linarith only[cm,q7,q3,ie,u2,av,u4,b4,lm,x8,high.eq,wax1,u9,wax2,q9,wax0]
        ·linarith only[x8,cm,uv,high.w5,high.eq,u4,b4,u2,j1,ie,u0,wax1,u9,wax2,q7,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (170) with q0|q0
     ·rcases step53 p (1653) with q1|q1
      ·exfalso;linarith only[j3,u2,u3,q6,q1,high.eq,j0,u1,q0,wax0]
      ·linarith only[av,q8,q0,u8,high.eq,u4,b4,hg,q1,u3,x6,u2,wax1,u9,wax2,wax0]
     ·rcases step53 p (1679) with q1|q1
      ·linarith only[j3,ie,u2,q1,high.eq,j0,b4,q6,cm,q2,ut,wax1,u9,wax2,q0,wax0]
      ·linarith only[high.eq,u0,u6,q0,u4,b4,cm,q1,ie,q2,ut,wax1,u9,wax2,q6,wax0]
    ·rcases h.vCases with q0|⟨q0,j1,f0,j4,y0,o0⟩
     ·linarith only[j3,cm,lm,u4,b4,u1,q6,q0,q2,ut,wax1,u9,wax2,high.eq,wax0]
     ·exfalso;linarith only[u6,q8,high.w2,u1,q0,j1]
    ·linarith only[j3,u2,u0,high.eq,lm,u4,b4,q6,cm,q2,ut,wax1,u9,wax2,ie,wax0]
    ·linarith only[j3,u0,cm,q6,high.eq,u4,b4,u2,lm,q2,ut,wax1,u9,wax2,ie,wax0]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3,g8⟩|⟨q2,q6,q8,j3,g8⟩
     ·rcases h.cash67 with q0|⟨q0,j1⟩
      ·exfalso;linarith only[q2,q0]
      ·linarith only[x8,cm,u0,ie,high.eq,u4,b4,u2,j1,high.w2,av,lm,u5,u9,y7,wax0]
     ·linarith only[j3,high.eq,u2,q6,u0,u4,b4,cm,ie,q2,ut,u5,u9,y7,high.w2,wax0]
     ·linarith only[j3,u6,cm,high.w5,high.w2,u4,b4,ie,lm,q2,ut,u5,u9,y7,high.eq,wax0]
     ·linarith only[j3,u2,u0,high.eq,lm,u4,b4,q6,cm,q2,ut,u5,u9,y7,ie,wax0]
     ·linarith only[j3,u2,cm,q6,u0,u4,b4,high.eq,lm,q2,ut,u5,u9,y7,ie,wax0]
    ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3,g8⟩|⟨q2,q6,q8,j3,g8⟩
     ·rcases h.cash67 with q0|⟨q0,j1⟩
      ·exfalso;linarith only[q2,q0]
      ·linarith only[x8,cm,u0,ie,high.eq,u4,b4,u2,j1,high.w2,av,lm,u5,u9,wax1,ge8]
     ·linarith only[j3,high.eq,ie,q6,u0,u4,b4,cm,u2,high.w2,av,ut,u5,u9,wax1,ge8]
     ·linarith only[j3,ie,cm,high.w5,u6,u4,b4,high.w2,lm,q2,ut,u5,u9,wax1,high.eq,ge8]
     ·linarith only[j3,lm,u0,high.eq,q6,u4,b4,u2,cm,q2,ut,u5,u9,wax1,ie,ge8]
     ·linarith only[j3,u2,cm,q6,u0,u4,b4,high.eq,lm,q2,ut,u5,u9,wax1,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[u6,high.eq,u0,f7,u8,lm,b4,ie,x8,x9,av,ut,u5,u9,y,j0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[u6,f7,u0,u8,lm,high.eq,b4,ie,x8,x9,av,ut,u5,u9,y,j0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[u6,high.eq,u0,u8,f7,lm,b4,ie,x8,x9,av,ut,u5,u9,y,j0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

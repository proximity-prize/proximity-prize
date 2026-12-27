import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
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
theorem G512Pay73Mainx202a0n0:Rules53 .g 512 ⟨767061116796159753166884978858762376192,767061116796159753166884978858762376192,-5074422012891973206351012654388183629824,-72493064473079804611273789548431530256,2609704070919066407786780116742523345168,-2537211006445986603175506327194091814912,-162183637296003175207287000156858833168,0,95779944919382529220560647667468680677,-15959112464788040669449856064092603247104,122376021681153161628974655829283225600,182165449416802277739130844820161601536,-1390179875820469027086367707110522337463,0,145431345038978479748049061434757942592,88192232681353571641913000534601265793,63894215461475948344550189988096403937⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t6:=h.q.he.1;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w4:=h.q.hr;have w7:=h.q.hX;have w9:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q9,f3,g2⟩|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
  ·linarith only[h.q.hi,erz,ezr,w0,q2,h.pay.pos,t2,un,q9,f3,g2]
  ·rcases h.noGPay with q3|⟨q3,q4⟩|q3
   ·exfalso;linarith only[h.so,hz.hw,az,q3,h.b0,t8,t9,t6,q2]
   ·rcases h.cash67 with q0|⟨q0,j3⟩
    ·exfalso;linarith only[q3,q0]
    ·rcases splitGap53 h.modT (by decide) (258) with q1|q1
     ·linarith only[t9,hz.hw,ezr,az,av,w0,erz,j3,t8,q1,w1,w7,q9,q2]
     ·linarith only[un,t6,t8,t9,w0,av,q2,erz,t4,w1,w7,q9,ezr,q1]
   ·rcases h.zeros60 with ⟨q0,j3⟩|⟨q0,j3⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5⟩
    ·rcases h.cash67 with q1|⟨q1,j2⟩
     ·exfalso;linarith only[q0,q1]
     ·linarith only[q3,hz.hw,t9,az,t8,w0,j2,erz,ezr,av,w1,w7,q9,q2]
    ·linarith only[q3,w9,ez,w4,t9,w0,j3,q0,ut,w1,w7,q9,ezr,q2]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j2⟩|q1|q1|q1
     ·exfalso;linarith only[q1,q0]
     ·exfalso;linarith only[q1,j3]
     ·linarith only[j5,ezr,t8,t9,w0,hz.hw,j8,t2,un,w1,w7,q9,q1,q2]
     ·linarith only[q1,erz,t9,w0,hz.hw,t6,q0,ut,w1,w7,q9,w9,q2]
     ·linarith only[q1,w4,t9,w0,ezr,w9,j2,q0,ut,w1,w7,q9,t6,q2]
     ·linarith only[q1,t9,ezr,t8,w0,j8,t6,q0,ut,w1,w7,q9,erz,q2]
     ·linarith only[q1,t9,w9,w4,w0,t6,erz,ezr,ut,w1,w7,q9,t8,q2]
     ·linarith only[q1,t9,w9,erz,t8,w0,t6,t2,w1,w7,q9,ezr,q2]
    ·rcases h.alignedZero73 q0 j3 with ⟨q1,alignedPay⟩|⟨⟨q1,j2⟩,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩
     ·rcases alignedPay with q5|q5
      ·linarith only[j5,w4,t6,t9,w0,ezr,q1,t2,un,w1,w7,q9,q5,q2]
      ·linarith only[q5,erz,t6,w0,t9,w9,q0,ut,w1,w7,q9,t8,q2]
     ·rcases alignedPay with q5|⟨q5,j4⟩
      ·linarith only[j5,j2,t6,w4,w0,ezr,t9,t2,un,w1,w7,q9,q5,q2]
      ·linarith only[w9,j4,w4,t8,w0,t9,erz,q0,ut,w1,w7,q9,t6,q2]
     ·linarith only[j5,q1,erz,w0,q0,t9,t6,t8,ut,w1,w7,q9,w4,q2]
     ·rcases alignedPay with q5|q5
      ·linarith only[q1,w4,t6,t9,w0,ezr,j5,t2,un,w1,w7,q9,q5,q2]
      ·linarith only[q5,erz,t9,w0,t8,w9,t6,q0,ut,w1,w7,q9,w4,q2]
     ·rcases alignedPay with q5|q5
      ·linarith only[q1,w4,j5,t6,w0,ezr,t9,t2,un,w1,w7,q9,q5,q2]
      ·linarith only[q5,erz,w9,t6,w0,q0,t9,t8,ut,w1,w7,q9,w4,q2]
    ·linarith only[j5,t9,ez,t8,w0,erz,j8,q0,ut,w1,w7,q9,w4,q2]
    ·rcases h.alignedZero73 q0 j3 with ⟨q1,alignedPay⟩|⟨⟨q1,j2⟩,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩
     ·rcases alignedPay with q5|q5
      ·linarith only[j5,w4,t6,w0,ezr,q1,t9,un,t2,w1,w7,q9,q5,q2]
      ·linarith only[q5,t6,erz,w0,t9,w9,q0,ut,w1,w7,q9,t8,q2]
     ·rcases alignedPay with q5|⟨q5,j4⟩
      ·linarith only[j2,t9,q1,t6,w0,w4,ezr,t2,un,w1,w7,q9,q5,q2]
      ·linarith only[j4,t9,q5,t6,w0,w4,ezr,t2,t8,w1,w7,q9,w9,q2]
     ·linarith only[j5,q1,t6,w4,w0,erz,t9,hz.hw,q0,ut,w1,w7,q9,q2]
     ·rcases alignedPay with q5|q5
      ·linarith only[q1,w4,t6,t9,w0,ezr,j5,t2,un,w1,w7,q9,q5,q2]
      ·linarith only[q5,w4,t6,t9,w0,erz,w9,hz.hw,q0,ut,w1,w7,q9,q2]
     ·rcases alignedPay with q5|q5
      ·linarith only[q1,w4,j5,t6,w0,ezr,t9,t2,un,w1,w7,q9,q5,q2]
      ·linarith only[q5,w4,w9,t6,w0,erz,t9,hz.hw,q0,ut,w1,w7,q9,q2]
    ·rcases h.alignedZero73 q0 j3 with ⟨q1,alignedPay⟩|⟨⟨q1,j2⟩,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩
     ·rcases alignedPay with q5|q5
      ·linarith only[j5,w4,t6,w0,t2,q1,ezr,un,t9,w1,w7,q9,q5,q2]
      ·linarith only[q5,t6,erz,w0,t9,w9,q0,ut,w1,w7,q9,t8,q2]
     ·rcases alignedPay with q5|⟨q5,j4⟩
      ·linarith only[j5,j2,t6,w4,w0,ezr,t9,t2,un,w1,w7,q9,q5,q2]
      ·linarith only[j4,t6,q5,w4,w0,ezr,t9,t2,t8,w1,w7,q9,w9,q2]
     ·linarith only[j5,q1,hz.hw,w4,w0,erz,t9,q0,ut,w1,w7,q9,t6,q2]
     ·rcases alignedPay with q5|q5
      ·linarith only[q1,t9,t6,w4,w0,ezr,j5,t2,un,w1,w7,q9,q5,q2]
      ·linarith only[q5,t9,hz.hw,w4,w0,erz,w9,q0,ut,w1,w7,q9,t6,q2]
     ·rcases alignedPay with q5|q5
      ·linarith only[q1,t6,j5,w4,w0,ezr,t9,t2,un,w1,w7,q9,q5,q2]
      ·linarith only[q5,hz.hw,w9,w4,w0,erz,t9,q0,ut,w1,w7,q9,t6,q2]
  ·rcases h.noGPay with q3|⟨q3,q4⟩|q3
   ·exfalso;linarith only[h.so,hz.hw,az,q3,h.b0,t8,t9,t6,q2]
   ·rcases h.cash67 with q0|⟨q0,j3⟩
    ·exfalso;linarith only[q3,q0]
    ·linarith only[t4,hz.hw,w4,ezr,av,w0,erz,j3,t8,t9,w1,w7,q9,q2]
   ·rcases h.zeros60 with ⟨q0,j3⟩|⟨q0,j3⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5⟩
    ·linarith only[j3,hz.hw,ez,az,w4,w0,t8,t9,q3,w1,w7,q9,ezr,q2]
    ·linarith only[q3,w9,ez,w4,t9,w0,j3,q0,ut,w1,w7,q9,ezr,q2]
    ·linarith only[j5,erz,t8,t9,w0,hz.hw,w9,q0,ut,w1,w7,q9,q2]
    ·linarith only[j5,ezr,ez,q3,w0,t8,t9,t2,w4,w1,w7,q9,w9,q2]
    ·linarith only[j5,t9,ez,t8,w0,erz,j8,q0,ut,w1,w7,q9,w4,q2]
    ·linarith only[j5,q3,ez,t8,w0,ezr,t9,w4,ut,w1,w7,q9,w9,q2]
    ·linarith only[j5,q3,ez,t8,w0,ezr,t9,w4,ut,w1,w7,q9,w9,q2]
  ·rcases h.noGPay with q3|⟨q3,q4⟩|q3
   ·exfalso;linarith only[h.so,hz.hw,az,q3,h.b0,t8,t9,t6,q2]
   ·rcases h.cash67 with q0|⟨q0,j3⟩
    ·exfalso;linarith only[q3,q0]
    ·linarith only[t4,hz.hw,w4,ezr,av,w0,erz,j3,t8,t9,w1,w7,q9,q2]
   ·linarith only[q3,w4,ez,az,hz.hw,w0,t8,t9,ut,w1,w7,q9,ezr,q2]
  ·linarith only[ez,kwz,t9,w0,h.q.hi,kz,h.pay.pos,uv,ut,w1,w7,q9,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.floor;have t5:=h.pay.pos;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have w7:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9,f3⟩|⟨q2,q9,f3⟩|⟨q2,q9⟩
  ·rcases h.fix with q3|⟨q3,q4,j1⟩
   ·rcases hf with q0|q0
    ·rcases step53 p (20429) with q1|q1
     ·rcases step53 w (-5126) with q5|q5
      ·exfalso;linarith only[t8,h.q.ha,t4,q1,ie,t9,h.q.hK,q5]
      ·rcases splitMultiple53 hb0 (by decide) (-49) with q7|q7
       ·linarith only[cm,t4,t7,h.q.hK,t9,q0,av,t8,q5,uk,ut,w1,w7,q9,q7]
       ·linarith only[t8,q0,t7,h.q.hK,t4,w0,av,t9,q7,q3,ut,w1,w7,q9,hg]
     ·rcases h.bucket hg with q5|⟨q5,j4⟩|⟨q5,j4⟩|⟨q5,j4⟩
      ·rcases step53 w (-5126) with q7|q7
       ·rcases step53 p (20433) with q8|q8
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j0|j0
         ·linarith only[q8,t9,h.q.hK,uk,t7,q5,t8,t4,cm,av,ut,w1,w7,q9,j0]
         ·exfalso;linarith only[t8,lf,ut,t9,j0,q7,q3,q8]
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j0|j0
         ·linarith only[lf,t8,q3,t7,ie,q5,cm,uk,ut,w1,w7,q9,j0]
         ·linarith only[t8,q0,t7,lf,ut,t9,w0,j0,hg,q7,q3,w1,w7,q9]
       ·rcases h.vCases with q8|⟨q8,g1,y3,o1,y8,o9⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j0|j0
         ·linarith only[q1,t9,t7,h.q.hK,q8,q5,q7,cm,uk,ut,w1,w7,q9,j0]
         ·linarith only[h.q.hK,q0,t7,j0,q8,w0,t9,hg,q3,ut,w1,w7,q9,q1]
        ·linarith only[g1,q0,t7,q3,t4,w0,q8,t9,hg,uk,ut,w1,w7,q9,lf]
      ·linarith only[t8,j4,t7,h.q.hK,t9,q0,t4,av,q5,q3,ut,w1,w7,q9,lf]
      ·linarith only[t8,j4,t7,h.q.hK,t9,q0,t4,av,q5,q3,ut,w1,w7,q9,lf]
      ·linarith only[t8,t7,h.q.hK,t9,j4,q0,t4,av,q5,q3,ut,w1,w7,q9,lf]
    ·linarith only[q2,q0,t7,h.so,w3,w0,h.b0,t9,av,t5,h.pay.pole.1,un,w1,w7,q9,hg]
   ·rcases hf with q0|q0
    ·linarith only[t7,q0,j1,uk,t8,t4,w0,av,t9,t5,h.q.ha,w1,w7,q9,hg]
    ·linarith only[t7,q0,h.so,q2,q4,q3,w0,h.b0,av,t9,t5,un,w1,w7,q9,hg]
  ·rcases hf with q3|q3
   ·linarith only[h.so,q2,t9,w3,w0,h.b0,t7,q3,t5,uv,ut,w1,w7,q9,hg]
   ·linarith only[h.so,q2,t7,t9,w3,w0,h.b0,av,q3,t5,h.pay.pole.1,un,w1,w7,q9,hg]
  ·linarith only[t5,h.so,ie,t7,her,gr,h.b0,cm,w3,uv,ut,w1,w7,f3,q2]
  ·linarith only[hw,t4,ie,t7,w3,her,gr,ut,cm,uv,av,w1,w7,f3,q2]
  ·linarith only[hw,t4,ie,t7,w3,her,gr,uv,cm,av,ut,w1,w7,q9,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t5:=h.pay.pos;have t7:=h.q.he.2;have t9:=h.q.hv.2;have w0:=h.q.hc;have w3:=h.q.hi;have m2:=h.b0;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[hk,t9,m3,w3,q3,w0,m2,t7,av,t5,t2,un,wax0,hX,wax1,lmu,hg]
    ·linarith only[m3,hk,t9,w3,q3,w0,m2,t7,t5,uv,ut,wax0,hX,wax1,lmu,hg]
   ·rcases nu with q3|q3
    ·linarith only[hk,t9,m3,w3,q3,w0,m2,t7,av,t5,t2,un,wax3,wax0,hg,xmu,wax1]
    ·linarith only[m3,hk,t9,w3,q3,w0,m2,t7,t5,uv,ut,wax3,wax0,hg,xmu,wax1]
   ·rcases nu with q3|q3
    ·linarith only[hk,t9,m3,w3,wax0,w0,m2,t7,av,t5,t2,un,hg,q3,xmu,lmu,wax3]
    ·linarith only[m3,hk,t9,w3,wax0,w0,m2,t7,t5,uv,ut,hg,q3,xmu,lmu,wax3]
   ·rcases nu with q3|q3
    ·linarith only[hk,t9,m3,w3,q3,w0,m2,t7,av,t5,t2,un,rv,hg,xmu,lmu,wax2]
    ·rcases h.vCases with q0|⟨q0,j3,j8,j5,g3,g8⟩
     ·rcases nearDiv53 nuq with q1|⟨q1,j2⟩
      ·linarith only[m3,hk,t9,q0,q3,q6,m2,t7,t5,ut,wax1,cm,wax0,q1,um,wax2]
      ·rcases h.cash67 with q5|⟨q5,j4⟩
       ·rcases step53 k (0) with q7|q7
        ·linarith only[m3,re,q7,q0,hk,q6,m2,t7,t5,q5,ut,wax1,cm,wax0,wax2]
        ·linarith only[hk,re,q0,t7,q6,q5,t5,ue,ut,wax1,cm,wax0,q7,wax2]
       ·rcases h.uCases with q7|⟨q7,f0,f8,f9,g6⟩
        ·linarith only[m3,re,t7,q0,hk,q6,m2,q7,t5,ue,wax1,cm,wax0,q5,wax2]
        ·rcases step53 T (7) with q8|q8
         ·rcases splitGap53 h.modT (by decide) (1) with j0|j0
          ·linarith only[q7,t7,g6,j0,q6,uv,t9,j4,wax1,cm,wax0,f8,hk,wax2]
          ·exfalso;linarith only[q8,q7,j0]
         ·rcases splitGap53 h.modT (by decide) (1) with j0|j0
          ·exfalso;linarith only[j0,um,q8]
          ·linarith only[q7,t7,f9,q6,uv,t9,t5,j0,wax1,cm,wax0,uk,hk,wax2]
     ·have vr:=hv q0
      rcases nearDiv53 nuq with q1|⟨q1,j2⟩
      ·linarith only[m3,hk,t9,q3,q6,m2,w3,t7,t5,uv,ut,wax1,cm,wax0,q1,wax2]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
       ·exfalso;linarith only[vr,t7,q5]
       ·rcases step53 k (2) with q7|q7
        ·exfalso;linarith only[j5,q5,q7,w3,q0,ie,hk]
        ·linarith only[q5,t7,ut,q6,hk,q0,t5,uv,w3,wax1,cm,wax0,q7,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[hk,t9,m3,w3,q3,av,m2,t7,cm,t5,t2,un,y,hX,xmu,lmu,q6]
   ·linarith only[m3,hk,t9,q3,t7,m2,cm,t5,uv,ut,y,rv,xmu,lmu,ue,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t5:=h.pay.pos;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w1:=h.q.hL;have w3:=h.q.hi;have w6:=h.q.ha;have w7:=h.q.hX;have m2:=h.b0;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,j9⟩|⟨q6,j9⟩|⟨q6,j9⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,m2,t9,t8,m3,w6,wax0,hg]
   ·exfalso;linarith only[t8,w6,t9,wax0,m2,hw,m3,high.eq,hg]
   ·linarith only[hw,av,un,t2,la,t7,h.q.hc,m2,t9,hg,high.eq,t5,wax1,w7,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (230) with q3|q3
    ·rcases h.vCases with q0|⟨q0,j3,j8,j5,g3,g8⟩
     ·rcases splitGap53 h.q.hp (by decide) (229) with q1|q1
      ·exfalso;linarith only[q1,high.eq,t7,t8,w6,m3,m2,hg,t9,wax0]
      ·rcases h.uCases with q5|⟨q5,j4,f4,f2,y0⟩
       ·linarith only[t7,high.eq,t5,q5,wax0,q6,m2,q0,cm,la,av,ut,w1,w7,wax1,q1]
       ·exfalso;linarith only[q3,m3,high.eq,f4,wax0,m2,t8,hg,t9,t7]
     ·exfalso;linarith only[high.eq,q3,j3,j5,t7,hg,wax0]
    ·rcases h.vCases with q0|⟨q0,j3,j8,j5,g3,g8⟩
     ·linarith only[q3,cm,t7,w3,wax0,q6,m2,q0,t5,m3,ut,w1,w7,wax1,um]
     ·linarith only[q0,high.eq,w3,t7,wax0,q6,q3,t5,uv,ut,w1,w7,wax1,j3,cm]
   ·linarith only[m2,high.eq,m3,t9,w3,h.q.hc,t7,t5,hg,av,t2,un,wax1,wax2,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (179) with q3|q3
    ·rcases h.vCases with q0|⟨q0,j3,j8,j5,g3,g8⟩
     ·rcases splitGap53 h.q.hp (by decide) (178) with q1|q1
      ·exfalso;linarith only[t9,t8,m3,t7,w6,high.eq,m2,hg,q1,wax0]
      ·rcases h.uCases with q5|⟨q5,j4,f4,f2,y0⟩
       ·linarith only[cm,t7,q5,q0,q6,q1,w3,m2,t5,m3,ut,w1,wax1,wax2,wax0]
       ·exfalso;linarith only[m2,high.eq,m3,hg,f4,t9,q3,t8,t7,wax0]
     ·exfalso;linarith only[j3,high.eq,j5,t7,hg,q3,wax0]
    ·linarith only[m3,t9,t7,q6,q3,cm,m2,w3,uv,ut,w1,wax1,wax2,t5,wax0]
   ·rcases h.mains60 high with ⟨q3,q4⟩|⟨q3,q4,j1,j7⟩|⟨q3,q4,j1,j7⟩|⟨q3,q4,j1,j7,g9⟩|⟨q3,q4,j1,j7,g9⟩
    ·rcases h.cash67 with q0|⟨q0,j3⟩
     ·exfalso;linarith only[q3,q0]
     ·rcases splitGap53 h.modT (by decide) (174) with q1|q1
      ·rcases h.vCases with q5|⟨q5,j4,f4,f2,y0,y5⟩
       ·linarith only[t4,cm,av,q5,high.eq,q6,q1,j3,t7,lm,wax1,w7,wax2,t9,wax0]
       ·exfalso;linarith only[q3,y0]
      ·linarith only[high.eq,t9,t8,cm,w6,q6,t7,lm,q1,av,t4,wax1,w7,wax2,wax0]
    ·rcases step53 p (1653) with q0|q0
     ·linarith only[j7,j1,t9,t8,high.eq,q6,cm,t7,q3,ut,wax1,w7,wax2,q0,wax0]
     ·rcases h.vCases with q1|⟨q1,j2,f5,f1,g0,y1⟩
      ·linarith only[t9,av,j1,q1,high.eq,h.q.hc,hg,q0,t7,t2,un,wax1,w7,wax2,wax0]
      ·linarith only[j7,q1,cm,high.eq,high.w2,t9,q6,t7,uv,ut,wax1,w7,wax2,j2,wax0]
    ·rcases h.vCases with q0|⟨q0,j3,j8,j5,g3,g8⟩
     ·linarith only[j7,cm,lm,q6,t7,q4,q0,q3,ut,wax1,w7,wax2,high.eq,wax0]
     ·exfalso;linarith only[w3,j1,high.w2,t7,q0,j3]
    ·linarith only[j7,t8,t7,high.eq,lm,q6,q4,cm,q3,ut,wax1,w7,wax2,ie,wax0]
    ·linarith only[j7,t7,cm,q4,high.eq,q6,t8,lm,q3,ut,wax1,w7,wax2,ie,wax0]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,q4⟩|⟨q3,q4,j1,j7⟩|⟨q3,q4,j1,j7⟩|⟨q3,q4,j1,j7,g9⟩|⟨q3,q4,j1,j7,g9⟩
     ·rcases h.cash67 with q0|⟨q0,j3⟩
      ·exfalso;linarith only[q3,q0]
      ·linarith only[t4,cm,av,t7,high.eq,q6,t9,j3,high.w2,t8,lm,w1,w7,y7,wax0]
     ·linarith only[j7,high.eq,t9,t8,j1,q6,cm,t7,q3,ut,w1,w7,y7,high.w2,wax0]
     ·linarith only[j7,t9,cm,high.w5,high.w2,q6,t7,q3,lm,ut,w1,w7,y7,high.eq,wax0]
     ·linarith only[j7,t8,t7,high.eq,lm,q6,q4,cm,q3,ut,w1,w7,y7,ie,wax0]
     ·linarith only[j7,t8,cm,q4,t7,q6,high.eq,lm,q3,ut,w1,w7,y7,ie,wax0]
    ·rcases h.mains60 high with ⟨q3,q4⟩|⟨q3,q4,j1,j7⟩|⟨q3,q4,j1,j7⟩|⟨q3,q4,j1,j7,g9⟩|⟨q3,q4,j1,j7,g9⟩
     ·rcases h.cash67 with q0|⟨q0,j3⟩
      ·exfalso;linarith only[q3,q0]
      ·linarith only[t4,cm,av,t7,high.eq,q6,t9,j3,high.w2,t8,lm,w1,w7,wax1,ge8]
     ·linarith only[j7,high.eq,t9,q4,w6,j1,q6,cm,t7,av,ut,w1,w7,wax1,ge8]
     ·linarith only[j7,t7,cm,high.w5,t9,q6,high.w2,q3,lm,ut,w1,w7,wax1,high.eq,ge8]
     ·linarith only[j7,lm,t7,high.eq,q4,q6,t8,cm,q3,ut,w1,w7,wax1,ie,ge8]
     ·linarith only[j7,t8,cm,q4,t7,q6,high.eq,lm,q3,ut,w1,w7,wax1,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q6 with q3|⟨q3,q4⟩|q3
   ·linarith only[av,high.eq,t9,j9,w3,q3,m2,t7,m3,t5,t2,un,w1,w7,y,q6]
   ·linarith only[m3,w3,av,j9,high.eq,t9,m2,t5,q6,t7,t2,un,q4,w7,y,q3]
   ·rcases h.mains60 high with ⟨q0,j3⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5,g3⟩|⟨q0,j3,j8,j5,g3⟩
    ·rcases h.cash67 with q1|⟨q1,j2⟩
     ·exfalso;linarith only[q0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (340) with q5|q5
      ·exfalso;linarith only[w6,t9,t8,lm,q6,t7,q5]
      ·rcases h.vCases with q7|⟨q7,f0,f8,f9,g6,y4⟩
       ·rcases h.uCases with q8|⟨q8,g1,y3,o1,y8⟩
        ·rcases step53 T (355) with j0|j0
         ·linarith only[t9,j9,high.eq,q7,q6,lm,j2,q5,t7,q8,w1,w7,y,j0,q3]
         ·linarith only[q6,j9,q7,ie,j0,q5,q3,q8,t4,high.eq,w1,w7,y,t7,lm]
        ·rcases splitGap53 h.q.hp (by decide) (341) with j0|j0
         ·exfalso;linarith only[t9,y3,q6,j0,lm,t7,t8]
         ·linarith only[t4,j9,high.eq,t9,q6,high.w5,j2,t7,q7,um,w1,w7,y,j0,q3]
       ·exfalso;linarith only[g6,q0]
    ·rcases splitGap53 h.q.hp (by decide) (340) with q1|q1
     ·exfalso;linarith only[t8,t9,w6,lm,q6,t7,q1]
     ·rcases h.vCases with q5|⟨q5,j4,f4,f2,y0,y5⟩
      ·rcases step53 p (798) with q7|q7
       ·linarith only[j5,t7,t9,j9,high.eq,j8,t8,q6,q0,ut,w1,w7,y,q7,q3]
       ·rcases step53 k (725) with q8|q8
        ·linarith only[t7,high.eq,q5,j9,q7,q8,q6,j8,q1,q0,ut,w1,w7,y,q3]
        ·linarith only[j5,high.eq,t9,j9,w6,q5,q8,t7,q6,q0,ut,w1,w7,y,q1]
      ·linarith only[j5,t7,high.w2,j9,high.eq,q5,t9,q6,uv,ut,w1,w7,y,j4,q3]
    ·rcases h.vCases with q1|⟨q1,j2,f5,f1,g0,y1⟩
     ·linarith only[j5,j9,q6,lm,t7,j3,q1,q0,ut,w1,w7,y,high.eq,q3]
     ·exfalso;linarith only[j8,w3,high.w2,t7,q1,j2]
    ·linarith only[j5,t8,t7,high.eq,lm,j3,j9,q6,q0,ut,w1,w7,y,ie,q3]
    ·linarith only[j5,j9,q6,j3,high.eq,t7,t8,lm,q0,ut,w1,w7,y,ie,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q6 with q3|⟨q3,q4,j1⟩|q3
   ·linarith only[av,j9,t9,q3,w3,high.eq,m2,t7,m3,t5,t2,un,w1,w7,y,q6]
   ·linarith only[t5,j9,w3,av,t9,high.eq,high.w2,t7,q6,t2,ut,q4,j1,y,q3]
   ·linarith only[q3,q6,t8,t9,t7,high.eq,t4,av,cm,high.w2,lm,ut,w1,w7,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,t9,high.w2,j9,w3,t7,t4,t5,t2,ut,w1,w7,y,q6]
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
theorem G64Pay73auxx426a0n1SB:MixRules62 .aux 64 ⟨351421925962677513622203242999396598848,351421925962677513622203242999396598848,-504995637974850924960315395794441008448,85536851493377993244059939293229243468,228438679035900041090188639170128064692,-313975530529278034334248578463357308160,10051822236107772325841085279683152332,0,102336495606992044503218396440750646621,552466031801285847750278302913168525184,8443098114895627523117787107796363392,12297555949956674870628081222225137984,-204026596065463531211889619968017545830,52998871417132332735975898406987618316,11823989496632938320438924557281956357,0,2692606615122327343354908413491186068⟩ 8833145236188722122662649734497936386:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t5:=h.pay.pos;have t6:=h.q.he.1;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have w4:=h.q.hr;have w9:=h.limit;have m0:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q9,f3,g2⟩|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q3,q4,j1,j7⟩|⟨q3,q4,j1,j7,g9⟩
   ·linarith only[q2,re,erz,ezr,w0,w3,t5,t2,un,m0,q9,g2,j7]
   ·linarith only[q2,re,erz,ezr,w0,w3,t5,t2,un,q9,g2,g9,j7]
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q3,q4⟩|⟨q3,q4,j1⟩
   ·rcases h.fix with q0|⟨q0,j3,j8⟩
    ·rcases h.noGPay with q1|⟨q1,j2⟩|q1
     ·linarith only[t8,ez,az,hz.hw,w0,q1,t9,t5,q0,ut,m0,w1,q9,q4,q2]
     ·exfalso;linarith only[q1,q0]
     ·rcases h.zeros60 with ⟨q5,j4⟩|⟨q5,j4⟩|⟨q5,j4,f4,f2⟩|⟨q5,j4,f4,f2⟩|⟨q5,j4,f4,f2⟩|⟨q5,j4,f4,f2⟩|⟨q5,j4,f4,f2⟩
      ·exfalso;linarith only[q5,q0]
      ·linarith only[q1,w9,ez,ezr,t9,w0,j4,t2,un,m0,w1,q9,q4,w3,q2]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
       ·exfalso;linarith only[q7,q0]
       ·exfalso;linarith only[q7,j4]
       ·linarith only[f2,ezr,t6,erz,w0,hz.hw,w3,t2,un,m0,w1,q9,q4,q7,q2]
       ·linarith only[q7,erz,t9,w0,hz.hw,w4,t6,q0,ut,m0,w1,q9,q4,w9,q2]
       ·linarith only[q7,t2,erz,w0,w4,w9,f0,ezr,un,m0,w1,q9,q4,t6,q2]
       ·linarith only[q7,q0,t8,ezr,f4,w0,erz,t6,ut,m0,w1,q9,q4,t9,q2]
       ·linarith only[q7,t9,t2,w0,t6,erz,t8,ezr,un,m0,w1,q9,q4,w9,q2]
       ·linarith only[q7,t9,w9,erz,t8,w0,t6,t2,w4,m0,w1,q9,q4,ezr,q2]
      ·rcases h.alignedZero73 q5 j4 with ⟨q7,alignedPay⟩|⟨⟨q7,f0⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
       ·rcases alignedPay with q8|q8
        ·linarith only[w3,w4,t6,erz,w0,ezr,q7,t2,t8,m0,w1,q9,q4,q8,q2]
        ·linarith only[q8,erz,w4,ez,w0,t8,w9,q0,ut,m0,w1,q9,q4,t6,q2]
       ·rcases alignedPay with q8|⟨q8,g1⟩
        ·linarith only[w3,f0,t6,w4,w0,ezr,erz,t2,t8,m0,w1,q9,q4,q8,q2]
        ·linarith only[w9,g1,w4,t6,w0,ezr,erz,q0,ut,m0,w1,q9,q4,ez,q2]
       ·linarith only[f2,q7,t6,w3,w0,q0,erz,ezr,ut,m0,w1,q9,q4,w4,q2]
       ·rcases alignedPay with q8|q8
        ·linarith only[q7,w4,t6,erz,w0,ezr,w3,t2,t8,m0,w1,q9,q4,q8,q2]
        ·linarith only[q8,erz,t9,w0,t8,w9,t6,ezr,ut,m0,w1,q9,q4,w4,q2]
       ·linarith only[q7,erz,w9,t6,w0,q0,t9,ezr,ut,m0,w1,q9,q4,w4,q2]
      ·linarith only[f2,q0,ez,ezr,f4,w0,erz,t8,ut,m0,w1,q9,q4,t6,q2]
      ·rcases h.vCases with q7|⟨q7,f0,f8,f9,g6,y4⟩
       ·rcases h.neg hz with q8|⟨q8,g1⟩
        ·rcases h.alignedZero73 q5 j4 with ⟨j0,alignedPay⟩|⟨⟨j0,g7⟩,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩
         ·rcases alignedPay with j6|j6
          ·linarith only[w3,hz.hw,ut,t6,w0,j0,w4,q0,erz,m0,w1,q9,q4,j6,q2]
          ·linarith only[w9,j6,t8,w4,w0,t6,t9,q0,ut,m0,w1,q9,q4,erz,q2]
         ·rcases alignedPay with j6|⟨j6,o2⟩
          ·linarith only[g7,w4,w3,t6,w0,ezr,erz,t2,t8,m0,w1,q9,q4,j6,q2]
          ·linarith only[o2,w9,w4,t6,w0,ezr,erz,t2,t8,m0,w1,q9,q4,t9,q2]
         ·linarith only[f2,j0,t6,ezr,w0,erz,w4,q0,ut,m0,w1,q9,q4,t9,q2]
         ·rcases alignedPay with j6|j6
          ·linarith only[j0,w4,t6,erz,w0,ezr,w3,t2,t8,m0,w1,q9,q4,j6,q2]
          ·linarith only[j6,ezr,t6,w4,w0,erz,w9,q0,ut,m0,w1,q9,q4,t9,q2]
         ·linarith only[j0,ezr,t6,w4,w0,erz,w9,q0,ut,m0,w1,q9,q4,t9,q2]
        ·rcases h.zero67 with j0|j0|j0|⟨j0,g7⟩|j0|j0|j0
         ·exfalso;linarith only[q0,j0]
         ·exfalso;linarith only[j0,j4]
         ·linarith only[w9,q0,w3,re,ut,w0,q7,j0,w4,q8,m0,w1,q9,q4,q2]
         ·linarith only[re,g7,t6,w9,w0,q8,w3,q7,ur,ut,m0,w1,q9,q4,q2]
         ·linarith only[w4,j0,re,q8,w0,av,w3,q7,t2,un,m0,w1,q9,q4,q2]
         ·linarith only[j0,t6,w3,q8,w0,w9,re,q7,ur,ut,m0,w1,q9,q4,q2]
         ·linarith only[j0,t6,w3,q8,w0,w9,re,q7,ur,ut,m0,w1,q9,q4,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
        linarith only[f2,q1,ez,av,w0,w3,vr,uv,ut,m0,w1,q9,q4,f0,q2]
      ·rcases h.vCases with q7|⟨q7,f0,f8,f9,g6,y4⟩
       ·rcases h.alignedZero73 q5 j4 with ⟨q8,alignedPay⟩|⟨⟨q8,g1⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
        ·rcases alignedPay with j0|j0
         ·linarith only[w3,erz,ut,w4,w0,q8,hz.hw,q0,t6,m0,w1,q9,q4,j0,q2]
         ·linarith only[w9,j0,t8,w4,w0,t6,t9,q0,ut,m0,w1,q9,q4,erz,q2]
        ·rcases alignedPay with j0|⟨j0,g7⟩
         ·linarith only[w3,g1,w4,t6,w0,ezr,erz,t2,t8,m0,w1,q9,q4,j0,q2]
         ·linarith only[g7,w9,w4,t6,w0,ezr,erz,t2,t8,m0,w1,q9,q4,t9,q2]
        ·linarith only[f2,q8,t6,ezr,w0,erz,w4,q0,ut,m0,w1,q9,q4,t9,q2]
        ·rcases alignedPay with j0|j0
         ·linarith only[q8,erz,t6,w4,w0,ezr,w3,t2,t8,m0,w1,q9,q4,j0,q2]
         ·linarith only[j0,w4,re,q7,w0,erz,w9,q0,ut,m0,w1,q9,q4,t9,q2]
        ·linarith only[q8,w4,t9,ezr,w0,erz,w9,q0,ut,m0,w1,q9,q4,t6,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
        linarith only[f2,q1,ez,av,w0,w3,vr,uv,ut,m0,w1,q9,q4,f0,q2]
    ·rcases h.cash67 with q1|⟨q1,j2⟩
     ·exfalso;linarith only[q0,q1]
     ·linarith only[t4,t8,ezr,ur,w0,erz,j2,av,hz.hw,m0,w1,q9,q4,w4,q2]
   ·linarith only[q4,hz.hw,ez,az,t4,w0,erz,t9,w4,ezr,rb,w1,q9,j1,q2]
  ·have mixZ:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q3,q4⟩
   ·rcases h.fix with q0|⟨q0,j3,j8⟩
    ·linarith only[rb,hz.hw,ez,w0,erz,t9,w4,q0,ut,m0,w1,q9,q4,q2]
    ·rcases h.cash67 with q1|⟨q1,j2⟩
     ·exfalso;linarith only[q0,q1]
     ·linarith only[t4,hz.hw,w4,ur,ezr,w0,erz,j2,t8,av,m0,w1,q9,q4,q2]
  ·have mixZ:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q3,q4⟩
   ·linarith only[rb,hz.hw,ez,az,t4,w0,erz,t9,w4,ezr,m0,w1,q9,q4,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q3,q4,j1⟩|⟨q3,q4,j1⟩|⟨q3,q4⟩
   ·rcases h.vCases with q0|⟨q0,j3,j8,j5,g3,g8⟩
    ·rcases h.fix with q1|⟨q1,j2,f5⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with q5|q5
      ·exfalso;linarith only[kwz,q5,t8,ez,q2]
      ·linarith only[q1,q5,q0,w0,h.b0,h.so,w3,t5,ut,m0,w1,q9,j1,h.q.he.2,q3]
     ·rcases h.cash67 with q5|⟨q5,j4⟩
      ·exfalso;linarith only[q5,q1]
      ·rcases h.uCases with q7|⟨q7,f0,f8,f9,g6⟩
       ·rcases splitGap53 h.q.hp (by decide) (7) with q8|q8
        ·exfalso;linarith only[kwz,t8,ez,q8,q2]
        ·linarith only[q1,q7,q8,q0,w0,h.b0,h.so,w3,t5,m0,w1,q9,j1,h.q.he.2,q3]
       ·rcases splitGap53 h.q.hp (by decide) (7) with q8|q8
        ·exfalso;linarith only[kwz,t8,ez,q8,q2]
        ·linarith only[h.q.he.2,j4,q8,w3,w0,g6,t5,av,q0,m0,w1,q9,j1,um,q2]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases h.neg hz with q1|⟨q1,j2⟩
     ·linarith only[q1,ez,ut,w3,w0,h.b0,h.so,t5,uv,m0,w1,q9,j1,q0,q2]
     ·linarith only[uv,ez,w3,w0,kz,j2,t5,q0,ut,m0,w1,q9,j1,q2]
   ·linarith only[q4,ez,kwz,w0,w3,uk,t5,uv,ut,w1,q9,j1,kz,q2]
   ·linarith only[ez,kwz,w0,w3,uk,t5,uv,ut,m0,w1,q9,q4,kz,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t5:=h.pay.pos;have t6:=h.q.he.1;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have m0:=h.cz;have m2:=h.b0;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9,f3⟩|⟨q2,q9,f3⟩|⟨q2,q9⟩
  ·obtain ⟨q3,q4⟩:=jointFarLeft73 mix q2
   rcases h.cash67 with q0|⟨q0,j3⟩
   ·rcases hf with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (63) with q5|q5
     ·rcases step53 p (2509) with q7|q7
      ·rcases splitMultiple53 hb0 (by decide) (-49) with q8|q8
       ·exfalso;linarith only[t4,t7,h.q.hK,h.q.ha,t8,q5,t9,q7,q8]
       ·linarith only[h.q.hK,q1,t8,t4,q5,w0,av,t9,q8,q0,ut,m0,w1,q9,q4,hg]
      ·rcases step53 w (-646) with q8|q8
       ·rcases splitMultiple53 hb0 (by decide) (-49) with j0|j0
        ·linarith only[lf,ie,t9,ut,q5,w0,q1,hg,q0,uk,m0,w1,q9,q4,j0]
        ·linarith only[q5,q1,ie,lf,ut,t9,w0,j0,hg,q8,q0,m0,w1,q9,q4]
       ·rcases splitMultiple53 hb0 (by decide) (-49) with j0|j0
        ·exfalso;linarith only[t7,t8,q5,q8,h.q.hK,t9,j0]
        ·linarith only[h.q.hK,q1,t7,j0,q5,w0,t9,hg,q0,ut,m0,w1,q9,q4,q7]
     ·rcases h.bucket hg with q7|⟨q7,f0⟩|⟨q7,f0⟩|⟨q7,f0⟩
      ·rcases splitMultiple53 hb0 (by decide) (-49) with q8|q8
       ·linarith only[cm,q5,t7,q0,ie,q7,lf,w3,uk,ut,m0,w1,q9,q4,q8]
       ·linarith only[av,cm,uv,q7,ie,t7,t4,w3,q8,uk,ut,m0,w1,q9,q4,q5]
      ·linarith only[h.q.hK,q7,f0,w3,t4,q1,ie,av,t9,lf,q0,ut,m0,w1,q9,q4]
      ·linarith only[w3,f0,uv,t7,ie,q1,t4,av,lf,uk,q0,m0,w1,q9,q4,q7]
      ·linarith only[w3,uv,t7,ie,f0,q1,t4,av,lf,uk,q0,m0,w1,q9,q4,q7]
    ·linarith only[q2,q1,ie,m3,w3,w0,m2,t6,av,t5,t2,un,m0,w1,q9,q4,hg]
   ·rcases hf with q1|q1
    ·linarith only[ie,q1,j3,m3,t7,w0,m2,av,t5,w3,h.q.hK,m0,w1,q9,q4,uk,hg]
    ·linarith only[ie,q1,t6,q2,m3,q0,w0,m2,av,t5,w3,un,m0,w1,q9,q4,hg]
  ·obtain ⟨q3,q4,j1⟩:=jointFarOne73 mix q2 (by decide)
   rcases hf with q0|q0
   ·linarith only[m3,q2,w3,w0,m2,ie,q0,t5,uv,ut,m0,w1,q9,j1,t6,hg]
   ·rcases step53 r (70) with q1|q1
    ·linarith only[t8,q2,ie,m3,h.q.ha,w0,m2,av,q0,t5,t2,q1,m0,w1,q9,j1,hg]
    ·rcases h.uCases with q5|⟨q5,j4,f4,f2,y0⟩
     ·rcases h.vCases with q7|⟨q7,f0,f8,f9,g6,y4⟩
      ·rcases h.bucket hg with q8|⟨q8,g1⟩|⟨q8,g1⟩|⟨q8,g1⟩
       ·linarith only[cm,q2,q7,w3,ie,q1,q8,m2,m3,t5,q5,ut,m0,w1,q9,j1]
       ·linarith only[av,q2,g1,w3,q0,ie,m2,m3,t6,t5,t2,un,m0,w1,q9,j1,q8]
       ·linarith only[g1,t6,m3,h.q.ha,q0,q2,m2,ie,w3,t5,av,ut,m0,w1,q9,j1,q8]
       ·linarith only[q2,t6,m3,h.q.ha,g1,q0,m2,ie,w3,t5,av,ut,m0,w1,q9,j1,q8]
      ·linarith only[hg,q2,q7,w3,m3,w0,m2,f0,q0,t5,q5,ut,m0,w1,q9,j1,ie]
     ·linarith only[hg,q2,t6,f4,j4,m3,w0,m2,uv,q0,t5,w3,m0,w1,q9,j1,t8]
  ·rcases jointFarTwo73 mix q2 hp (by decide) with ⟨q3,q4,j1⟩|⟨q3,q4⟩
   ·rcases hf with q0|q0
    ·linarith only[t5,m3,q0,ie,w3,w0,m2,hg,uv,ut,m0,q4,f3,j1,t6,q2]
    ·linarith only[t5,m3,q0,ie,t6,w3,w0,m2,av,hg,t2,un,m0,q4,f3,j1,q3]
   ·linarith only[hw,t4,ie,her,gr,av,cm,w3,uv,ut,m0,w1,f3,q4,w0,q3]
  ·obtain ⟨q3,q4⟩:=jointFarRest73 mix q2 (by decide) (by decide)
   linarith only[hw,t4,ie,av,her,gr,ut,cm,uv,w3,m0,w1,f3,q4,w0,q2]
  ·obtain ⟨q3,q4⟩:=jointFarRest73 mix q2 (by decide) (by decide)
   linarith only[hw,t4,ie,av,her,gr,uv,cm,w3,ut,m0,w1,q9,q4,w0,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.pos;have t6:=h.q.he.1;have w0:=h.q.hc;have w3:=h.q.hi;have w6:=h.q.ha;have m0:=h.cz;have m2:=h.b0;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q6|q6
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) q6 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨q3,q4⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,t6,m3,w6,q0,w0,m2,ie,w3,t5,av,ut,m0,q3,wax1,q4,lmu,hg]
    ·linarith only[m3,hk,w3,q0,w0,m2,ie,t5,uv,ut,m0,q3,wax1,q4,lmu,t6,hg]
   ·obtain ⟨q3,q4,j1,j7⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,t6,m3,w6,q0,w0,m2,ie,w3,t5,av,ut,m0,wax3,q3,hg,j7,wax1]
    ·linarith only[m3,hk,w3,q0,w0,m2,ie,t5,uv,ut,m0,wax3,q3,hg,j7,t6,wax1]
   ·obtain ⟨q3,q4,j1,j7⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,t6,m3,w6,q3,w0,m2,ie,w3,t5,av,ut,m0,hg,q0,j7,lmu,wax3]
    ·have q1:=q0
     rcases step53 k (10) with q5|q5
     ·linarith only[hk,ie,m3,wax0,w0,m2,lmu,q5,t5,uv,ut,m0,hg,q0,j7,h.q.hv.1,wax3]
     ·rcases h.vCases with q7|⟨q7,f0,f8,f9,g6,y4⟩
      ·rcases h.fix with q8|⟨q8,g1,y3⟩
       ·linarith only[q5,hk,t6,q7,wax0,w0,w3,t5,q8,ut,m0,hg,q0,j7,lmu,wax3]
       ·rcases h.cash67 with j0|⟨j0,g7⟩
        ·exfalso;linarith only[q8,j0]
        ·rcases splitGap53 h.modT (by decide) (0) with j6|j6
         ·linarith only[y3,hk,t6,q8,wax0,w0,uv,w3,lmu,j6,av,m0,cm,q0,j7,q5,wax3]
         ·linarith only[hk,q7,j6,ie,wax0,w0,q5,w3,t5,m0,hg,q0,j7,lmu,um,wax3]
      ·have vr:=hv q7
       rcases splitGap53 h.q.hp (by decide) (15) with q8|q8
       ·exfalso;linarith only[h.q.he.2,wax0,q7,q8,hg,h.q.hv.2,q1]
       ·linarith only[m3,hk,q6,m2,w3,ie,t5,uv,ut,m0,cm,j7,wax1,q8,q7,wax3]
   ·obtain ⟨q3,q4,j1⟩:=mixCell
    linarith only[hk,re,ue,ie,q6,h.q.hs,m3,w3,t5,m2,ut,m0,cm,wax0,wax2,j1]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·rcases nu with q0|q0
    ·linarith only[hk,t6,m3,w6,q3,w3,m2,ie,cm,t5,av,ut,m0,y,h.q.hr,y2,lmu2,q0,q6]
    ·linarith only[cm,hk,q0,t6,q3,m3,m2,h.pay.pole.1,ie,h.q.hr,w6,m0,y,w3,t5,lmu2,y2,av,q6]
   ·rcases nu with q0|q0
    ·linarith only[cm,hk,w3,q3,t6,q0,m3,m2,h.q.hr,ie,h.pay.pole.1,w6,m0,t5,y2,lmu,y,av,q6]
    ·rcases nearDiv53 nuq2 with q1|⟨q1,j2⟩
     ·linarith only[m3,hk,w3,q3,ie,m2,cm,t5,uv,ut,m0,y,y2,q1,lmu2,q0,t6,q6]
     ·rcases h.bucket hg with q5|⟨q5,j4⟩|⟨q5,j4⟩|⟨q5,j4⟩
      ·exfalso;linarith only[q5,q6]
      ·linarith only[m3,q1,w3,y2,hk,m2,h.q.hs,ie,t5,ur,ut,m0,j2,j4,rv,y,q0,q6]
      ·linarith only[m3,q1,w3,j4,y2,m2,h.q.hs,ie,t5,ur,ut,m0,j2,hk,rv,y,q0,q5]
      ·linarith only[m3,q1,w3,j4,y2,m2,h.q.hs,ie,t5,ur,ut,m0,j2,hk,rv,y,q0,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t5:=h.pay.pos;have t6:=h.q.he.1;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have w6:=h.q.ha;have m0:=h.cz;have m2:=h.b0;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,j9⟩|⟨q6,j9⟩|⟨q6,j9⟩
  ·have paired:=mainBands73 (by decide) (one q6) (mainY q6) (mainY q6)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[hw,high.eq,m2,t9,t8,m3,w6,wax0,hg]
   ·exfalso;linarith only[t8,w6,t9,wax0,m2,hw,m3,high.eq,hg]
   ·obtain ⟨q3,q4,j1⟩:=mixCell
    linarith only[hw,t8,ut,av,ie,m3,w0,m2,w6,hg,high.eq,t5,m0,wax1,wax2,j1,wax0]
   ·obtain ⟨q3,q4⟩:=mixCell
    linarith only[ie,high.eq,m3,t6,w3,w0,m2,av,hg,t5,t2,un,m0,w1,wax1,q4,wax0]
   ·obtain ⟨q3,q4,j1,j7⟩:=mixCell
    linarith only[ie,high.eq,m2,m3,t6,w3,w0,av,t5,j7,t2,un,m0,wax1,wax3,hg,wax0]
   ·obtain ⟨q3,q4,j1⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q1|q1
     ·exfalso;linarith only[t9,t8,m3,q1,w6,high.eq,m2,hg,wax0]
     ·rcases h.vCases with q5|⟨q5,j4,f4,f2,y0,y5⟩
      ·linarith only[q1,high.eq,t5,w6,la,w0,m2,q5,q0,hg,av,ut,m0,w1,wax2,j1,wax0]
      ·exfalso;linarith only[t7,high.eq,j4,f2,hg,q0,wax0]
    ·rcases h.uCases with q1|⟨q1,j2,f5,f1,g0⟩
     ·linarith only[q0,ie,q6,cm,m2,t5,q1,w3,t6,ut,m0,w1,wax2,j1,m3,wax0]
     ·rcases step53 r (46) with q5|q5
      ·exfalso;linarith only[m2,high.eq,m3,f5,ie,q5,q0,t8,hg,wax0]
      ·linarith only[q5,t5,j2,m3,t6,q6,uv,cm,w3,m2,q1,m0,w1,wax2,j1,wax0]
   ·obtain ⟨q3,q4,j1,_⟩:=mixCell
    rcases h.mains60 high with ⟨q0,j3⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5,g3⟩|⟨q0,j3,j8,j5,g3⟩
    ·rcases h.cash67 with q1|⟨q1,j2⟩
     ·exfalso;linarith only[q0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
      ·rcases splitGap53 h.modT (by decide) (23) with q7|q7
       ·rcases step53 r (42) with q8|q8
        ·exfalso;linarith only[ie,hg,w6,t8,lm,q8,t9]
        ·rcases h.vCases with j0|⟨j0,g7,o4,o5,y9,o6⟩
         ·rcases h.uCases with j6|⟨j6,o2,y6,o7,o8⟩
          ·rcases splitGap53 h.modT (by decide) (22) with f6|f6
           ·linarith only[f6,cm,j0,q8,lm,q6,w3,j2,high.eq,q5,j6,m0,wax1,wax2,j1,wax0]
           ·rcases step53 k (53) with f7|f7
            ·linarith only[f7,q7,cm,q5,high.eq,lm,q6,j0,j2,j6,m0,wax1,wax2,j1,q8,wax0]
            ·linarith only[f7,q7,t7,high.eq,w3,w0,av,j2,hg,un,m0,wax1,wax2,j1,q5,wax0]
          ·exfalso;linarith only[t9,hg,q5,lm,t8,y6,t7]
         ·exfalso;linarith only[q0,y9]
       ·rcases step53 r (42) with q8|q8
        ·exfalso;linarith only[t8,w6,q8,hg,lm,t9,ie]
        ·rcases h.vCases with j0|⟨j0,g7,o4,o5,y9,o6⟩
         ·rcases h.uCases with j6|⟨j6,o2,y6,o7,o8⟩
          ·rcases step53 p (30) with f6|f6
           ·rcases step53 i (0) with f7|f7
            ·exfalso;linarith only[high.eq,f7,f6,lm,q6,q8,q5,t4,wax0]
            ·rcases step53 T (99) with g4|g4
             ·rcases step53 k (52) with g5|g5
              ·exfalso;linarith only[g5,ie,high.eq,lm,q6,t8,t9,wax0]
              ·exfalso;linarith only[t7,g4,g5,f7,q6,j2,high.eq,f6,un,q5,wax0]
             ·rcases step53 k (52) with g5|g5
              ·exfalso;linarith only[t9,ie,lm,q6,t8,g5,high.eq,wax0]
              ·linarith only[f7,cm,ie,high.eq,g5,j0,q6,wax0,j2,t4,q8,m0,wax1,wax2,j1,j6]
           ·rcases step53 i (0) with f7|f7
            ·linarith only[cm,q7,q8,high.eq,f7,j0,q6,j6,q5,t4,lm,m0,wax1,wax2,j1,wax0]
            ·linarith only[f6,q7,ie,f7,q6,t9,lm,q8,high.eq,j6,m0,wax1,wax2,j1,cm,wax0]
          ·exfalso;linarith only[y6,hg,t7,lm,t9,q5,t8]
         ·exfalso;linarith only[y9,q7,un]
      ·rcases h.uCases with q7|⟨q7,f0,f8,f9,g6⟩
       ·rcases step53 k (53) with q8|q8
        ·linarith only[t8,cm,t4,high.eq,q6,q5,j2,ie,q8,q7,m0,wax1,wax2,j1,lm,wax0]
        ·rcases h.vCases with j0|⟨j0,g7,o4,o5,y9,o6⟩
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j6|j6
          ·linarith only[t4,w3,j6,t6,ay,high.eq,q6,ie,j2,wax0,q7,m0,wax1,wax2,j1,q5,cm]
          ·rcases step53 T (91) with f6|f6
           ·linarith only[f6,w3,wax0,ya,high.eq,q6,j0,j2,j6,q8,q7,m0,wax1,wax2,j1,t6,cm]
           ·linarith only[q8,f6,q5,w3,q7,high.eq,q6,t6,t4,j0,m0,wax1,wax2,j1,cm,wax0]
         ·exfalso;linarith only[y9,q0]
       ·rcases step53 k (53) with q8|q8
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j0|j0
         ·exfalso;linarith only[t8,q5,lm,high.eq,q6,ay,j0,q8,ie,wax0]
         ·rcases step53 r (44) with j6|j6
          ·exfalso;linarith only[t8,ie,j0,lm,ya,j6,q5,hg]
          ·linarith only[t8,cm,high.w5,high.eq,q6,t4,j2,ie,q8,um,m0,wax1,wax2,j1,j6,wax0]
        ·rcases step53 r (44) with j0|j0
         ·exfalso;linarith only[wax0,f8,high.eq,j0,q8,hg]
         ·rcases splitGap53 h.q.hp (by decide) (22) with j6|j6
          ·linarith only[t4,w3,wax0,cm,q6,uv,j2,j6,q8,q7,m0,wax1,wax2,j1,j0,high.eq]
          ·linarith only[t4,w3,wax0,t6,high.eq,j6,uv,j2,q8,q6,q7,m0,wax1,wax2,j1,cm]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q1|q1
     ·rcases step53 r (42) with q5|q5
      ·exfalso;linarith only[t8,t9,j3,q5,lm,hg,high.eq,w6]
      ·rcases h.vCases with q7|⟨q7,f0,f8,f9,g6,y4⟩
       ·linarith only[j5,high.eq,q5,j8,ie,cm,q6,q7,q0,ut,m0,wax1,wax2,j1,q1,wax0]
       ·exfalso;linarith only[high.eq,q7,q1,high.w2,hg,t9,f0,t7]
     ·rcases h.vCases with q5|⟨q5,j4,f4,f2,y0,y5⟩
      ·rcases h.highCash64 high with ⟨q7,f0⟩|q7|⟨q7,f0,f8,f9⟩|⟨q7,f0,f8,f9⟩
       ·exfalso;linarith only[q7,q0]
       ·linarith only[j5,t6,w3,q1,q6,cm,high.eq,ie,q0,ut,m0,wax1,wax2,j1,q7,wax0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
        ·exfalso;linarith only[f0,q8,ay]
        ·rcases step53 p (189) with j0|j0
         ·linarith only[f9,j3,q5,j0,ie,q6,cm,q1,q0,ut,m0,wax1,wax2,j1,high.eq,wax0]
         ·linarith only[j3,high.eq,q5,t6,w0,f0,j0,w3,q0,ut,m0,wax1,wax2,j1,cm,wax0]
       ·linarith only[f9,cm,j3,high.eq,q1,q6,q5,f8,q0,ut,m0,wax1,wax2,j1,w3,wax0]
      ·linarith only[j5,high.eq,q5,q1,q6,w3,cm,ie,uv,ut,m0,wax1,wax2,j1,j4,wax0]
    ·rcases h.vCases with q1|⟨q1,j2,f5,f1,g0,y1⟩
     ·rcases step53 k (53) with q5|q5
      ·exfalso;linarith only[lm,q5,q6,t7,j3,q1,high.eq,wax0]
      ·linarith only[j5,hg,j8,t7,w3,w0,q5,q1,q0,ut,m0,wax1,wax2,j1,high.eq,wax0]
     ·exfalso;linarith only[w3,q1,j8,t7,high.w2,j2]
    ·linarith only[j5,lm,t8,high.eq,j3,q6,cm,ie,t6,q0,ut,m0,wax1,wax2,j1,wax0]
    ·linarith only[j5,cm,t6,j3,ie,high.eq,q6,t8,lm,q0,ut,m0,wax1,wax2,j1,wax0]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q3,q4⟩:=mixCell
     rcases h.mains60 high with ⟨q0,j3⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5,g3⟩|⟨q0,j3,j8,j5,g3⟩
     ·linarith only[j3,av,t6,high.w2,ie,q6,lm,cm,high.eq,t4,w3,m0,w1,y7,q4,wax0]
     ·linarith only[j5,high.eq,w3,j3,t6,q6,cm,t8,q0,ut,m0,w1,y7,q4,high.w2,wax0]
     ·linarith only[j5,w3,cm,high.w5,high.w2,q6,ie,q0,lm,ut,m0,w1,y7,q4,high.eq,wax0]
     ·linarith only[j5,t8,cm,high.eq,j3,q6,t6,lm,q0,ut,m0,w1,y7,q4,ie,wax0]
     ·linarith only[j5,t6,cm,j3,high.eq,q6,t8,lm,q0,ut,m0,w1,y7,q4,ie,wax0]
    ·obtain ⟨q3,q4⟩:=mixCell
     linarith only[ge8,t4,ie,lm,t8,high.eq,q6,t6,cm,high.w2,av,ut,m0,w1,wax1,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,high.eq,t6,j9,w3,lm,m2,ie,m3,t5,t2,un,m0,w1,y,y2,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,j9,t6,w3,lm,high.eq,m2,ie,m3,t5,t2,un,m0,w1,y,y2,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[av,high.eq,t6,w3,j9,lm,m2,ie,m3,t5,t2,un,m0,w1,y,y2,q6]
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
theorem G64Pay73auxx443a0n0SB:MixRules62 .aux 64 ⟨180480,90240,-137088,66416,47248,-113664,-23824,0,9187,137088,0,11712,-41232,6650,3186,4851,0⟩ 929:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t7:=h.q.he.2;have t8:=h.q.hv.1;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have w7:=h.q.hX;have m0:=h.cz;have m1:=h.bi;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q9,f3,g2⟩|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q3,q4,j1,j7⟩|⟨q3,q4,j1,j7,g9⟩
   ·linarith only[q2,re,erz,ezr,w0,m1,t2,t8,m0,q9,f3,j7]
   ·linarith only[q2,re,erz,ezr,w0,m1,t2,t8,q9,f3,g9,j7]
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q3,q4⟩|⟨q3,q4,j1⟩
   ·linarith only[t8,t2,w0,m1,erz,ezr,re,m0,w1,w7,q4,q2]
   ·linarith only[q4,t8,t2,w0,m1,erz,ezr,re,w1,w7,j1,q2]
  ·have mixZ:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q3,q4⟩
   ·linarith only[t8,t2,ezr,w0,m1,erz,re,m0,w1,w7,q4,q2]
  ·have mixZ:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q3,q4⟩
   ·linarith only[t8,t2,ezr,w0,m1,erz,re,m0,w1,w7,q4,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q3,q4,j1⟩|⟨q3,q4,j1⟩|⟨q3,q4⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
    ·exfalso;linarith only[kwz,q0,t8,ez,q2]
    ·rcases h.uCases with q1|⟨q1,j2,f5,f1,g0⟩
     ·rcases h.zeros60 with ⟨q5,j4⟩|⟨q5,j4⟩|⟨q5,j4,f4,f2⟩|⟨q5,j4,f4,f2⟩|⟨q5,j4,f4,f2⟩|⟨q5,j4,f4,f2⟩|⟨q5,j4,f4,f2⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
       ·exfalso;linarith only[q5,q1,q7]
       ·rcases step53 k (0) with q8|q8
        ·linarith only[m3,q0,q8,w0,m1,q7,ez,t8,m0,w1,q4,j1,q3]
        ·linarith only[kz,q0,w3,w0,m1,q8,q7,ez,m0,w1,q4,j1,q2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
       ·rcases h.vCases with q8|⟨q8,g1,y3,o1,y8,o9⟩
        ·rcases step53 r (16) with j0|j0
         ·linarith only[q8,ut,q0,h.q.hK,w0,m1,m3,w3,j0,m0,w1,q4,j1]
         ·linarith only[ay,t7,j0,j4,w0,m1,q8,w3,ut,m0,w1,q4,j1,q7,q3]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
         linarith only[ut,ez,q0,w3,w0,m1,kz,q8,m0,w1,q4,j1,q2]
       ·rcases step53 k (0) with q8|q8
        ·rcases step53 r (16) with j0|j0
         ·linarith only[m3,q0,j0,w0,kz,m1,w3,ut,m0,w1,q4,j1,q2]
         ·linarith only[m3,ez,j0,w0,h.b0,q8,ut,m0,w1,q4,j1,t8,q3]
        ·rcases h.vCases with j0|⟨j0,g7,o4,o5,y9,o6⟩
         ·linarith only[ez,q0,w3,w0,m1,q8,j0,ut,m0,w1,q4,j1,q2]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j0
          exfalso;linarith only[q7,g7,ya]
      ·linarith only[w3,m3,ez,j4,w0,m1,f4,t7,ut,m0,w1,q4,j1,q2]
      ·linarith only[m3,ez,j4,w0,m1,f4,t7,ut,m0,w1,q4,j1,w3,q2]
      ·linarith only[w3,m3,ez,j4,w0,m1,f4,t7,ut,m0,w1,q4,j1,q2]
      ·linarith only[t7,m3,j4,w0,f4,w3,m1,ut,m0,w1,q4,j1,ez,q2]
      ·linarith only[w3,m3,f4,j4,w0,m1,ez,ut,m0,w1,q4,j1,t7,q2]
     ·linarith only[t7,q0,j2,w0,m1,g0,uv,m0,w1,q4,j1,q1,q2]
   ·rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
    ·exfalso;linarith only[kwz,q0,t8,ez,q2]
    ·rcases h.uCases with q1|⟨q1,j2,f5,f1,g0⟩
     ·rcases h.zeros60 with ⟨q5,j4⟩|⟨q5,j4⟩|⟨q5,j4,f4,f2⟩|⟨q5,j4,f4,f2⟩|⟨q5,j4,f4,f2⟩|⟨q5,j4,f4,f2⟩|⟨q5,j4,f4,f2⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
       ·exfalso;linarith only[q1,q7,q5]
       ·rcases step53 k (0) with q8|q8
        ·linarith only[q4,m3,q0,q8,w0,m1,q7,ez,t8,w1,w7,j1,q3]
        ·linarith only[q4,q0,w3,w0,m1,q8,q7,ez,kz,w1,w7,j1,q2]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
       ·rcases h.vCases with q8|⟨q8,g1,y3,o1,y8,o9⟩
        ·rcases step53 r (16) with j0|j0
         ·linarith only[q4,q8,ut,q0,h.q.hK,w0,m1,m3,w3,j0,w1,w7,j1]
         ·linarith only[q4,t7,j0,j4,w0,m1,q8,w3,ut,ay,w1,w7,j1,q7,q3]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
         linarith only[q4,ez,q0,w3,w0,m1,kz,q8,ut,w1,w7,j1,q2]
       ·rcases step53 k (0) with q8|q8
        ·rcases step53 r (16) with j0|j0
         ·linarith only[q4,m3,q0,j0,w0,kz,m1,w3,ut,w1,w7,j1,q2]
         ·linarith only[q4,m3,ez,j0,w0,h.b0,q8,ut,w1,w7,j1,t8,q3]
        ·rcases h.vCases with j0|⟨j0,g7,o4,o5,y9,o6⟩
         ·linarith only[q4,q0,w3,w0,m1,q8,j0,ut,ez,w1,w7,j1,q2]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j0
          exfalso;linarith only[g7,q7,ya]
      ·linarith only[q4,m3,ez,j4,w0,m1,f4,t7,ut,w3,w1,w7,j1,q2]
      ·linarith only[q4,m3,ez,j4,w0,m1,f4,t7,ut,w1,w7,j1,w3,q2]
      ·linarith only[q4,m3,ez,j4,w0,m1,f4,t7,ut,w3,w1,w7,j1,q2]
      ·linarith only[q4,m3,j4,w0,f4,w3,m1,ut,t7,w1,w7,j1,ez,q2]
      ·linarith only[q4,m3,f4,j4,w0,m1,ez,ut,w3,w1,w7,j1,t7,q2]
     ·linarith only[q4,t7,q0,j2,w0,m1,g0,uv,w1,w7,j1,q1,q2]
   ·linarith only[t7,ez,kwz,w0,m1,t8,kz,ut,m0,w1,w7,q4,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.q.he.1;have w1:=h.q.hL;have w3:=h.q.hi;have w7:=h.q.hX;have m0:=h.cz;have m1:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9,f3⟩|⟨q2,q9,f3⟩|⟨q2,q9⟩
  ·obtain ⟨q3,q4⟩:=jointFarLeft73 mix q2
   rcases hf with q0|q0
   ·linarith only[w3,q0,ie,h.q.hK,h.so,h.q.hc,m1,h.q.hv.2,ut,m0,w1,w7,q4,hg]
   ·linarith only[q2,q0,t6,h.so,h.q.ha,h.q.hc,m1,w3,h.q.hv.1,ut,m0,w1,w7,q4,hg]
  ·obtain ⟨q3,q4,j1⟩:=jointFarOne73 mix q2 (by decide)
   rcases h.far1 hg more q2 with q0|q0
   ·linarith only[h.so,q2,w3,her,gr,m1,ie,h.q.hc,ut,m0,w1,q0,j1,t6]
   ·linarith only[h.so,q2,w3,gr,ie,m1,cm,t6,ut,m0,w1,w7,j1,q0]
  ·rcases jointFarTwo73 mix q2 hp (by decide) with ⟨q3,q4,j1⟩|⟨q3,q4⟩
   ·linarith only[h.so,ie,her,gr,m1,t6,w3,h.q.hc,ut,m0,q4,w7,j1,q2]
   ·linarith only[hw,ef,ie,h.q.he.2,gr,m1,cm,w3,ut,m0,w1,w7,q4,q3]
  ·obtain ⟨q3,q4⟩:=jointFarRest73 mix q2 (by decide) (by decide)
   linarith only[hw,ef,ie,h.q.he.2,gr,m1,ut,cm,w3,m0,w1,w7,q4,q2]
  ·obtain ⟨q3,q4⟩:=jointFarRest73 mix q2 (by decide) (by decide)
   linarith only[hw,ef,ie,h.q.he.2,gr,m1,cm,w3,ut,m0,w1,w7,q4,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.q.he.1;have t8:=h.q.hv.1;have w0:=h.q.hc;have w3:=h.q.hi;have w6:=h.q.ha;have m0:=h.cz;have m1:=h.bi;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q6|q6
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) q6 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨q3,q4⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,t6,m3,w6,q0,w0,m1,w3,t8,ut,m0,xmu,hX,q4,lmu,hg]
    ·linarith only[m3,hk,q0,w0,m1,ie,t8,ut,m0,q3,hX,q4,lmu,hg]
   ·obtain ⟨q3,q4,j1,j7⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,t6,m3,w6,q0,w0,m1,w3,t8,ut,m0,q3,hg,j7,xmu,wax1]
    ·linarith only[m3,hk,q0,w0,m1,ie,t8,ut,m0,q3,hg,j7,xmu,wax1]
   ·obtain ⟨q3,q4,j1,j7⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,t6,m3,w6,wax2,w0,m1,w3,t8,ut,m0,hg,q0,j7,xmu,lmu]
    ·have q1:=q0
     rcases h.uCases with q5|⟨q5,j4,f4,f2,y0⟩
     ·rcases step53 k (9) with q7|q7
      ·exfalso;linarith only[h.q.hv.2,hk,m3,wax0,q7,hg,h.b0,q1,t8]
      ·rcases splitGap53 h.q.hp (by decide) (15) with q8|q8
       ·linarith only[q7,hk,h.q.he.2,lmu,wax0,w0,m1,q8,ut,m0,hg,q0,j7,xmu,h.q.hv.2]
       ·rcases step53 k (10) with j0|j0
        ·linarith only[hk,wax2,m3,cm,q6,h.b0,q8,j0,ut,m0,ie,j7,wax1,t8]
        ·rcases h.vCases with j6|⟨j6,o2,y6,o7,o8,t1⟩
         ·linarith only[j0,hk,t6,j6,wax0,w0,m1,w3,ut,m0,hg,q0,j7,xmu,lmu]
         ·have vr:=hv j6
          linarith only[m3,hk,j6,wax2,q6,m1,w3,ie,ut,m0,cm,j7,wax1,q8]
     ·rcases step53 k (10) with q7|q7
      ·rcases splitGap53 h.q.hp (by decide) (15) with q8|q8
       ·rcases h.cash67 with j0|⟨j0,g7⟩
        ·exfalso;linarith only[j4,j0]
        ·rcases step53 k (9) with j6|j6
         ·exfalso;linarith only[hk,wax0,h.b0,t8,h.q.hv.2,j6,hg,m3,q1]
         ·linarith only[hk,h.q.he.2,q8,m1,wax0,w0,lmu,j6,uv,ut,m0,hg,q0,j7,xmu,q5]
       ·linarith only[t8,hk,wax2,m3,j4,cm,q6,h.b0,q7,wax1,q8,m0,ie,j7,um]
      ·linarith only[q7,hk,t6,j4,wax0,w0,m1,uv,w3,m0,hg,q0,j7,xmu,lmu,q5]
   ·obtain ⟨q3,q4,j1⟩:=mixCell
    linarith only[m1,h.q.hr,re,h.q.hK,ie,q6,m3,w3,ut,m0,wax1,cm,wax0,j1]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·linarith only[hk,t6,m3,w6,q3,t8,m1,w3,cm,ut,m0,xmu2,hX,y2,lmu2,q6]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,j3⟩
    ·linarith only[m3,hk,q3,ie,m1,cm,t8,ut,m0,xmu2,y2,q0,lmu2,q6]
    ·rcases nu with q1|q1
     ·linarith only[q0,t6,y2,w6,q1,t8,m1,w3,cm,ut,m0,j3,m3,xmu,lmu,hk,q6]
     ·rcases h.bucket hg with q5|⟨q5,j4⟩|⟨q5,j4⟩|⟨q5,j4⟩
      ·exfalso;linarith only[q5,q6]
      ·linarith only[m3,q0,w3,y2,hk,m1,t6,t8,ut,m0,j3,j4,rv,xmu2,q6]
      ·linarith only[m3,q0,w3,j4,y2,m1,t6,t8,ut,m0,j3,hk,rv,xmu2,q5]
      ·linarith only[m3,q0,w3,j4,y2,m1,t6,t8,ut,m0,j3,hk,rv,xmu2,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.q.he.1;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have w6:=h.q.ha;have w7:=h.q.hX;have m0:=h.cz;have m1:=h.bi;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,j9⟩|⟨q6,j9⟩|⟨q6,j9⟩
  ·have paired:=mainBands73 (by decide) (one q6) (mainY q6) (mainY q6)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,t9,t8,m3,w6,wax0,hg]
   ·exfalso;linarith only[t8,w6,t9,wax0,h.b0,hw,m3,high.eq,hg]
   ·obtain ⟨q3,q4,j1⟩:=mixCell
    linarith only[hw,t8,ut,la,m3,w0,ie,w6,hg,high.eq,m0,wax1,w7,j1,wax0]
   ·obtain ⟨q3,q4⟩:=mixCell
    rcases step53 r (57) with q0|q0
    ·linarith only[ie,high.eq,t8,w6,m3,w0,t7,q0,hg,ut,m0,w1,w7,q4,wax0]
    ·rcases h.uCases with q1|⟨q1,j2,f5,f1,g0⟩
     ·rcases step53 k (35) with q5|q5
      ·rcases step53 e (0) with q7|q7
       ·exfalso;linarith only[m3,q5,q0,h.b0,q7,t8,ie,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (28) with q8|q8
        ·exfalso;linarith only[q8,t7,q0]
        ·linarith only[q8,cm,q5,q6,m1,q7,m3,t8,ut,m0,w1,w7,q4,wax0]
      ·rcases h.vCases with q7|⟨q7,f0,f8,f9,g6,y4⟩
       ·linarith only[cm,q0,w3,q6,m1,q5,q7,wax0,ut,m0,w1,w7,q4,ie]
       ·linarith only[q7,m3,hg,w3,w0,m1,f0,wax0,high.eq,ut,m0,w1,w7,q4,ie]
     ·linarith only[m3,j2,t6,w3,w0,m1,wax0,f5,hg,high.eq,t8,m0,w1,w7,q4,uv]
   ·obtain ⟨q3,q4,j1,j7⟩:=mixCell
    linarith only[t8,high.eq,m1,m3,t6,w3,w0,av,j7,h.pay.pole.1,un,m0,wax1,wax2,hg,wax0]
   ·obtain ⟨q3,q4,j1⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q1|q1
     ·exfalso;linarith only[t9,t8,m3,q1,w6,high.eq,h.b0,hg,wax0]
     ·linarith only[la,high.eq,q1,q0,w0,ut,hg,t8,m0,w1,wax1,j1,wax0]
    ·linarith only[q0,ie,q6,cm,m1,w3,t6,ut,m0,w1,wax1,j1,m3,wax0]
   ·obtain ⟨q3,q4,j1,_⟩:=mixCell
    rcases h.mains60 high with ⟨q0,j3⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5,g3⟩|⟨q0,j3,j8,j5,g3⟩
    ·rcases h.vCases with q1|⟨q1,j2,f5,f1,g0,y1⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
      ·rcases step53 k (53) with q7|q7
       ·rcases h.cash67 with q8|⟨q8,g1⟩
        ·exfalso;linarith only[q0,q8]
        ·rcases step53 e (0) with j0|j0
         ·exfalso;linarith only[t8,j0,high.eq,q6,ie,q7,lm,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with j6|j6
          ·exfalso;linarith only[hg,j6,t9,av,t8,lm,q0,q5,t7]
          ·linarith only[cm,high.w5,j6,q6,m1,j0,q0,um,m0,wax1,w7,j1,q1,wax0]
       ·linarith only[q5,av,q0,high.eq,q6,t6,uv,q7,w3,cm,m0,wax1,w7,j1,m1,wax0]
      ·rcases h.cash67 with q7|⟨q7,f0⟩
       ·exfalso;linarith only[q7,q0]
       ·rcases splitGap53 h.q.hp (by decide) (21) with q8|q8
        ·rcases step53 r (42) with j0|j0
         ·exfalso;linarith only[ie,w6,hg,t8,lm,t9,j0]
         ·linarith only[high.eq,cm,q1,j0,lm,q6,m1,q5,q8,m0,wax1,w7,j1,wax0]
        ·rcases step53 k (53) with j0|j0
         ·linarith only[cm,ie,q5,high.eq,q6,m1,q8,j0,q1,m0,wax1,w7,j1,lm,wax0]
         ·linarith only[t6,w3,wax0,q6,m1,q1,q5,j0,m0,wax1,w7,j1,q8,cm]
     ·exfalso;linarith only[q0,g0]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q1|q1
     ·rcases step53 r (42) with q5|q5
      ·exfalso;linarith only[t8,t9,j3,q5,lm,hg,high.eq,w6]
      ·rcases h.vCases with q7|⟨q7,f0,f8,f9,g6,y4⟩
       ·linarith only[high.eq,q5,j8,cm,q6,m1,q7,ut,m0,wax1,w7,j1,q1,wax0]
       ·exfalso;linarith only[high.eq,q7,q1,high.w2,hg,t9,f0,t7]
     ·rcases h.vCases with q5|⟨q5,j4,f4,f2,y0,y5⟩
      ·linarith only[j3,q5,t6,q1,q6,m1,cm,high.eq,ut,m0,wax1,w7,j1,w3,wax0]
      ·linarith only[high.eq,q5,q1,q6,m1,w3,cm,ie,ut,m0,wax1,w7,j1,j4,wax0]
    ·rcases h.vCases with q1|⟨q1,j2,f5,f1,g0,y1⟩
     ·rcases step53 k (53) with q5|q5
      ·exfalso;linarith only[lm,q5,q6,t7,j3,q1,high.eq,wax0]
      ·linarith only[w6,j8,t7,w3,w0,m1,q5,q1,ut,m0,wax1,w7,j1,high.eq,wax0]
     ·exfalso;linarith only[w3,q1,j8,t7,high.w2,j2]
    ·rcases h.vCases with q1|⟨q1,j2,f5,f1,g0,y1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
      ·exfalso;linarith only[lm,t8,high.eq,ay,j3,ie,q5]
      ·rcases step53 k (53) with q7|q7
       ·rcases splitGap53 h.q.hp (by decide) (21) with q8|q8
        ·exfalso;linarith only[lm,t8,ya,t9,hg,q5,q8,t7]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j0|j0
         ·exfalso;linarith only[ie,lm,q8,high.eq,q7,q6,j0,t8,ay,wax0]
         ·rcases step53 r (44) with j6|j6
          ·exfalso;linarith only[ie,lm,j6,t8,hg,j0,q8,ya]
          ·linarith only[ie,q7,cm,j6,q6,m1,high.w5,ut,m0,wax1,w7,j1,q1,wax0]
       ·linarith only[t6,q7,j3,w3,w0,m1,q1,hg,ut,m0,wax1,w7,j1,wax0,high.eq]
     ·exfalso;linarith only[q1,high.w2,ie,j3,j2]
    ·rcases h.vCases with q1|⟨q1,j2,f5,f1,g0,y1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
      ·exfalso;linarith only[j3,ie,high.eq,t8,lm,ay,q5]
      ·rcases step53 k (53) with q7|q7
       ·rcases splitGap53 h.q.hp (by decide) (21) with q8|q8
        ·exfalso;linarith only[hg,q8,t9,t7,lm,q5,ya,t8]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j0|j0
         ·exfalso;linarith only[high.eq,t8,j0,q7,q6,ie,q8,ay,lm,wax0]
         ·rcases step53 r (44) with j6|j6
          ·exfalso;linarith only[lm,hg,t8,q8,j0,j6,ya,ie]
          ·linarith only[j6,high.w5,q1,cm,q6,m1,q7,ut,m0,wax1,w7,j1,ie,wax0]
       ·linarith only[high.eq,q7,ie,q1,wax0,w0,m1,j3,ut,m0,wax1,w7,j1,w3,hg]
     ·exfalso;linarith only[j3,ie,q1,high.w2,j2]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q3,q4⟩:=mixCell
     linarith only[w3,lm,high.eq,ie,q6,m1,t6,cm,high.w2,ut,m0,w1,w7,q4,wax0]
    ·obtain ⟨q3,q4⟩:=mixCell
     linarith only[ge8,high.eq,lm,w3,ie,q6,m1,t6,cm,high.w2,ut,m0,w1,w7,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[w3,high.eq,t6,j9,w6,lm,m1,ie,m3,ut,m0,w1,w7,y2,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[w3,j9,t6,w6,lm,high.eq,m1,ie,m3,ut,m0,w1,w7,y2,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[w3,high.eq,t6,w6,j9,lm,m1,ie,m3,ut,m0,w1,w7,y2,q6]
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
theorem G64Pay73psix135a0n0SB:MixRules62 .psi 64 ⟨40238834918133632,36755116199082240,-52259985089446144,11699148438212280,24490552836044200,-36189701274256480,-8420269020854536,0,1461076413078462,52259985089446144,536635443226304,781621189047008,-12983973540585944,0,1244574383026055,0,0⟩ 1334279334746954:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t5:=h.pay.pos;have t6:=h.q.he.1;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have w4:=h.q.hr;have w9:=h.limit;have m1:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q9,f3,g2⟩|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9⟩
  ·have mixZ:=rootZero73 (by decide) q2 mix (by decide)
   obtain ⟨q3,q4,j1,j7⟩:=mixZ
   linarith only[q2,re,erz,ezr,w0,m1,w3,t5,t2,t8,q9,j7]
  ·have mixZ:=rootOne73 (by decide) q2 mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨q3,q4⟩:=mixZ
   rcases h.fix with q0|⟨q0,j3,j8⟩
   ·rcases h.noGPay with q1|⟨q1,j2⟩|q1
    ·linarith only[t8,ez,az,hz.hw,w0,m1,q1,t9,t5,q0,ut,w1,q4,q2]
    ·exfalso;linarith only[q1,q0]
    ·rcases h.zeros60 with ⟨q5,j4⟩|⟨q5,j4⟩|⟨q5,j4,f4,f2⟩|⟨q5,j4,f4,f2⟩|⟨q5,j4,f4,f2⟩|⟨q5,j4,f4,f2⟩|⟨q5,j4,f4,f2⟩
     ·exfalso;linarith only[q5,q0]
     ·linarith only[q1,w9,ez,ezr,t9,w0,m1,j4,t2,un,w1,q4,w3,q2]
     ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f0⟩|q7|q7|q7
      ·exfalso;linarith only[q7,q0]
      ·exfalso;linarith only[q7,j4]
      ·linarith only[f2,ezr,t8,erz,w0,m1,hz.hw,w4,ut,w1,q4,q7,q2]
      ·linarith only[q7,erz,w9,w0,m1,hz.hw,t9,t6,q0,ut,w1,q4,w4,q2]
      ·linarith only[q7,t8,erz,w0,m1,t2,w9,f0,ezr,w4,w1,q4,t6,q2]
      ·linarith only[q7,q0,t8,ezr,f4,w0,m1,erz,t6,ut,w1,q4,t9,q2]
      ·linarith only[q7,t9,t2,w0,m1,t6,erz,t8,ezr,un,w1,q4,w9,q2]
      ·linarith only[q7,t2,t9,w9,ezr,w0,m1,t6,erz,un,w1,q4,t8,q2]
     ·rcases h.zero66 with q7|q7|q7|q7
      ·exfalso;linarith only[q7,q0]
      ·exfalso;linarith only[j4,q7]
      ·rcases h.alignedZero73 q5 j4 with ⟨q8,alignedPay⟩|⟨⟨q8,g1⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
       ·rcases alignedPay with j0|j0
        ·linarith only[ut,t6,erz,w0,m1,ezr,q8,w4,t8,w1,q4,j0,q2]
        ·linarith only[j0,erz,w4,ez,w0,m1,t6,q0,t8,ut,w1,q4,w9,q2]
       ·rcases alignedPay with j0|⟨j0,g7⟩
        ·linarith only[g1,t6,w4,w0,m1,ezr,erz,t2,t8,w1,q4,j0,q2]
        ·linarith only[w9,g7,q0,w4,w0,m1,t6,erz,t8,ut,w1,q4,ez,q2]
       ·linarith only[f2,q8,t8,w0,m1,q0,erz,ezr,ut,w1,q4,w4,q2]
       ·rcases alignedPay with j0|j0
        ·linarith only[q8,w4,t6,erz,w0,m1,ezr,f2,t2,t8,w1,q4,j0,q2]
        ·linarith only[j0,erz,t9,w0,m1,t8,w9,t6,ezr,ut,w1,q4,w4,q2]
       ·rcases alignedPay with j0|j0
        ·linarith only[q8,w4,f2,t6,w0,m1,ezr,erz,t2,t8,w1,q4,j0,q2]
        ·linarith only[j0,t6,w9,erz,w0,m1,q0,t9,t8,ut,w1,q4,w4,q2]
      ·rcases h.zero67 with q8|q8|q8|⟨q8,g1⟩|q8|q8|q8
       ·exfalso;linarith only[q8,q0]
       ·exfalso;linarith only[j4,q8]
       ·linarith only[w4,erz,t6,f4,w3,w0,m1,q7,q8,q0,ut,w1,q4,q2]
       ·linarith only[g1,q7,t8,w4,w0,m1,t6,ezr,ut,w1,q4,erz,q2]
       ·linarith only[f2,q8,w4,w0,m1,t6,t8,ezr,ut,w1,q4,erz,q2]
       ·linarith only[q8,q7,ezr,t8,w0,m1,f2,t6,t2,re,w1,q4,erz,q2]
       ·linarith only[q8,q7,w3,t8,f4,w0,m1,q0,ezr,ut,w1,q4,erz,q2]
     ·linarith only[f2,q0,ez,w4,erz,w0,m1,f4,t8,re,ut,w1,q4,q2]
     ·rcases h.vCases with q7|⟨q7,f0,f8,f9,g6,y4⟩
      ·rcases h.alignedZero73 q5 j4 with ⟨q8,alignedPay⟩|⟨⟨q8,g1⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
       ·rcases alignedPay with j0|j0
        ·linarith only[hz.hw,ut,t6,w0,m1,q8,w4,q0,erz,w1,q4,j0,q2]
        ·linarith only[w9,j0,t8,w4,w0,m1,t6,t9,q0,ut,w1,q4,erz,q2]
       ·rcases alignedPay with j0|⟨j0,g7⟩
        ·linarith only[g1,w4,t6,w0,m1,ezr,erz,t2,t8,w1,q4,j0,q2]
        ·linarith only[g7,w4,w9,t6,w0,m1,ezr,erz,t2,t8,w1,q4,t9,q2]
       ·linarith only[f2,q8,t8,hz.hw,w0,m1,erz,w4,q0,ut,w1,q4,t9,q2]
       ·rcases alignedPay with j0|j0
        ·linarith only[q8,w4,t6,erz,w0,m1,ezr,f2,t2,t8,w1,q4,j0,q2]
        ·linarith only[j0,re,t8,w4,w0,m1,erz,w9,q0,ut,w1,q4,t9,q2]
       ·rcases alignedPay with j0|j0
        ·linarith only[q8,w4,t6,erz,w0,m1,ezr,f2,t2,t8,w1,q4,j0,q2]
        ·linarith only[j0,hz.hw,t8,w4,w0,m1,erz,w9,q0,ut,w1,q4,t9,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
       linarith only[f2,erz,ez,av,w0,m1,w3,vr,uv,ut,w1,q4,f0,q2]
     ·rcases h.alignedZero73 q5 j4 with ⟨q7,alignedPay⟩|⟨⟨q7,f0⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
      ·rcases alignedPay with q8|q8
       ·linarith only[ut,t6,w0,m1,w4,q7,hz.hw,q0,erz,w1,q4,q8,q2]
       ·linarith only[w9,q8,erz,ez,w0,m1,t8,w4,q0,ut,w1,q4,t6,q2]
      ·rcases alignedPay with q8|⟨q8,g1⟩
       ·linarith only[f0,w4,t6,w0,m1,ezr,erz,t2,t8,w1,q4,q8,q2]
       ·linarith only[g1,w4,w9,t6,w0,m1,ezr,erz,t2,t8,w1,q4,t9,q2]
      ·linarith only[f2,q7,t8,hz.hw,w0,m1,erz,w4,q0,ut,w1,q4,t9,q2]
      ·rcases alignedPay with q8|q8
       ·linarith only[q7,erz,t6,w4,w0,m1,ezr,f2,t2,t8,w1,q4,q8,q2]
       ·linarith only[q8,w4,t8,re,w0,m1,erz,w9,q0,ut,w1,q4,t9,q2]
      ·rcases alignedPay with q8|q8
       ·linarith only[q7,erz,t6,w4,w0,m1,ezr,f2,t2,t8,w1,q4,q8,q2]
       ·linarith only[q8,w4,t9,hz.hw,w0,m1,erz,w9,q0,ut,w1,q4,t8,q2]
   ·rcases h.cash67 with q1|⟨q1,j2⟩
    ·exfalso;linarith only[q0,q1]
    ·linarith only[t4,t8,ezr,t9,w0,m1,erz,j2,av,hz.hw,w1,q4,w4,q2]
  ·have mixZ:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,q4⟩
   ·rcases h.fix with q0|⟨q0,j3,j8⟩
    ·rcases h.zeros60 with ⟨q1,j2⟩|⟨q1,j2⟩|⟨q1,j2,f5,f1⟩|⟨q1,j2,f5,f1⟩|⟨q1,j2,f5,f1⟩|⟨q1,j2,f5,f1⟩|⟨q1,j2,f5,f1⟩
     ·exfalso;linarith only[q1,q0]
     ·linarith only[rb,w9,ez,ezr,q0,w0,m1,j2,uv,t6,w1,q4,w3,q2]
     ·linarith only[f1,erz,t8,t9,w0,m1,hz.hw,w4,q0,ut,w1,q4,w9,q2]
     ·linarith only[f1,ezr,t8,erz,w0,m1,w3,h.q.he.2,t2,un,w1,q4,w9,q2]
     ·linarith only[f1,q0,ez,w4,erz,w0,m1,f5,t8,re,ut,w1,q4,q2]
     ·linarith only[f1,erz,ez,ezr,t6,w0,m1,w9,t2,un,w1,q4,w3,q2]
     ·linarith only[f1,erz,ez,ezr,h.q.he.2,w0,m1,w9,t2,un,w1,q4,w3,q2]
    ·rcases h.cash67 with q1|⟨q1,j2⟩
     ·exfalso;linarith only[q0,q1]
     ·linarith only[t4,hz.hw,w4,t9,ezr,w0,m1,erz,j2,t8,av,w1,q4,q2]
  ·have mixZ:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,q4⟩
   ·linarith only[rb,hz.hw,ez,az,t4,w0,m1,erz,t8,w4,ezr,w1,q4,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,q4,j1⟩|⟨q3,q4,j1⟩|⟨q3,q4⟩
   ·linarith only[ez,kwz,w0,m1,w3,uk,t5,uv,ut,w1,j1,kz,q2]
   ·linarith only[ez,kwz,w0,m1,w3,uk,t5,uv,ut,w1,j1,kz,q2]
   ·rcases h.vCases with q0|⟨q0,j3,j8,j5,g3,g8⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q1|q1
     ·exfalso;linarith only[kwz,q1,t8,ez,q3]
     ·linarith only[q1,q0,w0,m1,h.so,w3,t5,uk,ut,w1,q4,h.q.he.2,q3]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     linarith only[ut,ez,kwz,w3,w0,m1,kz,t5,uv,w1,q4,q0,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.floor;have t5:=h.pay.pos;have t7:=h.q.he.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q9⟩|⟨q2,q9⟩|⟨q2,q9,f3⟩|⟨q2,q9,f3⟩|⟨q2,q9⟩
  ·obtain ⟨q3,q4⟩:=jointFarLeft73 mix q2
   rcases hf with q0|q0
   ·linarith only[w3,q0,ie,uk,h.so,w0,h.bi,t5,uv,ut,w1,q4,t7,hg]
   ·linarith only[q2,q0,ie,h.so,h.q.ha,w0,h.b0,h.q.he.1,w3,t5,av,ut,w1,q4,hg]
  ·obtain ⟨q3,q4,j1⟩:=jointFarOne73 mix q2 (by decide)
   rcases hf with q0|q0
   ·linarith only[h.so,q2,w3,w0,h.b0,ie,q0,t5,uv,ut,w1,j1,h.q.he.1,hg]
   ·linarith only[h.so,q2,h.q.hv.1,h.q.he.1,w3,w0,h.b0,av,q0,t5,h.pay.pole.1,un,w1,j1,hg]
  ·rcases jointFarTwo73 mix q2 hp (by decide) with ⟨q3,q4,j1⟩|⟨q3,q4⟩
   ·linarith only[t5,h.so,ie,her,gr,h.b0,uv,w3,w0,ut,q4,j1,um,ef]
   ·linarith only[hw,t4,ie,t7,her,gr,h.bi,av,cm,w3,uv,ut,w1,q4,q3]
  ·obtain ⟨q3,q4⟩:=jointFarRest73 mix q2 (by decide) (by decide)
   linarith only[hw,t4,ie,av,t7,her,gr,h.bi,ut,cm,uv,w3,w1,q4,q2]
  ·obtain ⟨q3,q4⟩:=jointFarRest73 mix q2 (by decide) (by decide)
   linarith only[hw,t4,ie,av,t7,her,gr,h.bi,uv,cm,w3,ut,w1,q4,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.pos;have t6:=h.q.he.1;have w0:=h.q.hc;have w3:=h.q.hi;have m2:=h.b0;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q6|q6
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) q6 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨q3,q4⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,t6,m3,h.q.ha,q0,w0,m2,ie,w3,t5,av,ut,q3,q4,lmu,hg]
    ·linarith only[m3,hk,w3,q0,w0,m2,ie,t5,uv,ut,q3,q4,lmu,t6,hg]
   ·obtain ⟨q3,q4,j1,j7⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,t6,m3,h.q.ha,q0,w0,m2,ie,w3,t5,av,ut,q3,hg,j7,wax1]
    ·linarith only[m3,hk,w3,q0,w0,m2,ie,t5,uv,ut,q3,hg,j7,t6,wax1]
   ·obtain ⟨q3,q4,j1,j7⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,t6,m3,h.q.ha,q3,w0,m2,ie,w3,t5,av,ut,hg,q0,j7,lmu]
    ·linarith only[m3,hk,w3,q3,w0,m2,ie,t5,uv,ut,hg,q0,j7,lmu,t6]
   ·obtain ⟨q3,q4,j1⟩:=mixCell
    linarith only[ur,re,h.q.hs,ie,q6,m2,m3,w3,t5,hk,ut,cm,j1,wax0]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·linarith only[hk,t6,m3,h.q.ha,q3,w3,m2,ie,cm,t5,av,ut,y2,hL,lmu2,q6]
   ·linarith only[m3,hk,w3,q3,ie,m2,t6,cm,t5,ut,y2,rv,lmu2,ur,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t5:=h.pay.pos;have t6:=h.q.he.1;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have w6:=h.q.ha;have m1:=h.bi;have m2:=h.b0;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,j9⟩|⟨q6,j9⟩|⟨q6,j9⟩
  ·have paired:=mainBands73 (by decide) (one q6) (mainY q6) (mainY q6)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[hw,high.eq,m2,t9,t8,m3,w6,wax0,hg]
   ·exfalso;linarith only[t8,w6,t9,wax0,m2,hw,m3,high.eq,hg]
   ·obtain ⟨q3,q4,j1⟩:=mixCell
    linarith only[hw,t8,ut,av,ie,m3,w0,m2,w6,hg,high.eq,t5,wax1,j1,wax0]
   ·obtain ⟨q3,q4⟩:=mixCell
    rcases step53 r (57) with q0|q0
    ·linarith only[ie,high.eq,t8,w6,m3,w0,m2,q0,hg,t5,av,ut,w1,q4,wax0]
    ·rcases h.uCases with q1|⟨q1,j2,f5,f1,g0⟩
     ·rcases h.vCases with q5|⟨q5,j4,f4,f2,y0,y5⟩
      ·rcases step53 k (35) with q7|q7
       ·rcases step53 e (0) with q8|q8
        ·exfalso;linarith only[m3,q7,q0,m2,q8,t8,ie,wax0]
        ·linarith only[t5,t8,m3,q1,q7,q0,q6,m2,q8,cm,ut,w1,q4,wax0]
       ·linarith only[cm,q0,w3,q1,t5,q6,m1,q7,q5,wax0,ut,w1,q4,ie]
      ·linarith only[q5,m3,hg,q1,w3,t5,w0,m2,j4,wax0,high.eq,ut,w1,q4,ie]
     ·linarith only[t5,m3,j2,t6,w3,w0,m2,wax0,f5,hg,high.eq,t8,w1,q4,uv]
   ·obtain ⟨q3,q4,j1,j7⟩:=mixCell
    linarith only[t8,high.eq,m2,m3,t6,w3,w0,av,t5,hg,t2,un,wax1,j7,wax0]
   ·obtain ⟨q3,q4,j1⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q1|q1
     ·exfalso;linarith only[t9,t8,m3,q1,w6,high.eq,m2,hg,wax0]
     ·rcases h.vCases with q5|⟨q5,j4,f4,f2,y0,y5⟩
      ·rcases h.uCases with q7|⟨q7,f0,f8,f9,g6⟩
       ·linarith only[q1,high.eq,t5,q7,la,w0,m2,q5,q0,hg,ut,w1,j1,wax0]
       ·exfalso;linarith only[t7,high.eq,m3,f8,t8,m2,hg,q0,t9,wax0]
      ·exfalso;linarith only[t7,high.eq,j4,f2,hg,q0,wax0]
    ·rcases h.uCases with q1|⟨q1,j2,f5,f1,g0⟩
     ·linarith only[q0,ie,q6,cm,m2,t5,t6,w3,m3,ut,w1,j1,q1,wax0]
     ·rcases step53 r (46) with q5|q5
      ·exfalso;linarith only[m2,high.eq,m3,f5,ie,q5,q0,t8,hg,wax0]
      ·linarith only[q5,t5,j2,m3,t6,q6,uv,cm,w3,m2,q1,w1,j1,wax0]
   ·obtain ⟨q3,q4,j1,_⟩:=mixCell
    rcases h.vCases with q0|⟨q0,j3,j8,j5,g3,g8⟩
    ·rcases h.mains60 high with ⟨q1,j2⟩|⟨q1,j2,f5,f1⟩|⟨q1,j2,f5,f1⟩|⟨q1,j2,f5,f1,g0⟩|⟨q1,j2,f5,f1,g0⟩
     ·rcases h.cash67 with q5|⟨q5,j4⟩
      ·exfalso;linarith only[q1,q5]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q7|q7
       ·rcases splitGap53 h.modT (by decide) (23) with q8|q8
        ·rcases step53 r (42) with j0|j0
         ·exfalso;linarith only[ie,hg,w6,t8,lm,j0,t9]
         ·rcases h.uCases with j6|⟨j6,o2,y6,o7,o8⟩
          ·rcases splitGap53 h.modT (by decide) (22) with f6|f6
           ·rcases step53 k (53) with f7|f7
            ·linarith only[q0,cm,f7,j0,lm,q6,m1,f6,j4,high.eq,q7,j6,wax1,j1,wax0]
            ·linarith only[f6,w3,q7,wax0,q0,w0,m1,w6,j4,high.eq,f7,av,wax1,j1,j0]
           ·rcases step53 k (53) with f7|f7
            ·rcases step53 b (0) with g4|g4
             ·linarith only[f7,q8,cm,q7,high.eq,lm,q6,g4,q0,j4,j6,wax1,j1,j0,wax0]
             ·linarith only[j0,q8,g4,q0,high.eq,lm,q6,cm,m1,j4,ie,j6,wax1,j1,wax0]
            ·linarith only[f7,q8,t7,high.eq,w3,w0,m1,av,j4,hg,un,wax1,j1,q7,wax0]
          ·exfalso;linarith only[t9,hg,q7,lm,t8,y6,t7]
        ·rcases step53 r (42) with j0|j0
         ·exfalso;linarith only[t8,w6,j0,hg,lm,t9,ie]
         ·rcases h.uCases with j6|⟨j6,o2,y6,o7,o8⟩
          ·rcases step53 p (30) with f6|f6
           ·rcases step53 b (0) with f7|f7
            ·rcases step53 i (0) with g4|g4
             ·exfalso;linarith only[high.eq,g4,f6,lm,q6,j0,q7,t4,wax0]
             ·rcases step53 T (99) with g5|g5
              ·rcases step53 k (52) with o0|o0
               ·exfalso;linarith only[o0,ie,high.eq,lm,q6,t8,t9,wax0]
               ·exfalso;linarith only[t7,g5,o0,g4,q6,j4,high.eq,f6,un,q7,wax0]
              ·rcases step53 k (52) with o0|o0
               ·exfalso;linarith only[t9,ie,lm,q6,t8,o0,high.eq,wax0]
               ·linarith only[g4,cm,ie,high.eq,o0,q0,q6,f7,wax0,j4,t4,j0,wax1,j1,j6]
            ·rcases step53 T (99) with g4|g4
             ·rcases step53 k (52) with g5|g5
              ·exfalso;linarith only[g5,high.eq,lm,q6,ie,t8,t9,wax0]
              ·exfalso;linarith only[t7,g4,g5,m1,q6,wax0,j4,high.eq,f6,un,q7,f7]
             ·rcases step53 k (52) with g5|g5
              ·exfalso;linarith only[t9,ie,lm,q6,t8,g5,high.eq,wax0]
              ·linarith only[t9,cm,ie,high.eq,g5,m1,q6,wax0,f7,j4,t4,j0,wax1,j1,j6]
           ·rcases step53 b (0) with f7|f7
            ·rcases step53 i (0) with g4|g4
             ·rcases step53 k (53) with g5|g5
              ·exfalso;linarith only[high.eq,q7,g5,g4,lm,q6,j0,wax0]
              ·linarith only[cm,q8,high.eq,w3,q0,q6,m1,j6,j0,t4,g5,wax1,j1,q7,wax0]
             ·linarith only[f6,q8,ie,g4,q6,f7,t9,lm,j0,high.eq,j6,wax1,j1,cm,wax0]
            ·rcases step53 k (52) with g4|g4
             ·exfalso;linarith only[t9,lm,q6,g4,t8,high.eq,ie,wax0]
             ·linarith only[f6,f7,m1,high.eq,cm,q6,wax0,t9,j4,ie,g4,j6,wax1,j1,j0]
          ·exfalso;linarith only[y6,hg,t7,lm,t9,q7,t8]
       ·rcases h.uCases with q8|⟨q8,g1,y3,o1,y8⟩
        ·rcases step53 k (53) with j0|j0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j6|j6
          ·exfalso;linarith only[t8,j0,ie,ay,high.eq,q6,q7,j6,lm,wax0]
          ·rcases splitGap53 h.modT (by decide) (22) with f6|f6
           ·linarith only[t8,cm,j6,high.w5,ie,lm,q6,m1,ya,j4,f6,q8,wax1,j1,j0,wax0]
           ·rcases step53 r (44) with f7|f7
            ·exfalso;linarith only[j6,f7,ya,ie,lm,t8,hg,q7]
            ·linarith only[f7,high.eq,high.w5,cm,j0,q6,m1,t8,j4,t4,q8,wax1,j1,ie,wax0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j6|j6
          ·linarith only[t4,w3,j6,t6,ay,high.eq,q6,m1,ie,j4,wax0,q8,wax1,j1,q7,cm]
          ·rcases step53 T (91) with f6|f6
           ·linarith only[f6,w3,wax0,ya,high.eq,q6,m1,q0,j4,j6,j0,q8,wax1,j1,t6,cm]
           ·linarith only[j0,f6,w3,q7,q8,high.eq,q6,m1,t6,t4,q0,wax1,j1,cm,wax0]
        ·rcases step53 k (53) with j0|j0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j6|j6
          ·exfalso;linarith only[t8,j0,lm,high.eq,q6,ay,j6,q7,ie,wax0]
          ·rcases step53 r (44) with f6|f6
           ·exfalso;linarith only[t8,ie,j6,lm,ya,f6,hg,q7]
           ·rcases step53 e (0) with f7|f7
            ·exfalso;linarith only[t8,high.w5,q6,j0,ie,f7,f6,wax0]
            ·linarith only[high.eq,cm,high.w5,t4,f6,q6,m1,f7,j4,q0,um,wax1,j1,j0,wax0]
         ·rcases step53 r (44) with j6|j6
          ·exfalso;linarith only[wax0,y3,high.eq,j6,j0,hg]
          ·rcases splitGap53 h.q.hp (by decide) (22) with f6|f6
           ·linarith only[t4,w3,wax0,cm,q6,m1,uv,j4,f6,j0,q8,wax1,j1,j6,high.eq]
           ·linarith only[t4,w3,wax0,t6,high.eq,f6,m1,uv,j4,j0,q6,q8,wax1,j1,cm]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
      ·rcases step53 r (42) with q7|q7
       ·exfalso;linarith only[t8,t9,j2,q7,lm,hg,high.eq,w6]
       ·rcases step53 p (158) with q8|q8
        ·exfalso;linarith only[f1,high.eq,t9,t8,q6,j2,t7,q8,q5,wax0]
        ·rcases step53 k (53) with j0|j0
         ·linarith only[high.eq,q5,j0,t9,q7,q6,m1,cm,q8,f5,q1,ut,wax1,j1,wax0]
         ·linarith only[f1,q5,w3,av,t7,hg,w0,m1,j0,high.eq,t2,un,wax1,j1,wax0]
      ·rcases h.highCash64 high with ⟨q7,f0⟩|q7|⟨q7,f0,f8,f9⟩|⟨q7,f0,f8,f9⟩
       ·exfalso;linarith only[q7,q1]
       ·linarith only[f1,t6,w3,q5,q6,m1,cm,high.eq,ie,q1,ut,wax1,j1,q7,wax0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
        ·exfalso;linarith only[f0,q8,ay]
        ·rcases step53 p (189) with j0|j0
         ·linarith only[f9,j2,j0,q0,ie,q6,m1,cm,q5,q1,ut,wax1,j1,high.eq,wax0]
         ·linarith only[j2,high.eq,q0,q5,q6,m1,f0,j0,w3,q1,ut,wax1,j1,cm,wax0]
       ·linarith only[f9,cm,j2,high.eq,q5,q6,m1,q0,f8,q1,ut,wax1,j1,w3,wax0]
     ·rcases step53 k (53) with q5|q5
      ·exfalso;linarith only[lm,q5,q6,t7,j2,q0,high.eq,wax0]
      ·linarith only[f1,hg,f5,t7,w3,w0,m1,q5,q0,q1,ut,wax1,j1,high.eq,wax0]
     ·linarith only[f1,lm,w3,high.eq,j2,q6,m1,cm,ie,t6,q1,ut,wax1,j1,wax0]
     ·linarith only[f1,cm,t6,j2,ie,high.eq,q6,m1,w3,lm,q1,ut,wax1,j1,wax0]
    ·rcases h.mains60 high with ⟨q1,j2⟩|⟨q1,j2,f5,f1⟩|⟨q1,j2,f5,f1⟩|⟨q1,j2,f5,f1,g0⟩|⟨q1,j2,f5,f1,g0⟩
     ·exfalso;linarith only[q1,g3]
     ·linarith only[f1,q0,high.w2,w3,ie,high.eq,q6,m1,cm,uv,ut,wax1,j1,j3,wax0]
     ·exfalso;linarith only[w3,q0,f5,t7,high.w2,j3]
     ·exfalso;linarith only[q0,high.w2,ie,j2,j3]
     ·exfalso;linarith only[j2,ie,q0,high.w2,j3]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q3,q4⟩:=mixCell
     rcases h.mains60 high with ⟨q0,j3⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5,g3⟩|⟨q0,j3,j8,j5,g3⟩
     ·rcases h.cash67 with q1|⟨q1,j2⟩
      ·exfalso;linarith only[q0,q1]
      ·rcases h.vCases with q5|⟨q5,j4,f4,f2,y0,y5⟩
       ·rcases splitGap53 h.q.hp (by decide) (21) with q7|q7
        ·rcases splitGap53 h.modT (by decide) (55) with q8|q8
         ·rcases step53 r (42) with j0|j0
          ·exfalso;linarith only[ie,hg,w6,t8,t9,lm,j0]
          ·linarith only[t4,cm,q5,j0,q7,q6,m1,q8,j2,lm,high.eq,av,w1,q4,wax0]
         ·rcases step53 r (42) with j0|j0
          ·exfalso;linarith only[lm,j0,t8,t9,w6,ie,hg]
          ·linarith only[lm,j0,q5,t4,q6,m1,q7,j2,cm,av,high.eq,w1,q4,t9,wax0]
        ·rcases h.uCases with q8|⟨q8,g1,y3,o1,y8⟩
         ·rcases step53 k (69) with j0|j0
          ·linarith only[t8,cm,high.eq,ie,t4,q6,m1,q7,j2,j0,q8,w1,q4,lm,wax0]
          ·linarith only[t4,w3,eq7,high.eq,q6,m1,q5,j2,t6,j0,q8,w1,q4,q7,cm]
         ·rcases step53 k (69) with j0|j0
          ·linarith only[t8,cm,high.eq,t4,lm,q6,m1,j2,j0,q7,um,w1,q4,ie,wax0]
          ·linarith only[t4,w3,eq7,high.eq,q6,m1,uv,j2,j0,av,q8,w1,q4,t6,cm]
       ·exfalso;linarith only[y0,q0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q1|q1
      ·rcases step53 r (42) with q5|q5
       ·exfalso;linarith only[lm,t9,j3,q5,t8,hg,high.eq,w6]
       ·linarith only[j5,high.w2,q5,high.eq,ie,j8,q6,m1,cm,q0,ut,w1,q4,q1,wax0]
      ·linarith only[j5,j3,w3,ie,j8,q6,m1,cm,high.eq,q0,ut,w1,q4,q1,wax0]
     ·rcases h.vCases with q1|⟨q1,j2,f5,f1,g0,y1⟩
      ·linarith only[j5,cm,w6,lm,q6,m1,w3,j3,q1,q0,ut,w1,q4,high.eq,wax0]
      ·exfalso;linarith only[w3,j8,high.w2,t7,q1,j2]
     ·linarith only[j5,w3,cm,high.eq,j3,q6,m1,t6,lm,q0,ut,w1,q4,ie,wax0]
     ·linarith only[j5,t6,cm,j3,high.eq,q6,m1,w3,lm,q0,ut,w1,q4,ie,wax0]
    ·obtain ⟨q3,q4⟩:=mixCell
     linarith only[ge8,t4,high.eq,lm,w3,ie,q6,m1,cm,high.w2,av,ut,w1,q4,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q6 with q3|⟨q3,q4⟩|q3
   ·linarith only[w3,high.eq,t6,j9,w6,q3,m2,ie,m3,t5,av,ut,w1,y2,q6]
   ·linarith only[m3,w3,av,j9,high.eq,t6,m2,t5,q6,t8,t2,un,q4,y2,q3]
   ·rcases h.vCases with q0|⟨q0,j3,j8,j5,g3,g8⟩
    ·rcases h.mains60 high with ⟨q1,j2⟩|⟨q1,j2,f5,f1⟩|⟨q1,j2,f5,f1⟩|⟨q1,j2,f5,f1,g0⟩|⟨q1,j2,f5,f1,g0⟩
     ·linarith only[j2,j9,t4,q0,lm,high.w2,m1,ie,high.eq,t6,q6,av,w1,y2,q3]
     ·linarith only[f1,q0,t6,j9,lm,high.eq,j2,m1,q6,w6,q1,ut,w1,y2,q3]
     ·linarith only[f1,j9,q6,w6,high.eq,m1,w3,j2,lm,q1,ut,w1,y2,q0,q3]
     ·linarith only[f1,lm,w3,high.eq,ie,j2,m1,j9,q6,t6,q1,ut,w1,y2,q3]
     ·linarith only[f1,j9,q6,t6,high.eq,w3,m1,ie,j2,lm,q1,ut,w1,y2,q3]
    ·linarith only[q3,t4,w3,j9,high.eq,m1,ie,q6,high.w2,uv,ut,w1,y2,j3,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q6 with q3|⟨q3,q4,j1⟩|q3
   ·linarith only[w3,j9,t6,q3,w6,high.eq,m2,ie,m3,t5,av,ut,w1,y2,q6]
   ·linarith only[t5,j9,w3,av,t6,high.eq,high.w2,m2,t8,w6,t2,m3,q4,y2,q6]
   ·linarith only[q3,q6,w3,lm,high.eq,ie,t4,m1,cm,high.w2,av,ut,w1,y2,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,t6,w3,j9,lm,m2,ie,m3,t5,t2,un,w1,y2,cm]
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
theorem wide71PriceProofP6463x337r1:Rules53 .p 64 ⟨7284744809,3000,-13145795054,2862786722,3876555665,-6739341987,-2124628569,169855725,230870481,120,52013241,200,-1620938111,19207723139,44860150,66241922,220116717⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t5:=h.pay.pos;have t6:=h.q.he.1;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have w4:=h.q.hr;have w7:=h.q.hX;have w9:=h.limit;have m0:=h.cz;have m1:=h.bi;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q9,f3,g2⟩|⟨q2,q9,f3,g2,t0⟩|⟨q2,q9⟩|⟨q2,q9,f3⟩|⟨q2,q9⟩|⟨q2,q9,f3⟩|⟨q2,q9,f3⟩|⟨q2,q9⟩
  ·rcases h.zeros60 with ⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4,j1,j7⟩|⟨q3,q4,j1,j7⟩|⟨q3,q4,j1,j7⟩|⟨q3,q4,j1,j7⟩|⟨q3,q4,j1,j7⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[w0,t8,m1,m3,m0,t5,av,ay,ez,ezr,az,q2,q9,f3,g2,q3,q0]
    ·rcases step53 r (0) with q1|q1
     ·rcases step53 k (-1) with q5|q5
      ·linarith only[w0,t6,t8,w4,m3,m0,t5,yn,ez,ezr,q2,q9,f3,g2,q0,q5]
      ·linarith only[w0,w3,m1,m0,t5,re,un,yn,ezr,q2,q9,f3,g2,q0,q1,q5]
     ·rcases h.uCases with q5|⟨q5,j4,f4,f2,y0⟩
      ·rcases h.vCases with q7|⟨q7,f0,f8,f9,g6,y4⟩
       ·rcases step53 e (0) with q8|q8
        ·linarith only[w0,t9,m1,m3,m0,t5,yn,q2,q9,f3,g2,q0,q1,q5,q7,q8]
        ·linarith only[w0,t8,m1,m0,t5,yn,ez,erz,q2,q9,f3,g2,q0,q1,q5,q8]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
        exfalso;linarith only[q3,g6]
      ·linarith only[w0,t8,m1,m3,m0,t5,ay,ez,ezr,az,q2,q9,f3,g2,q0,q5,f4]
   ·rcases step53 r (0) with q0|q0
    ·rcases step53 k (-1) with q1|q1
     ·linarith only[w0,t6,t8,w4,m3,m0,t5,ut,ay,ez,q2,q9,f3,g2,q3,q4,q1]
     ·linarith only[w0,w3,m1,m0,t5,t2,re,un,yn,ezr,q2,q9,f3,g2,q0,q1]
    ·rcases h.vCases with q1|⟨q1,j2,f5,f1,g0,y1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
      ·linarith only[w0,t7,m1,m0,t5,ut,ay,erz,q2,q9,f3,g2,q3,q4,q0,q1,q5]
      ·rcases step53 e (0) with q7|q7
       ·linarith only[w0,t9,m1,m3,m0,t5,ut,q2,q9,f3,g2,q3,q0,q1,q5,q7]
       ·linarith only[w0,t8,m1,m0,t5,ut,ez,erz,q2,q9,f3,g2,q3,q0,q5,q7]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[w0,w3,m1,m0,t5,t2,yn,q2,q9,f3,g2,q4,q1,j2,y1,ve,vr]
   ·linarith only[w0,m1,m3,m0,t5,ut,yn,ez,erz,kz,q2,q9,f3,g2,q3,q4,j1]
   ·linarith only[w0,t9,m1,m3,m0,t5,ut,yn,ez,erz,q2,q9,f3,g2,q3,q4,j1]
   ·linarith only[w0,t9,m1,m3,m0,t5,ut,yn,ez,erz,q2,q9,f3,g2,q3,q4,j1]
   ·linarith only[w0,m1,m3,m0,t5,ut,ay,ez,erz,q2,q9,f3,g2,q3,q4,j1,j7]
   ·linarith only[w0,t8,m1,m3,m0,ut,ay,ez,erz,q2,q9,f3,g2,q3,q4,j1,j7]
  ·linarith only[w0,m1,m3,t5,t2,re,un,yn,ez,ezr,erz,q2,q9,f3,g2,t0]
  ·rcases h.noGPay with q3|⟨q3,q4⟩|q3
   ·linarith only[w0,w1,w7,t8,t9,m1,m0,t5,um,ut,ay,ez,az,hz.hw,q2,q9,q3]
   ·rcases h.cash67 with q0|⟨q0,j3⟩
    ·exfalso;linarith only[q3,q0]
    ·linarith only[w0,w1,w7,t6,w4,m1,m0,av,yn,ez,ezr,erz,hz.hw,q2,q9,q3,j3]
   ·rcases h.zeros60 with ⟨q0,j3⟩|⟨q0,j3⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5⟩|⟨q0,j3,j8,j5⟩
    ·linarith only[w0,w1,w7,t8,t9,w4,m1,m0,av,yn,ezr,erz,hz.hw,q2,q9,q3,j3]
    ·linarith only[w0,w1,w7,t9,m1,m0,w9,t2,un,uv,ay,ez,ezr,q2,q9,q3,j3]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j2⟩|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[j3,q1]
     ·linarith only[w0,w1,w7,t6,t8,w4,m1,m0,ut,yn,ez,erz,q2,q9,q0,j5,q1]
     ·linarith only[w0,w1,w7,t6,t8,t9,w4,m1,m0,w9,ut,ay,erz,q2,q9,q0,q1]
     ·linarith only[w0,w1,w7,t8,t9,w4,m1,m0,w9,ut,ay,ez,erz,q2,q9,q0,q1]
     ·linarith only[w0,w1,w7,t6,t8,w4,m1,m0,ut,yn,ez,erz,q2,q9,q0,j8,q1]
     ·linarith only[w0,w1,w7,t6,t8,w4,m1,m0,w9,ut,ay,ez,erz,q2,q9,q0,q1]
     ·linarith only[w0,w1,w7,t6,t8,w4,m1,m0,ut,yn,ay,ez,erz,q2,q9,q0,q1]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j2⟩|q1|q1|q1
     ·exfalso;linarith only[q0,q1]
     ·exfalso;linarith only[j3,q1]
     ·linarith only[w0,w1,w7,t8,t9,w4,m1,m0,ut,yn,ez,erz,q2,q9,q0,j5,q1]
     ·linarith only[w0,w1,w7,t6,w4,m1,m0,w9,ut,ay,ez,erz,hz.hw,q2,q9,q0,q1]
     ·linarith only[w0,w1,w7,t8,t9,w4,m1,m0,w9,ut,ay,ez,erz,q2,q9,q0,j2]
     ·linarith only[w0,w1,w7,t8,t9,w4,m1,m0,ut,ay,ez,erz,q2,q9,q0,j5,q1]
     ·linarith only[w0,w1,w7,t8,t9,w4,m1,m0,w9,ut,ay,ez,erz,q2,q9,q0,q1]
     ·linarith only[w0,w1,w7,t8,t9,w4,m1,m0,ut,ay,ez,erz,q2,q9,q0,j5,q1]
    ·linarith only[w0,w1,w7,t8,t9,w4,m1,m0,ut,yn,ez,erz,q2,q9,q0,j8,j5]
    ·rcases h.alignedZero73 q0 j3 with ⟨q1,alignedPay⟩|⟨⟨q1,j2⟩,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩
     ·rcases alignedPay with q5|q5
      ·linarith only[w0,w1,w7,t6,w4,m1,m0,t2,ut,yn,ez,ezr,erz,q2,q9,j5,q5]
      ·linarith only[w0,w1,w7,t6,t8,t9,w4,m1,m0,w9,ut,ay,erz,q2,q9,q0,q5]
     ·rcases alignedPay with q5|⟨q5,j4⟩
      ·linarith only[w0,w1,w7,t9,w4,m1,m0,t2,ut,yn,ez,ezr,erz,q2,q9,j5,q5]
      ·linarith only[w0,w1,w7,t8,t9,w4,m1,m0,w9,ut,ay,ez,erz,q2,q9,q0,q5]
     ·linarith only[w0,w1,w7,t8,t9,w4,m1,m0,ut,ay,ez,erz,q2,q9,q0,j5,q1]
     ·rcases alignedPay with q5|q5
      ·linarith only[w0,w1,w7,t9,w4,m1,m0,t2,ut,yn,ez,ezr,erz,q2,q9,j5,q5]
      ·linarith only[w0,w1,w7,t8,t9,w4,m1,m0,w9,ut,ay,ez,erz,q2,q9,q0,q5]
     ·linarith only[w0,w1,w7,t8,t9,m1,m0,t2,un,ay,ezr,erz,hz.hw,q2,q9,j5,q1]
    ·rcases h.alignedZero73 q0 j3 with ⟨q1,alignedPay⟩|⟨⟨q1,j2⟩,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩
     ·rcases alignedPay with q5|q5
      ·linarith only[w0,w1,w7,t6,w4,m1,m0,t2,un,yn,ez,ezr,q2,q9,j8,j5,q5]
      ·linarith only[w0,w1,w7,t6,t8,w4,m1,m0,w9,ut,ay,ez,erz,q2,q9,q0,q5]
     ·rcases alignedPay with q5|⟨q5,j4⟩
      ·linarith only[w0,w1,w7,t9,w4,m1,m0,ut,yn,ez,ezr,erz,q2,q9,q0,j5,q5]
      ·linarith only[w0,w1,w7,t8,t9,w4,m1,m0,w9,ut,ay,ez,erz,q2,q9,q0,q5]
     ·linarith only[w0,w1,w7,t8,t9,w4,m1,m0,ut,ay,ez,erz,q2,q9,q0,j5,q1]
     ·rcases alignedPay with q5|q5
      ·linarith only[w0,w1,w7,t9,w4,m1,m0,ut,yn,ez,ezr,erz,q2,q9,q0,j5,q5]
      ·linarith only[w0,w1,w7,t8,t9,w4,m1,m0,w9,ut,ay,ez,erz,q2,q9,q0,q5]
     ·linarith only[w0,w1,w7,t8,t9,w4,m1,m0,ut,ay,ezr,erz,q2,q9,q0,j5,q1]
  ·linarith only[w0,w1,w7,t6,m1,t4,yn,ay,rb,ez,ezr,erz,az,hz.hw,q2,q9,f3]
  ·linarith only[w0,w1,w7,t6,m1,m0,t4,yn,ay,rb,ez,ezr,erz,az,hz.hw,q2,q9]
  ·linarith only[w0,w1,w3,m1,m3,m0,t5,ut,uk,yn,ez,kz,kwz,q2,q9,f3]
  ·linarith only[w0,w1,w7,w3,m1,m3,t5,ut,uk,yn,ez,kz,kwz,q2,q9,f3]
  ·rcases splitGap53 h.q.hp (by decide) (15) with q3|q3
   ·exfalso;linarith only[t8,ez,kwz,q2,q3]
   ·rcases h.vCases with q0|⟨q0,j3,j8,j5,g3,g8⟩
    ·rcases h.uCases with q1|⟨q1,j2,f5,f1,g0⟩
     ·rcases splitMultiple53 hb0 (by decide) (-3) with q5|q5
      ·linarith only[w0,w1,w7,t7,t8,m1,m3,m0,t5,t2,yn,ez,kwz,q9,q1,q5]
      ·rcases h.zeros60 with ⟨q7,f0⟩|⟨q7,f0⟩|⟨q7,f0,f8,f9⟩|⟨q7,f0,f8,f9⟩|⟨q7,f0,f8,f9⟩|⟨q7,f0,f8,f9⟩|⟨q7,f0,f8,f9⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
        ·exfalso;linarith only[q1,q7,q8]
        ·rcases step53 w (0) with j0|j0
         ·linarith only[w0,w1,w7,w3,h.q.hK,m1,m0,t5,yn,q9,q3,q0,q1,q5,q8,j0]
         ·rcases step53 e (0) with j6|j6
          ·rcases step53 k (-1) with f6|f6
           ·linarith only[w0,w1,w7,t8,t9,m3,m0,t5,yn,q9,q3,q1,q8,j0,j6,f6]
           ·linarith only[w0,w1,w7,m1,m3,m0,t5,yn,q2,q9,q0,q1,q8,j0,j6,f6]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f6|f6
           ·exfalso;linarith only[t8,ay,ez,az,j0,j6,f6]
           ·linarith only[w0,w1,w7,t7,t8,m1,m3,m0,t5,ez,q2,q9,q1,q8,j0,f6]
       ·rcases step53 w (0) with q8|q8
        ·linarith only[w0,w1,w7,w3,h.q.hK,m1,m0,t5,t2,yn,q9,q3,q0,q1,q5,q8]
        ·rcases step53 k (-1) with j0|j0
         ·linarith only[w0,w1,w7,t8,t9,m3,m0,t5,t2,ay,ez,q9,q3,q1,f0,q8,j0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j6|j6
          ·exfalso;linarith only[ay,f0,q8,j0,j6]
          ·rcases step53 k (0) with f6|f6
           ·rcases step53 e (0) with f7|f7
            ·linarith only[w0,w1,w7,m1,m3,m0,t5,t2,q2,q9,q0,q1,q8,j0,j6,f7]
            ·exfalso;linarith only[t8,h.b0,m3,ez,q8,f6,f7]
           ·linarith only[w0,w1,w7,t7,w3,m1,m0,t5,t2,q2,q9,q0,q1,q8,j6,f6]
       ·linarith only[w0,w1,w7,t7,m1,m3,m0,t2,t4,ay,ez,q2,q9,q0,q1,f0,f8]
       ·linarith only[w0,w1,w7,t7,m1,m3,m0,t2,ay,ez,q2,q9,q0,q1,f0,f8,f9]
       ·linarith only[w0,w1,w7,t7,m1,m3,m0,t2,t4,ay,ez,q2,q9,q0,q1,f0,f8]
       ·linarith only[w0,w1,w7,t7,m1,m3,m0,t2,ay,ez,q2,q9,q0,q1,f0,f8,f9]
       ·linarith only[w0,w1,w7,t7,m1,m3,m0,t2,ay,ez,q2,q9,q0,q1,f0,f8,f9]
     ·rcases h.fix with q5|⟨q5,j4,f4⟩
      ·exfalso;linarith only[j2,q5]
      ·rcases h.cash67 with q7|⟨q7,f0⟩
       ·exfalso;linarith only[j2,q7]
       ·linarith only[w0,w1,w7,t7,m1,m0,uk,ay,ez,q2,q9,q3,q0,q1,j2,f5,f0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases h.neg hz with q1|⟨q1,j2⟩
     ·linarith only[w0,w1,w7,w3,m1,m0,t5,t2,yn,q2,q9,q0,j5,g8,ve,q1]
     ·rcases splitGap53 h.q.hp (by decide) (16) with q5|q5
      ·exfalso;linarith only[q2,q0,ve,j2,q5]
      ·linarith only[w0,w1,w7,t9,m1,m0,t5,t2,yn,kz,q9,q0,g8,ve,q1,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t5:=h.pay.pos;have t7:=h.q.he.2;have t9:=h.q.hv.2;have w7:=h.q.hX;have m0:=h.cz;have m1:=h.bi;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q9⟩|⟨q2,q9,f3⟩|⟨q2,q9,f3⟩|⟨q2,q9⟩
  ·rcases hf with q3|q3
   ·linarith only[h.q.hL,w7,t7,t9,h.q.hK,m1,m3,m0,t5,t2,uv,uk,yn,cm,hg,q9,q3]
   ·linarith only[h.q.hL,w7,t7,h.q.hv.1,t9,h.q.ha,m1,m3,m0,t5,t2,av,yn,cm,hg,q2,q9,q3]
  ·linarith only[h.q.hL,w7,t7,h.q.hi,t9,m1,m3,m0,t5,t2,uv,yn,cm,gr,her,q9,f3]
  ·rcases hf with q3|q3
   ·linarith only[w7,t7,h.q.hv.1,m1,m3,m0,t5,um,ut,av,ay,cm,hg,ie,q2,q9,f3,q3]
   ·rcases h.vCases with q0|⟨q0,j3,j8,j5,g3,g8⟩
    ·linarith only[w7,t7,h.q.ha,m1,m0,t5,ut,av,yn,cm,ef,her,hw,q2,q9,f3,q3,q0]
    ·rcases step53 r (65) with q1|q1
     ·exfalso;linarith only[hg,q2,q3,j3,j5,q1]
     ·rcases h.bucket hg with q5|⟨q5,j4⟩|⟨q5,j4⟩|⟨q5,j4⟩
      ·linarith only[h.q.hc,w7,t7,t9,m1,m3,m0,t5,t2,yn,q2,q9,f3,q0,g8,q1,q5]
      ·linarith only[w7,t7,t9,m1,m3,m0,t5,t2,yn,q2,q9,f3,q3,q0,j3,g8,q5,j4]
      ·linarith only[w7,t7,t9,m1,m3,m0,t5,t2,yn,q2,q9,f3,q3,q0,j3,g8,q5,j4]
      ·linarith only[w7,t7,t9,m1,m3,m0,t5,t2,yn,q2,q9,f3,q3,q0,j3,g8,q5,j4]
  ·linarith only[h.q.hL,w7,t7,h.q.hi,t9,m1,m0,t2,h.pay.floor,uv,av,yn,cm,gr,her,hw,q2,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t5:=h.pay.pos;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have m0:=h.cz;have m1:=h.bi;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[w0,t7,t8,m1,m3,m0,t5,t2,un,av,yn,hg,ie,hk,hL,hX,wax0,wax1,q3]
    ·linarith only[w0,t7,t8,m1,m3,m0,t5,um,ut,av,ay,hg,ie,hk,hL,hX,wax0,wax1,q3]
   ·rcases nu with q3|q3
    ·linarith only[w0,t7,t8,m1,m3,m0,t5,t2,un,av,yn,hg,ie,hk,wax0,wax1,wax2,wax3,q3]
    ·linarith only[w0,t7,t8,m1,m3,m0,t5,um,ut,av,ay,hg,ie,hk,wax0,wax1,wax2,wax3,q3]
   ·rcases nu with q3|q3
    ·linarith only[w0,t7,t8,m1,m3,m0,t5,t2,un,av,yn,hg,ie,hk,wax0,wax1,wax2,wax3,q3]
    ·linarith only[w0,t7,t8,m1,m3,m0,t5,um,ut,av,ay,hg,ie,hk,wax0,wax1,wax2,wax3,q3]
   ·rcases h.vCases with q3|⟨q3,q4,j1,j7,g9,o3⟩
    ·rcases h.uCases with q0|⟨q0,j3,j8,j5,g3⟩
     ·rcases step53 w (1) with q1|q1
      ·linarith only[w0,t7,m1,m3,m0,t5,t2,re,yn,hk,q6,wax0,wax1,wax2,q3,q0,q1]
      ·linarith only[w0,t7,t8,t9,m1,m3,m0,t5,t2,yn,hk,q6,wax0,wax1,wax2,q0,q1]
     ·rcases h.cash67 with q1|⟨q1,j2⟩
      ·exfalso;linarith only[j3,q1]
      ·linarith only[w0,t7,t9,m1,m0,uk,ur,ay,hk,q6,wax0,wax1,wax2,q3,q0,j3,j8,j2]
    ·have vr:=hv q3
     rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
     ·exfalso;linarith only[t7,vr,q0]
     ·linarith only[w0,t7,t9,m1,m3,m0,t5,t2,yn,hs,q6,wax0,wax1,wax2,q3,o3,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[t7,t8,t9,h.q.ha,m1,m3,m0,t5,t2,av,yn,cm,hk,hX,lmu,xmu,q6,y,q3]
   ·linarith only[t7,m1,m3,m0,t5,re,ut,uv,av,ay,cm,ie,hk,rv,lmu,xmu,q6,y,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t5:=h.pay.pos;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w6:=h.q.ha;have w7:=h.q.hX;have m0:=h.cz;have m1:=h.bi;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,j9⟩|⟨q6,j9⟩|⟨q6,j9⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t8,t9,w6,h.b0,m3,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t8,t9,w6,h.b0,m3,hg,hw,high.eq,wax0]
   ·rcases h.uCases with q3|⟨q3,q4,j1,j7,g9⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q0|q0
     ·exfalso;linarith only[t7,t8,t9,w6,h.b0,m3,hg,high.eq,wax0,q0]
     ·exfalso;linarith only[t8,t9,h.b0,m3,ie,hw,wax0,q0]
    ·exfalso;linarith only[t8,t9,h.b0,m3,hg,hw,high.eq,wax0,j1]
   ·linarith only[w0,w1,w7,t7,t8,t9,m1,m3,m0,t5,ut,av,yn,hg,la,high.eq,wax0,wax1]
   ·rcases h.uCases with q3|⟨q3,q4,j1,j7,g9⟩
    ·rcases step53 w (77) with q0|q0
     ·linarith only[w0,t7,t8,t9,m1,m0,t5,t2,yn,hg,la,high.eq,wax0,wax1,wax2,wax3,q3,q0]
     ·linarith only[w0,t7,t8,t9,m1,m3,m0,t5,t2,ay,high.eq,q6,wax0,wax1,wax2,wax3,q3,q0]
    ·linarith only[w0,t7,t8,t9,m1,m3,m0,t5,um,ay,hg,high.eq,wax0,wax1,wax2,wax3,q4,j1]
   ·rcases h.uCases with q3|⟨q3,q4,j1,j7,g9⟩
    ·linarith only[w0,w1,t7,t8,t9,m1,m3,m0,t5,t2,yn,hg,la,high.eq,wax0,wax1,wax2,q3]
    ·linarith only[w0,w1,t7,t8,t9,m1,m3,m0,t5,um,ay,hg,high.eq,wax0,wax1,wax2,q4,j1]
   ·linarith only[w0,w7,t7,t9,m1,m0,t4,ut,uv,av,ay,lm,high.eq,high.w2,q6,wax0,wax1,wax2]
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,q4⟩|⟨q3,q4,j1,j7⟩|⟨q3,q4,j1,j7⟩|⟨q3,q4,j1,j7,g9⟩|⟨q3,q4,j1,j7,g9⟩
     ·rcases h.cash67 with q0|⟨q0,j3⟩
      ·exfalso;linarith only[q3,q0]
      ·linarith only[w0,w1,w7,t7,t9,m1,m0,uv,ay,lm,high.eq,high.w2,high.w5,q6,wax0,wax1,q3,j3]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q0|q0
      ·exfalso;linarith only[t7,t8,t9,w6,hg,lm,q0]
      ·rcases h.vCases with q1|⟨q1,j2,f5,f1,g0,y1⟩
       ·linarith only[w0,w1,w7,t7,t9,m1,m0,ut,yn,high.eq,q6,wax0,wax1,q3,q4,j7,q0,q1]
       ·linarith only[w0,w1,w7,t7,t9,m1,m0,t2,yn,high.eq,high.w2,q6,wax0,wax1,j7,q1,j2,y1]
     ·rcases h.vCases with q0|⟨q0,j3,j8,j5,g3,g8⟩
      ·linarith only[w0,w1,w7,t7,w6,m1,m0,ut,yn,lm,high.eq,q6,wax0,wax1,q3,q4,j7,q0]
      ·exfalso;linarith only[t7,h.q.hi,high.w2,j1,q0,j3]
     ·linarith only[w0,w1,w7,t9,m1,m0,ut,ay,ie,lm,high.eq,q6,wax0,wax1,q3,q4,j1,j7]
     ·linarith only[w0,w1,w7,t9,m1,m0,ut,ay,ie,lm,high.eq,q6,wax0,wax1,q3,q4,j1,j7]
    ·linarith only[w0,w1,w7,t7,t9,m1,m0,t4,ut,uv,av,ay,lm,high.eq,high.w2,q6,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q3|⟨q3,q4,j1,j7,g9,o3⟩
   ·rcases hb2 q6 with q0|⟨q0,j3⟩|q0
    ·linarith only[w1,w7,t7,t8,t9,m1,m3,m0,t5,ut,av,yn,la,high.eq,q6,j9,y,q0]
    ·linarith only[w7,t7,t8,t9,m1,m3,m0,t5,ut,av,yn,la,high.eq,q6,j9,y,q0,j3]
    ·rcases h.mains60 high with ⟨q1,j2⟩|⟨q1,j2,f5,f1⟩|⟨q1,j2,f5,f1⟩|⟨q1,j2,f5,f1,g0⟩|⟨q1,j2,f5,f1,g0⟩
     ·linarith only[w1,w7,t7,t9,m1,m0,t5,av,yn,lm,high.eq,high.w2,q6,j9,y,q3,q0,j2]
     ·linarith only[w1,w7,t7,t8,t9,m1,m0,ut,yn,high.eq,high.w2,q6,j9,y,q0,q1,f5,f1]
     ·linarith only[w1,w7,t7,w6,m1,m0,ut,yn,lm,high.eq,q6,j9,y,q3,q0,q1,j2,f1]
     ·linarith only[w1,w7,t9,m1,m0,ut,ay,ie,lm,high.eq,q6,j9,y,q3,q0,q1,j2,f1]
     ·linarith only[w1,w7,t9,m1,m0,ut,ay,ie,lm,high.eq,q6,j9,y,q3,q0,q1,j2,f1]
   ·rcases hb2 q6 with q0|⟨q0,j3⟩|q0
    ·linarith only[w1,w7,t7,t9,m1,m3,m0,t5,t2,yn,high.eq,q6,j9,y,q3,q4,o3,q0]
    ·linarith only[w7,t7,t9,m1,m3,m0,t5,t2,yn,high.eq,q6,j9,y,q3,q4,o3,q0,j3]
    ·linarith only[w1,w7,t7,t9,m1,m0,t2,t4,yn,high.eq,high.w2,q6,j9,y,q3,q4,o3,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q6 with q3|⟨q3,q4,j1⟩|q3
   ·linarith only[w1,w7,t7,t8,t9,m1,m3,m0,t5,ut,av,yn,la,high.eq,q6,j9,y,q3]
   ·rcases h.uCases with q0|⟨q0,j3,j8,j5,g3⟩
    ·rcases h.mains60 high with ⟨q1,j2⟩|⟨q1,j2,f5,f1⟩|⟨q1,j2,f5,f1⟩|⟨q1,j2,f5,f1,g0⟩|⟨q1,j2,f5,f1,g0⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
      ·exfalso;linarith only[q0,q1,q5]
      ·rcases splitGap53 h.q.hp (by decide) (63) with q7|q7
       ·exfalso;linarith only[t7,t8,t9,w6,lm,q6,q7]
       ·rcases h.vCases with q8|⟨q8,g1,y3,o1,y8,o9⟩
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
         ·linarith only[m1,m3,m0,t5,ay,ie,high.eq,q6,j9,y,q3,q4,j1,q0,q5,q7,q8,j0]
         ·rcases step53 w (257) with j6|j6
          ·linarith only[t7,m1,m3,m0,t5,q6,j9,y,q3,q4,j1,q0,q5,q7,q8,j0,j6]
          ·linarith only[t7,t8,t9,m1,m3,m0,t5,ay,high.eq,q6,j9,y,q3,q4,j1,q0,q5,j6]
        ·exfalso;linarith only[q1,y8]
     ·rcases splitGap53 h.q.hp (by decide) (63) with q5|q5
      ·exfalso;linarith only[t7,t8,t9,w6,lm,q6,q5]
      ·rcases h.vCases with q7|⟨q7,f0,f8,f9,g6,y4⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
        ·linarith only[m1,m3,m0,t5,t2,ay,high.eq,q6,j9,y,q3,q4,j1,q0,j2,q5,q7,q8]
        ·linarith only[t9,m1,m0,t5,t2,high.eq,q6,j9,y,q3,q4,j1,q0,j2,f5,q5,q7,q8]
       ·rcases splitGap53 h.q.hp (by decide) (64) with q8|q8
        ·exfalso;linarith only[t7,t9,high.eq,high.w2,q6,q7,f0,q8]
        ·linarith only[h.q.hi,m1,m0,t2,yn,ie,high.eq,q6,j9,y,q3,q4,j1,q0,f1,q7,f0,q8]
     ·rcases h.vCases with q5|⟨q5,j4,f4,f2,y0,y5⟩
      ·rcases step53 b (0) with q7|q7
       ·linarith only[t7,w6,m0,t5,t2,yn,lm,la,high.eq,q6,j9,y,q3,q4,j1,q0,q5,q7]
       ·exfalso;linarith only[t7,m1,j2,q5,q7]
      ·exfalso;linarith only[t7,h.q.hi,high.w2,f5,q5,j4]
     ·linarith only[t8,t9,m3,m0,t5,t2,ay,ie,lm,high.eq,q6,j9,y,q3,q4,j1,q0,j2]
     ·linarith only[t8,t9,m3,m0,t5,t2,ay,ie,lm,high.eq,q6,j9,y,q3,q4,j1,q0,j2]
    ·rcases h.cash67 with q1|⟨q1,j2⟩
     ·exfalso;linarith only[j3,q1]
     ·rcases step53 r (129) with q5|q5
      ·exfalso;linarith only[t8,t9,ie,lm,q6,j8,q5]
      ·linarith only[t7,t9,m1,m3,m0,um,uv,ay,high.eq,q6,j9,y,q3,q4,j1,j3,j2,q5]
   ·linarith only[w1,w7,t7,t9,m1,m0,t4,ut,uv,av,ay,lm,high.eq,high.w2,q6,j9,y,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w1,w7,t7,t9,m1,m3,m0,t5,ut,av,yn,lm,la,high.eq,high.w2,q6,j9,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

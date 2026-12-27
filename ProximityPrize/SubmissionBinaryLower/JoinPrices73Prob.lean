import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.ZeroJoin73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section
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
theorem payCase72x64x231probe1r0:MixRules62 .psi 64 ⟨3299047682,3030218415,-3384603126,652600109,2108349392,-2760949100,-509152699,0,63961279,120,61693688,124215651,-1104029640,10,103224639,0,38620958⟩ 57257110:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w7:=h.q.hr;have m1:=h.limit;have m2:=h.cz;have m3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,j1,g1,y6⟩|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
  ·have mixZ:=rootZero73 (by decide) q2 mix (by decide)
   obtain ⟨q1,q5,j3,j5⟩:=mixZ
   linarith only[w3,w6,h.q.hs,m3,m2,t7,t4,un,ue,ezr,erz,q2,j1,y6,j5]
  ·have mixZ:=rootOne73 (by decide) q2 mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨q1,q5⟩:=mixZ
   rcases h.fix with q0|⟨q0,q4,j6⟩
   ·rcases h.noGPay with q3|⟨q3,q7⟩|q3
    ·linarith only[w3,w4,t8,w0,w1,m3,m2,t7,ut,erz,az,q2,j1,q5,q0,q3]
    ·exfalso;linarith only[q0,q3]
    ·rcases h.zeros60 with ⟨q6,j2⟩|⟨q6,j2⟩|⟨q6,j2,j8,f0⟩|⟨q6,j2,j8,f0⟩|⟨q6,j2,j8,f0⟩|⟨q6,j2,j8,f0⟩|⟨q6,j2,j8,f0⟩
     ·exfalso;linarith only[q0,q6]
     ·linarith only[w3,w4,t9,w6,m3,m2,m1,t4,un,ez,ezr,q2,j1,q5,q3,j2]
     ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
      ·exfalso;linarith only[q0,q8]
      ·exfalso;linarith only[j2,q8]
      ·linarith only[w3,w4,t8,w0,w7,m3,m2,ut,erz,q2,j1,q5,q0,j8,f0,q8]
      ·linarith only[w3,w4,t8,w0,w7,m3,m2,m1,ut,ez,erz,q2,j1,q5,q0,q8]
      ·linarith only[w3,w4,w0,w7,m3,m2,m1,t4,ut,ezr,erz,q2,j1,q5,q8,f2]
      ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,ut,erz,q2,j1,q5,q0,j8,q8]
      ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,j1,q5,q0,q8]
      ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,j1,q5,q0,q8]
     ·rcases h.zero66 with q8|q8|q8|q8
      ·exfalso;linarith only[q0,q8]
      ·exfalso;linarith only[j2,q8]
      ·rcases h.alignedZero73 q6 j2 with ⟨q9,alignedPay⟩|⟨⟨q9,f5⟩,alignedPay⟩|⟨q9,alignedPay⟩|⟨q9,alignedPay⟩|⟨q9,alignedPay⟩
       ·rcases alignedPay with j4|j4
        ·linarith only[w3,w4,t8,w7,m3,m2,ut,erz,hz.hw,q2,j1,q5,q0,f0,q9,j4]
        ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,j1,q5,q0,j4]
       ·rcases alignedPay with j4|⟨j4,g6⟩
        ·linarith only[w3,w4,w0,w7,m3,m2,ut,erz,q2,j1,q5,q0,f0,q8,f5,j4]
        ·linarith only[w3,w4,w1,w7,m3,m2,m1,ut,erz,q2,j1,q5,q0,q8,j4,g6]
       ·linarith only[w3,w4,w0,w1,w7,m3,m2,ut,erz,q2,j1,q5,q0,f0,q8,q9]
       ·rcases alignedPay with j4|j4
        ·linarith only[w3,w4,w7,m3,m2,ut,ezr,erz,q2,j1,q5,q0,f0,q8,q9,j4]
        ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,j1,q5,q0,j4]
       ·rcases alignedPay with j4|j4
        ·linarith only[w3,w4,w0,w7,m3,m2,ut,erz,q2,j1,q5,q0,f0,q8,q9,j4]
        ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,j1,q5,q0,j4]
      ·rcases h.zero67 with q9|q9|q9|⟨q9,f5⟩|q9|q9|q9
       ·exfalso;linarith only[q0,q9]
       ·exfalso;linarith only[j2,q9]
       ·linarith only[w3,w4,t8,w0,w7,m3,m2,ut,erz,q2,j1,q5,q0,f0,q8,q9]
       ·linarith only[w3,w4,t8,w0,m3,m2,t4,un,ezr,erz,q2,j1,q5,f0,q8,f5]
       ·linarith only[w3,w4,w0,m3,m2,t4,un,ezr,erz,hz.hw,q2,j1,q5,f0,q8,q9]
       ·linarith only[w3,w4,t8,w0,m3,m2,t4,un,ezr,erz,q2,j1,q5,f0,q8,q9]
       ·linarith only[w3,w4,t8,w0,w7,m3,m2,ut,erz,q2,j1,q5,q0,j8,q8,q9]
     ·linarith only[w3,w4,w0,w7,m3,m2,re,ut,ez,erz,q2,j1,q5,q0,j8,f0]
     ·rcases h.neg hz with q8|⟨q8,f2⟩
      ·rcases h.vCases with q9|⟨q9,f5,y0,y1,o2,o0⟩
       ·rcases h.alignedZero73 q6 j2 with ⟨j4,alignedPay⟩|⟨⟨j4,g6⟩,alignedPay⟩|⟨j4,alignedPay⟩|⟨j4,alignedPay⟩|⟨j4,alignedPay⟩
        ·rcases alignedPay with f3|f3
         ·linarith only[w3,w4,t8,w0,w7,m3,m2,ut,erz,q2,j1,q5,q0,f0,j4,f3]
         ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,j1,q5,q0,f3]
        ·rcases alignedPay with f3|⟨f3,y4⟩
         ·linarith only[w3,w4,w0,w7,m3,m2,re,ut,erz,q2,j1,q5,q0,j4,g6,f3]
         ·linarith only[w3,w4,w0,w7,m3,m2,m1,ut,ez,erz,q2,j1,q5,q0,f3,y4]
        ·linarith only[w3,w4,w7,m3,m2,ut,ez,erz,hz.hw,q2,j1,q5,q0,f0,q9,j4]
        ·rcases alignedPay with f3|f3
         ·linarith only[w3,w4,w7,m3,m2,re,ut,erz,q2,j1,q5,q0,f0,q9,j4,f3]
         ·linarith only[w3,w4,w7,m3,m2,m1,ut,ez,erz,hz.hw,q2,j1,q5,q0,q9,f3]
        ·rcases alignedPay with f3|f3
         ·linarith only[w3,w4,w0,w7,m3,m2,re,ut,erz,q2,j1,q5,q0,f0,j4,f3]
         ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,j1,q5,q0,f3]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q9
        linarith only[w3,w4,w6,m3,m2,t4,j1,q1,q5,f0,q8,q9,f5,o0,ve,vr]
      ·rcases h.zero67 with q9|q9|q9|⟨q9,f5⟩|q9|q9|q9
       ·exfalso;linarith only[q0,q9]
       ·exfalso;linarith only[j2,q9]
       ·linarith only[w3,w4,t8,w6,w7,m3,m2,m1,t4,un,ezr,q2,j1,q5,q8,q9]
       ·linarith only[w3,w4,w6,w7,m3,m2,m1,t4,un,ue,ezr,q2,j1,q5,q8,f5]
       ·linarith only[w3,w4,t8,w6,w7,m3,m2,t4,un,av,ezr,q2,j1,q5,q8,q9]
       ·linarith only[w3,w4,t8,w6,m3,m2,m1,t4,un,ue,ezr,q2,j1,q5,q8,q9]
       ·linarith only[w3,w4,w6,w7,m3,m2,m1,t4,un,ue,ezr,q2,j1,q5,q8,q9]
     ·rcases h.alignedZero73 q6 j2 with ⟨q8,alignedPay⟩|⟨⟨q8,f2⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
      ·rcases alignedPay with q9|q9
       ·linarith only[w3,w4,t8,w0,w7,m3,m2,ut,erz,q2,j1,q5,q0,f0,q8,q9]
       ·linarith only[w3,w4,t8,w0,w7,m3,m2,m1,ut,ez,erz,q2,j1,q5,q0,q9]
      ·rcases alignedPay with q9|⟨q9,f5⟩
       ·linarith only[w3,w4,w0,w7,m3,m2,re,ut,erz,q2,j1,q5,q0,f0,f2,q9]
       ·linarith only[w3,w4,w0,w7,m3,m2,m1,ut,ez,erz,q2,j1,q5,q0,q9,f5]
      ·linarith only[w3,w4,t8,w0,w7,m3,m2,ut,ez,erz,q2,j1,q5,q0,f0,q8]
      ·rcases alignedPay with q9|q9
       ·linarith only[w3,w4,w7,m3,m2,re,ut,ezr,erz,q2,j1,q5,q0,f0,q8,q9]
       ·linarith only[w3,w4,t8,w0,w7,m3,m2,m1,ut,ez,erz,q2,j1,q5,q0,q9]
      ·rcases alignedPay with q9|q9
       ·linarith only[w3,w4,w0,w7,m3,m2,re,ut,erz,q2,j1,q5,q0,f0,q8,q9]
       ·linarith only[w3,w4,t8,w0,w7,m3,m2,m1,ut,ez,erz,q2,j1,q5,q0,q9]
   ·rcases h.cash67 with q3|⟨q3,q7⟩
    ·exfalso;linarith only[q0,q3]
    ·linarith only[w3,w4,t8,w0,w7,h.q.ha,m3,m2,t6,ur,ezr,erz,q2,j1,q5,q7]
  ·rcases h.fix with q1|⟨q1,q5,j3⟩
   ·have mixZ:=pickZero73_2 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q4⟩
    ·rcases h.zeros60 with ⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩
     ·exfalso;linarith only[q1,q3]
     ·linarith only[w3,w4,w1,m3,m2,m1,ut,uv,rb,ez,ezr,q2,j1,q1,q4,q7]
     ·linarith only[w3,w4,t8,w0,w1,m3,m2,m1,ut,ezr,erz,q2,j1,q1,q4,f1]
     ·linarith only[w3,w4,t9,w6,w0,m3,m2,m1,t4,un,ezr,erz,q2,j1,q4,f1]
     ·linarith only[w3,w4,w0,w7,m3,m2,ut,ez,ezr,erz,q2,j1,q1,q4,j7,f1]
     ·linarith only[w3,w4,t9,w6,m3,m2,m1,t4,un,rb,ez,ezr,q2,j1,q4,f1]
     ·linarith only[w3,w4,t9,w6,m3,m2,m1,t4,un,rb,ez,ezr,q2,j1,q4,f1]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·exfalso;linarith only[q1,q0]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,t8,w0,w7,h.q.ha,m3,m2,t6,ur,ezr,erz,q2,j1,q4,q7]
  ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
   ·exfalso;linarith only[t8,w0,w1,h.b0,h.so,az,hz.hw,q2,q1]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·exfalso;linarith only[q1,q0]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,w0,w7,m3,m2,t6,ur,ezr,erz,az,hz.hw,q2,j1,q4,q7]
   ·have mixZ:=pickZero73_3 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q4⟩
    ·linarith only[w3,w4,w0,m3,m2,t4,re,av,ez,ezr,erz,hz.hw,q2,j1,q1,q4]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q1,q5,j3⟩|⟨q1,q5,j3⟩|⟨q1,q5⟩
   ·linarith only[w3,w4,w6,m3,m2,t7,ut,uv,uk,ez,kz,kwz,q2,j1,j3]
   ·linarith only[w3,w4,w6,m3,t7,ut,uv,uk,ez,kz,kwz,q2,j1,q5,j3]
   ·linarith only[w3,w4,w6,m3,m2,t7,ut,uv,uk,ez,kz,kwz,j1,q1,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t6:=h.pay.floor;have t7:=h.pay.pos;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w4:=h.q.hL;have w6:=h.q.hi;have w8:=h.q.ha;have m2:=h.cz;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1,g1⟩|⟨q2,j1,g1⟩|⟨q2,j1⟩
  ·rcases hf with q1|q1
   ·obtain ⟨q0,q4⟩:=jointFarLeft73 mix q2
    linarith only[w4,t9,w6,w1,h.q.hK,h.bi,m2,t7,t4,t6,av,uk,cm,hg,j1,q1,q4]
   ·obtain ⟨q0,q4⟩:=jointFarLeft73 mix q2
    linarith only[w4,t9,w6,w0,w8,m4,m5,m2,t7,t4,av,cm,hg,q2,j1,q1,q4]
  ·rcases h.far1 hg more q2 with q1|q1
   ·obtain ⟨q0,q4,j6⟩:=jointFarOne73 mix q2 (by decide)
    rcases hf with q3|q3
    ·linarith only[w4,t9,w6,w1,m4,m5,m2,t7,ut,uv,cm,hg,q2,j1,j6,q3]
    ·linarith only[w4,t9,w6,w0,w8,m4,m5,m2,t7,t4,av,cm,hg,q2,j1,j6,q3]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q3|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,t9,w6,w1,m4,m5,m2,t7,ut,uv,q2,j1,q1,q0,q7,j8]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,t9,w6,w1,m4,m5,m2,t7,ut,uv,q2,j1,q0,q3,q7,j8]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,t9,w6,w1,m4,m5,m2,t7,ut,uv,q2,j1,q0,q3,q7,j8]
    ·rcases h.bucket hg with q3|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,t9,w6,w0,w8,m4,m5,m2,t7,t4,av,q2,j1,q1,q0,q7,j8]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,t9,w6,w0,w8,m4,m5,m2,t7,t4,av,q2,j1,q0,q3,q7,j8]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,t9,w6,w0,w8,m4,m5,m2,t7,t4,av,q2,j1,q0,q3,q7,j8]
  ·rcases id hp with q1|⟨q1,q5⟩|q1
   ·exfalso;linarith only[q2,q1]
   ·rcases jointFarTwo73 mix q2 hp (by decide) with ⟨q0,q4,j6⟩|⟨q0,q4⟩
    ·linarith only[t9,w6,w1,m4,m5,m2,t7,ut,uv,cm,gr,her,q2,g1,q5,j6]
    ·exfalso;linarith only[q1,q0]
   ·rcases jointFarTwo73 mix q2 hp (by decide) with ⟨q0,q4,j6⟩|⟨q0,q4⟩
    ·exfalso;linarith only[q1,q0]
    ·linarith only[w4,t9,w6,w1,h.bi,m2,t6,ut,uv,av,cm,gr,her,hw,g1,q1,q4]
  ·obtain ⟨q1,q5⟩:=jointFarRest73 mix q2 (by decide) (by decide)
   linarith only[w4,t9,w6,w1,h.bi,m2,t6,ut,uv,av,cm,gr,her,hw,q2,g1,q5]
  ·obtain ⟨q1,q5⟩:=jointFarRest73 mix q2 (by decide) (by decide)
   linarith only[w4,t9,w6,w1,h.bi,m2,t6,ut,uv,av,cm,gr,her,hw,q2,j1,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w3:=h.q.hc;have w6:=h.q.hi;have w8:=h.q.ha;have m2:=h.cz;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) j0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q3,q7⟩:=mixCell
     linarith only[w3,t9,w6,w0,w8,m4,m5,m2,t7,t4,av,hg,hs,hL,wax1,q1,q3,q7]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      obtain ⟨q6,j2⟩:=mixCell
      linarith only[w3,t9,w6,m4,m5,m2,t7,t4,un,uv,hg,hs,hL,wax1,q1,q6,j2]
     ·have q3:=q1
      obtain ⟨q6,j2⟩:=mixCell
      exfalso;linarith only[hg,q4,q6]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q3,q7,j7,f1⟩:=mixCell
     linarith only[w3,t9,w6,w0,w8,m4,m5,m2,t7,t4,av,hg,hs,wax1,wax3,q1,q3,f1]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      obtain ⟨q6,j2,j8,f0⟩:=mixCell
      linarith only[w3,t9,w6,m4,m5,m2,t7,t4,un,uv,hg,hs,wax1,wax3,q1,q6,f0]
     ·have q3:=q1
      obtain ⟨q6,j2,j8,f0⟩:=mixCell
      exfalso;linarith only[hg,q4,q6]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q3,q7,j7,f1⟩:=mixCell
     linarith only[w3,t9,w6,w0,w8,m4,m5,m2,t7,t4,av,hg,hs,wax1,wax3,q1,q3,f1]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      obtain ⟨q6,j2,j8,f0⟩:=mixCell
      linarith only[w3,t9,w6,m4,m5,m2,t7,t4,un,uv,hs,j0,wax1,wax3,q1,q0,f0]
     ·have q3:=q1
      obtain ⟨q6,j2,j8,f0⟩:=mixCell
      exfalso;linarith only[hg,q4,q6]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q3,q7,j7⟩:=mixCell
     linarith only[w3,t9,w6,m4,m5,m2,t7,t4,un,av,ue,hs,rv,lmu,j0,wax2,q1,j7]
    ·have q0:=q1
     obtain ⟨q3,q7,j7⟩:=mixCell
     rcases h.vCases with q6|⟨q6,j2,j8,f0,g9,g8⟩
     ·rcases step53 w (0) with q8|q8
      ·linarith only[w3,w6,h.bi,m2,t7,t4,re,uk,ue,hk,j0,wax0,wax2,j7,q6,q8]
      ·rcases h.uCases with q9|⟨q9,f5,y0,y1,o2⟩
       ·rcases step53 i (0) with j4|j4
        ·linarith only[w3,t9,w0,m4,m5,m2,t7,t4,hs,j0,wax0,wax2,j7,q8,q9,j4]
        ·linarith only[w3,t9,m4,m5,m2,t7,t4,re,hs,j0,wax0,wax2,j7,q6,q9,j4]
       ·linarith only[w3,t9,w6,h.bi,m2,t7,uk,ur,hk,j0,wax0,wax2,j7,q6,q9,f5]
     ·have vr:=hv q6
      rcases nearDiv53 nuq with q8|⟨q8,f2⟩
      ·linarith only[w3,t9,w6,m4,m5,m2,t7,t4,hs,j0,wax0,wax2,q1,j7,q6,g8,q8]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q9|q9
       ·exfalso;linarith only[t9,vr,q9]
       ·linarith only[w3,t9,w6,m4,m5,m2,t7,t4,hs,j0,wax0,wax2,j7,q6,g8,q9]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith only[t9,w6,w0,w8,m4,m5,m2,t7,t4,av,cm,hs,hL,lmu2,j0,y2,y,q1,q0]
    ·linarith only[t9,w6,w8,m4,m5,m2,t7,t4,un,av,ue,cm,hs,lmu2,j0,y2,y,q1,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
    ·rcases nu with q3|q3
     ·linarith only[t9,w6,w8,m4,m5,m2,t7,t4,un,av,cm,hs,lmu,j0,y2,y,q1,q0,q3]
     ·linarith only[t9,w6,h.q.hv.2,m4,m5,m2,t7,t4,uv,cm,hs,lmu2,j0,y2,y,q1,q0,q3]
    ·rcases nu with q3|q3
     ·linarith only[t9,w6,w0,m4,m5,m2,t7,t4,un,av,ue,cm,hs,lmu,j0,y2,y,q4,q3]
     ·linarith only[t9,w6,m4,m5,m2,t7,ut,uv,ue,cm,hs,rv,j0,y2,y,q0,q4,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t6:=h.pay.floor;have t7:=h.pay.pos;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w8:=h.q.ha;have m2:=h.cz;have m3:=h.bi;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f4⟩|⟨j0,f4⟩|⟨j0,f4⟩
  ·have paired:=mainBands73 (by decide) (one j0) (mainY j0) (mainY j0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[w0,w1,w8,m4,m5,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[w0,w1,w8,m4,m5,hg,hw,high.eq,wax0]
   ·obtain ⟨q1,q5,j3⟩:=mixCell
    linarith only[w3,t9,w0,m4,m5,m2,t7,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2,j3]
   ·obtain ⟨q1,q5⟩:=mixCell
    rcases h.uCases with q0|⟨q0,q4,j6,j9,g3⟩
    ·rcases splitGap53 h.q.hp (by decide) (28) with q3|q3
     ·linarith only[w3,w4,t9,w8,m4,m2,t7,t4,av,hg,la,high.eq,wax0,wax1,q5,q0,q3]
     ·linarith only[w3,w4,t9,w6,m4,m5,m2,t7,t4,un,av,hg,high.eq,wax0,wax1,q5,q3]
    ·linarith only[w3,w4,t9,w6,m4,m5,m2,t7,um,uv,hg,high.eq,wax0,wax1,q5,q4,j6]
   ·obtain ⟨q1,q5,j3,j5⟩:=mixCell
    linarith only[w3,t9,w6,w0,m4,m5,m2,t7,ut,av,hg,la,high.eq,wax0,wax1,wax3,j5]
   ·obtain ⟨q1,q5,j3⟩:=mixCell
    rcases h.uCases with q0|⟨q0,q4,j6,j9,g3⟩
    ·linarith only[w3,w4,t9,w6,w8,m4,m2,t7,t4,av,hg,la,high.eq,wax0,wax2,j3,q0]
    ·linarith only[w3,w4,t9,w6,m4,m5,m2,t7,um,uv,hg,high.eq,wax0,wax2,j3,q4,j6]
   ·obtain ⟨q1,q5,j3,_⟩:=mixCell
    rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9,g3⟩|⟨q0,q4,j6,j9,g3⟩
    ·rcases h.cash67 with q3|⟨q3,q7⟩
     ·exfalso;linarith only[q0,q3]
     ·linarith only[w3,t9,w6,m3,m2,t6,uv,av,lm,high.eq,high.w2,j0,wax0,wax1,wax2,j3,q7]
    ·rcases splitGap53 h.q.hp (by decide) (20) with q3|q3
     ·exfalso;linarith only[t9,w0,w1,w8,hg,lm,q3]
     ·rcases h.vCases with q6|⟨q6,j2,j8,f0,g9,g8⟩
      ·rcases step53 a (0) with q8|q8
       ·rcases step53 k (53) with q9|q9
        ·rcases step53 r (42) with j4|j4
         ·exfalso;linarith only[w8,hg,high.eq,q4,q3,j4]
         ·exfalso;linarith only[high.eq,j0,wax0,q8,q9,j4]
        ·linarith only[w3,t9,w6,w8,m3,m2,ut,high.eq,j0,wax0,wax1,wax2,j3,q0,j9,q6,q9]
       ·rcases step53 p (158) with q9|q9
        ·linarith only[w3,t9,w0,w1,m3,m2,ut,high.eq,j0,wax0,wax1,wax2,j3,q0,q4,j9,q9]
        ·rcases step53 b (0) with j4|j4
         ·linarith only[w3,m2,ut,high.eq,j0,wax0,wax1,wax2,j3,q0,q4,j6,j9,q6,q8,q9,j4]
         ·linarith only[w3,t9,m3,m2,ut,high.eq,j0,wax0,wax1,wax2,j3,q0,q4,q3,q6,q9,j4]
      ·linarith only[w3,t9,w6,m3,m2,t4,high.eq,high.w2,j0,wax0,wax1,wax2,j3,j9,q6,j2,g8]
    ·rcases h.vCases with q3|⟨q3,q7,j7,f1,g5,g2⟩
     ·rcases step53 b (0) with q6|q6
      ·rcases step53 i (0) with q8|q8
       ·rcases step53 k (53) with q9|q9
        ·exfalso;linarith only[lm,high.eq,j0,wax0,q4,q3,q8,q9]
        ·linarith only[w3,t9,w6,w8,m2,ut,high.eq,j0,wax0,wax1,wax2,j3,q0,j9,q3,q6,q9]
       ·exfalso;linarith only[t9,q4,q3,q8]
      ·exfalso;linarith only[t9,m3,q4,q3,q6]
     ·exfalso;linarith only[t9,w6,high.w2,j6,q3,q7]
    ·linarith only[w3,w0,w1,m3,m2,ut,ie,lm,high.eq,j0,wax0,wax1,wax2,j3,q0,q4,j9]
    ·linarith only[w3,w0,w1,m3,m2,ut,ie,lm,high.eq,j0,wax0,wax1,wax2,j3,q0,q4,j9]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5,f9⟩|⟨q1,q5,j3,j5,f9⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q3,q7⟩:=mixCell
       linarith only[w3,w4,t9,w6,m3,m2,t6,uv,av,lm,high.eq,high.w2,j0,wax0,y7,q4,q7]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,t9,w0,w1,m3,m2,ut,high.eq,high.w2,j0,wax0,y7,q1,j3,j5,q4]
     ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
      ·obtain ⟨q3,q7⟩:=mixCell
       linarith only[w3,w4,t9,w8,m3,m2,ut,lm,high.eq,j0,wax0,y7,q1,q5,j5,q0,q7]
      ·exfalso;linarith only[t9,w6,high.w2,j3,q0,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,t9,w0,m3,m2,ut,ie,lm,high.eq,j0,wax0,y7,q1,q5,j5,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,w0,w1,m3,m2,ut,ie,lm,high.eq,j0,wax0,y7,q1,q5,j5,q4]
    ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5,f9⟩|⟨q1,q5,j3,j5,f9⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q3,q7⟩:=mixCell
       linarith only[w3,w4,t9,w6,m3,m2,t6,uv,av,lm,high.eq,high.w2,j0,wax1,ge8,q4,q7]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,t9,w0,w1,m3,m2,ut,high.eq,high.w2,j0,wax1,ge8,q1,j3,j5,q4]
     ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
      ·obtain ⟨q3,q7⟩:=mixCell
       linarith only[w3,w4,t9,w8,m3,m2,ut,lm,high.eq,j0,wax1,ge8,q1,q5,j5,q0,q7]
      ·exfalso;linarith only[t9,w6,high.w2,j3,q0,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,t9,w0,m3,m2,ut,ie,lm,high.eq,j0,wax1,ge8,q1,q5,j5,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,t9,w0,m3,m2,ut,ie,lm,high.eq,j0,wax1,ge8,q1,q5,j5,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with q1|⟨q1,q5,j3,j5,f9,o3⟩
   ·rcases hb2 j0 with q0|⟨q0,q4⟩|q0
    ·linarith only[w4,t9,w6,w0,m4,m5,m2,t7,ut,av,la,high.eq,j0,f4,y,y2,q0]
    ·linarith only[t9,w6,w0,m4,m5,m2,t7,ut,av,la,high.eq,j0,f4,y,y2,q0,q4]
    ·rcases h.mains60 high with ⟨q3,q7⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1,g5⟩|⟨q3,q7,j7,f1,g5⟩
     ·rcases h.cash67 with q6|⟨q6,j2⟩
      ·exfalso;linarith only[q3,q6]
      ·linarith only[w4,t9,w8,m3,m2,t7,t6,av,lm,high.eq,j0,f4,y,y2,q1,q0,j2]
     ·rcases step53 p (53) with q6|q6
      ·linarith only[w4,w0,w1,m3,m2,ut,high.eq,j0,f4,y,y2,q0,q3,q7,j7,f1,q6]
      ·rcases step53 b (0) with q8|q8
       ·linarith only[w4,w8,m2,ut,lm,high.eq,j0,f4,y,y2,q1,q0,q3,j7,f1,q6,q8]
       ·linarith only[w4,t9,w8,m3,m2,ut,high.eq,j0,f4,y,y2,q1,q0,q3,q7,q6,q8]
     ·linarith only[w4,t9,w8,m3,m2,ut,lm,high.eq,j0,f4,y,y2,q1,q0,q3,q7,f1]
     ·linarith only[w4,w0,w1,m3,m2,ut,ie,lm,high.eq,j0,f4,y,y2,q0,q3,q7,f1]
     ·linarith only[w4,w0,w1,m3,m2,ut,ie,lm,high.eq,j0,f4,y,y2,q0,q3,q7,f1]
   ·rcases hb2 j0 with q0|⟨q0,q4⟩|q0
    ·linarith only[w4,t9,w6,m4,m5,m2,t7,t4,high.eq,j0,f4,y,y2,q1,q5,o3,q0]
    ·linarith only[t9,w6,m4,m5,m2,t7,t4,high.eq,j0,f4,y,y2,q1,q5,o3,q0,q4]
    ·rcases h.mains60 high with ⟨q3,q7⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1,g5⟩|⟨q3,q7,j7,f1,g5⟩
     ·exfalso;linarith only[f9,q3]
     ·linarith only[w4,t9,w6,m3,m2,t4,high.eq,high.w2,j0,f4,y,y2,q1,q5,o3,q0,f1]
     ·exfalso;linarith only[t9,w6,high.w2,q1,q5,j7]
     ·exfalso;linarith only[ie,high.w2,q1,q5,q7]
     ·exfalso;linarith only[ie,high.w2,q1,q5,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j0 with q1|⟨q1,q5,j3⟩|q1
   ·linarith only[w4,t9,w6,w0,m4,m5,m2,t7,ut,av,la,high.eq,j0,f4,y,y2,q1]
   ·linarith only[t9,w6,m4,m5,m2,t7,ut,av,lm,la,high.eq,j0,f4,y,y2,q1,q5]
   ·linarith only[w4,t9,w0,w1,m3,m2,t4,t6,av,lm,high.eq,high.w2,j0,f4,y,y2,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[w4,t9,w6,m4,m5,m2,t7,ut,av,lm,la,high.eq,high.w2,j0,f4,y,y2]
theorem payCase72x64x316probe1r0:MixRules62 .psi 64 ⟨39714910632,36873116209,-39999997000,8284590393,24361047236,-32645637229,-6139042981,0,666541294,120,724176780,1538013656,-12866292612,10,1227671252,0,0⟩ 1325934634:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w7:=h.q.hr;have m1:=h.limit;have m2:=h.cz;have m3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,j1,g1,y6⟩|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
  ·have mixZ:=rootZero73 (by decide) q2 mix (by decide)
   obtain ⟨q1,q5,j3,j5⟩:=mixZ
   linarith only[w3,w6,h.q.hs,m3,m2,t7,t4,un,ue,ezr,erz,q2,j1,j5]
  ·have mixZ:=rootOne73 (by decide) q2 mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨q1,q5⟩:=mixZ
   rcases h.fix with q0|⟨q0,q4,j6⟩
   ·rcases h.noGPay with q3|⟨q3,q7⟩|q3
    ·linarith only[w3,w4,t8,w0,w1,m3,m2,t7,ut,erz,az,q2,q5,q0,q3]
    ·exfalso;linarith only[q0,q3]
    ·rcases h.zeros60 with ⟨q6,j2⟩|⟨q6,j2⟩|⟨q6,j2,j8,f0⟩|⟨q6,j2,j8,f0⟩|⟨q6,j2,j8,f0⟩|⟨q6,j2,j8,f0⟩|⟨q6,j2,j8,f0⟩
     ·exfalso;linarith only[q0,q6]
     ·linarith only[w3,w4,t9,w6,m3,m2,m1,t4,un,ez,ezr,q2,q5,q3,j2]
     ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
      ·exfalso;linarith only[q0,q8]
      ·exfalso;linarith only[j2,q8]
      ·linarith only[w3,w4,t8,w6,w0,w7,m3,m2,ut,erz,q2,q5,q0,f0,q8]
      ·linarith only[w3,w4,t8,w0,w7,m3,m2,m1,ut,ez,erz,q2,q5,q0,q8]
      ·linarith only[w3,w4,w0,w7,m3,m2,m1,ut,ezr,erz,q2,q5,q0,q8,f2]
      ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,ut,erz,q2,q5,q0,j8,q8]
      ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,q5,q0,q8]
      ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,q5,q0,q8]
     ·rcases h.zero66 with q8|q8|q8|q8
      ·exfalso;linarith only[q0,q8]
      ·exfalso;linarith only[j2,q8]
      ·rcases h.alignedZero73 q6 j2 with ⟨q9,alignedPay⟩|⟨⟨q9,f5⟩,alignedPay⟩|⟨q9,alignedPay⟩|⟨q9,alignedPay⟩|⟨q9,alignedPay⟩
       ·rcases alignedPay with j4|j4
        ·linarith only[w3,w4,t8,w6,w7,m3,m2,ut,erz,hz.hw,q2,q5,q0,q9,j4]
        ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,q5,q0,j4]
       ·rcases alignedPay with j4|⟨j4,g6⟩
        ·linarith only[w3,w4,w6,w0,w7,m3,m2,ut,erz,q2,q5,q0,q8,f5,j4]
        ·linarith only[w3,w4,w1,w7,m3,m2,m1,ut,erz,q2,q5,q0,q8,j4,g6]
       ·linarith only[w3,w4,w6,w0,w7,m3,m2,ut,erz,q2,q5,q0,f0,q8,q9]
       ·rcases alignedPay with j4|j4
        ·linarith only[w3,w4,w0,w7,m3,m2,ut,erz,q2,q5,q0,f0,q8,q9,j4]
        ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,q5,q0,j4]
       ·rcases alignedPay with j4|j4
        ·linarith only[w3,w4,w0,w7,m3,m2,ut,erz,q2,q5,q0,f0,q8,q9,j4]
        ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,q5,q0,j4]
      ·rcases h.zero67 with q9|q9|q9|⟨q9,f5⟩|q9|q9|q9
       ·exfalso;linarith only[q0,q9]
       ·exfalso;linarith only[j2,q9]
       ·linarith only[w3,w4,t8,w6,w0,w7,m3,m2,ut,erz,q2,q5,q0,q8,q9]
       ·linarith only[w3,w4,t8,w6,w0,m3,m2,t4,un,ezr,erz,q2,q5,q8,f5]
       ·linarith only[w3,w4,w0,w7,h.q.ha,m3,m2,re,ut,erz,q2,q5,q0,f0,q9]
       ·linarith only[w3,w4,t8,w0,m3,m2,t4,un,ezr,erz,q2,q5,f0,q8,q9]
       ·linarith only[w3,w4,t8,w0,w7,m3,m2,ut,erz,q2,q5,q0,j8,q8,q9]
     ·linarith only[w3,w4,w0,w7,m3,m2,re,ut,ez,erz,q2,q5,q0,j8,f0]
     ·rcases h.neg hz with q8|⟨q8,f2⟩
      ·rcases h.vCases with q9|⟨q9,f5,y0,y1,o2,o0⟩
       ·rcases h.alignedZero73 q6 j2 with ⟨j4,alignedPay⟩|⟨⟨j4,g6⟩,alignedPay⟩|⟨j4,alignedPay⟩|⟨j4,alignedPay⟩|⟨j4,alignedPay⟩
        ·rcases alignedPay with f3|f3
         ·linarith only[w3,w4,t8,w6,w0,w7,m3,m2,ut,erz,q2,q5,q0,j4,f3]
         ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,q5,q0,f3]
        ·rcases alignedPay with f3|⟨f3,y4⟩
         ·linarith only[w3,w4,w0,w7,m3,m2,re,ut,ue,erz,q2,q5,q0,g6,f3]
         ·linarith only[w3,w4,w0,w7,m3,m2,m1,ut,ez,erz,q2,q5,q0,f3,y4]
        ·linarith only[w3,w4,w7,m3,m2,ut,ez,erz,hz.hw,q2,q5,q0,f0,q9,j4]
        ·rcases alignedPay with f3|f3
         ·linarith only[w3,w4,w0,w7,m3,m2,re,ut,erz,q2,q5,q0,f0,j4,f3]
         ·linarith only[w3,w4,w7,m3,m2,m1,ut,ez,erz,hz.hw,q2,q5,q0,q9,f3]
        ·rcases alignedPay with f3|f3
         ·linarith only[w3,w4,t8,w0,w7,m3,m2,ut,erz,q2,q5,q0,f0,j4,f3]
         ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,q5,q0,f3]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q9
        linarith only[w3,w4,w6,m3,m2,t4,q1,q5,f0,q8,q9,f5,o0,ve,vr]
      ·rcases h.zero67 with q9|q9|q9|⟨q9,f5⟩|q9|q9|q9
       ·exfalso;linarith only[q0,q9]
       ·exfalso;linarith only[j2,q9]
       ·linarith only[w3,w4,t8,w6,w7,m3,m2,m1,t4,un,ezr,q2,q5,q8,q9]
       ·linarith only[w3,w4,w6,w7,m3,m2,m1,t4,un,ue,ezr,q2,q5,q8,f5]
       ·linarith only[w3,w4,t8,w6,w7,h.q.ha,m3,m2,t4,un,ezr,q2,q5,q8,q9]
       ·linarith only[w3,w4,t8,w6,m3,m2,m1,t4,un,ue,ezr,q2,q5,q8,q9]
       ·linarith only[w3,w4,t8,w6,m3,m2,m1,t4,un,ue,ezr,q2,q5,q8,q9]
     ·rcases h.alignedZero73 q6 j2 with ⟨q8,alignedPay⟩|⟨⟨q8,f2⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
      ·rcases alignedPay with q9|q9
       ·linarith only[w3,w4,t8,w0,w7,m3,m2,ut,ue,erz,q2,q5,q0,q8,q9]
       ·linarith only[w3,w4,t8,w0,w7,m3,m2,m1,ut,ez,erz,q2,q5,q0,q9]
      ·rcases alignedPay with q9|⟨q9,f5⟩
       ·linarith only[w3,w4,w0,w7,m3,m2,re,ut,ue,erz,q2,q5,q0,f2,q9]
       ·linarith only[w3,w4,w0,w7,m3,m2,m1,ut,ez,erz,q2,q5,q0,q9,f5]
      ·linarith only[w3,w4,t8,w0,w7,m3,m2,ut,ez,erz,q2,q5,q0,f0,q8]
      ·rcases alignedPay with q9|q9
       ·linarith only[w3,w4,w0,w7,m3,m2,re,ut,erz,q2,q5,q0,f0,q8,q9]
       ·linarith only[w3,w4,t8,w0,w7,m3,m2,m1,ut,ez,erz,q2,q5,q0,q9]
      ·rcases alignedPay with q9|q9
       ·linarith only[w3,w4,t8,w0,w7,m3,m2,ut,erz,q2,q5,q0,f0,q8,q9]
       ·linarith only[w3,w4,t8,w0,w7,m3,m2,m1,ut,ez,erz,q2,q5,q0,q9]
   ·rcases h.cash67 with q3|⟨q3,q7⟩
    ·exfalso;linarith only[q0,q3]
    ·linarith only[w3,w4,t8,w0,w7,h.q.ha,m3,m2,t6,ur,ezr,erz,q2,q5,q7]
  ·rcases h.fix with q1|⟨q1,q5,j3⟩
   ·have mixZ:=pickZero73_2 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q4⟩
    ·rcases h.zeros60 with ⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩
     ·exfalso;linarith only[q1,q3]
     ·linarith only[w3,w4,w1,m3,m2,m1,ut,uv,rb,ez,ezr,q2,q1,q4,q7]
     ·linarith only[w3,w4,t8,w0,w1,m3,m2,m1,ut,ezr,erz,q2,q1,q4,f1]
     ·linarith only[w3,w4,t9,w6,w0,m3,m2,m1,t4,un,ezr,erz,q2,q4,f1]
     ·linarith only[w3,w4,w0,w7,m3,m2,ut,ez,ezr,erz,q2,q1,q4,j7,f1]
     ·linarith only[w3,w4,t9,w6,m3,m2,m1,t4,un,rb,ez,ezr,q2,q4,f1]
     ·linarith only[w3,w4,t9,w6,m3,m2,m1,t4,un,rb,ez,ezr,q2,q4,f1]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·exfalso;linarith only[q1,q0]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,t8,w0,w7,h.q.ha,m3,m2,t6,ur,ezr,erz,q2,q4,q7]
  ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
   ·exfalso;linarith only[t8,w0,w1,h.b0,h.so,az,hz.hw,q2,q1]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·exfalso;linarith only[q1,q0]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,w0,w7,m3,m2,t6,ur,ezr,erz,az,hz.hw,q2,q4,q7]
   ·have mixZ:=pickZero73_3 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q4⟩
    ·linarith only[w3,w4,w0,m3,m2,t4,re,av,ez,ezr,erz,hz.hw,q2,q1,q4]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q1,q5,j3⟩|⟨q1,q5,j3⟩|⟨q1,q5⟩
   ·linarith only[w3,w4,w6,m3,m2,t7,ut,uv,uk,ez,kz,kwz,q2,j3]
   ·linarith only[w3,w4,w6,m3,t7,ut,uv,uk,ez,kz,kwz,q2,q5,j3]
   ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
    ·rcases h.fix with q3|⟨q3,q7,j7⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with q6|q6
      ·exfalso;linarith only[w0,ez,kwz,q1,q6]
      ·linarith only[w3,w4,t9,w6,h.q.hK,m3,h.so,m2,t7,ut,q5,q0,q3,q6]
     ·rcases h.uCases with q6|⟨q6,j2,j8,f0,g9⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with q8|q8
       ·exfalso;linarith only[w0,ez,kwz,q1,q8]
       ·linarith only[w3,w4,t9,w6,h.q.hK,m3,h.so,m2,t7,q5,q0,q3,q6,q8]
      ·rcases h.cash67 with q8|⟨q8,f2⟩
       ·exfalso;linarith only[q3,q8]
       ·linarith only[w3,w4,t9,w6,m3,m2,t7,uk,kwz,q1,q5,q0,q6,j8,f2]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     linarith only[w3,w4,w6,m3,m2,t7,t4,kz,kwz,q1,q5,q0,g4,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t6:=h.pay.floor;have t7:=h.pay.pos;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w4:=h.q.hL;have w6:=h.q.hi;have w8:=h.q.ha;have m2:=h.cz;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1,g1⟩|⟨q2,j1,g1⟩|⟨q2,j1⟩
  ·rcases hf with q1|q1
   ·obtain ⟨q0,q4⟩:=jointFarLeft73 mix q2
    linarith only[w4,t9,w1,m4,h.bi,m5,m2,t7,ut,uv,uk,cm,hg,q1,q4]
   ·obtain ⟨q0,q4⟩:=jointFarLeft73 mix q2
    linarith only[w4,t9,w0,w8,m4,h.bi,m5,m2,t7,t4,av,cm,hg,q2,q1,q4]
  ·rcases h.far1 hg more q2 with q1|q1
   ·obtain ⟨q0,q4,j6⟩:=jointFarOne73 mix q2 (by decide)
    rcases hf with q3|q3
    ·linarith only[w4,t9,w6,w1,m4,m5,m2,t7,ut,uv,cm,hg,q2,j6,q3]
    ·linarith only[w4,t9,w6,w0,w8,m4,m5,m2,t7,t4,av,cm,hg,q2,j6,q3]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q3|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,t9,w6,w1,m4,m5,m2,t7,ut,uv,q2,q1,q0,q7,j8]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,t9,w6,w1,m4,m5,m2,t7,ut,uv,q2,q0,q3,q7,j8]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,t9,w6,w1,m4,m5,m2,t7,ut,uv,q2,q0,q3,q7,j8]
    ·rcases h.bucket hg with q3|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,t9,w6,w0,w8,m4,m5,m2,t7,t4,av,q2,q1,q0,q7,j8]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,t9,w6,w0,w8,m4,m5,m2,t7,t4,av,q2,q0,q3,q7,j8]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,t9,w6,w0,w8,m4,m5,m2,t7,t4,av,q2,q0,q3,q7,j8]
  ·rcases id hp with q1|⟨q1,q5⟩|q1
   ·exfalso;linarith only[q2,q1]
   ·rcases jointFarTwo73 mix q2 hp (by decide) with ⟨q0,q4,j6⟩|⟨q0,q4⟩
    ·linarith only[t9,w6,w1,m4,m5,m2,t7,ut,uv,cm,gr,her,q1,q5,j6]
    ·exfalso;linarith only[q1,q0]
   ·rcases jointFarTwo73 mix q2 hp (by decide) with ⟨q0,q4,j6⟩|⟨q0,q4⟩
    ·exfalso;linarith only[q1,q0]
    ·linarith only[w4,t9,w6,w1,h.bi,m2,t6,ut,uv,av,cm,gr,her,hw,q1,q4]
  ·obtain ⟨q1,q5⟩:=jointFarRest73 mix q2 (by decide) (by decide)
   linarith only[w4,t9,w6,w1,h.bi,m2,t6,ut,uv,av,cm,gr,her,hw,q2,q5]
  ·obtain ⟨q1,q5⟩:=jointFarRest73 mix q2 (by decide) (by decide)
   linarith only[w4,t9,w6,w1,h.bi,m2,t6,ut,uv,av,cm,gr,her,hw,q2,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w3:=h.q.hc;have w6:=h.q.hi;have m2:=h.cz;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) j0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q3,q7⟩:=mixCell
     linarith only[w3,t9,w6,w0,h.q.ha,m4,m5,m2,t7,t4,av,hg,hs,hL,q1,q3,q7]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      obtain ⟨q6,j2⟩:=mixCell
      linarith only[w3,t9,w6,m4,m5,m2,t7,t4,un,uv,hg,hs,hL,q1,q6,j2]
     ·have q3:=q1
      obtain ⟨q6,j2⟩:=mixCell
      exfalso;linarith only[hg,q4,q6]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q3,q7,j7,f1⟩:=mixCell
     linarith only[w3,t9,w6,w0,h.q.ha,m4,m5,m2,t7,t4,av,hg,hs,wax1,q1,q3,f1]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      obtain ⟨q6,j2,j8,f0⟩:=mixCell
      linarith only[w3,t9,w6,m4,m5,m2,t7,t4,un,uv,hg,hs,wax1,q1,q6,f0]
     ·have q3:=q1
      obtain ⟨q6,j2,j8,f0⟩:=mixCell
      exfalso;linarith only[hg,q4,q6]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q3,q7,j7,f1⟩:=mixCell
     linarith only[w3,t9,w6,w0,h.q.ha,m4,m5,m2,t7,t4,av,hg,hs,wax1,q1,q3,f1]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      obtain ⟨q6,j2,j8,f0⟩:=mixCell
      linarith only[w3,t9,w6,m4,m5,m2,t7,t4,un,uv,hs,j0,wax1,q1,q0,f0]
     ·have q3:=q1
      obtain ⟨q6,j2,j8,f0⟩:=mixCell
      exfalso;linarith only[hg,q4,q6]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q3,q7,j7⟩:=mixCell
     linarith only[w3,t9,w6,m4,m5,m2,t7,t4,un,av,ue,hs,rv,lmu,j0,q1,j7]
    ·have q0:=q1
     obtain ⟨q3,q7,j7⟩:=mixCell
     rcases h.vCases with q6|⟨q6,j2,j8,f0,g9,g8⟩
     ·rcases step53 w (0) with q8|q8
      ·linarith only[w3,w6,h.bi,m2,t7,t4,h.oddLimit,re,ue,yn,hk,j0,wax0,j7,q6,q8]
      ·rcases h.uCases with q9|⟨q9,f5,y0,y1,o2⟩
       ·rcases step53 i (0) with j4|j4
        ·linarith only[w3,t9,w0,m4,m5,m2,t7,t4,hs,j0,wax0,j7,q8,q9,j4]
        ·linarith only[w3,t9,m4,m5,m2,t7,t4,re,hs,j0,wax0,j7,q6,q9,j4]
       ·linarith only[w3,t9,w6,h.bi,m2,t7,uk,ur,hk,j0,wax0,j7,q6,q9,f5]
     ·have vr:=hv q6
      rcases nearDiv53 nuq with q8|⟨q8,f2⟩
      ·linarith only[w3,t9,w6,m4,m5,m2,t7,t4,hs,j0,wax0,q1,j7,q6,g8,q8]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q9|q9
       ·exfalso;linarith only[t9,vr,q9]
       ·linarith only[w3,t9,w6,m4,m5,m2,t7,t4,hs,j0,wax0,j7,q6,g8,q9]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·linarith only[t9,w6,w0,h.q.ha,m4,m5,m2,t7,t4,av,cm,hs,hL,lmu2,j0,y2,q1]
   ·linarith only[t9,w6,m4,m5,m2,t7,ut,uv,ue,cm,hs,rv,lmu2,j0,y2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t6:=h.pay.floor;have t7:=h.pay.pos;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w8:=h.q.ha;have m2:=h.cz;have m3:=h.bi;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f4⟩|⟨j0,f4⟩|⟨j0,f4⟩
  ·have paired:=mainBands73 (by decide) (one j0) (mainY j0) (mainY j0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[w0,w1,w8,m4,m5,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[w0,w1,w8,m4,m5,hg,hw,high.eq,wax0]
   ·obtain ⟨q1,q5,j3⟩:=mixCell
    linarith only[w3,t9,w0,m4,m5,m2,t7,ut,av,hg,la,hw,high.eq,wax0,wax1,j3]
   ·obtain ⟨q1,q5⟩:=mixCell
    rcases h.uCases with q0|⟨q0,q4,j6,j9,g3⟩
    ·rcases splitGap53 h.q.hp (by decide) (28) with q3|q3
     ·linarith only[w3,w4,t9,w8,m4,m2,t7,t4,av,hg,la,high.eq,wax0,q5,q0,q3]
     ·linarith only[w3,w4,t9,w6,m4,m5,m2,t7,t4,un,av,hg,high.eq,wax0,q5,q3]
    ·linarith only[w3,w4,t9,w6,m4,m5,m2,t7,um,uv,hg,high.eq,wax0,q5,q4,j6]
   ·obtain ⟨q1,q5,j3,j5⟩:=mixCell
    linarith only[w3,t9,w6,w0,m4,m5,m2,t7,ut,av,hg,la,high.eq,wax0,wax1,j5]
   ·obtain ⟨q1,q5,j3⟩:=mixCell
    rcases h.uCases with q0|⟨q0,q4,j6,j9,g3⟩
    ·linarith only[w3,w4,t9,w6,w8,m4,m2,t7,t4,av,hg,la,high.eq,wax0,j3,q0]
    ·linarith only[w3,w4,t9,w6,m4,m5,m2,t7,um,uv,hg,high.eq,wax0,j3,q4,j6]
   ·obtain ⟨q1,q5,j3,_⟩:=mixCell
    rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9,g3⟩|⟨q0,q4,j6,j9,g3⟩
    ·rcases h.cash67 with q3|⟨q3,q7⟩
     ·exfalso;linarith only[q0,q3]
     ·linarith only[w3,t9,w6,m3,m2,t6,uv,av,lm,high.eq,high.w2,j0,wax0,wax1,j3,q7]
    ·rcases splitGap53 h.q.hp (by decide) (20) with q3|q3
     ·exfalso;linarith only[t9,w0,w1,w8,hg,lm,q3]
     ·rcases h.vCases with q6|⟨q6,j2,j8,f0,g9,g8⟩
      ·rcases step53 a (0) with q8|q8
       ·rcases step53 k (53) with q9|q9
        ·rcases step53 r (42) with j4|j4
         ·exfalso;linarith only[w8,hg,high.eq,q4,q3,j4]
         ·exfalso;linarith only[high.eq,j0,wax0,q8,q9,j4]
        ·linarith only[w3,t9,w6,w8,m3,m2,ut,high.eq,j0,wax0,wax1,j3,q0,j9,q6,q9]
       ·rcases step53 p (158) with q9|q9
        ·linarith only[w3,t9,w0,w1,m3,m2,ut,high.eq,j0,wax0,wax1,j3,q0,q4,j9,q9]
        ·rcases step53 b (0) with j4|j4
         ·linarith only[w3,m2,ut,high.eq,j0,wax0,wax1,j3,q0,q4,j6,j9,q6,q8,q9,j4]
         ·linarith only[w3,t9,m3,m2,ut,high.eq,j0,wax0,wax1,j3,q0,q4,q3,q6,q9,j4]
      ·linarith only[w3,t9,w6,m3,m2,t4,high.eq,high.w2,j0,wax0,wax1,j3,j9,q6,j2,g8]
    ·rcases h.vCases with q3|⟨q3,q7,j7,f1,g5,g2⟩
     ·rcases step53 b (0) with q6|q6
      ·rcases step53 i (0) with q8|q8
       ·rcases step53 k (53) with q9|q9
        ·exfalso;linarith only[lm,high.eq,j0,wax0,q4,q3,q8,q9]
        ·linarith only[w3,t9,w6,w8,m2,ut,high.eq,j0,wax0,wax1,j3,q0,j9,q3,q6,q9]
       ·exfalso;linarith only[t9,q4,q3,q8]
      ·exfalso;linarith only[t9,m3,q4,q3,q6]
     ·exfalso;linarith only[t9,w6,high.w2,j6,q3,q7]
    ·linarith only[w3,w0,w1,m3,m2,ut,ie,lm,high.eq,j0,wax0,wax1,j3,q0,q4,j9]
    ·linarith only[w3,w0,w1,m3,m2,ut,ie,lm,high.eq,j0,wax0,wax1,j3,q0,q4,j9]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5,f9⟩|⟨q1,q5,j3,j5,f9⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q3,q7⟩:=mixCell
       linarith only[w3,w4,t9,w6,m3,m2,t6,uv,av,lm,high.eq,high.w2,j0,wax0,q4,q7]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,t9,w0,w1,m3,m2,ut,high.eq,high.w2,j0,wax0,q1,j3,j5,q4]
     ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
      ·obtain ⟨q3,q7⟩:=mixCell
       linarith only[w3,w4,t9,w8,m3,m2,ut,lm,high.eq,j0,wax0,q1,q5,j5,q0,q7]
      ·exfalso;linarith only[t9,w6,high.w2,j3,q0,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,t9,w0,m3,m2,ut,ie,lm,high.eq,j0,wax0,q1,q5,j5,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,w0,w1,m3,m2,ut,ie,lm,high.eq,j0,wax0,q1,q5,j5,q4]
    ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5,f9⟩|⟨q1,q5,j3,j5,f9⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q3,q7⟩:=mixCell
       linarith only[w3,w4,t9,w6,m3,m2,t6,uv,av,lm,high.eq,high.w2,j0,ge8,q4,q7]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,t9,w0,w1,m3,m2,ut,high.eq,high.w2,j0,ge8,q1,j3,j5,q4]
     ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
      ·obtain ⟨q3,q7⟩:=mixCell
       linarith only[w3,w4,t9,w8,m3,m2,ut,lm,high.eq,j0,ge8,q1,q5,j5,q0,q7]
      ·exfalso;linarith only[t9,w6,high.w2,j3,q0,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,t9,w0,m3,m2,ut,ie,lm,high.eq,j0,ge8,q1,q5,j5,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,w0,w1,m3,m2,ut,ie,lm,high.eq,j0,ge8,q1,q5,j5,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with q1|⟨q1,q5,j3,j5,f9,o3⟩
   ·rcases hb2 j0 with q0|⟨q0,q4⟩|q0
    ·linarith only[w4,t9,w6,w0,m4,m5,m2,t7,ut,av,la,high.eq,j0,f4,y2,q0]
    ·linarith only[t9,w6,w0,m4,m5,m2,t7,ut,av,la,high.eq,j0,f4,y2,q0,q4]
    ·rcases h.mains60 high with ⟨q3,q7⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1,g5⟩|⟨q3,q7,j7,f1,g5⟩
     ·rcases h.cash67 with q6|⟨q6,j2⟩
      ·exfalso;linarith only[q3,q6]
      ·linarith only[w4,t9,w8,m3,m2,t7,t6,av,lm,high.eq,j0,f4,y2,q1,q0,j2]
     ·rcases step53 p (53) with q6|q6
      ·linarith only[w4,w0,w1,m3,m2,ut,high.eq,j0,f4,y2,q0,q3,q7,j7,f1,q6]
      ·rcases step53 b (0) with q8|q8
       ·linarith only[w4,w8,m2,ut,lm,high.eq,j0,f4,y2,q1,q0,q3,j7,f1,q6,q8]
       ·linarith only[w4,t9,w8,m3,m2,ut,high.eq,j0,f4,y2,q1,q0,q3,q7,q6,q8]
     ·linarith only[w4,t9,w8,m3,m2,ut,lm,high.eq,j0,f4,y2,q1,q0,q3,q7,f1]
     ·linarith only[w4,w0,w1,m3,m2,ut,ie,lm,high.eq,j0,f4,y2,q0,q3,q7,f1]
     ·linarith only[w4,w0,w1,m3,m2,ut,ie,lm,high.eq,j0,f4,y2,q0,q3,q7,f1]
   ·rcases hb2 j0 with q0|⟨q0,q4⟩|q0
    ·linarith only[w4,t9,w6,m4,m5,m2,t7,t4,high.eq,j0,f4,y2,q1,q5,o3,q0]
    ·linarith only[t9,w6,m4,m5,m2,t7,t4,high.eq,j0,f4,y2,q1,q5,o3,q0,q4]
    ·rcases h.mains60 high with ⟨q3,q7⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1,g5⟩|⟨q3,q7,j7,f1,g5⟩
     ·exfalso;linarith only[f9,q3]
     ·linarith only[w4,t9,w6,m3,m2,t4,high.eq,high.w2,j0,f4,y2,q1,q5,o3,q0,f1]
     ·exfalso;linarith only[t9,w6,high.w2,q1,q5,j7]
     ·exfalso;linarith only[ie,high.w2,q1,q5,q7]
     ·exfalso;linarith only[ie,high.w2,q1,q5,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j0 with q1|⟨q1,q5,j3⟩|q1
   ·linarith only[w4,t9,w6,w0,m4,m5,m2,t7,ut,av,la,high.eq,j0,f4,y2,q1]
   ·linarith only[t9,w6,m4,m5,m2,t7,ut,av,lm,la,high.eq,j0,f4,y2,q1,q5]
   ·linarith only[w4,t9,w1,m3,m2,t4,t6,ut,av,lm,high.eq,high.w2,j0,f4,y2,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[w4,t9,w6,m4,m5,m2,t7,ut,av,lm,la,high.eq,high.w2,j0,f4,y2]
theorem payCase72x64x316probe6r0:MixRules62 .psi 64 ⟨30814116539,29917854473,-31676226160,6329049210,19465474070,-25794522880,-5259996750,0,1159009654,40000000120,591251802,861171296,-10254517106,10,985984716,0,0⟩ 1051763074:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w7:=h.q.hr;have m1:=h.limit;have m2:=h.cz;have m3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,j1,g1,y6⟩|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
  ·have mixZ:=rootZero73 (by decide) q2 mix (by decide)
   obtain ⟨q1,q5,j3,j5⟩:=mixZ
   linarith only[w3,w6,h.q.hs,m3,m2,t7,t4,un,ue,ezr,erz,q2,j1,j5]
  ·have mixZ:=rootOne73 (by decide) q2 mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨q1,q5⟩:=mixZ
   rcases h.fix with q0|⟨q0,q4,j6⟩
   ·rcases h.noGPay with q3|⟨q3,q7⟩|q3
    ·linarith only[w3,w4,t8,w0,m3,m2,t7,ut,ez,erz,az,q2,q5,q0,q3]
    ·exfalso;linarith only[q0,q3]
    ·rcases h.zeros60 with ⟨q6,j2⟩|⟨q6,j2⟩|⟨q6,j2,j8,f0⟩|⟨q6,j2,j8,f0⟩|⟨q6,j2,j8,f0⟩|⟨q6,j2,j8,f0⟩|⟨q6,j2,j8,f0⟩
     ·exfalso;linarith only[q0,q6]
     ·linarith only[w3,w4,t9,w6,m3,m2,m1,t4,un,ez,ezr,q2,q5,q3,j2]
     ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
      ·exfalso;linarith only[q0,q8]
      ·exfalso;linarith only[j2,q8]
      ·linarith only[w3,w4,t8,w6,w0,w7,m3,m2,ut,erz,q2,q5,q0,f0,q8]
      ·linarith only[w3,w4,t8,w0,w7,m3,m2,m1,ut,ez,erz,q2,q5,q0,q8]
      ·linarith only[w3,w4,w0,w7,m3,m2,m1,ut,ezr,erz,q2,q5,q0,q8,f2]
      ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,ut,erz,q2,q5,q0,j8,q8]
      ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,q5,q0,q8]
      ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,q5,q0,q8]
     ·rcases h.zero66 with q8|q8|q8|q8
      ·exfalso;linarith only[q0,q8]
      ·exfalso;linarith only[j2,q8]
      ·rcases h.alignedZero73 q6 j2 with ⟨q9,alignedPay⟩|⟨⟨q9,f5⟩,alignedPay⟩|⟨q9,alignedPay⟩|⟨q9,alignedPay⟩|⟨q9,alignedPay⟩
       ·rcases alignedPay with j4|j4
        ·linarith only[w3,w4,t8,w6,w7,m3,m2,ut,erz,hz.hw,q2,q5,q0,q9,j4]
        ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,q5,q0,j4]
       ·rcases alignedPay with j4|⟨j4,g6⟩
        ·linarith only[w3,w4,t8,w6,w0,w7,m3,m2,ut,erz,q2,q5,q0,f5,j4]
        ·linarith only[w3,w4,w1,w7,m3,m2,m1,ut,erz,q2,q5,q0,q8,j4,g6]
       ·linarith only[w3,w4,w6,w0,w7,m3,m2,ut,erz,q2,q5,q0,f0,q8,q9]
       ·rcases alignedPay with j4|j4
        ·linarith only[w3,w4,t8,w0,w7,m3,m2,ut,erz,q2,q5,q0,f0,q9,j4]
        ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,q5,q0,j4]
       ·rcases alignedPay with j4|j4
        ·linarith only[w3,w4,t8,w0,w7,m3,m2,ut,erz,q2,q5,q0,f0,q9,j4]
        ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,q5,q0,j4]
      ·rcases h.zero67 with q9|q9|q9|⟨q9,f5⟩|q9|q9|q9
       ·exfalso;linarith only[q0,q9]
       ·exfalso;linarith only[j2,q9]
       ·linarith only[w3,w4,t8,w6,w0,w7,m3,m2,ut,erz,q2,q5,q0,q8,q9]
       ·linarith only[w3,w4,t8,w6,w0,w7,m3,m2,ut,erz,q2,q5,q0,q8,f5]
       ·linarith only[w3,w4,w0,w7,h.q.ha,m3,m2,re,ut,erz,q2,q5,q0,f0,q9]
       ·linarith only[w3,w4,t8,w0,w7,m3,m2,ut,erz,q2,q5,q0,f0,q8,q9]
       ·linarith only[w3,w4,t8,w0,w7,m3,m2,ut,erz,q2,q5,q0,j8,q8,q9]
     ·linarith only[w3,w4,w0,w7,m3,m2,re,ut,ez,erz,q2,q5,q0,j8,f0]
     ·rcases h.neg hz with q8|⟨q8,f2⟩
      ·rcases h.vCases with q9|⟨q9,f5,y0,y1,o2,o0⟩
       ·rcases h.alignedZero73 q6 j2 with ⟨j4,alignedPay⟩|⟨⟨j4,g6⟩,alignedPay⟩|⟨j4,alignedPay⟩|⟨j4,alignedPay⟩|⟨j4,alignedPay⟩
        ·rcases alignedPay with f3|f3
         ·linarith only[w3,w4,t8,w6,w0,w7,m3,m2,ut,erz,q2,q5,q0,j4,f3]
         ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,q5,q0,f3]
        ·rcases alignedPay with f3|⟨f3,y4⟩
         ·linarith only[w3,w4,t8,w6,w0,w7,m3,m2,ut,erz,q2,q5,q0,g6,f3]
         ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,q5,q0,y4]
        ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,ut,erz,q2,q5,q0,f0,j4]
        ·rcases alignedPay with f3|f3
         ·linarith only[w3,w4,t8,w0,w7,m3,m2,ut,erz,q2,q5,q0,f0,j4,f3]
         ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,q5,q0,f3]
        ·rcases alignedPay with f3|f3
         ·linarith only[w3,w4,t8,w0,w7,m3,m2,ut,erz,q2,q5,q0,f0,j4,f3]
         ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,q5,q0,f3]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q9
        linarith only[w3,w4,w6,m3,m2,t4,q1,q5,f0,q8,q9,f5,o0,ve,vr]
      ·rcases h.zero67 with q9|q9|q9|⟨q9,f5⟩|q9|q9|q9
       ·exfalso;linarith only[q0,q9]
       ·exfalso;linarith only[j2,q9]
       ·linarith only[w3,w4,t8,w6,w7,m3,m2,m1,t4,un,ezr,q2,q5,q8,q9]
       ·linarith only[w3,w4,w6,w7,m3,m2,m1,t4,un,ue,ezr,q2,q5,q8,f5]
       ·linarith only[w3,w4,t8,w6,w7,h.q.ha,m3,m2,t4,un,ezr,q2,q5,q8,q9]
       ·linarith only[w3,w4,t8,w6,m3,m2,m1,t4,un,ue,ezr,q2,q5,q8,q9]
       ·linarith only[w3,w4,w6,w7,m3,m2,m1,t4,un,ue,ezr,q2,q5,q8,q9]
     ·rcases h.alignedZero73 q6 j2 with ⟨q8,alignedPay⟩|⟨⟨q8,f2⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
      ·rcases alignedPay with q9|q9
       ·linarith only[w3,w4,t8,w0,w7,m3,m2,ut,ue,erz,q2,q5,q0,q8,q9]
       ·linarith only[w3,w4,t8,w0,w7,m3,m2,m1,ut,ez,erz,q2,q5,q0,q9]
      ·rcases alignedPay with q9|⟨q9,f5⟩
       ·linarith only[w3,w4,t8,w6,w0,w7,m3,m2,ut,erz,q2,q5,q0,f2,q9]
       ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,q5,q0,f5]
      ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,ut,erz,q2,q5,q0,f0,q8]
      ·rcases alignedPay with q9|q9
       ·linarith only[w3,w4,t8,w0,w7,m3,m2,ut,erz,q2,q5,q0,f0,q8,q9]
       ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,q5,q0,q9]
      ·rcases alignedPay with q9|q9
       ·linarith only[w3,w4,t8,w0,w7,m3,m2,ut,erz,q2,q5,q0,f0,q8,q9]
       ·linarith only[w3,w4,t8,w0,w7,m3,m2,m1,ut,ez,erz,q2,q5,q0,q9]
   ·rcases h.cash67 with q3|⟨q3,q7⟩
    ·exfalso;linarith only[q0,q3]
    ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,t6,av,ezr,erz,q2,q5,q7]
  ·rcases h.fix with q1|⟨q1,q5,j3⟩
   ·have mixZ:=pickZero73_2 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q4⟩
    ·rcases h.zeros60 with ⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩
     ·exfalso;linarith only[q1,q3]
     ·linarith only[w3,w4,t8,m3,m2,m1,ut,uv,rb,ez,ezr,q2,q1,q4,q7]
     ·linarith only[w3,w4,t8,w0,w1,m3,m2,m1,ut,ezr,erz,q2,q1,q4,f1]
     ·linarith only[w3,w4,t9,w6,w0,m3,m2,m1,t4,un,ezr,erz,q2,q4,f1]
     ·linarith only[w3,w4,w0,w7,m3,m2,re,ut,ez,erz,q2,q1,q4,j7,f1]
     ·linarith only[w3,w4,t9,w6,m3,m2,m1,ut,rb,ez,ezr,q2,q1,q4,f1]
     ·linarith only[w3,w4,t9,w6,m3,m2,m1,t4,un,rb,ez,ezr,q2,q4,f1]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·exfalso;linarith only[q1,q0]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,t8,w0,w1,w7,m3,m2,t6,av,ezr,erz,q2,q4,q7]
  ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
   ·exfalso;linarith only[t8,w0,w1,h.b0,h.so,az,hz.hw,q2,q1]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·exfalso;linarith only[q1,q0]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,t8,w0,w7,h.q.ha,m3,m2,t6,ez,ezr,erz,q2,q4,q7]
   ·have mixZ:=pickZero73_3 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q4⟩
    ·linarith only[w3,w4,t8,w0,m3,m2,t4,ut,av,ez,ezr,erz,q2,q1,q4]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q1,q5,j3⟩|⟨q1,q5,j3⟩|⟨q1,q5⟩
   ·linarith only[w3,w4,w6,m3,m2,t7,ut,uv,uk,ez,kz,kwz,q2,j3]
   ·linarith only[w3,w4,w6,m3,t7,ut,uv,uk,ez,kz,kwz,q2,q5,j3]
   ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
    ·rcases h.fix with q3|⟨q3,q7,j7⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with q6|q6
      ·exfalso;linarith only[w0,ez,kwz,q1,q6]
      ·linarith only[w3,w4,t9,w6,h.q.hK,h.b0,h.so,m2,t7,ut,q5,q0,q3,q6]
     ·rcases h.uCases with q6|⟨q6,j2,j8,f0,g9⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with q8|q8
       ·exfalso;linarith only[w0,ez,kwz,q1,q8]
       ·linarith only[w3,w4,t9,w6,h.q.hK,h.b0,h.so,m2,t7,q5,q0,q3,q6,q8]
      ·rcases h.cash67 with q8|⟨q8,f2⟩
       ·exfalso;linarith only[q3,q8]
       ·linarith only[w3,w4,t9,w6,m3,m2,t7,uk,kwz,q1,q5,q0,q6,j8,f2]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     linarith only[w3,w4,w6,m3,m2,t7,t4,kz,kwz,q1,q5,q0,g4,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w4:=h.q.hL;have w6:=h.q.hi;have w8:=h.q.ha;have m2:=h.cz;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1,g1⟩|⟨q2,j1,g1⟩|⟨q2,j1⟩
  ·rcases hf with q1|q1
   ·obtain ⟨q0,q4⟩:=jointFarLeft73 mix q2
    linarith only[w4,w6,w1,m4,m5,m2,t7,ut,uv,uk,cm,hg,ie,q1,q4]
   ·obtain ⟨q0,q4⟩:=jointFarLeft73 mix q2
    linarith only[w4,t8,w6,w0,w8,m4,m5,m2,t7,t4,av,cm,hg,q2,q1,q4]
  ·rcases h.far1 hg more q2 with q1|q1
   ·obtain ⟨q0,q4,j6⟩:=jointFarOne73 mix q2 (by decide)
    rcases hf with q3|q3
    ·linarith only[w4,w6,m4,m5,m2,t7,um,ut,uv,cm,hg,ie,q2,j6,q3]
    ·linarith only[w4,t8,w6,w0,w8,m4,m5,m2,t7,t4,av,cm,hg,q2,j6,q3]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q3|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,t8,w6,m4,m5,m2,t7,ut,uv,ie,q2,q1,q0,q7,j8]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,t8,w6,m4,m5,m2,t7,ut,uv,ie,q2,q0,q3,q7,j8]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,t8,w6,m4,m5,m2,t7,ut,uv,ie,q2,q0,q3,q7,j8]
    ·rcases h.bucket hg with q3|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
     ·exfalso;linarith only[q1,q3]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,t8,w6,w0,w8,m4,m5,m2,t7,t4,av,q2,q1,q0,q7,j8]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,t8,w6,w0,w8,m4,m5,m2,t7,t4,av,q2,q0,q3,q7,j8]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,t8,w6,w0,w8,m4,m5,m2,t7,t4,av,q2,q0,q3,q7,j8]
  ·rcases id hp with q1|⟨q1,q5⟩|q1
   ·exfalso;linarith only[q2,q1]
   ·rcases jointFarTwo73 mix q2 hp (by decide) with ⟨q0,q4,j6⟩|⟨q0,q4⟩
    ·linarith only[t8,w6,m4,m2,t7,ut,uv,cm,hg,ie,ef,gr,q2,q5,j6]
    ·exfalso;linarith only[q1,q0]
   ·rcases jointFarTwo73 mix q2 hp (by decide) with ⟨q0,q4,j6⟩|⟨q0,q4⟩
    ·exfalso;linarith only[q1,q0]
    ·linarith only[w4,w6,w1,h.bi,m2,t6,ut,uv,av,cm,ie,gr,her,hw,q1,q4]
  ·obtain ⟨q1,q5⟩:=jointFarRest73 mix q2 (by decide) (by decide)
   linarith only[w4,w6,w1,h.bi,m2,t6,ut,uv,av,cm,ie,gr,her,hw,q2,q5]
  ·obtain ⟨q1,q5⟩:=jointFarRest73 mix q2 (by decide) (by decide)
   linarith only[w4,w6,w1,h.bi,m2,t6,ut,uv,av,cm,ie,gr,her,hw,q2,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t8:=h.q.he.1;have w0:=h.q.hv.1;have w3:=h.q.hc;have w6:=h.q.hi;have m2:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) j0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q3,q7⟩:=mixCell
     linarith only[w3,t8,w6,w0,h.q.ha,h.b0,h.so,m2,t7,t4,av,hg,hs,hL,q1,q3,q7]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      obtain ⟨q6,j2⟩:=mixCell
      linarith only[w3,t8,w6,h.b0,h.so,m2,t7,ut,uv,hg,ie,hs,hL,q1,q6,j2]
     ·have q3:=q1
      obtain ⟨q6,j2⟩:=mixCell
      exfalso;linarith only[hg,q4,q6]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q3,q7,j7,f1⟩:=mixCell
     linarith only[w3,t8,w6,w0,h.q.ha,h.b0,h.so,m2,t7,t4,av,hg,hs,wax1,q1,q3,f1]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      obtain ⟨q6,j2,j8,f0⟩:=mixCell
      linarith only[w3,t8,w6,h.b0,h.so,m2,t7,ut,uv,hg,ie,hs,wax1,q1,q6,f0]
     ·have q3:=q1
      obtain ⟨q6,j2,j8,f0⟩:=mixCell
      exfalso;linarith only[hg,q4,q6]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q3,q7,j7,f1⟩:=mixCell
     linarith only[w3,t8,w6,w0,h.q.ha,h.b0,h.so,m2,t7,t4,av,hg,hs,wax1,q1,q3,f1]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      obtain ⟨q6,j2,j8,f0⟩:=mixCell
      linarith only[w3,t8,w6,h.b0,h.so,m2,t7,ut,uv,ie,hs,j0,wax1,q1,q0,f0]
     ·have q3:=q1
      obtain ⟨q6,j2,j8,f0⟩:=mixCell
      exfalso;linarith only[hg,q4,q6]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q3,q7,j7⟩:=mixCell
     linarith only[w3,t8,w6,h.q.hs,h.bi,m2,t7,t4,av,uk,ur,hs,rv,lmu,j0,q1,j7]
    ·have q0:=q1
     obtain ⟨q3,q7,j7⟩:=mixCell
     linarith only[w3,t8,w6,h.bi,m2,t7,t4,ut,uk,ur,hs,rv,j0,wax0,j7]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·linarith only[t8,w6,w0,h.q.ha,h.b0,h.so,m2,t7,t4,av,cm,hs,hL,lmu2,j0,y2,q1]
   ·linarith only[t8,w6,h.bi,m2,t7,ut,ur,cm,ie,hk,hs,rv,lmu2,j0,y2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w8:=h.q.ha;have m2:=h.cz;have m3:=h.bi;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f4⟩|⟨j0,f4⟩|⟨j0,f4⟩
  ·have paired:=mainBands73 (by decide) (one j0) (mainY j0) (mainY j0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[w0,w1,w8,m4,m5,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[w0,w1,w8,m4,m5,hg,hw,high.eq,wax0]
   ·obtain ⟨q1,q5,j3⟩:=mixCell
    linarith only[w3,w0,w8,m4,m5,m2,t7,t4,av,hg,ie,hw,high.eq,wax0,wax1,j3]
   ·obtain ⟨q1,q5⟩:=mixCell
    rcases step53 r (57) with q0|q0
    ·linarith only[w3,w4,w0,w8,m4,m5,m2,t7,t4,av,hg,ie,high.eq,wax0,q5,q0]
    ·rcases h.uCases with q3|⟨q3,q7,j7,f1,g5⟩
     ·rcases h.vCases with q6|⟨q6,j2,j8,f0,g9,g8⟩
      ·rcases step53 k (35) with q8|q8
       ·linarith only[w3,w4,w0,m4,m5,m2,t7,t4,ie,j0,wax0,q5,q0,q3,q8]
       ·linarith only[w3,w4,t8,w6,m3,m2,t7,t4,j0,wax0,q5,q0,q3,q6,q8]
      ·linarith only[w3,w4,w6,m4,m5,m2,t7,t4,hg,ie,high.eq,wax0,q5,q3,q6,j2]
     ·linarith only[w3,w4,t8,w6,m4,m5,m2,t7,um,uv,hg,high.eq,wax0,q5,q7,j7]
   ·obtain ⟨q1,q5,j3,j5⟩:=mixCell
    linarith only[w3,t8,w6,w0,w8,m4,m5,m2,t7,t4,av,hg,high.eq,wax0,wax1,j5]
   ·obtain ⟨q1,q5,j3⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q3|q3
     ·exfalso;linarith only[w0,w1,w8,m4,m5,hg,high.eq,wax0,q3]
     ·rcases h.uCases with q6|⟨q6,j2,j8,f0,g9⟩
      ·linarith only[w3,w4,m4,m2,t7,t4,av,yn,ya,hg,la,high.eq,wax0,j3,q0,q3,q6]
      ·exfalso;linarith only[t9,w0,w1,m4,m5,hg,high.eq,wax0,q0,j8]
    ·rcases h.uCases with q3|⟨q3,q7,j7,f1,g5⟩
     ·linarith only[w3,w4,t8,w6,m4,m5,m2,t7,t4,ie,j0,wax0,j3,q0,q3]
     ·rcases step53 r (46) with q6|q6
      ·exfalso;linarith only[w0,m4,m5,hg,ie,high.eq,wax0,q0,j7,q6]
      ·linarith only[w3,w4,t8,w6,m4,m5,m2,t7,uv,j0,wax0,j3,q3,q7,q6]
   ·obtain ⟨q1,q5,j3,_⟩:=mixCell
    rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9,g3⟩|⟨q0,q4,j6,j9,g3⟩
    ·rcases h.cash67 with q3|⟨q3,q7⟩
     ·exfalso;linarith only[q0,q3]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q6|q6
      ·rcases splitGap53 h.modT (by decide) (23) with q8|q8
       ·rcases step53 r (42) with q9|q9
        ·exfalso;linarith only[w0,w1,w8,hg,ie,lm,q9]
        ·rcases h.vCases with j4|⟨j4,g6,o7,o8,o5,t1⟩
         ·rcases h.uCases with f3|⟨f3,y4,o4,o9,o6⟩
          ·rcases splitGap53 h.modT (by decide) (22) with g0|g0
           ·rcases step53 p (66) with f8|f8
            ·linarith only[w3,m3,m2,lm,high.eq,j0,wax0,wax1,j3,q7,q6,q9,j4,f3,g0,f8]
            ·rcases step53 k (53) with g7|g7
             ·linarith only[w3,m3,m2,lm,high.eq,j0,wax0,wax1,j3,q7,q6,q9,j4,f3,f8,g7]
             ·linarith only[w3,w6,w8,m3,m2,j0,wax1,q1,j3,q7,q6,q9,j4,f3,g0,g7]
           ·rcases step53 a (0) with f8|f8
            ·linarith only[w3,w6,m3,m2,high.eq,j0,wax1,q1,j3,q7,q6,q8,q9,j4,f3,f8]
            ·linarith only[w3,m3,m2,lm,high.eq,j0,wax0,wax1,j3,q7,q6,q8,q9,j4,f3,f8]
          ·exfalso;linarith only[t9,w0,w1,hg,lm,q6,o4]
         ·exfalso;linarith only[q0,o5]
       ·rcases step53 r (42) with q9|q9
        ·exfalso;linarith only[w0,w1,w8,hg,ie,lm,q9]
        ·rcases h.vCases with j4|⟨j4,g6,o7,o8,o5,t1⟩
         ·rcases h.uCases with f3|⟨f3,y4,o4,o9,o6⟩
          ·rcases step53 p (30) with g0|g0
           ·rcases step53 b (0) with f8|f8
            ·rcases step53 i (0) with g7|g7
             ·exfalso;linarith only[t6,high.eq,high.w5,j0,wax0,q6,q9,g0,g7]
             ·rcases step53 T (99) with y5|y5
              ·rcases step53 p (15) with y9|y9
               ·exfalso;linarith only[w0,un,ie,lm,high.eq,j0,wax0,q7,q6,q9,y5,y9]
               ·rcases step53 k (52) with t0|t0
                ·exfalso;linarith only[w0,w1,ie,lm,high.eq,j0,wax0,t0]
                ·exfalso;linarith only[t9,un,high.eq,j0,wax0,q7,q6,g0,g7,y5,t0]
              ·rcases step53 k (52) with y9|y9
               ·exfalso;linarith only[w0,w1,ie,lm,high.eq,j0,wax0,y9]
               ·linarith only[w3,m2,t6,ie,high.eq,j0,wax0,wax1,j3,q7,q9,j4,f3,f8,g7,y9]
            ·rcases step53 T (99) with g7|g7
             ·rcases step53 p (15) with y5|y5
              ·exfalso;linarith only[w0,un,ie,lm,high.eq,j0,wax0,q7,q6,q9,g7,y5]
              ·rcases step53 k (52) with y9|y9
               ·exfalso;linarith only[w0,w1,ie,lm,high.eq,j0,wax0,y9]
               ·exfalso;linarith only[t9,m3,un,high.eq,j0,wax0,q7,q6,g0,f8,g7,y9]
             ·rcases step53 k (52) with y5|y5
              ·exfalso;linarith only[w0,w1,ie,lm,high.eq,j0,wax0,y5]
              ·linarith only[w3,m3,m2,t6,high.eq,j0,wax0,wax1,j3,q7,q6,q9,j4,f3,f8,y5]
           ·rcases step53 b (0) with f8|f8
            ·rcases step53 i (0) with g7|g7
             ·rcases step53 k (53) with y5|y5
              ·exfalso;linarith only[lm,high.eq,j0,wax0,q6,q9,g7,y5]
              ·linarith only[w3,w6,w8,m2,t6,j0,wax1,q1,j3,q6,q8,q9,j4,f3,f8,y5]
             ·linarith only[w3,m2,ie,lm,high.eq,j0,wax0,wax1,j3,q8,q9,j4,f3,g0,f8,g7]
            ·linarith only[w3,m3,m2,lm,high.eq,j0,wax0,wax1,j3,q6,q8,q9,j4,f3,g0,f8]
          ·exfalso;linarith only[t9,w0,w1,hg,lm,q6,o4]
         ·exfalso;linarith only[un,q8,o5]
      ·rcases h.uCases with q8|⟨q8,f2,f6,f7,y8⟩
       ·rcases step53 p (48) with q9|q9
        ·rcases step53 T (84) with j4|j4
         ·rcases step53 k (53) with f3|f3
          ·exfalso;linarith only[w0,un,ie,lm,high.eq,high.w5,j0,wax0,q7,q9,j4,f3]
          ·linarith only[w3,m3,m2,t6,ie,high.eq,high.w5,j0,wax0,wax1,j3,q7,q8,q9,j4,f3]
         ·rcases step53 k (53) with f3|f3
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with g0|g0
           ·exfalso;linarith only[w0,ay,ie,lm,high.eq,j0,wax0,q6,f3,g0]
           ·rcases splitGap53 h.modT (by decide) (22) with f8|f8
            ·linarith only[w3,w0,m3,m2,ya,ie,high.eq,high.w5,j0,wax0,wax1,j3,q7,q8,f3,g0,f8]
            ·linarith only[w3,w0,m3,m2,t6,ya,ie,high.eq,high.w5,j0,wax0,wax1,j3,q8,f3,g0,f8]
          ·linarith only[w3,t9,m3,m2,t6,ie,high.eq,j0,wax0,wax1,j3,q7,q6,q8,q9,f3]
        ·rcases step53 k (53) with j4|j4
         ·linarith only[w3,w0,m3,m2,ie,high.eq,high.w5,j0,wax0,wax1,j3,q7,q6,q8,q9,j4]
         ·rcases h.vCases with f3|⟨f3,y4,o4,o9,o6,t3⟩
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with g0|g0
           ·linarith only[w3,t8,w6,m3,m2,t6,ay,high.eq,j0,wax0,wax1,j3,q7,q6,q8,f3,g0]
           ·rcases step53 T (91) with f8|f8
            ·linarith only[w3,t8,w6,m3,m2,ya,j0,wax0,wax1,j3,q7,q6,q8,j4,f3,g0,f8]
            ·linarith only[w3,t8,w6,m3,m2,t6,ya,j0,wax0,wax1,j3,q6,q8,j4,f3,g0,f8]
          ·exfalso;linarith only[q0,o6]
       ·rcases step53 k (53) with q9|q9
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j4|j4
         ·exfalso;linarith only[w0,ay,ie,lm,high.eq,j0,wax0,q6,q9,j4]
         ·rcases step53 r (44) with f3|f3
          ·exfalso;linarith only[w0,ya,hg,ie,lm,q6,j4,f3]
          ·linarith only[w3,w0,m3,m2,t6,um,ie,high.eq,high.w5,j0,wax0,wax1,j3,q7,q9,f3]
        ·rcases step53 r (44) with j4|j4
         ·exfalso;linarith only[hg,high.eq,wax0,f6,q9,j4]
         ·rcases splitGap53 h.q.hp (by decide) (22) with f3|f3
          ·linarith only[w3,w6,m3,m2,t6,uv,high.eq,j0,wax0,wax1,j3,q7,q8,q9,j4,f3]
          ·linarith only[w3,t8,w6,m3,m2,t6,uv,high.eq,j0,wax0,wax1,j3,q7,q8,q9,f3]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
     ·rcases step53 r (42) with q6|q6
      ·exfalso;linarith only[w0,w1,w8,hg,lm,high.eq,q4,q6]
      ·rcases h.vCases with q8|⟨q8,f2,f6,f7,y8,o1⟩
       ·rcases step53 p (158) with q9|q9
        ·exfalso;linarith only[t9,w0,w1,high.eq,j0,wax0,q4,j9,q3,q9]
        ·rcases step53 k (53) with j4|j4
         ·linarith only[w3,m3,m2,ut,high.eq,j0,wax0,wax1,j3,q0,j6,q3,q6,q8,q9,j4]
         ·linarith only[w3,w6,w8,m3,m2,ut,j0,wax1,q1,j3,q0,j9,q3,q6,q8,j4]
       ·exfalso;linarith only[t9,w1,hg,high.eq,high.w2,q3,q8,f2]
     ·rcases h.vCases with q6|⟨q6,j2,j8,f0,g9,g8⟩
      ·rcases h.highCash64 high with ⟨q8,f2⟩|q8|⟨q8,f2,f6,f7⟩|⟨q8,f2,f6,f7⟩
       ·exfalso;linarith only[q0,q8]
       ·linarith only[w3,t8,w6,m3,m2,ut,high.eq,j0,wax0,wax1,j3,q0,j9,q3,q6,q8]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
        ·exfalso;linarith only[ay,f2,q9]
        ·rcases step53 p (189) with j4|j4
         ·linarith only[w3,m3,m2,ut,ie,high.eq,j0,wax0,wax1,j3,q0,q4,q3,q6,f7,j4]
         ·linarith only[w3,t8,w6,m3,m2,ut,high.eq,j0,wax0,wax1,j3,q0,q4,q6,f2,j4]
       ·linarith only[w3,w6,m3,m2,ut,high.eq,j0,wax0,wax1,j3,q0,q4,q3,q6,f6,f7]
      ·linarith only[w3,w6,m3,m2,t4,ie,high.eq,j0,wax0,wax1,j3,j9,q3,q6,j2,g8]
    ·rcases h.vCases with q3|⟨q3,q7,j7,f1,g5,g2⟩
     ·rcases step53 k (53) with q6|q6
      ·exfalso;linarith only[t9,lm,high.eq,j0,wax0,q4,q3,q6]
      ·linarith only[w3,w6,w8,m3,m2,ut,high.eq,j0,wax0,wax1,j3,q0,j6,j9,q3,q6]
     ·exfalso;linarith only[t9,w6,high.w2,j6,q3,q7]
    ·linarith only[w3,t8,w0,m3,m2,ut,ie,lm,high.eq,j0,wax0,wax1,j3,q0,q4,j9]
    ·linarith only[w3,t8,w0,m3,m2,ut,ie,lm,high.eq,j0,wax0,wax1,j3,q0,q4,j9]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5,f9⟩|⟨q1,q5,j3,j5,f9⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q3,q7⟩:=mixCell
       rcases splitGap53 h.q.hp (by decide) (21) with q6|q6
       ·rcases splitGap53 h.modT (by decide) (55) with q8|q8
        ·linarith only[w3,w4,w8,m3,m2,av,ie,lm,high.eq,high.w2,j0,wax0,q4,q7,q6,q8]
        ·linarith only[w3,w4,w8,m3,m2,t6,av,ie,lm,high.eq,high.w2,j0,wax0,q7,q6,q8]
       ·rcases h.uCases with q8|⟨q8,f2,f6,f7,y8⟩
        ·linarith only[w3,w4,t8,w6,m3,m2,t6,ie,lm,high.eq,j0,wax0,q4,q7,q6,q8]
        ·rcases step53 k (69) with q9|q9
         ·linarith only[w3,w4,w0,m3,m2,t6,um,ie,high.eq,high.w5,j0,wax0,q4,q7,q6,q9]
         ·linarith only[w3,w4,t8,w6,m3,m2,t6,uv,high.eq,j0,eq7,q4,q7,q8,f6,q9]
     ·obtain ⟨q0,q4⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
      ·linarith only[w3,w4,w0,w8,m3,m2,ut,high.eq,high.w2,j0,wax0,q1,q5,j5,q4,q3]
      ·linarith only[w3,w4,w6,m3,m2,ut,ie,high.eq,j0,wax0,q1,q5,j3,j5,q4,q3]
     ·obtain ⟨q0,q4⟩:=mixCell
      rcases h.vCases with q3|⟨q3,q7,j7,f1,g5,g2⟩
      ·linarith only[w3,w4,w6,w8,m3,m2,ut,lm,high.eq,j0,wax0,q1,q5,j5,q4,q3]
      ·exfalso;linarith only[t9,w6,high.w2,j3,q3,q7]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,t8,w0,m3,m2,ut,ie,lm,high.eq,j0,wax0,q1,q5,j5,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,t8,w0,m3,m2,ut,ie,lm,high.eq,j0,wax0,q1,q5,j5,q4]
    ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5,f9⟩|⟨q1,q5,j3,j5,f9⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q3,q7⟩:=mixCell
       linarith only[w3,w4,t8,w6,m3,m2,t6,av,ie,lm,high.eq,high.w2,j0,ge8,q4,q7]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,t8,w6,w0,m3,m2,ut,high.eq,high.w2,j0,ge8,q1,q5,j5,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,w6,m3,m2,ut,ie,lm,high.w2,high.w5,j0,ge8,q1,q5,j5,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,t8,w0,m3,m2,ut,ie,lm,high.eq,j0,ge8,q1,q5,j5,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,t8,w0,m3,m2,ut,ie,lm,high.eq,j0,ge8,q1,q5,j5,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j0 with q1|⟨q1,q5⟩|q1
   ·linarith only[w4,t8,w6,w0,w8,m4,m5,m2,t7,t4,av,high.eq,j0,f4,y2,q1]
   ·linarith only[t8,w6,w0,w8,m4,m5,m2,t7,t4,av,high.eq,j0,f4,y2,q1,q5]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9,g3⟩|⟨q0,q4,j6,j9,g3⟩
    ·rcases h.cash67 with q3|⟨q3,q7⟩
     ·exfalso;linarith only[q0,q3]
     ·linarith only[w4,t8,w6,m3,m2,t6,av,ie,lm,high.eq,high.w2,j0,f4,y2,q1,q7]
    ·linarith only[w4,t8,w6,w0,m3,m2,ut,high.eq,high.w2,j0,f4,y2,q1,q0,q4,j9]
    ·linarith only[w4,w6,m3,m2,ut,ie,lm,high.w2,high.w5,j0,f4,y2,q1,q0,q4,j9]
    ·linarith only[w4,t8,w0,m3,m2,ut,ie,lm,high.eq,j0,f4,y2,q1,q0,q4,j9]
    ·linarith only[w4,t8,w0,m3,m2,ut,ie,lm,high.eq,j0,f4,y2,q1,q0,q4,j9]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j0 with q1|⟨q1,q5,j3⟩|q1
   ·linarith only[w4,t8,w6,w0,w8,m4,m5,m2,t7,t4,av,high.eq,j0,f4,y2,q1]
   ·linarith only[t8,w6,m5,m2,t7,ut,av,yn,ya,lm,high.eq,high.w2,j0,f4,y2,q1,q5]
   ·linarith only[w4,t8,m3,m2,t4,t6,ut,av,ie,lm,high.eq,high.w2,j0,f4,y2,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[w4,t8,w6,w0,w8,m4,m5,m2,t7,t4,av,cm,high.eq,high.w2,f4,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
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
theorem payDrop72x566b0r2:MixRules62 .aux 512 ⟨28483374605,24370909273,-39999997000,8705776228,15698283608,-24404059436,-648720163,0,40000000000,40000000120,598568751,1385242775,-14010769711,40000000010,1061478717,1133473909,54060014⟩ 391859546:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w7:=h.q.hr;have w9:=h.q.hX;have m1:=h.limit;have m2:=h.cz;have m3:=h.bi;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,j1,g1,y6⟩|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5,f9⟩
   ·linarith only[w3,w6,h.q.hs,m3,m2,t7,t4,un,ue,ezr,erz,q2,j1,g1,y6,j5]
   ·linarith only[w3,w6,h.q.hs,m3,t7,t4,un,ue,ezr,erz,q2,j1,g1,y6,j5,f9]
  ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
   ·exfalso;linarith only[t8,w0,w1,m4,m5,az,hz.hw,q2,q1]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·exfalso;linarith only[q1,q0]
    ·have mixZ:=pickZero73_1 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩|⟨q3,q7,j7⟩
     ·linarith only[w3,w4,w9,w7,m3,m2,t6,re,ur,ezr,erz,az,hz.hw,q2,j1,q4,q7]
     ·linarith only[w3,w4,w9,w7,m3,t6,re,ur,ezr,erz,az,hz.hw,q2,j1,q4,q7,j7]
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩
    ·rcases h.cash67 with q3|⟨q3,q7⟩
     ·exfalso;linarith only[q0,q3]
     ·have mixZ:=pickZero73_1 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩|⟨q6,j2,j8⟩
      ·linarith only[w3,w4,w9,w1,w7,m3,m2,re,ezr,erz,az,hz.hw,q2,j1,q1,q7,j2]
      ·linarith only[w3,w4,w9,w1,w7,m3,re,ezr,erz,az,hz.hw,q2,j1,q1,q7,j2,j8]
    ·rcases h.vCases with q3|⟨q3,q7,j7,f1,g5,g2⟩
     ·have mixZ:=pickZero73_1 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩|⟨q6,j2,j8⟩
      ·linarith only[w3,w4,w9,t9,m3,m2,m1,re,ut,ez,q2,j1,q1,q0,q4,q3,j2]
      ·linarith only[w3,w4,w9,t9,m3,m1,re,ut,ez,q2,j1,q1,q0,q4,q3,j2,j8]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      have mixZ:=pickZero73_1 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩|⟨q6,j2,j8⟩
      ·linarith only[w3,w4,w9,m4,m3,m2,t4,q2,j1,q1,q4,q3,q7,g2,ve,vr,j2]
      ·linarith only[w3,w4,w9,w6,m3,t4,q2,j1,q1,q4,q3,q7,g2,ve,vr,j2,j8]
    ·have mixZ:=pickZero73_1 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩|⟨q3,q7,j7⟩
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j2⟩|q6|q6|q6
      ·exfalso;linarith only[q0,q6]
      ·exfalso;linarith only[q4,q6]
      ·linarith only[w3,w4,w9,t8,w0,w7,m3,m2,ut,erz,q2,j1,q0,j6,j9,q7,q6]
      ·linarith only[w3,w4,w9,t8,w0,w7,m3,m2,m1,ut,ez,erz,q2,j1,q0,q7,q6]
      ·linarith only[w3,w4,w9,t8,w7,m3,m2,m1,ut,ez,ezr,erz,q2,j1,q0,q7,j2]
      ·linarith only[w3,w4,w9,t8,w0,w7,m3,m2,ut,ez,erz,q2,j1,q0,j6,q7,q6]
      ·linarith only[w3,w4,w9,t8,w7,m3,m2,m1,ut,ez,ezr,erz,q2,j1,q0,q7,q6]
      ·linarith only[w3,w4,w9,t8,w0,w7,m3,m2,m1,ut,ez,erz,q2,j1,q0,q7,q6]
     ·linarith only[w3,w4,w9,t8,w0,w7,m3,m1,ut,ez,erz,q2,j1,q0,j9,q7,j7]
    ·have mixZ:=pickZero73_1 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩|⟨q3,q7,j7⟩
     ·rcases h.zero66 with q6|q6|q6|q6
      ·exfalso;linarith only[q0,q6]
      ·exfalso;linarith only[q4,q6]
      ·rcases h.vCases with q8|⟨q8,f2,f6,f7,y8,o1⟩
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f5⟩|q9|q9|q9
        ·exfalso;linarith only[q0,q9]
        ·exfalso;linarith only[q4,q9]
        ·rcases h.zero67 with j4|j4|j4|⟨j4,g6⟩|j4|j4|j4
         ·exfalso;linarith only[q0,j4]
         ·exfalso;linarith only[q4,j4]
         ·linarith only[w3,w4,w9,t8,w7,m3,m2,ut,erz,q2,j1,q0,j9,q7,q8,q9,j4]
         ·linarith only[w3,w4,w9,w7,m3,m2,ut,erz,q2,j1,q0,j9,q7,q6,q8,q9,g6]
         ·linarith only[w3,w4,w9,w7,m3,m2,ut,erz,q2,j1,q0,j9,q7,q6,q8,q9,j4]
         ·linarith only[w3,w4,w9,w7,m3,m2,ut,erz,q2,j1,q0,j9,q7,q6,q8,q9,j4]
         ·linarith only[w3,w4,w9,w7,m3,m2,ut,erz,q2,j1,q0,j9,q7,q6,q8,q9,j4]
        ·linarith only[w3,w4,w9,t8,w0,w7,m3,m2,m1,ut,ez,erz,q2,j1,q0,q7,q9]
        ·linarith only[w3,w4,w9,t8,w7,m3,m2,m1,ut,ez,erz,q2,j1,q0,q7,q8,f5]
        ·linarith only[w3,w4,w9,t8,w7,m3,m2,ut,ez,erz,q2,j1,q0,j9,q7,q8,q9]
        ·linarith only[w3,w4,w9,t8,w7,m3,m2,m1,ut,ez,erz,q2,j1,q0,q7,q8,q9]
        ·linarith only[w3,w4,w9,t8,w0,w7,m3,m2,m1,ut,ez,erz,q2,j1,q0,q7,q9]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
        linarith only[w3,w4,w9,w6,m3,m2,t4,q2,j1,j9,q7,q6,q8,f2,o1,vr,vw]
      ·linarith only[w3,w4,w9,t9,w6,m3,m2,t4,un,ez,ezr,erz,q2,j1,j9,q7,q6]
     ·linarith only[w3,w4,w9,t9,w6,m3,m1,t4,un,ez,ezr,erz,q2,j1,j9,q7,j7]
    ·have mixZ:=pickZero73_1 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩|⟨q3,q7,j7⟩
     ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,ut,ez,erz,q2,j1,q0,j6,j9,q7]
     ·linarith only[w3,w4,w9,w0,w1,w7,m3,ut,ez,erz,q2,j1,q0,j6,j9,q7,j7]
    ·rcases h.vCases with q3|⟨q3,q7,j7,f1,g5,g2⟩
     ·have mixZ:=pickZero73_1 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩|⟨q6,j2,j8⟩
      ·rcases h.alignedZero73 q0 q4 with ⟨q8,alignedPay⟩|⟨⟨q8,f2⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
       ·rcases alignedPay with q9|q9
        ·linarith only[w3,w4,w9,t8,w7,m3,m2,ut,erz,q2,j1,q0,j9,q3,j2,q8,q9]
        ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,j1,q0,j2,q9]
       ·rcases alignedPay with q9|⟨q9,f5⟩
        ·linarith only[w3,w4,w9,w7,m3,m2,re,ut,erz,q2,j1,q0,j9,q3,j2,f2,q9]
        ·linarith only[w3,w4,w9,w1,w7,m3,m2,m1,ut,ez,erz,q2,j1,q0,q3,j2,f5]
       ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,ut,erz,q2,j1,q0,j9,j2,q8]
       ·rcases alignedPay with q9|q9
        ·linarith only[w3,w4,w9,w7,m3,m2,re,ut,erz,q2,j1,q0,j9,q3,j2,q8,q9]
        ·linarith only[w3,w4,w9,t8,w1,w7,m3,m2,m1,ut,erz,q2,j1,q0,q3,j2,q9]
       ·rcases alignedPay with q9|q9
        ·linarith only[w3,w4,w9,w7,m3,m2,re,ut,erz,q2,j1,q0,j9,q3,j2,q8,q9]
        ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,j1,q0,j2,q9]
      ·linarith only[w3,w4,w9,m3,m1,re,ut,ue,ez,q2,j1,q1,q0,j9,q3,j2,j8]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      have mixZ:=pickZero73_1 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩|⟨q6,j2,j8⟩
      ·rcases h.zero67 with q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
       ·exfalso;linarith only[q0,q8]
       ·exfalso;linarith only[q4,q8]
       ·linarith only[w3,w4,w9,w6,m3,m2,t4,q2,j1,j9,q3,q7,g2,ve,vr,j2,q8]
       ·linarith only[w3,w4,w9,w6,m3,m2,t4,q2,j1,j9,q3,q7,g2,ve,vr,j2,f2]
       ·linarith only[w3,w4,w9,w6,m3,m2,t4,q2,j1,j9,q3,q7,g2,ve,vr,j2,q8]
       ·linarith only[w3,w4,w9,w6,m3,m2,t4,q2,j1,j9,q3,q7,g2,ve,vr,j2,q8]
       ·linarith only[w3,w4,w9,w6,m3,m2,t4,q2,j1,j9,q3,q7,g2,ve,vr,j2,q8]
      ·linarith only[w3,w4,w9,w6,m3,t4,q2,j1,q1,j9,q3,q7,g2,ve,vr,j2,j8]
    ·rcases h.vCases with q3|⟨q3,q7,j7,f1,g5,g2⟩
     ·have mixZ:=pickZero73_1 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩|⟨q6,j2,j8⟩
      ·rcases h.alignedZero73 q0 q4 with ⟨q8,alignedPay⟩|⟨⟨q8,f2⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
       ·rcases alignedPay with q9|q9
        ·linarith only[w3,w4,w9,w7,m3,m2,ut,erz,hz.hw,q2,j1,q0,j9,q3,j2,q8,q9]
        ·linarith only[w3,w4,w9,t8,w0,w7,m3,m2,m1,ut,ez,erz,q2,j1,q0,j2,q9]
       ·rcases alignedPay with q9|⟨q9,f5⟩
        ·linarith only[w3,w4,w9,w7,m3,m2,re,ut,erz,q2,j1,q0,j9,q3,j2,f2,q9]
        ·linarith only[w3,w4,w9,w1,w7,m3,m2,m1,ut,ez,erz,q2,j1,q0,q3,j2,f5]
       ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,ut,erz,q2,j1,q0,j9,j2,q8]
       ·rcases alignedPay with q9|q9
        ·linarith only[w3,w4,w9,w7,m3,m2,re,ut,erz,q2,j1,q0,j9,q3,j2,q8,q9]
        ·linarith only[w3,w4,w9,t8,w1,w7,m3,m2,m1,ut,erz,q2,j1,q0,q3,j2,q9]
       ·rcases alignedPay with q9|q9
        ·linarith only[w3,w4,w9,w7,m3,m2,re,ut,erz,q2,j1,q0,j9,q3,j2,q8,q9]
        ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,m1,ut,erz,q2,j1,q0,j2,q9]
      ·linarith only[w3,w4,w9,m3,m1,re,ut,ue,ez,q2,j1,q1,q0,j9,q3,j2,j8]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      have mixZ:=pickZero73_1 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩|⟨q6,j2,j8⟩
      ·rcases h.zero67 with q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
       ·exfalso;linarith only[q0,q8]
       ·exfalso;linarith only[q4,q8]
       ·linarith only[w3,w4,w9,w6,m3,m2,t4,q2,j1,j9,q3,q7,g2,ve,vr,j2,q8]
       ·linarith only[w3,w4,w9,w6,m3,m2,t4,q2,j1,j9,q3,q7,g2,ve,vr,j2,f2]
       ·linarith only[w3,w4,w9,w6,m3,m2,t4,q2,j1,j9,q3,q7,g2,ve,vr,j2,q8]
       ·linarith only[w3,w4,w9,w6,m3,m2,t4,q2,j1,j9,q3,q7,g2,ve,vr,j2,q8]
       ·linarith only[w3,w4,w9,w6,m3,m2,t4,q2,j1,j9,q3,q7,g2,ve,vr,j2,q8]
      ·linarith only[w3,w4,w9,w6,m3,t4,q2,j1,q1,j9,q3,q7,g2,ve,vr,j2,j8]
  ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
   ·exfalso;linarith only[t8,w0,w1,m4,m5,az,hz.hw,q2,q1]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·exfalso;linarith only[q1,q0]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,w9,w7,m3,m2,t6,re,ur,ezr,erz,az,hz.hw,q2,j1,q4,q7]
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩
    ·rcases h.cash67 with q3|⟨q3,q7⟩
     ·exfalso;linarith only[q0,q3]
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩
      ·linarith only[w3,w4,w9,w1,w7,m3,m2,re,ezr,erz,az,hz.hw,q2,j1,q1,q7,j2]
    ·rcases h.vCases with q3|⟨q3,q7,j7,f1,g5,g2⟩
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩
      ·linarith only[w3,w4,w9,t9,m3,m2,m1,re,ut,ez,q2,j1,q1,q0,q4,q3,j2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩
      ·linarith only[w3,w4,w9,w6,m3,m2,t4,q2,j1,q1,q4,q3,q7,g2,ve,vr,j2]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,w9,t8,w0,w7,m3,m2,m1,ut,ez,erz,q2,j1,q0,j9,q7]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,t4,un,ez,ezr,erz,q2,j1,j9,q7]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,ut,ez,erz,q2,j1,q0,j6,j9,q7]
    ·rcases h.vCases with q3|⟨q3,q7,j7,f1,g5,g2⟩
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩
      ·linarith only[w3,w4,w9,m3,m2,m1,re,ut,ue,ez,q2,j1,q1,q0,j9,q3,j2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩
      ·linarith only[w3,w4,w9,w6,m3,m2,t4,q2,j1,q1,j9,q3,q7,g2,ve,vr,j2]
    ·rcases h.vCases with q3|⟨q3,q7,j7,f1,g5,g2⟩
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩
      ·linarith only[w3,w4,w9,m3,m2,m1,re,ut,ue,ez,q2,j1,q1,q0,j9,q3,j2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩
      ·linarith only[w3,w4,w9,w6,m3,m2,t4,q2,j1,q1,j9,q3,q7,g2,ve,vr,j2]
  ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
   ·exfalso;linarith only[t8,w0,w1,m4,m5,az,hz.hw,q2,q1]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·exfalso;linarith only[q1,q0]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,w9,w7,m3,m2,t6,re,ur,ezr,erz,az,hz.hw,q2,j1,q4,q7]
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩
    ·rcases h.cash67 with q3|⟨q3,q7⟩
     ·exfalso;linarith only[q0,q3]
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩
      ·linarith only[w3,w4,w9,w1,w7,m3,m2,re,ezr,erz,az,hz.hw,q2,j1,q1,q7,j2]
    ·rcases h.vCases with q3|⟨q3,q7,j7,f1,g5,g2⟩
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩
      ·linarith only[w3,w4,w9,t9,m3,m2,m1,re,ut,ez,q2,j1,q1,q0,q4,q3,j2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩
      ·linarith only[w3,w4,w9,w6,m3,m2,t4,q2,j1,q1,q4,q3,q7,g2,ve,vr,j2]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,w9,t8,w0,w7,m3,m2,m1,ut,ez,erz,q2,j1,q0,j9,q7]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,w9,t9,w6,m3,m2,m1,t4,un,ez,ezr,erz,q2,j1,j9,q7]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,ut,ez,erz,q2,j1,q0,j6,j9,q7]
    ·rcases h.vCases with q3|⟨q3,q7,j7,f1,g5,g2⟩
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩
      ·linarith only[w3,w4,w9,m3,m2,m1,re,ut,ue,ez,q2,j1,q1,q0,j9,q3,j2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩
      ·linarith only[w3,w4,w9,w6,m3,m2,t4,q2,j1,q1,j9,q3,q7,g2,ve,vr,j2]
    ·rcases h.vCases with q3|⟨q3,q7,j7,f1,g5,g2⟩
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩
      ·linarith only[w3,w4,w9,m3,m2,m1,re,ut,ue,ez,q2,j1,q1,q0,j9,q3,j2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,auxSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩
      ·linarith only[w3,w4,w9,w6,m3,m2,t4,q2,j1,q1,j9,q3,q7,g2,ve,vr,j2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q1,q5,j3⟩|⟨q1,q5,j3⟩|⟨q1,q5⟩
   ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
    ·rcases h.fix with q3|⟨q3,q7,j7⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with q6|q6
      ·exfalso;linarith only[w0,ez,kwz,q2,q6]
      ·rcases h.zeros60 with ⟨q8,f2⟩|⟨q8,f2⟩|⟨q8,f2,f6,f7⟩|⟨q8,f2,f6,f7⟩|⟨q8,f2,f6,f7⟩|⟨q8,f2,f6,f7⟩|⟨q8,f2,f6,f7⟩
       ·exfalso;linarith only[q3,q8]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
        ·rcases step53 r (128) with j4|j4
         ·linarith only[w3,w4,w6,m3,m5,m2,t7,ut,j1,q1,q5,j3,q0,q3,q6,j4]
         ·linarith only[w3,w4,t9,w6,m3,m2,t7,ut,ay,j1,q1,q5,j3,q0,q3,f2,q9,j4]
        ·rcases step53 w (0) with j4|j4
         ·linarith only[w3,w4,w6,h.q.hK,m3,m2,t7,ut,j1,q1,q5,j3,q0,q3,q6,j4]
         ·linarith only[w3,w4,t9,w0,m4,m5,m2,t7,ut,ez,q2,j1,q5,j3,q3,j4]
       ·linarith only[w3,w4,t9,m4,m5,m2,t6,ut,ez,q2,j1,q5,j3,q0,q3,f2,f6]
       ·linarith only[w3,w4,t9,w6,m4,m5,m2,ut,q2,j1,q5,j3,q0,q3,f2,f6,f7]
       ·linarith only[w3,w4,t9,m4,m5,m2,t6,ut,ez,q2,j1,q5,j3,q0,q3,f2,f6]
       ·linarith only[w3,w4,t9,w6,m4,m5,m2,ut,q2,j1,q5,j3,q0,q3,f2,f6,f7]
       ·linarith only[w3,w4,t9,m4,m5,m2,ut,ez,q2,j1,q5,j3,q0,q3,f2,f6,f7]
     ·rcases h.uCases with q6|⟨q6,j2,j8,f0,g9⟩
      ·rcases splitGap53 h.q.hp (by decide) (63) with q8|q8
       ·exfalso;linarith only[w0,ez,kwz,q2,q8]
       ·rcases splitGap53 h.modT (by decide) (0) with q9|q9
        ·exfalso;linarith only[q3,q6,q9]
        ·rcases step53 w (0) with j4|j4
         ·linarith only[w3,w4,w6,m3,m2,t7,kwz,j1,q1,q5,j3,q0,q6,q8,q9,j4]
         ·linarith only[w3,w4,t9,w0,m4,m5,m2,t7,ez,q2,j1,q5,j3,q6,q9,j4]
      ·rcases h.cash67 with q8|⟨q8,f2⟩
       ·exfalso;linarith only[q3,q8]
       ·rcases splitGap53 h.q.hp (by decide) (63) with q9|q9
        ·exfalso;linarith only[w0,ez,kwz,q2,q9]
        ·rcases step53 T (10) with j4|j4
         ·linarith only[w3,w4,t9,w6,m3,m2,uk,q2,j1,q5,j3,q0,q6,j8,f2,q9,j4]
         ·linarith only[w3,w4,t9,w6,m3,m2,t7,um,uk,j1,q1,q5,j3,q0,q9,j4]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases h.neg hz with q3|⟨q3,q7⟩
     ·linarith only[w3,w4,w6,m3,m2,t7,t4,q2,j1,q5,j3,q0,j9,g4,ve,q3]
     ·rcases splitGap53 h.q.hp (by decide) (64) with q6|q6
      ·exfalso;linarith only[q2,q0,ve,q7,q6]
      ·linarith only[w3,w4,t8,w6,m3,m2,t7,t4,j1,q1,q5,j3,q0,g4,q3,q6]
   ·linarith only[w3,w4,w9,w6,m3,t7,ut,uv,uk,ez,kz,kwz,q2,j1,q5,j3]
   ·linarith only[w3,w4,w9,w6,m3,m2,t7,ut,uv,uk,ez,kz,kwz,j1,q1,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have w4:=h.q.hL;have w6:=h.q.hi;have w9:=h.q.hX;have m2:=h.cz;have m3:=h.bi;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1,g1⟩|⟨q2,j1,g1⟩|⟨q2,j1⟩
  ·rcases hf with q1|q1
   ·obtain ⟨q0,q4⟩:=jointFarLeft73 mix q2
    linarith only[w4,w9,h.q.he.2,w6,m3,m2,t7,t6,ut,uv,av,uk,cm,hg,ie,j1,q1,q4]
   ·obtain ⟨q0,q4⟩:=jointFarLeft73 mix q2
    linarith only[w4,w9,t8,w6,h.q.ha,h.b0,m5,m2,t7,t4,av,cm,hg,ie,q2,j1,q1,q4]
  ·rcases hf with q1|q1
   ·rcases h.far1 hg more q2 with q0|q0
    ·obtain ⟨q3,q7,j7⟩:=jointFarOne73 mix q2 (by decide)
     linarith only[w4,t8,w6,m3,m5,m2,t7,ut,uv,cm,hg,ie,q2,j1,q1,q0,j7]
    ·rcases h.bucket hg with q3|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
     ·exfalso;linarith only[q0,q3]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,w9,t8,w6,m3,m5,m2,t7,ut,uv,ie,q2,j1,q1,q0,q7,j8]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,w9,t8,w6,m3,m5,m2,t7,ut,uv,ie,q2,j1,q1,q3,q7,j8]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,w9,t8,w6,m3,m5,m2,t7,ut,uv,ie,q2,j1,q1,q3,q7,j8]
   ·rcases h.far1 hg more q2 with q0|q0
    ·obtain ⟨q3,q7,j7⟩:=jointFarOne73 mix q2 (by decide)
     linarith only[w4,t8,w6,h.b0,m5,m2,t7,t4,un,av,cm,hg,ie,q2,j1,q1,q0,j7]
    ·rcases h.bucket hg with q3|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
     ·exfalso;linarith only[q0,q3]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,w9,t8,w6,h.b0,m5,m2,t7,t4,un,av,ie,q2,j1,q1,q0,q7,j8]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,w9,t8,w6,h.b0,m5,m2,t7,t4,un,av,ie,q2,j1,q1,q3,q7,j8]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,w9,t8,w6,h.b0,m5,m2,t7,t4,un,av,ie,q2,j1,q1,q3,q7,j8]
  ·rcases id hp with q1|⟨q1,q5⟩|q1
   ·exfalso;linarith only[q2,q1]
   ·rcases jointFarTwo73 mix q2 hp (by decide) with ⟨q0,q4,j6⟩|⟨q0,q4⟩
    ·linarith only[w9,w6,m3,m5,m2,t7,um,ut,cm,hg,ie,gr,her,q2,g1,q5,j6]
    ·exfalso;linarith only[q1,q0]
   ·rcases jointFarTwo73 mix q2 hp (by decide) with ⟨q0,q4,j6⟩|⟨q0,q4⟩
    ·exfalso;linarith only[q1,q0]
    ·linarith only[w4,w9,h.q.he.2,w6,m3,m2,t6,ut,uv,av,cm,hg,ie,her,hw,g1,q1,q4]
  ·obtain ⟨q1,q5⟩:=jointFarRest73 mix q2 (by decide) (by decide)
   linarith only[w4,w9,w6,h.q.hv.2,m3,m2,t6,ut,uv,av,cm,hg,ie,her,hw,q2,g1,q5]
  ·obtain ⟨q1,q5⟩:=jointFarRest73 mix q2 (by decide) (by decide)
   linarith only[w4,w9,w6,h.q.hv.2,m3,m2,t6,ut,uv,av,cm,hg,ie,her,hw,q2,j1,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t8:=h.q.he.1;have w3:=h.q.hc;have w6:=h.q.hi;have m2:=h.cz;have m3:=h.bi;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) j0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q3,q7⟩:=mixCell
     linarith only[w3,t8,w6,m4,m5,m2,t7,t4,un,av,hg,ie,hk,hL,hX,wax1,q1,q3,q7]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      obtain ⟨q6,j2⟩:=mixCell
      linarith only[w3,t8,w6,m3,m5,m2,t7,ut,uv,hg,ie,hk,hL,hX,wax1,q1,q6,j2]
     ·have q3:=q1
      obtain ⟨q6,j2⟩:=mixCell
      exfalso;linarith only[hg,q4,q6]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q3,q7,j7,f1⟩:=mixCell
     linarith only[w3,t8,w6,m4,m5,m2,t7,t4,un,av,hg,ie,hk,wax1,wax2,wax3,q1,q3,f1]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      obtain ⟨q6,j2,j8,f0⟩:=mixCell
      linarith only[w3,t8,w6,m3,m5,m2,t7,ut,uv,hg,ie,hk,wax1,wax2,wax3,q1,q6,f0]
     ·have q3:=q1
      obtain ⟨q6,j2,j8,f0⟩:=mixCell
      exfalso;linarith only[hg,q4,q6]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q3,q7,j7,f1⟩:=mixCell
     linarith only[w3,t8,w6,m4,m5,m2,t7,t4,un,av,hg,ie,hk,wax1,wax2,wax3,q1,q3,f1]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      obtain ⟨q6,j2,j8,f0⟩:=mixCell
      rcases step53 w (170) with q8|q8
      ·rcases h.vCases with q9|⟨q9,f5,y0,y1,o2,o0⟩
       ·rcases h.fix with j4|⟨j4,g6,o7⟩
        ·linarith only[w3,t8,m3,m2,t7,ut,ie,hk,j0,wax1,wax2,wax3,q1,q0,f0,q8,q9,j4]
        ·rcases h.cash67 with f3|⟨f3,y4⟩
         ·exfalso;linarith only[j4,f3]
         ·rcases step53 T (9) with g0|g0
          ·rcases splitGap53 h.modT (by decide) (1) with f8|f8
           ·linarith only[w3,t8,w6,m3,m2,um,av,hk,j0,wax1,wax2,wax3,q1,q0,f0,q8,q9,y4,f8]
           ·linarith only[w3,t8,m3,m2,t7,ie,hk,j0,wax1,wax2,wax3,q1,q0,f0,q8,q9,g0,f8]
          ·linarith only[w3,t8,m3,m2,t7,um,ie,hk,j0,wax1,wax2,wax3,q1,q0,f0,q8,q9,g0]
       ·have vr:=hv q9
        rcases splitGap53 h.q.hp (by decide) (127) with j4|j4
        ·exfalso;linarith only[h.q.he.2,h.q.hv.2,q1,q0,q9,j4]
        ·linarith only[w3,w6,m3,m2,t7,t4,ie,hk,j0,wax1,wax2,wax3,f0,q8,q9,o0,j4]
      ·rcases step53 k (85) with q9|q9
       ·rcases step53 e (0) with j4|j4
        ·exfalso;linarith only[h.q.hv.1,m4,m5,ie,q8,q9,j4]
        ·linarith only[w3,h.q.hv.2,m4,m5,m2,t7,ut,uv,hk,j0,wax1,wax2,wax3,q1,q0,f0,q8,j4]
       ·linarith only[w3,w6,m3,m5,m2,t7,ut,uv,ie,hk,j0,wax1,wax2,wax3,f0,q8,q9]
     ·have q3:=q1
      obtain ⟨q6,j2,j8,f0⟩:=mixCell
      exfalso;linarith only[hg,q4,q6]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q3,q7,j7⟩:=mixCell
     linarith only[w3,t8,w6,h.q.hr,m4,m5,m2,t7,t4,un,av,hg,hk,rv,lmu,xmu,wax2,q1,j7]
    ·have q0:=q1
     obtain ⟨q3,q7,j7⟩:=mixCell
     linarith only[w3,t8,w6,m3,m5,m2,t7,ut,ur,ie,hk,rv,j0,wax0,wax1,wax2,j7]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith only[t8,w6,h.q.ha,m4,m5,m2,t7,t4,av,cm,ie,hs,hX,lmu2,xmu2,j0,y2,y,q1,q0]
    ·linarith only[t8,w6,m4,m5,m2,t7,t4,un,av,cm,ie,hk,lmu2,xmu2,lmu,j0,y2,y,q1,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
    ·rcases nu with q3|q3
     ·linarith only[t8,w6,m4,m5,m2,t7,t4,un,av,cm,ie,hs,lmu,xmu,j0,y2,y,q1,q0,q3]
     ·linarith only[t8,w6,m3,m5,m2,t7,ut,uv,cm,ie,hk,lmu2,xmu2,j0,y2,y,q1,q0,q3]
    ·rcases nu with q3|q3
     ·linarith only[t8,w6,m4,m5,m2,t7,t4,un,av,cm,ie,hs,rv,lmu,xmu,j0,y2,y,q4,q3]
     ·linarith only[t8,w6,m3,m5,m2,t7,ut,ur,cm,ie,hk,rv,xmu2,j0,y2,y,q0,q4,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w8:=h.q.ha;have w9:=h.q.hX;have m2:=h.cz;have m3:=h.bi;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f4⟩|⟨j0,f4⟩|⟨j0,f4⟩
  ·have paired:=mainBands73 (by decide) (one j0) (mainY j0) (mainY j0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[w0,w1,w8,m4,m5,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[w0,w1,w8,m4,m5,hg,hw,high.eq,wax0]
   ·obtain ⟨q1,q5,j3⟩:=mixCell
    linarith only[w3,w9,w0,m4,m5,m2,t7,t4,un,av,hg,ie,hw,high.eq,wax0,wax1,wax2,j3]
   ·obtain ⟨q1,q5⟩:=mixCell
    linarith only[w3,w4,w9,t8,w6,m4,m5,m2,t7,t4,un,av,hg,ie,high.eq,wax0,wax1,q5]
   ·obtain ⟨q1,q5,j3,j5⟩:=mixCell
    linarith only[w3,t8,w6,m4,m5,m2,t7,t4,un,av,hg,ie,high.eq,wax0,wax1,wax2,wax3,j5]
   ·obtain ⟨q1,q5,j3⟩:=mixCell
    rcases step53 r (358) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (178) with q3|q3
     ·exfalso;linarith only[t9,w0,w1,w8,m4,m5,hg,high.eq,wax0,q3]
     ·exfalso;linarith only[w0,w8,m4,m5,hg,ie,high.eq,wax0,q0,q3]
    ·rcases h.vCases with q3|⟨q3,q7,j7,f1,g5,g2⟩
     ·rcases h.uCases with q6|⟨q6,j2,j8,f0,g9⟩
      ·rcases splitGap53 h.q.hp (by decide) (179) with q8|q8
       ·linarith only[w3,w4,w6,m4,m2,t7,t4,la,high.eq,j0,wax0,wax1,wax2,j3,q0,q3,q6,q8]
       ·linarith only[w3,w4,t8,w6,m3,m5,m2,t7,t4,j0,wax0,wax1,wax2,j3,q3,q6,q8]
      ·rcases step53 k (333) with q8|q8
       ·linarith only[w3,w4,w0,m4,m5,m2,t7,um,hg,ie,high.eq,wax0,wax1,wax2,j3,j2,j8,q8]
       ·linarith only[w3,w4,t8,w6,m3,m2,t7,um,hg,high.eq,wax0,wax1,wax2,j3,q3,j2,j8,q8]
     ·rcases splitGap53 h.q.hp (by decide) (179) with q6|q6
      ·exfalso;linarith only[t9,hg,high.eq,wax0,q7,f1,q6]
      ·linarith only[w3,w4,w6,m3,m2,t4,t6,ie,high.eq,j0,wax0,wax1,wax2,j3,q3,q7,g2,q6]
   ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5,f9⟩|⟨q1,q5,j3,j5,f9⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·exfalso;linarith only[q1,q0]
     ·obtain ⟨q3,q7,j7,_⟩:=mixCell
      linarith only[w3,w9,t8,w6,m3,m2,t6,av,ie,lm,high.eq,high.w2,j0,wax0,wax1,wax2,q4,j7]
    ·obtain ⟨q0,q4,j6,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (170) with q3|q3
     ·rcases step53 p (1653) with q6|q6
      ·exfalso;linarith only[t9,w0,w1,high.eq,j0,wax0,q5,j5,q3,q6]
      ·linarith only[w3,w9,w0,w8,m3,m2,ut,hg,high.eq,high.w2,wax0,wax1,wax2,q1,j3,j6,q3,q6]
     ·rcases h.vCases with q6|⟨q6,j2,j8,f0,g9,g8⟩
      ·rcases step53 p (1679) with q8|q8
       ·linarith only[w3,w9,m3,m2,ut,ie,high.eq,j0,wax0,wax1,wax2,q1,q5,j5,j6,q3,q6,q8]
       ·linarith only[w3,w9,t8,w6,m3,m2,ut,high.eq,j0,wax0,wax1,wax2,q1,q5,j6,q3,q6,q8]
      ·linarith only[w3,w9,w6,m3,m2,t4,ie,high.eq,j0,wax0,wax1,wax2,j5,j6,q3,q6,j2,g8]
    ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
     ·obtain ⟨q3,q7,j7,_⟩:=mixCell
      linarith only[w3,w9,w6,w8,m3,m2,ut,lm,high.eq,j0,wax0,wax1,wax2,q1,q5,j5,q0,j7]
     ·exfalso;linarith only[t9,w6,high.w2,j3,q0,q4]
    ·obtain ⟨q0,q4,j6,_⟩:=mixCell
     linarith only[w3,w9,t8,w0,m3,m2,ut,ie,lm,high.eq,j0,wax0,wax1,wax2,q1,q5,j5,j6]
    ·obtain ⟨q0,q4,j6,_⟩:=mixCell
     linarith only[w3,w9,t8,w0,m3,m2,ut,ie,lm,high.eq,j0,wax0,wax1,wax2,q1,q5,j5,j6]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5,f9⟩|⟨q1,q5,j3,j5,f9⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q3,q7⟩:=mixCell
       linarith only[w3,w4,w9,t8,w6,m3,m2,t6,av,ie,lm,high.eq,high.w2,j0,wax0,y7,q4,q7]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,w9,t8,w0,m3,m2,ut,ie,high.eq,high.w2,j0,wax0,y7,q1,q5,j5,q4]
     ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
      ·obtain ⟨q3,q7⟩:=mixCell
       linarith only[w3,w4,w9,w6,w8,m3,m2,ut,lm,high.eq,j0,wax0,y7,q1,q5,j5,q0,q7]
      ·exfalso;linarith only[t9,w6,high.w2,j3,q0,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,w9,t8,w0,m3,m2,ut,ie,lm,high.eq,j0,wax0,y7,q1,q5,j5,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,w9,t8,w0,m3,m2,ut,ie,lm,high.eq,j0,wax0,y7,q1,q5,j5,q4]
    ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5,f9⟩|⟨q1,q5,j3,j5,f9⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q3,q7⟩:=mixCell
       linarith only[w3,w4,w9,t8,w6,m3,m2,t6,av,ie,lm,high.eq,high.w2,j0,wax1,ge8,q4,q7]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,w9,t8,w0,m3,m2,ut,ie,high.eq,high.w2,j0,wax1,ge8,q1,q5,j5,q4]
     ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
      ·obtain ⟨q3,q7⟩:=mixCell
       linarith only[w3,w4,w9,w6,w8,m3,m2,ut,lm,high.eq,j0,wax1,ge8,q1,q5,j5,q0,q7]
      ·exfalso;linarith only[t9,w6,high.w2,j3,q0,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,w9,t8,w0,m3,m2,ut,ie,lm,high.eq,j0,wax1,ge8,q1,q5,j5,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,w9,t8,w0,m3,m2,ut,ie,lm,high.eq,j0,wax1,ge8,q1,q5,j5,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[w4,w9,t8,w6,m4,m5,m2,t7,t4,un,av,lm,high.eq,high.w2,j0,f4,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[w4,w9,t8,w6,m4,m5,m2,t7,t4,un,av,lm,high.eq,high.w2,j0,f4,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[w4,w9,t8,w6,m4,m5,m2,t7,t4,un,av,lm,high.eq,high.w2,j0,f4,y,y2]
theorem payDrop72x566b1r1:MixRules62 .aux 512 ⟨34952697272,13779730243,-39999997000,10306600117,12536744275,-22843343992,-1687653692,0,5599945365,120,155490301,2781210362,-11570208831,2905037592,715289234,60291698,140637788⟩ 484172930:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w7:=h.q.hr;have w9:=h.q.hX;have m1:=h.limit;have m2:=h.cz;have m3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,j1,g1,y6⟩|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5,f9⟩
   ·linarith only[w3,w6,m3,m2,t7,t4,h.oddLimit,re,un,yn,ezr,erz,q2,j1,g1,y6,j5]
   ·linarith only[w3,w6,m3,t7,t4,h.oddLimit,re,un,yn,ezr,erz,q2,j1,g1,y6,j5,f9]
  ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·exfalso;linarith only[q1,q0]
    ·have mixZ:=pickZero73_1 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩|⟨q3,q7,j7⟩
     ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,ezr,erz,az,q2,j1,q1,q4,q7]
     ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,ezr,erz,az,q2,j1,q1,q4,q7,j7]
   ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
    ·have mixZ:=pickZero73_1 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩|⟨q3,q7,j7⟩
     ·linarith only[w3,w4,w9,t9,m3,m2,m1,re,ut,rb,ez,q2,j1,q1,q5,q0,q7]
     ·linarith only[w3,w4,w9,t9,m3,m1,re,ut,rb,ez,q2,j1,q1,q5,q0,q7,j7]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     have mixZ:=pickZero73_1 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩|⟨q3,q7,j7⟩
     ·linarith only[w3,w4,w9,w6,m3,m2,t4,rb,q2,j1,q5,q0,q4,g4,ve,vr,q7]
     ·linarith only[w3,w4,w9,w6,m3,t4,rb,q2,j1,q5,q0,q4,g4,ve,vr,q7,j7]
   ·have mixZ:=pickZero73_1 (by decide) q2 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q0,q4⟩|⟨q0,q4,j6⟩
    ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,q7⟩|q3|q3|q3
     ·exfalso;linarith only[q1,q3]
     ·exfalso;linarith only[q5,q3]
     ·linarith only[w3,w4,w9,w0,w7,m3,m2,t4,un,ezr,erz,q2,j1,j3,j5,q4,q3]
     ·linarith only[w3,w4,w9,t8,w7,m3,m2,m1,ut,ez,ezr,erz,q2,j1,q1,q4,q3]
     ·linarith only[w3,w4,w9,t8,w7,m3,m2,m1,t4,un,ez,ezr,erz,q2,j1,q4,q3]
     ·linarith only[w3,w4,w9,t8,w7,m3,m2,t4,ut,ez,ezr,erz,q2,j1,j3,q4,q3]
     ·linarith only[w3,w4,w9,t8,w7,m3,m2,m1,t4,ut,ez,ezr,erz,q2,j1,q4,q3]
     ·linarith only[w3,w4,w9,t8,w7,m3,m2,m1,t4,ut,ez,ezr,erz,q2,j1,q4,q3]
    ·linarith only[w3,w4,w9,t8,w7,m3,m1,ut,ez,ezr,erz,q2,j1,q1,j5,q4,j6]
   ·have mixZ:=pickZero73_1 (by decide) q2 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q0,q4⟩|⟨q0,q4,j6⟩
    ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,q7⟩|q3|q3|q3
     ·exfalso;linarith only[q1,q3]
     ·exfalso;linarith only[q5,q3]
     ·linarith only[w3,w4,w9,w6,w0,w7,m3,m2,t4,un,ezr,erz,q2,j1,j5,q4,q3]
     ·linarith only[w3,w4,w9,t8,w7,m3,m2,m1,ut,ez,ezr,erz,q2,j1,q1,q4,q3]
     ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,t4,un,ezr,erz,q2,j1,q4,q3]
     ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,t4,un,ezr,erz,q2,j1,j5,q4,q3]
     ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,t4,un,ezr,erz,q2,j1,q4,q3]
     ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,t4,un,ezr,erz,q2,j1,q4,q3]
    ·linarith only[w3,w4,w9,w0,w1,m3,m1,t4,un,ez,ezr,erz,q2,j1,j5,q4,j6]
   ·have mixZ:=pickZero73_1 (by decide) q2 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q0,q4⟩|⟨q0,q4,j6⟩
    ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,t4,un,ezr,erz,q2,j1,j3,j5,q4]
    ·linarith only[w3,w4,w9,w0,w1,w7,m3,t4,un,ezr,erz,q2,j1,j3,j5,q4,j6]
   ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
    ·have mixZ:=pickZero73_1 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩|⟨q3,q7,j7⟩
     ·rcases h.alignedZero73 q1 q5 with ⟨q6,alignedPay⟩|⟨⟨q6,j2⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
      ·rcases alignedPay with q8|q8
       ·linarith only[w3,w4,w9,w7,m3,m2,re,ut,erz,q2,j1,q1,j5,q0,q7,q6,q8]
       ·linarith only[w3,w4,w9,t8,w7,m3,m2,m1,ut,ez,erz,q2,j1,q1,q0,q7,q8]
      ·rcases alignedPay with q8|⟨q8,f2⟩
       ·linarith only[w3,w4,w9,w7,m3,m2,re,ut,erz,q2,j1,q1,q0,q7,q6,j2,q8]
       ·linarith only[w3,w4,w9,w1,w7,m3,m2,m1,re,ut,erz,q2,j1,q1,q0,q7,q8]
      ·linarith only[w3,w4,w9,w1,w7,m3,m2,re,ut,erz,q2,j1,q1,j5,q0,q7,q6]
      ·rcases alignedPay with q8|q8
       ·linarith only[w3,w4,w9,w7,m3,m2,re,ut,erz,q2,j1,q1,j5,q0,q7,q6,q8]
       ·linarith only[w3,w4,w9,w7,m3,m2,m1,re,ut,ez,erz,q2,j1,q1,q0,q7,q8]
      ·rcases alignedPay with q8|q8
       ·linarith only[w3,w4,w9,w7,m3,m2,re,ut,erz,q2,j1,q1,j5,q0,q7,q6,q8]
       ·linarith only[w3,w4,w9,w7,m3,m2,m1,re,ut,ez,erz,q2,j1,q1,q0,q7,q8]
     ·linarith only[w3,w4,w9,t9,m3,m1,re,ut,ez,erz,q2,j1,q1,j5,q0,q7,j7]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     have mixZ:=pickZero73_1 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩|⟨q3,q7,j7⟩
     ·linarith only[w3,w4,w9,w6,m3,m2,t4,q2,j1,j5,q0,q4,g4,ve,vr,vw,q7]
     ·linarith only[w3,w4,w9,w6,m3,t4,q2,j1,j5,q0,q4,g4,ve,vr,vw,q7,j7]
   ·have mixZ:=pickZero73_1 (by decide) q2 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q0,q4⟩|⟨q0,q4,j6⟩
    ·rcases h.alignedZero73 q1 q5 with ⟨q3,alignedPay⟩|⟨⟨q3,q7⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
     ·rcases alignedPay with q6|q6
      ·linarith only[w3,w4,w9,w0,w7,m3,m2,t4,un,ezr,erz,q2,j1,j5,q4,q3,q6]
      ·linarith only[w3,w4,w9,t8,w7,m3,m2,m1,ut,ez,ezr,erz,q2,j1,q1,q4,q6]
     ·rcases alignedPay with q6|⟨q6,j2⟩
      ·linarith only[w3,w4,w9,w0,w7,m3,m2,t4,un,ezr,erz,q2,j1,j5,q4,q7,q6]
      ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,t4,un,ezr,erz,q2,j1,q4,q6]
     ·linarith only[w3,w4,w9,t8,w0,w1,m3,m2,t4,un,ezr,erz,q2,j1,j5,q4,q3]
     ·rcases alignedPay with q6|q6
      ·linarith only[w3,w4,w9,w0,w7,m3,m2,t4,un,ezr,erz,q2,j1,j5,q4,q3,q6]
      ·linarith only[w3,w4,w9,t8,w0,w1,m3,m2,m1,t4,un,ezr,erz,q2,j1,q4,q6]
     ·rcases alignedPay with q6|q6
      ·linarith only[w3,w4,w9,w7,m3,m2,t4,re,un,ezr,erz,q2,j1,j5,q4,q3,q6]
      ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,m1,t4,un,ezr,erz,q2,j1,q4,q6]
    ·linarith only[w3,w4,w9,t9,w0,m3,m1,t4,un,ez,ezr,erz,q2,j1,j5,q4,j6]
  ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·exfalso;linarith only[q1,q0]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,ezr,erz,az,q2,j1,q1,q4,q7]
   ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,w9,t9,m3,m2,m1,re,ut,rb,ez,q2,j1,q1,q5,q0,q7]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,w9,w6,m3,m2,t4,rb,q2,j1,q5,q0,q4,g4,ve,vr,q7]
   ·have mixZ:=pickZero73_2 (by decide) q2 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q0,q4⟩
    ·linarith only[w3,w4,w9,t8,w7,m3,m2,m1,ut,ez,ezr,erz,q2,j1,q1,j5,q4]
   ·have mixZ:=pickZero73_2 (by decide) q2 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q0,q4⟩
    ·linarith only[w3,w4,w9,w0,w1,m3,m2,m1,t4,un,ez,ezr,erz,q2,j1,j5,q4]
   ·have mixZ:=pickZero73_2 (by decide) q2 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q0,q4⟩
    ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,t4,un,ezr,erz,q2,j1,j3,j5,q4]
   ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,w9,t9,m3,m2,m1,re,ut,ez,erz,q2,j1,q1,j5,q0,q7]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,w9,w6,m3,m2,t4,q2,j1,j5,q0,q4,g4,ve,vr,vw,q7]
   ·have mixZ:=pickZero73_2 (by decide) q2 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q0,q4⟩
    ·linarith only[w3,w4,w9,t9,w0,m3,m2,m1,t4,un,ez,ezr,erz,q2,j1,j5,q4]
  ·rcases h.zeros60 with ⟨q1,q5⟩|⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·exfalso;linarith only[q1,q0]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,w9,t8,w0,w1,w7,m3,m2,ezr,erz,az,q2,j1,q1,q4,q7]
   ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,w9,t9,m3,m2,m1,re,ut,rb,ez,q2,j1,q1,q5,q0,q7]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,w9,w6,m3,m2,t4,rb,q2,j1,q5,q0,q4,g4,ve,vr,q7]
   ·have mixZ:=pickZero73_3 (by decide) q2 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q0,q4⟩
    ·linarith only[w3,w4,w9,t8,w7,m3,m2,m1,ut,ez,ezr,erz,q2,j1,q1,j5,q4]
   ·have mixZ:=pickZero73_3 (by decide) q2 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q0,q4⟩
    ·linarith only[w3,w4,w9,w0,w1,m3,m2,m1,t4,un,ez,ezr,erz,q2,j1,j5,q4]
   ·have mixZ:=pickZero73_3 (by decide) q2 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q0,q4⟩
    ·linarith only[w3,w4,w9,w0,w1,w7,m3,m2,t4,un,ezr,erz,q2,j1,j3,j5,q4]
   ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,w9,t9,m3,m2,m1,re,ut,ez,erz,q2,j1,q1,j5,q0,q7]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[w3,w4,w9,w6,m3,m2,t4,q2,j1,j5,q0,q4,g4,ve,vr,vw,q7]
   ·have mixZ:=pickZero73_3 (by decide) q2 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q0,q4⟩
    ·linarith only[w3,w4,w9,t9,w0,m3,m2,m1,t4,un,ez,ezr,erz,q2,j1,j5,q4]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q1,q5,j3⟩|⟨q1,q5,j3⟩|⟨q1,q5⟩
   ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with q3|q3
     ·exfalso;linarith only[w0,ez,kwz,q2,q3]
     ·rcases h.uCases with q6|⟨q6,j2,j8,f0,g9⟩
      ·rcases h.zeros60 with ⟨q8,f2⟩|⟨q8,f2⟩|⟨q8,f2,f6,f7⟩|⟨q8,f2,f6,f7⟩|⟨q8,f2,f6,f7⟩|⟨q8,f2,f6,f7⟩|⟨q8,f2,f6,f7⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q9|q9
        ·exfalso;linarith only[q6,q8,q9]
        ·linarith only[w3,w4,t9,w6,m3,h.so,m2,t7,j1,q1,q5,j3,q0,q3,q6,q9]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
        ·rcases step53 r (128) with j4|j4
         ·linarith only[w3,w4,w6,h.q.hK,m3,m2,t7,t4,q2,j1,q5,j3,q0,q3,q6,j4]
         ·linarith only[w3,w4,t9,w6,m3,m2,t7,t4,ay,j1,q1,q5,j3,q0,q6,f2,q9,j4]
        ·rcases step53 w (0) with j4|j4
         ·linarith only[w3,w4,w6,h.q.hK,m3,m2,t7,t4,j1,q1,q5,j3,q0,q3,q6,j4]
         ·rcases step53 k (0) with f3|f3
          ·linarith only[w3,w4,w0,m3,h.so,m2,t7,t4,ez,q2,j1,q5,j3,q6,j4,f3]
          ·linarith only[w3,w4,t9,w6,m3,m2,t7,t4,q2,j1,q5,j3,q0,q6,j4,f3]
       ·linarith only[w3,w4,t9,m3,h.so,m2,t4,h.pay.floor,ez,q2,j1,q5,j3,q0,q6,f2,f6]
       ·linarith only[w3,w4,t9,w6,m3,h.so,m2,t4,q2,j1,q5,j3,q0,q6,f2,f6,f7]
       ·linarith only[w3,w4,t9,m3,h.so,m2,t4,h.pay.floor,ez,q2,j1,q5,j3,q0,q6,f2,f6]
       ·linarith only[w3,w4,t9,w6,m3,h.so,m2,t4,q2,j1,q5,j3,q0,q6,f2,f6,f7]
       ·linarith only[w3,w4,t9,w6,m3,h.so,m2,t4,q2,j1,q5,j3,q0,q6,f2,f6,f7]
      ·rcases h.fix with q8|⟨q8,f2,f6⟩
       ·exfalso;linarith only[j2,q8]
       ·rcases h.cash67 with q9|⟨q9,f5⟩
        ·exfalso;linarith only[j2,q9]
        ·linarith only[w3,w4,t9,m3,m2,uk,ez,q2,j1,q5,j3,q0,q3,q6,j8,f6,f5]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases h.neg hz with q3|⟨q3,q7⟩
     ·linarith only[w3,w4,w6,m3,m2,t7,t4,q2,j1,q5,j3,q0,j9,g4,ve,q3]
     ·rcases splitGap53 h.q.hp (by decide) (64) with q6|q6
      ·exfalso;linarith only[q2,q0,ve,q7,q6]
      ·linarith only[w3,w4,t8,w6,m3,m2,t7,t4,j1,q1,q5,j3,q0,g4,q3,q6]
   ·linarith only[w3,w4,w9,w6,m3,t7,ut,uv,uk,ez,kz,kwz,q2,j1,q5,j3]
   ·linarith only[w3,w4,w9,w6,m3,m2,t7,ut,uv,uk,ez,kz,kwz,j1,q1,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t6:=h.pay.floor;have t7:=h.pay.pos;have t9:=h.q.he.2;have w1:=h.q.hv.2;have w4:=h.q.hL;have w6:=h.q.hi;have w8:=h.q.ha;have w9:=h.q.hX;have m2:=h.cz;have m3:=h.bi;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1,g1⟩|⟨q2,j1,g1⟩|⟨q2,j1⟩
  ·rcases hf with q1|q1
   ·obtain ⟨q0,q4⟩:=jointFarLeft73 mix q2
    linarith only[w4,w9,t9,w6,w1,m3,m5,m2,t7,t4,un,uk,cm,hg,j1,q1,q4]
   ·obtain ⟨q0,q4⟩:=jointFarLeft73 mix q2
    linarith only[w4,w9,t9,w6,w1,m3,m5,m2,t7,t4,un,av,cm,hg,q2,j1,q1,q4]
  ·rcases hf with q1|q1
   ·rcases h.far1 hg more q2 with q0|q0
    ·obtain ⟨q3,q7,j7⟩:=jointFarOne73 mix q2 (by decide)
     linarith only[w4,t9,w6,w1,m3,m5,m2,t7,ut,uv,cm,hg,q2,j1,q1,q0,j7]
    ·rcases h.bucket hg with q3|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
     ·exfalso;linarith only[q0,q3]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,w9,t9,w6,w1,m3,m5,m2,t7,ut,uv,q2,j1,q1,q0,q7,j8]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,w9,t9,w6,w1,m3,m5,m2,t7,ut,uv,q2,j1,q1,q3,q7,j8]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,w9,t9,w6,w1,m3,m5,m2,t7,ut,uv,q2,j1,q1,q3,q7,j8]
   ·rcases h.far1 hg more q2 with q0|q0
    ·obtain ⟨q3,q7,j7⟩:=jointFarOne73 mix q2 (by decide)
     rcases step53 r (564) with q6|q6
     ·rcases h.vCases with q8|⟨q8,f2,f6,f7,y8,o1⟩
      ·rcases step53 k (229) with q9|q9
       ·exfalso;linarith only[h.q.hv.1,w1,w8,h.b0,m5,hg,q2,q1,q9]
       ·rcases step53 b (0) with j4|j4
        ·rcases step53 k (230) with f3|f3
         ·rcases step53 i (0) with g0|g0
          ·exfalso;linarith only[h.q.hv.1,w8,h.b0,m5,hg,q2,q1,f3,g0]
          ·linarith only[w4,t9,w8,m2,t7,ut,av,cm,hg,q2,j1,q1,q0,j7,q8,q9,j4,g0]
         ·linarith only[w4,t9,w6,w8,m2,t7,ut,av,cm,hg,q2,j1,q1,q0,j7,q8,j4,f3]
        ·linarith only[w4,t9,w8,m3,m2,t7,ut,av,cm,hg,q2,j1,q1,q0,j7,q8,q9,j4]
      ·exfalso;linarith only[hg,q2,q1,q6,f2,f7]
     ·rcases h.bucket hg with q8|⟨q8,f2⟩|⟨q8,f2⟩|⟨q8,f2⟩
      ·rcases step53 k (232) with q9|q9
       ·rcases h.vCases with j4|⟨j4,g6,o7,o8,o5,t1⟩
        ·linarith only[h.q.hc,w4,t9,w6,m3,m5,m2,t7,um,ut,q2,j1,q0,j7,q6,q8,j4]
        ·exfalso;linarith only[q2,q6,q9,o8]
       ·linarith only[h.q.hc,w4,t9,w6,w1,m3,m2,t7,ut,av,q2,j1,q1,q0,j7,q6,q8,q9]
      ·linarith only[w4,t9,w6,w1,m3,m5,m2,t7,t4,un,av,q2,j1,q1,q0,j7,q8,f2]
      ·linarith only[w4,t9,w6,w1,m3,m5,m2,t7,t4,un,av,q2,j1,q1,q0,j7,q8,f2]
      ·linarith only[w4,t9,w6,w1,m3,m5,m2,t7,t4,un,av,q2,j1,q1,q0,j7,q8,f2]
    ·rcases h.bucket hg with q3|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
     ·exfalso;linarith only[q0,q3]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,w9,t9,w6,w1,m3,m5,m2,t7,t4,un,av,q2,j1,q1,q0,q7,j8]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,w9,t9,w6,w1,m3,m5,m2,t7,t4,un,av,q2,j1,q1,q3,q7,j8]
     ·obtain ⟨q6,j2,j8⟩:=jointFarOne73 mix q2 (by decide)
      linarith only[w4,w9,t9,w6,w1,m3,m5,m2,t7,t4,un,av,q2,j1,q1,q3,q7,j8]
  ·rcases id hp with q1|⟨q1,q5⟩|q1
   ·exfalso;linarith only[q2,q1]
   ·rcases jointFarTwo73 mix q2 hp (by decide) with ⟨q0,q4,j6⟩|⟨q0,q4⟩
    ·linarith only[w9,t9,w6,w1,m3,m5,m2,t7,t4,uv,cm,gr,her,q2,g1,q5,j6]
    ·exfalso;linarith only[q1,q0]
   ·rcases jointFarTwo73 mix q2 hp (by decide) with ⟨q0,q4,j6⟩|⟨q0,q4⟩
    ·exfalso;linarith only[q1,q0]
    ·linarith only[w4,w9,t9,w6,w1,m3,m2,t4,t6,uv,av,cm,gr,her,hw,g1,q1,q4]
  ·obtain ⟨q1,q5⟩:=jointFarRest73 mix q2 (by decide) (by decide)
   linarith only[w4,w9,t9,w6,w1,m3,m2,t6,ut,uv,av,cm,gr,her,hw,q2,g1,q5]
  ·obtain ⟨q1,q5⟩:=jointFarRest73 mix q2 (by decide) (by decide)
   linarith only[w4,w9,t9,w6,w1,m3,m2,t6,ut,uv,av,cm,gr,her,hw,q2,j1,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w6:=h.q.hi;have m2:=h.cz;have m3:=h.bi;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) j0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q3,q7⟩:=mixCell
     linarith only[w3,t9,w6,w1,m3,m5,m2,t7,t4,un,av,hg,hs,hL,hX,wax1,q1,q3,q7]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      obtain ⟨q6,j2⟩:=mixCell
      linarith only[w3,t9,w6,w1,m3,m5,m2,t7,ut,uv,hg,hk,hL,hX,wax1,q1,q6,j2]
     ·have q3:=q1
      obtain ⟨q6,j2⟩:=mixCell
      exfalso;linarith only[hg,q4,q6]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q3,q7,j7,f1⟩:=mixCell
     linarith only[w3,t9,w6,w1,m3,m5,m2,t7,t4,un,av,hg,hs,wax1,wax2,wax3,q1,q3,f1]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      obtain ⟨q6,j2,j8,f0⟩:=mixCell
      linarith only[w3,t9,w6,w1,m3,m5,m2,t7,ut,uv,hg,hk,wax1,wax2,wax3,q1,q6,f0]
     ·have q3:=q1
      obtain ⟨q6,j2,j8,f0⟩:=mixCell
      exfalso;linarith only[hg,q4,q6]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q3,q7,j7,f1⟩:=mixCell
     linarith only[w3,t9,w6,w1,m3,m5,m2,t7,t4,un,av,hg,hs,wax1,wax2,wax3,q1,q3,f1]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      obtain ⟨q6,j2,j8,f0⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (127) with q8|q8
      ·rcases h.cash67 with q9|⟨q9,f5⟩
       ·linarith only[w3,t9,w1,m3,m5,m2,t7,ut,hk,j0,wax1,wax2,wax3,q1,q0,f0,q8,q9]
       ·rcases step53 w (170) with j4|j4
        ·linarith only[w3,t9,w1,m3,m2,um,av,hk,j0,wax1,wax2,wax3,q1,q0,f0,q8,q9,f5,j4]
        ·linarith only[w3,t9,w0,w1,m5,m2,t7,um,hk,j0,wax1,wax2,wax3,f0,q8,q9,j4]
      ·linarith only[w3,t9,w6,w1,m3,m5,m2,t7,ut,uv,hk,j0,wax1,wax2,wax3,f0,q8]
     ·have q3:=q1
      obtain ⟨q6,j2,j8,f0⟩:=mixCell
      exfalso;linarith only[hg,q4,q6]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q3,q7,j7⟩:=mixCell
     linarith only[w3,t9,w6,m3,m5,m2,t7,t4,ut,av,ue,hk,rv,lmu,xmu,j0,wax2,q1,j7]
    ·have q0:=q1
     obtain ⟨q3,q7,j7⟩:=mixCell
     rcases h.vCases with q6|⟨q6,j2,j8,f0,g9,g8⟩
     ·rcases nearDiv53 nuq with q8|⟨q8,f2⟩
      ·linarith only[w3,t9,w1,m3,m5,m2,t7,um,ut,hk,j0,wax0,wax1,wax2,q1,j7,q6,q8]
      ·have q9:=q8
       have f5:=f2
       rcases step53 w (0) with j4|j4
       ·linarith only[w3,w6,m3,m2,t7,h.oddLimit,re,ut,ue,yn,hk,j0,wax0,wax1,wax2,j7,q6,j4]
       ·rcases h.uCases with f3|⟨f3,y4,o4,o9,o6⟩
        ·rcases step53 b (0) with g0|g0
         ·rcases step53 k (0) with f8|f8
          ·rcases step53 i (0) with g7|g7
           ·exfalso;linarith only[w0,h.b0,m5,j4,f8,g7]
           ·linarith only[w3,t9,m5,m2,t7,t4,re,hk,j0,wax0,wax1,wax2,j7,q6,f3,g0,g7]
          ·linarith only[w3,t9,w6,m2,t7,t4,hk,j0,wax0,wax1,wax2,j7,q6,j4,f3,g0,f8]
         ·rcases step53 w (1) with f8|f8
          ·linarith only[w3,m3,m2,t7,t4,re,ie,hk,j0,wax0,wax1,wax2,j7,q6,f3,g0,f8]
          ·linarith only[w3,t9,w0,w1,m3,m5,m2,t7,t4,hk,j0,wax0,wax1,wax2,j7,f3,f8]
        ·rcases h.cash67 with g0|⟨g0,t2⟩
         ·exfalso;linarith only[y4,g0]
         ·linarith only[w3,t9,w1,m3,m2,uk,ur,hk,j0,wax0,wax1,wax2,j7,q6,f3,y4,o4,t2]
     ·have vr:=hv q6
      rcases nearDiv53 nuq with q8|⟨q8,f2⟩
      ·linarith only[w3,t9,w1,m3,m5,m2,t7,t4,hk,j0,wax0,wax1,wax2,q1,j7,q6,g8,q8]
      ·have q9:=q8
       have f5:=f2
       rcases splitGap53 h.q.hp (by decide) (0) with j4|j4
       ·exfalso;linarith only[t9,vr,j4]
       ·rcases step53 k (2) with f3|f3
        ·exfalso;linarith only[w6,ie,hk,q6,f0,j4,f3]
        ·linarith only[w3,t9,w6,m3,m2,t7,t4,hk,j0,wax0,wax1,wax2,j7,q6,g8,j4,f3]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith only[t9,w6,w1,m3,m5,m2,t7,t4,un,av,cm,hk,rv,lmu2,xmu2,j0,y2,y,q1,q0]
    ·linarith only[t9,w6,w1,m3,m5,m2,t7,t4,un,av,cm,hk,rv,lmu2,xmu2,j0,y2,y,q1,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q4⟩
    ·rcases nu with q3|q3
     ·linarith only[t9,w6,w1,m3,m5,m2,t7,t4,un,av,cm,hk,lmu,xmu,j0,y2,y,q1,q0,q3]
     ·linarith only[t9,w6,w1,m3,m5,m2,t7,ut,uv,cm,hk,lmu2,xmu2,j0,y2,y,q1,q0,q3]
    ·rcases nu with q3|q3
     ·linarith only[t9,w6,m3,m5,m2,t7,t4,un,av,ue,cm,hk,rv,lmu,xmu,j0,y2,y,q4,q3]
     ·rcases h.bucket hg with q6|⟨q6,j2⟩|⟨q6,j2⟩|⟨q6,j2⟩
      ·exfalso;linarith only[j0,q6]
      ·linarith only[t9,w6,m3,m5,m2,t7,ut,uv,ue,hk,rv,xmu2,j0,y2,y,q0,q4,q3,j2]
      ·rcases h.vCases with q8|⟨q8,f2,f6,f7,y8,o1⟩
       ·rcases h.uCases with q9|⟨q9,f5,y0,y1,o2⟩
        ·rcases nearDiv53 nuq with j4|⟨j4,g6⟩
         ·linarith only[t9,w1,m3,m5,m2,t7,t4,hk,xmu2,y2,y,q0,q4,q3,q6,j2,q8,q9,j4]
         ·rcases step53 w (0) with f3|f3
          ·linarith only[w6,m3,m2,t7,t4,h.oddLimit,re,yn,hk,xmu,y2,y,q4,q6,j2,q8,q9,j4,g6,f3]
          ·rcases step53 b (0) with g0|g0
           ·rcases step53 k (0) with f8|f8
            ·rcases step53 i (0) with g7|g7
             ·exfalso;linarith only[w0,h.b0,m5,f3,f8,g7]
             ·linarith only[t9,m5,m2,t7,t4,re,hk,xmu,y2,y,q4,q6,j2,q8,q9,j4,g6,g0,g7]
            ·linarith only[t9,w6,m2,t7,t4,hk,xmu,y2,y,q4,q6,j2,q8,q9,j4,g6,f3,g0,f8]
           ·rcases step53 w (1) with f8|f8
            ·linarith only[m3,m2,t7,t4,re,ie,hk,xmu,y2,y,q4,q6,j2,q8,q9,j4,g6,g0,f8]
            ·linarith only[t9,w0,w1,m3,m5,m2,t7,t4,hk,xmu,y2,y,q4,q6,j2,q9,j4,g6,f8]
        ·rcases nearDiv53 nuq with j4|⟨j4,g6⟩
         ·linarith only[t9,w1,m3,m5,m2,t7,um,hk,xmu2,y2,y,q0,q4,q3,q6,j2,q8,f5,j4]
         ·rcases h.cash67 with f3|⟨f3,y4⟩
          ·exfalso;linarith only[f5,f3]
          ·linarith only[t9,w1,m3,m2,uk,ur,hk,xmu,y2,y,q4,q6,j2,q8,q9,f5,y0,j4,g6,y4]
       ·have vr:=hv q8
        rcases nearDiv53 nuq with q9|⟨q9,f5⟩
        ·linarith only[t9,w1,m3,m5,m2,t7,t4,hk,xmu2,y2,y,q0,q4,q3,q6,j2,q8,o1,q9]
        ·rcases splitGap53 h.q.hp (by decide) (0) with j4|j4
         ·exfalso;linarith only[t9,vr,j4]
         ·rcases step53 k (2) with f3|f3
          ·exfalso;linarith only[w6,ie,hk,q8,f7,j4,f3]
          ·linarith only[t9,w6,m3,m2,t7,t4,hk,xmu,y2,y,q4,q6,j2,q8,o1,q9,f5,j4,f3]
      ·linarith only[t9,w6,m3,m5,m2,t7,ut,uv,ue,cm,hk,rv,xmu2,y2,y,q0,q4,q3,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.pole.1;have t7:=h.pay.pos;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w8:=h.q.ha;have w9:=h.q.hX;have m2:=h.cz;have m3:=h.bi;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f4⟩|⟨j0,f4⟩|⟨j0,f4⟩
  ·have paired:=mainBands73 (by decide) (one j0) (mainY j0) (mainY j0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[w0,w1,w8,h.b0,m5,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[w0,w1,w8,h.b0,m5,hg,hw,high.eq,wax0]
   ·obtain ⟨q1,q5,j3⟩:=mixCell
    linarith only[w3,w9,t9,w0,w1,m5,m2,t7,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2,j3]
   ·obtain ⟨q1,q5⟩:=mixCell
    linarith only[w3,w4,w9,t9,w6,w1,m3,m5,m2,t7,t4,un,av,hg,high.eq,wax0,wax1,q5]
   ·obtain ⟨q1,q5,j3,j5⟩:=mixCell
    linarith only[w3,t9,w6,w1,m3,m5,m2,t7,t4,un,av,hg,high.eq,wax0,wax1,wax2,wax3,j5]
   ·obtain ⟨q1,q5,j3⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (179) with q0|q0
    ·rcases h.vCases with q3|⟨q3,q7,j7,f1,g5,g2⟩
     ·rcases splitGap53 h.q.hp (by decide) (178) with q6|q6
      ·exfalso;linarith only[t9,w0,w1,w8,h.b0,m5,hg,high.eq,wax0,q6]
      ·rcases h.uCases with q8|⟨q8,f2,f6,f7,y8⟩
       ·linarith only[w3,w4,t9,w6,m3,m5,m2,t7,t4,j0,wax0,wax1,wax2,j3,q3,q6,q8]
       ·exfalso;linarith only[t9,w0,w1,h.b0,m5,hg,high.eq,wax0,q0,f6]
     ·exfalso;linarith only[t9,hg,high.eq,wax0,q0,q7,f1]
    ·linarith only[w3,w4,t9,w6,w1,m3,m5,m2,t7,ut,uv,j0,wax0,wax1,wax2,j3,q0]
   ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5,f9⟩|⟨q1,q5,j3,j5,f9⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·exfalso;linarith only[q1,q0]
     ·obtain ⟨q3,q7,j7,_⟩:=mixCell
      linarith only[w3,w9,t9,w6,m3,m2,uv,av,lm,high.eq,high.w2,j0,wax0,wax1,wax2,q1,q4,j7]
    ·obtain ⟨q0,q4,j6,_⟩:=mixCell
     rcases step53 p (1653) with q3|q3
     ·linarith only[w3,w9,w0,w1,m3,m2,ut,high.eq,j0,wax0,wax1,wax2,q1,q5,j3,j5,j6,q3]
     ·linarith only[w3,w9,t9,w8,m3,m2,ut,av,high.eq,high.w2,j0,wax0,wax1,wax2,q1,j3,j6,q3]
    ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
     ·obtain ⟨q3,q7,j7,_⟩:=mixCell
      linarith only[w3,w9,t9,w8,m3,m2,ut,lm,high.eq,j0,wax0,wax1,wax2,q1,q5,j5,q0,j7]
     ·exfalso;linarith only[t9,w6,high.w2,j3,q0,q4]
    ·obtain ⟨q0,q4,j6,_⟩:=mixCell
     linarith only[w3,w9,w1,m3,m2,ut,ie,lm,high.eq,j0,wax0,wax1,wax2,q1,q5,j3,j5,j6]
    ·obtain ⟨q0,q4,j6,_⟩:=mixCell
     linarith only[w3,w9,t9,m3,m2,ut,ie,lm,high.eq,j0,wax0,wax1,wax2,q1,q5,j3,j5,j6]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5,f9⟩|⟨q1,q5,j3,j5,f9⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q3,q7⟩:=mixCell
       linarith only[w3,w4,w9,t9,w6,m3,m2,uv,av,lm,high.eq,high.w2,j0,wax0,y7,q1,q4,q7]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,w9,t9,w0,w1,m3,m2,ut,high.eq,high.w2,j0,wax0,y7,q1,j3,j5,q4]
     ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
      ·obtain ⟨q3,q7⟩:=mixCell
       linarith only[w3,w4,w9,t9,w8,m3,m2,ut,lm,high.eq,j0,wax0,y7,q1,q5,j5,q0,q7]
      ·exfalso;linarith only[t9,w6,high.w2,j3,q0,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,w9,w1,m3,m2,ut,ie,lm,high.eq,j0,wax0,y7,q1,q5,j3,j5,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,w9,t9,m3,m2,ut,ie,lm,high.eq,j0,wax0,y7,q1,q5,j3,j5,q4]
    ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5,f9⟩|⟨q1,q5,j3,j5,f9⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q3,q7⟩:=mixCell
       linarith only[w3,w4,w9,t9,w6,m3,m2,uv,av,lm,high.eq,high.w2,j0,wax1,ge8,q1,q4,q7]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,w9,t9,w0,w1,m3,m2,ut,high.eq,high.w2,j0,wax1,ge8,q1,j3,j5,q4]
     ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
      ·obtain ⟨q3,q7⟩:=mixCell
       linarith only[w3,w4,w9,t9,w8,m3,m2,ut,lm,high.eq,j0,wax1,ge8,q1,q5,j5,q0,q7]
      ·exfalso;linarith only[t9,w6,high.w2,j3,q0,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,w9,w1,m3,m2,ut,ie,lm,high.eq,j0,wax1,ge8,q1,q5,j3,j5,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[w3,w4,w9,t9,m3,m2,ut,ie,lm,high.eq,j0,wax1,ge8,q1,q5,j3,j5,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[w4,w9,t9,w6,w1,m3,m5,m2,t7,t4,un,av,high.eq,high.w2,j0,f4,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[w4,w9,t9,w6,w1,m3,m5,m2,t7,t4,un,av,high.eq,high.w2,j0,f4,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[w4,w9,t9,w6,w1,m3,m5,m2,t7,t4,un,av,high.eq,high.w2,j0,f4,y,y2]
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
private theorem geFarhighB128d {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem highB128d:JRulesB72 .d .psi 128 ⟨290631746584563062160654508032,249465784567798023151261992192,-293972794298503648383920979968,68187208048181997219282672888,170512708890880909559808271112,-238699916939062906779090944000,-39017498956758899767110927112,0,6072325790927405406766949256,291440917090134506959959022592,5609758061115358066505011200,-39899836561663779142719078400,-103690414301963516090121347246,13794096100168256850427398226,10328590168319477066426411072,477653972436115512198369760,0⟩ 9754374739189724941777731778 1208421638119455818577101505:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w7:=h.q.hr;have w9:=h.q.hX;have m1:=h.limit;have m2:=h.cz;have m3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine Int.not_lt.mp ?_
  intro payContra73
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 128≤z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,j1,g1,y6⟩|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
  ·have mixZ:=rootZero73 (by decide) q2 mix (by decide)
   obtain ⟨q1,q5,j3,j5⟩:=mixZ
   have jetCostZ:=rootZero73 (by decide) q2 jetCost (by decide)
   obtain ⟨q0,q4,j6,j9⟩:=jetCostZ
   rcases splitGap53 h.modT (by decide) (0) with q3|q3
   ·linarith only[payContra73,q2,ue,w0,erz,w6,w3,m3,ezr,t7,q3,m2,j1,g1,j5,j9,bzero]
   ·linarith only[payContra73,q2,re,erz,ezr,w3,m3,w6,t7,bone,un,m2,j1,g1,j5,j9,q3]
  ·have mixZ:=rootOne73 (by decide) q2 mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨q1,q5⟩:=mixZ
   have jetCostZ:=rootOne73 (by decide) q2 jetCost (by decide)
   try simp only[JSpec72,dSpec] at jetCostZ
   obtain ⟨q0,q4⟩:=jetCostZ
   rcases h.noGPay with q3|⟨q3,q7⟩|q3
   ·linarith only[hz.hw,t8,az,q3,h.b0,w0,w1,h.so,q2]
   ·linarith only[payContra73,q7,hz.hw,ez,az,w7,w3,m3,erz,w1,bone,ezr,m2,w4,w9,q5,q4,h.pay.floor,q2]
   ·rcases h.zeros60 with ⟨q6,j2⟩|⟨q6,j2⟩|⟨q6,j2,j8,f0⟩|⟨q6,j2,j8,f0⟩|⟨q6,j2,j8,f0⟩|⟨q6,j2,j8,f0⟩|⟨q6,j2,j8,f0⟩
    ·linarith only[payContra73,j2,hz.hw,ez,az,w7,w3,m3,erz,w1,bone,m2,w4,w9,q5,ezr,q4,q3,q2]
    ·linarith only[payContra73,q3,m1,ez,ezr,q6,w3,m3,j2,un,re,m2,w4,w9,q5,w6,q4,bzero,q2]
    ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f2⟩|q8|q8|q8
     ·linarith only[q8,q6]
     ·linarith only[q8,j2]
     ·linarith only[payContra73,f0,ezr,w0,erz,w3,m3,hz.hw,j8,q6,un,m2,w4,w9,q5,q8,q4,bzero,q2]
     ·linarith only[payContra73,q8,erz,w1,w3,m3,hz.hw,w7,t8,q6,ut,m2,w4,w9,q5,m1,q4,bzero,q2]
     ·linarith only[payContra73,q8,un,erz,w3,m3,ezr,m1,w1,q6,w7,m2,w4,w9,q5,w0,q4,bzero,q2]
     ·linarith only[payContra73,q8,w1,w0,ezr,q6,w3,m3,erz,t8,j8,ut,m2,w4,w9,q5,q4,bzero,q2]
     ·linarith only[payContra73,q8,w7,q6,w3,m3,t8,erz,w0,ezr,w1,m2,w4,w9,q5,m1,q4,bzero,q2]
     ·linarith only[payContra73,q8,q6,m1,erz,w1,w3,m3,t8,w0,w7,m2,w4,w9,q5,ezr,q4,bzero,q2]
    ·rcases h.zero66 with q8|q8|q8|q8
     ·linarith only[q8,q6]
     ·linarith only[j2,q8]
     ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f5⟩|q9|q9|q9
      ·linarith only[q9,q6]
      ·linarith only[j2,q9]
      ·rcases h.zero67 with j4|j4|j4|⟨j4,g6⟩|j4|j4|j4
       ·linarith only[j4,q6]
       ·linarith only[j4,j2]
       ·linarith only[payContra73,f0,w7,t8,erz,w3,m3,ezr,j4,q6,w0,m2,w4,w9,q5,q9,q4,bzero,q2]
       ·linarith only[payContra73,f0,g6,t8,w7,w3,m3,ezr,erz,q6,w0,m2,w4,w9,q5,q9,q4,bzero,q2]
       ·linarith only[payContra73,f0,j4,t8,w7,w3,m3,ezr,erz,q6,w0,m2,w4,w9,q5,q9,q4,bzero,q2]
       ·linarith only[payContra73,j4,w7,t8,erz,w3,m3,ezr,f0,q6,w0,m2,w4,w9,q5,q9,q4,bzero,q2]
       ·linarith only[payContra73,j4,w7,f0,t8,w3,m3,ezr,erz,q6,w0,m2,w4,w9,q5,q9,q4,bzero,q2]
      ·linarith only[payContra73,q9,erz,ez,w7,t8,w3,m3,w0,q6,ut,m2,w4,w9,q5,m1,q4,bzero,q2]
      ·linarith only[payContra73,m1,f5,ut,w7,w3,m3,t8,erz,w0,q6,m2,w4,w9,q5,ez,q4,bzero,q2]
      ·linarith only[payContra73,q9,t8,f0,w3,m3,q6,w1,erz,w0,ut,m2,w4,w9,q5,w7,q4,bzero,q2]
      ·linarith only[payContra73,q9,erz,w1,w3,m3,w0,m1,t8,q6,ut,m2,w4,w9,q5,w7,q4,bzero,q2]
      ·linarith only[payContra73,q9,t8,m1,erz,w3,m3,ut,w1,w0,q6,m2,w4,w9,q5,w7,q4,bzero,q2]
     ·linarith only[payContra73,f0,q8,ez,erz,w3,m3,w6,q6,un,re,m2,w4,w9,q5,ezr,q4,bzero,q2]
    ·linarith only[payContra73,f0,w1,w0,erz,w3,m3,j8,ez,q6,ut,m2,w4,w9,q5,w7,q4,bzero,q2]
    ·rcases h.alignedZero73 q6 j2 with ⟨q8,alignedPay⟩|⟨⟨q8,f2⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
     ·rcases alignedPay with q9|q9
      ·linarith only[payContra73,f0,w7,q6,t8,w3,m3,hz.hw,q8,ut,erz,m2,w4,w9,q5,q9,q4,bzero,q2]
      ·linarith only[payContra73,m1,q9,ez,erz,w0,w3,m3,w7,q6,ut,m2,w4,w9,q5,t8,q4,bzero,q2]
     ·rcases alignedPay with q9|⟨q9,f5⟩
      ·linarith only[payContra73,f2,erz,q8,t8,w3,m3,w7,ezr,q6,w0,m2,w4,w9,q5,q9,q4,bzero,q2]
      ·linarith only[payContra73,f5,erz,w7,t8,w3,m3,m1,ezr,q6,w0,m2,w4,w9,q5,w1,q4,bzero,q2]
     ·linarith only[payContra73,f0,q8,w0,hz.hw,w3,m3,erz,w7,q6,ut,m2,w4,w9,q5,w1,q4,bzero,q2]
     ·rcases alignedPay with q9|q9
      ·linarith only[payContra73,q8,w7,t8,erz,w3,m3,ezr,f0,q6,w0,m2,w4,w9,q5,q9,q4,bzero,q2]
      ·linarith only[payContra73,q9,w7,hz.hw,w1,w3,m3,erz,m1,q6,ut,m2,w4,w9,q5,w0,q4,bzero,q2]
     ·rcases alignedPay with q9|q9
      ·linarith only[payContra73,q8,w7,t8,erz,w3,m3,ezr,f0,q6,w0,m2,w4,w9,q5,q9,q4,bzero,q2]
      ·linarith only[payContra73,q9,w7,hz.hw,erz,w3,m3,m1,w1,q6,ut,m2,w4,w9,q5,w0,q4,bzero,q2]
    ·rcases h.alignedZero73 q6 j2 with ⟨q8,alignedPay⟩|⟨⟨q8,f2⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
     ·rcases alignedPay with q9|q9
      ·linarith only[payContra73,f0,w7,q6,t8,w3,m3,hz.hw,q8,ut,erz,m2,w4,w9,q5,q9,q4,bzero,q2]
      ·linarith only[payContra73,m1,q9,ez,erz,w0,w3,m3,w7,q6,ut,m2,w4,w9,q5,t8,q4,bzero,q2]
     ·rcases alignedPay with q9|⟨q9,f5⟩
      ·linarith only[payContra73,f0,f2,w7,t8,w3,m3,ezr,erz,q6,w0,m2,w4,w9,q5,q9,q4,bzero,q2]
      ·linarith only[payContra73,f5,t8,w7,m1,w3,m3,ezr,erz,q6,w0,m2,w4,w9,q5,w1,q4,bzero,q2]
     ·linarith only[payContra73,f0,q8,w0,hz.hw,w3,m3,erz,w1,q6,ut,m2,w4,w9,q5,w7,q4,bzero,q2]
     ·rcases alignedPay with q9|q9
      ·linarith only[payContra73,q8,erz,t8,w7,w3,m3,ezr,f0,q6,w0,m2,w4,w9,q5,q9,q4,bzero,q2]
      ·linarith only[payContra73,q9,w1,w0,hz.hw,w3,m3,erz,m1,q6,ut,m2,w4,w9,q5,w7,q4,bzero,q2]
     ·rcases alignedPay with q9|q9
      ·linarith only[payContra73,q8,erz,t8,w7,w3,m3,ezr,f0,q6,w0,m2,w4,w9,q5,q9,q4,bzero,q2]
      ·linarith only[payContra73,q9,w1,w7,hz.hw,w3,m3,erz,m1,q6,ut,m2,w4,w9,q5,w0,q4,bzero,q2]
  ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
   ·linarith only[h.so,hz.hw,t8,az,q1,h.b0,w0,w1,q2]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·linarith only[q1,q0]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j2⟩
      ·linarith only[payContra73,q5,hz.hw,w7,az,q1,w3,bone,erz,q4,w0,av,m2,w4,w9,q7,j2,m3,q2]
   ·have mixZ:=pickZero73_2 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q4⟩
    ·rcases h.zeros60 with ⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩
     ·rcases h.cash67 with q6|⟨q6,j2⟩
      ·linarith only[q3,q6]
      ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,f2⟩
       ·linarith only[payContra73,q7,hz.hw,bone,az,av,w3,m3,j2,erz,q3,w7,m2,w4,w9,q4,w0,f2,q2]
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j2⟩
      ·linarith only[payContra73,q1,m1,ez,ezr,q3,w3,m3,q7,un,re,m2,w4,w9,q4,w6,j2,bzero,q2]
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j2⟩
      ·linarith only[payContra73,f1,erz,w0,w1,w3,m3,hz.hw,m1,q3,ut,m2,w4,w9,q4,w7,j2,bzero,q2]
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j2⟩
      ·linarith only[payContra73,f1,ezr,ez,erz,w3,m3,w6,q3,un,re,m2,w4,w9,q4,m1,j2,bzero,q2]
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j2⟩
      ·linarith only[payContra73,f1,w1,w0,erz,w3,m3,j7,ez,q3,ut,m2,w4,w9,q4,w7,j2,bzero,q2]
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j2⟩
      ·linarith only[payContra73,f1,q1,ez,w6,w3,m3,ezr,q3,un,re,m2,w4,w9,q4,m1,j2,bzero,q2]
     ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j2⟩
      ·linarith only[payContra73,f1,q1,ez,w6,w3,m3,ezr,q3,un,t9,m2,w4,w9,q4,m1,j2,bzero,q2]
  ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
   ·linarith only[h.so,hz.hw,t8,az,q1,h.b0,w0,w1,q2]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·linarith only[q1,q0]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j2⟩
      ·linarith only[payContra73,q5,hz.hw,w7,az,q1,w3,m3,bone,q4,w0,av,m2,w4,w9,q7,j2,erz,q2]
   ·have mixZ:=pickZero73_3 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q4⟩
    ·rcases h.zeros60 with ⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩
     ·rcases h.cash67 with q6|⟨q6,j2⟩
      ·linarith only[q3,q6]
      ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,f2⟩
       ·linarith only[payContra73,q7,hz.hw,q3,az,w0,w3,m3,j2,erz,w7,av,m2,w4,w9,q4,bone,f2,q2]
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j2⟩
      ·linarith only[payContra73,q1,m1,ez,ezr,q3,w3,m3,q7,un,re,m2,w4,w9,q4,w6,j2,bzero,q2]
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j2⟩
      ·linarith only[payContra73,f1,erz,w0,w1,w3,m3,hz.hw,m1,q3,ut,m2,w4,w9,q4,w7,j2,bzero,q2]
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j2⟩
      ·linarith only[payContra73,f1,ezr,ez,erz,w3,m3,w6,q3,un,re,m2,w4,w9,q4,m1,j2,bzero,q2]
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j2⟩
      ·linarith only[payContra73,f1,w1,w0,erz,w3,m3,j7,ez,q3,ut,m2,w4,w9,q4,w7,j2,bzero,q2]
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j2⟩
      ·linarith only[payContra73,f1,q1,ez,w6,w3,m3,ezr,q3,un,re,m2,w4,w9,q4,m1,j2,bzero,q2]
     ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j2⟩
      ·linarith only[payContra73,f1,q1,ez,w6,w3,m3,ezr,q3,un,t9,m2,w4,w9,q4,m1,j2,bzero,q2]
  ·rcases cashZ with q1|q1|⟨q1,q5⟩|⟨q1,q5⟩|q1
   ·have joinedZ:=rootNeg73 (by decide) q2 mix jetCost (by decide) (by decide)
    simp only[TSpec62,psiSpec,JSpec72,dSpec] at joinedZ
    rcases joinedZ with ⟨⟨q0,q4,j6⟩,joinedOther⟩|⟨⟨q0,q4,j6⟩,joinedOther⟩|⟨⟨q0,q4⟩,joinedOther⟩
    ·obtain ⟨q3,q7,j7⟩:=joinedOther
     linarith only[payContra73,q1,ez,kwz,w3,m3,w6,uk,t7,uv,bone,w4,q4,j6,kz,j7,bzero,q2]
    ·obtain ⟨q3,q7,j7⟩:=joinedOther
     linarith only[payContra73,q1,ez,kwz,w3,m3,w6,uk,t7,uv,bone,w4,w9,j6,kz,j7,bzero,q2]
    ·obtain ⟨q3,q7⟩:=joinedOther
     linarith only[payContra73,ez,q1,w3,m3,w6,uk,t7,uv,bone,kwz,w4,w9,q4,kz,q7,bzero,q0]
   ·have joinedZ:=rootNeg73 (by decide) q2 mix jetCost (by decide) (by decide)
    simp only[TSpec62,psiSpec,JSpec72,dSpec] at joinedZ
    rcases joinedZ with ⟨⟨q0,q4,j6⟩,joinedOther⟩|⟨⟨q0,q4,j6⟩,joinedOther⟩|⟨⟨q0,q4⟩,joinedOther⟩
    ·linarith only[q0,q1]
    ·linarith only[q0,q1]
    ·obtain ⟨q3,q7⟩:=joinedOther
     linarith only[payContra73,ez,kwz,w3,m3,w6,uk,t7,uv,bone,m2,w4,w9,q4,kz,q7,bzero,q1]
   ·have mixZ:=pickZero73_4 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q4,j6⟩|⟨q0,q4,j6⟩|⟨q0,q4⟩
    ·linarith only[q0,q1]
    ·linarith only[q0,q1]
    ·rcases h.vCases with q3|⟨q3,q7,j7,f1,g5,g2⟩
     ·rcases h.fix with q6|⟨q6,j2,j8⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with q8|q8
       ·linarith only[kwz,q8,w0,ez,q1]
       ·linarith only[payContra73,q6,q8,q3,w3,m3,h.so,w6,t7,ut,m2,w4,w9,q4,t9,q1,bzero,q5]
      ·rcases h.uCases with q8|⟨q8,f2,f6,f7,y8⟩
       ·rcases splitGap53 h.q.hp (by decide) (31) with q9|q9
        ·linarith only[kwz,w0,q9,ez,q1]
        ·rcases splitGap53 h.modT (by decide) (0) with j4|j4
         ·linarith only[q6,q8,j4]
         ·linarith only[payContra73,j4,un,q9,q3,w3,m3,h.so,w6,t7,bone,m2,w4,w9,q4,t9,q1,q5]
       ·linarith only[payContra73,f6,t8,kwz,j8,w3,m3,bone,uk,t7,ez,m2,w4,w9,q4,q8,q1,q3,q5]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      linarith only[payContra73,g5,ez,kwz,w6,w3,m3,kz,t7,uv,m2,w4,w9,q4,q3,q1,bzero,q5]
   ·have mixZ:=pickZero73_4 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q4,j6⟩|⟨q0,q4,j6⟩|⟨q0,q4⟩
    ·linarith only[payContra73,ez,kwz,w3,m3,w6,uk,t7,uv,bone,m2,w4,q4,j6,kz,q2,bzero,q5]
    ·linarith only[payContra73,q4,ez,kwz,w3,m3,w6,uk,t7,uv,bone,w4,w9,j6,kz,q2,bzero,q5]
    ·linarith only[q1,q0]
   ·linarith only[q1,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have w0:=h.q.hv.1;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w9:=h.q.hX;have m2:=h.cz;have m3:=h.bi;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine Int.not_lt.mp ?_
  intro payContra73
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1,g1⟩|⟨q2,j1,g1⟩|⟨q2,j1⟩
  ·rcases hf with q1|q1
   ·rcases geFarhighB128d more with q0|q0|q0
    ·obtain ⟨q3,q7⟩:=jointFarLeft73 mix q2
     linarith only[payContra73,m5,q0,ie,w6,w3,m3,q1,t7,uv,bone,m2,w4,w9,q7,t8,jetCost,bzero,hg]
    ·obtain ⟨q3,q7⟩:=jointFarLeft73 mix q2
     linarith only[payContra73,q0,m5,q1,w6,av,w3,h.b0,ie,t7,uv,bone,m2,w4,w9,q7,t8,jetCost,bzero,hg]
    ·obtain ⟨q3,q7⟩:=jointFarLeft73 mix q2
     linarith only[payContra73,m5,q0,ie,w6,w3,m3,q1,t7,uv,bone,m2,w4,w9,q7,t8,jetCost,bzero,hg]
   ·obtain ⟨q0,q4⟩:=jointFarLeft73 mix q2
    linarith only[payContra73,q2,q1,t8,m5,h.q.ha,w3,h.b0,w6,w0,t7,av,bone,m2,w4,w9,q4,jetCost,bzero,hg]
  ·rcases hf with q1|q1
   ·obtain ⟨q0,q4,j6⟩:=jointFarOne73 mix q2 (by decide)
    linarith only[payContra73,m5,q2,w6,w3,m3,ie,q1,t7,uv,bone,m2,w4,w9,j6,t8,jetCost,bzero,hg]
   ·obtain ⟨q0,q4,j6⟩:=jointFarOne73 mix q2 (by decide)
    linarith only[payContra73,m5,q2,w0,t8,w6,w3,h.b0,av,q1,t7,bone,un,m2,w4,w9,j6,jetCost,bzero,hg]
  ·rcases hf with q1|q1
   ·rcases id hp with q0|⟨q0,q4⟩|q0
    ·linarith only[q0,q2]
    ·rcases jointFarTwo73 mix q2 hp (by decide) with ⟨q3,q7,j7⟩|⟨q3,q7⟩
     ·linarith only[payContra73,t7,m5,q1,ie,w6,w3,m3,hg,uv,bone,m2,q4,w9,j7,t8,jetCost,bzero,q0]
     ·linarith only[q0,q3]
    ·rcases jointFarTwo73 mix q2 hp (by decide) with ⟨q3,q7,j7⟩|⟨q3,q7⟩
     ·linarith only[q3,q0]
     ·linarith only[payContra73,t7,m5,q1,ie,w6,w3,m3,hg,uv,bone,m2,w4,w9,q7,t8,jetCost,bzero,ef]
   ·rcases id hp with q0|⟨q0,q4⟩|q0
    ·linarith only[q0,q2]
    ·rcases jointFarTwo73 mix q2 hp (by decide) with ⟨q3,q7,j7⟩|⟨q3,q7⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
      ·linarith only[payContra73,t7,m5,q1,av,w0,w6,w3,h.b0,t8,hg,q6,un,m2,q4,w9,j7,jetCost,bzero,q0]
      ·linarith only[payContra73,q6,m5,q1,bone,w0,w6,w3,h.b0,t8,hg,un,t7,m2,q4,w9,j7,jetCost,av,q0]
     ·linarith only[q0,q3]
    ·rcases jointFarTwo73 mix q2 hp (by decide) with ⟨q3,q7,j7⟩|⟨q3,q7⟩
     ·linarith only[q3,q0]
     ·linarith only[payContra73,t6,q1,av,ie,w6,hw,m3,her,cm,h.q.he.2,un,bone,m2,w4,w9,q7,jetCost,bzero,q0]
  ·rcases hf with q1|q1
   ·obtain ⟨q0,q4⟩:=jointFarRest73 mix q2 (by decide) (by decide)
    linarith only[payContra73,hw,t6,ie,av,w6,w3,m3,q1,hg,h.q.hv.2,uv,bone,m2,w4,w9,q4,jetCost,bzero,q2]
   ·obtain ⟨q0,q4⟩:=jointFarRest73 mix q2 (by decide) (by decide)
    linarith only[payContra73,t6,q1,av,ie,her,h.q.he.2,m3,hw,cm,w6,bone,un,m2,w4,w9,q4,jetCost,bzero,q2]
  ·rcases hf with q1|q1
   ·obtain ⟨q0,q4⟩:=jointFarRest73 mix q2 (by decide) (by decide)
    linarith only[payContra73,hw,t6,ie,av,w6,w3,m3,q1,hg,h.q.hv.2,uv,bone,m2,w4,w9,q4,jetCost,bzero,q2]
   ·obtain ⟨q0,q4⟩:=jointFarRest73 mix q2 (by decide) (by decide)
    linarith only[payContra73,q2,t6,ie,un,hw,her,h.q.he.2,m3,av,cm,q1,w6,bone,m2,w4,w9,q4,jetCost,bzero]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pos;have t8:=h.q.he.1;have w0:=h.q.hv.1;have w3:=h.q.hc;have w6:=h.q.hi;have w8:=h.q.ha;have m2:=h.cz;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine Int.not_lt.mp ?_
  intro payContra73
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q1|q1
    ·have q0:=q1
     have q3:=q1
     obtain ⟨q6,j2⟩:=mixCell
     obtain ⟨q8,f2⟩:=jetCell
     linarith only[payContra73,hk,t8,m5,w8,q1,w3,m4,w6,w0,t7,av,bone,m2,wax0,hX,j2,lmu,hg,bzero,f2]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      have q6:=q1
      obtain ⟨q8,f2⟩:=mixCell
      obtain ⟨q9,f5⟩:=jetCell
      linarith only[payContra73,m5,hk,w6,q1,w3,h.bi,ie,t7,uv,bone,m2,wax0,hX,f2,lmu,t8,hg,bzero,f5]
     ·have q3:=q1
      have q6:=q1
      obtain ⟨q8,f2⟩:=mixCell
      obtain ⟨q9,f5⟩:=jetCell
      linarith only[q9,q4,hg]
   ·rcases nu with q1|q1
    ·have q0:=q1
     have q3:=q1
     obtain ⟨q6,j2,j8,f0⟩:=mixCell
     obtain ⟨q8,f2,f6,f7⟩:=jetCell
     linarith only[payContra73,hk,t8,m5,w8,q1,w3,m4,w6,w0,t7,av,bone,m2,wax0,f7,f0,xmu,hg,bzero,wax1]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      have q6:=q1
      obtain ⟨q8,f2,f6,f7⟩:=mixCell
      obtain ⟨q9,f5,y0,y1⟩:=jetCell
      linarith only[payContra73,m5,hk,w6,q1,w3,h.bi,ie,t7,uv,bone,m2,wax0,y1,f7,xmu,t8,hg,bzero,wax1]
     ·have q3:=q1
      have q6:=q1
      obtain ⟨q8,f2,f6,f7⟩:=mixCell
      obtain ⟨q9,f5,y0,y1⟩:=jetCell
      linarith only[q4,q9,hg]
   ·rcases nu with q1|q1
    ·have q0:=q1
     have q3:=q1
     obtain ⟨q6,j2,j8,f0⟩:=mixCell
     obtain ⟨q8,f2,f6,f7⟩:=jetCell
     linarith only[payContra73,hk,t8,m5,w8,wax0,w3,m4,w6,w0,t7,av,bone,m2,f7,q1,xmu,f0,lmu,hg,bzero]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      have q6:=q1
      obtain ⟨q8,f2,f6,f7⟩:=mixCell
      obtain ⟨q9,f5,y0,y1⟩:=jetCell
      linarith only[payContra73,m5,hk,w6,wax0,w3,h.bi,ie,t7,uv,bone,m2,y1,q1,xmu,f7,lmu,t8,hg,bzero]
     ·have q3:=q1
      have q6:=q1
      obtain ⟨q8,f2,f6,f7⟩:=mixCell
      obtain ⟨q9,f5,y0,y1⟩:=jetCell
      linarith only[q4,q9,hg]
   ·rcases nu with q1|q1
    ·have q0:=q1
     have q3:=q1
     obtain ⟨q6,j2,j8⟩:=mixCell
     obtain ⟨q8,f2,f6⟩:=jetCell
     linarith only[payContra73,hk,t8,m5,ie,q1,j0,m4,w6,uk,t7,av,bone,m2,h.q.hr,f6,j8,xmu,lmu,cm,bzero]
    ·have q0:=q1
     have q3:=q1
     obtain ⟨q6,j2,j8⟩:=mixCell
     obtain ⟨q8,f2,f6⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with q9|q9
     ·linarith only[payContra73,m5,hk,w6,j0,h.bi,t8,ie,t7,ur,q9,m2,wax1,f6,j8,wax0,rv,cm,bzero]
     ·linarith only[payContra73,hk,h.q.hs,t8,q9,w6,j0,h.bi,w0,t7,bone,un,m2,wax1,f6,j8,wax0,rv,cm]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q1|q1
   ·rcases nu2 with q0|q0
    ·linarith only[payContra73,hk,t8,m5,w8,q1,w0,m4,w6,cm,t7,av,bone,m2,y2,hX,hL,lmu3,y3,q0,bzero,j0]
    ·linarith only[payContra73,cm,hk,q0,ie,q1,m5,m4,t8,uk,w6,bone,m2,y2,t7,h.q.hr,xmu3,av,y3,lmu3,bzero,j0]
   ·rcases nearDiv53 nuq3 with q0|⟨q0,q4⟩
    ·rcases nu2 with q3|q3
     ·linarith only[payContra73,cm,hk,q1,w8,q3,m5,m4,t8,w0,w6,bone,m2,xmu3,t7,lmu2,y2,av,y3,lmu3,bzero,j0]
     ·linarith only[payContra73,m5,hk,w6,q1,ie,h.bi,cm,t7,uv,bone,m2,y2,q0,xmu3,lmu3,t8,y3,q3,bzero,j0]
    ·rcases nu2 with q3|q3
     ·linarith only[payContra73,q0,t8,lmu2,w8,q3,w0,m4,w6,cm,t7,av,bone,m2,m5,xmu2,y2,y3,hk,bzero,j0]
     ·linarith only[payContra73,m5,q0,w6,xmu3,ie,h.bi,t8,cm,t7,bone,m2,q4,hk,rv,y2,ur,y3,q3,bzero,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w8:=h.q.ha;have w9:=h.q.hX;have m2:=h.cz;have m3:=h.bi;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine Int.not_lt.mp ?_
  intro payContra73
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f4⟩|⟨j0,f4⟩|⟨j0,f4⟩
  ·have oneAll:=mainBands73 (by decide) (one j0) (mainY j0) (mainJ j0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·linarith only[hw,high.eq,m4,w1,w0,m5,w8,wax0,hg]
   ·linarith only[w0,w8,w1,wax0,m4,hw,m5,high.eq,hg]
   ·obtain ⟨q1,q5,j3⟩:=mixCell
    obtain ⟨q0,q4,j6⟩:=jetCell
    linarith only[payContra73,hw,w0,bone,av,ie,m5,w3,m4,w8,hg,high.eq,t7,m2,wax1,w9,j3,j6,bzero,wax0]
   ·obtain ⟨q1,q5⟩:=jetCell
    obtain ⟨q0,q4⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q3|q3
    ·rcases splitGap53 h.q.hp (by decide) (57) with q6|q6
     ·rcases step53 k (69) with q8|q8
      ·linarith only[q8,high.eq,w1,w0,w8,m5,m4,hg,wax0]
      ·rcases step53 i (0) with q9|q9
       ·linarith only[q9,high.eq,la,w0,w8,m4,t9,hg,q6,wax0]
       ·linarith only[payContra73,ie,high.eq,q6,m3,q9,w3,q8,t9,hg,t7,av,q3,m2,w4,w9,q4,wax0,bzero,q5]
     ·rcases h.uCases with q8|⟨q8,f2,f6,f7,y8⟩
      ·rcases h.highCash64 high with ⟨q9,f5⟩|q9|⟨q9,f5,y0,y1⟩|⟨q9,f5,y0,y1⟩
       ·linarith only[q9,q8,q3]
       ·linarith only[payContra73,q6,high.eq,w6,q9,j0,m3,wax0,t7,ie,q3,t8,m2,w4,w9,q4,q8,cm,bzero,q5]
       ·linarith only[payContra73,wax0,f5,m5,ie,w3,m4,high.eq,hg,t7,w6,q3,m2,w4,w9,q4,t8,q8,bzero,q5]
       ·linarith only[w1,high.eq,m5,t9,hw,m4,y0,hg,w0,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (58) with q9|q9
       ·linarith only[payContra73,hg,high.eq,q9,f6,uv,w3,m4,wax0,m5,w6,w0,q3,m2,w4,w9,q4,t7,bzero,q5]
       ·linarith only[payContra73,q9,cm,m5,t8,j0,m3,wax0,uv,w6,w0,q3,m2,w4,w9,q4,t7,bzero,q5]
    ·rcases splitGap53 h.q.hp (by decide) (57) with q6|q6
     ·linarith only[payContra73,q3,high.eq,bone,m4,m5,w3,w8,w0,hg,t7,la,q6,m2,w4,w9,q4,wax0,un,q5]
     ·linarith only[payContra73,q3,q6,w6,bone,j0,m3,wax0,t7,ie,t8,m2,w4,w9,q4,m5,cm,un,q5]
   ·obtain ⟨q1,q5,j3,j5⟩:=jetCell
    obtain ⟨q0,q4,j6,j9⟩:=mixCell
    linarith only[payContra73,m4,high.eq,m5,t8,w6,w3,w0,t7,j5,av,bone,un,m2,wax1,wax2,j9,hg,bzero,wax0]
   ·obtain ⟨q1,q5,j3⟩:=mixCell
    obtain ⟨q0,q4,j6⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q3|q3
    ·rcases step53 r (89) with q6|q6
     ·linarith only[payContra73,w0,m5,q6,w8,high.eq,w3,m4,t7,hg,ie,av,q3,m2,w4,wax1,j3,j6,bzero,wax0]
     ·rcases h.uCases with q8|⟨q8,f2,f6,f7,y8⟩
      ·rcases h.vCases with q9|⟨q9,f5,y0,y1,o2,o0⟩
       ·rcases step53 k (83) with j4|j4
        ·linarith only[payContra73,ie,t7,w0,j4,j0,m4,cm,q6,m5,q8,q3,m2,w4,wax1,j3,j6,bzero,wax0]
        ·linarith only[payContra73,t8,w6,q6,q8,j0,m3,q9,cm,t7,j4,q3,m2,w4,wax1,j3,j6,bzero,wax0]
       ·linarith only[payContra73,ie,high.eq,w6,m5,f5,t7,w3,q9,m4,hg,q8,q3,m2,w4,wax1,j3,j6,bzero,wax0]
      ·rcases step53 r (91) with q9|q9
       ·linarith only[payContra73,high.eq,m5,f6,w0,w3,q9,ie,hg,m4,um,q3,m2,w4,wax1,j3,t7,j6,bzero,wax0]
       ·linarith only[payContra73,q9,w0,m5,uv,j0,cm,w6,t8,m3,q3,m2,w4,wax1,j3,t7,j6,bzero,wax0]
    ·rcases step53 r (89) with q6|q6
     ·linarith only[payContra73,w0,m5,bone,w8,high.eq,w3,m4,t7,hg,q3,un,ie,m2,w4,wax1,j3,j6,q6,wax0]
     ·linarith only[payContra73,ie,high.eq,q6,m5,bone,av,j0,m4,cm,q3,un,t7,m2,w4,wax1,j3,j6,w6,wax0]
   ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5,f9⟩|⟨q1,q5,j3,j5,f9⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·linarith only[q1,q0]
     ·obtain ⟨q3,q7,j7,_⟩:=mixCell
      obtain ⟨q6,j2,j8,_⟩:=jetCell
      linarith only[payContra73,q5,cm,high.eq,ie,bone,j0,m3,lm,q4,high.w2,t8,av,m2,wax1,w9,j7,j8,w0,wax0]
    ·obtain ⟨q0,q4,j6,_⟩:=mixCell
     obtain ⟨q3,q7,j7,_⟩:=jetCell
     rcases splitGap53 h.q.hp (by decide) (42) with q6|q6
     ·rcases step53 p (373) with q8|q8
      ·linarith only[j5,w0,w1,q5,q8,high.eq,j0,t9,q6,wax0]
      ·linarith only[payContra73,av,j3,q6,w8,high.eq,w3,m3,hg,q8,w1,q1,w0,m2,wax1,w9,j6,j7,bzero,wax0]
     ·linarith only[payContra73,j5,high.eq,w6,j3,ie,j0,m3,q5,cm,q1,ut,m2,wax1,w9,j6,q6,j7,bzero,wax0]
    ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
     ·obtain ⟨q3,q7,j7,_⟩:=mixCell
      obtain ⟨q6,j2,j8,_⟩:=jetCell
      linarith only[payContra73,j5,cm,w8,lm,j0,m3,t9,q5,q0,q1,ut,m2,wax1,w9,j7,high.eq,j8,bzero,wax0]
     ·linarith only[w6,j3,high.w2,t9,q0,q4]
    ·obtain ⟨q0,q4,j6,_⟩:=mixCell
     obtain ⟨q3,q7,j7,_⟩:=jetCell
     linarith only[payContra73,j5,w0,cm,high.eq,lm,q5,j0,m3,t8,q1,ut,m2,wax1,w9,j6,ie,j7,bzero,wax0]
    ·obtain ⟨q0,q4,j6,_⟩:=mixCell
     obtain ⟨q3,q7,j7,_⟩:=jetCell
     linarith only[payContra73,j5,t8,w0,q5,high.eq,j0,m3,cm,lm,q1,ut,m2,wax1,w9,j6,ie,j7,bzero,wax0]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5,f9⟩|⟨q1,q5,j3,j5,f9⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·linarith only[q1,q0]
      ·obtain ⟨q3,q7⟩:=mixCell
       obtain ⟨q6,j2⟩:=jetCell
       linarith only[payContra73,q5,cm,high.eq,ie,bone,j0,m3,lm,q4,high.w2,t8,av,m2,w4,w9,q7,j2,w0,wax0]
     ·obtain ⟨q0,q4⟩:=mixCell
      obtain ⟨q3,q7⟩:=jetCell
      linarith only[payContra73,j5,high.eq,w0,q5,lm,t8,j0,m3,cm,q1,ut,m2,w4,w9,q4,high.w2,q7,bzero,wax0]
     ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
      ·obtain ⟨q3,q7⟩:=mixCell
       obtain ⟨q6,j2⟩:=jetCell
       linarith only[payContra73,j5,cm,w8,lm,j0,m3,t9,q5,q0,q1,ut,m2,w4,w9,q7,high.eq,j2,bzero,wax0]
      ·linarith only[w6,j3,high.w2,t9,q0,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      obtain ⟨q3,q7⟩:=jetCell
      linarith only[payContra73,j5,w0,t8,high.eq,lm,j0,m3,q5,cm,q1,ut,m2,w4,w9,q4,ie,q7,bzero,wax0]
     ·obtain ⟨q0,q4⟩:=mixCell
      obtain ⟨q3,q7⟩:=jetCell
      linarith only[payContra73,j5,w0,cm,q5,t8,j0,m3,high.eq,lm,q1,ut,m2,w4,w9,q4,ie,q7,bzero,wax0]
    ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5,f9⟩|⟨q1,q5,j3,j5,f9⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·linarith only[q1,q0]
      ·obtain ⟨q3,q7⟩:=mixCell
       obtain ⟨q6,j2⟩:=jetCell
       linarith only[payContra73,q5,cm,t8,ie,high.eq,j0,m3,bone,q4,high.w2,lm,av,m2,w4,w9,q7,j2,w0,ge8]
     ·obtain ⟨q0,q4⟩:=mixCell
      obtain ⟨q3,q7⟩:=jetCell
      linarith only[payContra73,j5,high.eq,high.w2,q5,lm,t8,j0,m3,cm,w0,q1,ut,m2,w4,w9,q4,q7,bzero,ge8]
     ·rcases h.vCases with q0|⟨q0,q4,j6,j9,g3,g4⟩
      ·obtain ⟨q3,q7⟩:=mixCell
       obtain ⟨q6,j2⟩:=jetCell
       linarith only[payContra73,j5,t9,cm,w8,j0,m3,lm,q5,q0,q1,ut,m2,w4,w9,q7,high.eq,j2,bzero,ge8]
      ·linarith only[high.w2,j3,w6,t9,q0,q4]
     ·obtain ⟨q0,q4⟩:=mixCell
      obtain ⟨q3,q7⟩:=jetCell
      linarith only[payContra73,j5,lm,t8,high.eq,q5,j0,m3,w0,cm,q1,ut,m2,w4,w9,q4,ie,q7,bzero,ge8]
     ·obtain ⟨q0,q4⟩:=mixCell
      obtain ⟨q3,q7⟩:=jetCell
      linarith only[payContra73,j5,w0,cm,q5,t8,j0,m3,high.eq,lm,q1,ut,m2,w4,w9,q4,ie,q7,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j0 with q1|⟨q1,q5⟩|q1
   ·linarith only[payContra73,w0,high.eq,la,f4,w6,q1,m4,t8,m5,t7,av,bone,m2,w4,w9,y2,y3,bzero,j0]
   ·linarith only[payContra73,m5,w6,av,f4,high.eq,t8,m4,t7,j0,w0,bone,un,m2,q5,w9,y2,y3,bzero,q1]
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9,g3⟩|⟨q0,q4,j6,j9,g3⟩
    ·linarith only[payContra73,q4,f4,w0,h.pay.floor,t8,lm,high.w2,m3,ie,j0,bone,av,m2,w4,w9,y2,y3,high.eq,q1]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q3|q3
     ·rcases step53 r (170) with q6|q6
      ·linarith only[w0,w1,q6,lm,q4,j0,high.eq,w8]
      ·linarith only[payContra73,j9,high.eq,q6,f4,ie,j0,j6,m3,high.w2,q0,ut,m2,w4,w9,y2,q3,y3,bzero,q1]
     ·linarith only[payContra73,j9,q4,w6,f4,q3,j6,m3,j0,high.eq,q0,ut,m2,w4,w9,y2,ie,y3,bzero,q1]
    ·rcases h.vCases with q3|⟨q3,q7,j7,f1,g5,g2⟩
     ·linarith only[payContra73,j9,f4,j0,w8,lm,m3,t9,q4,q3,q0,ut,m2,w4,w9,y2,high.eq,y3,bzero,q1]
     ·linarith only[q3,j6,w6,t9,high.w2,q7]
    ·linarith only[payContra73,j9,lm,w0,high.eq,q4,j0,m3,f4,ie,t8,q0,ut,m2,w4,w9,y2,y3,bzero,q1]
    ·linarith only[payContra73,j9,f4,t8,q4,ie,high.eq,j0,m3,w0,lm,q0,ut,m2,w4,w9,y2,y3,bzero,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j0 with q1|⟨q1,q5,j3⟩|q1
   ·linarith only[payContra73,w0,f4,la,q1,w6,high.eq,m4,t8,m5,t7,av,bone,m2,w4,w9,y2,y3,bzero,j0]
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[payContra73,t7,f4,w6,av,t8,high.eq,high.w2,m4,w0,j0,q0,m5,m2,q5,j3,y2,y3,bzero,q1]
    ·linarith only[payContra73,q0,f4,w6,av,t8,high.eq,high.w2,m3,bone,m5,un,t7,m2,q5,j3,y2,y3,w0,j0]
   ·linarith only[payContra73,q1,j0,t9,lm,ie,high.eq,h.pay.floor,m3,w0,cm,high.w2,av,bone,m2,w4,w9,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[payContra73,av,high.eq,t8,w6,f4,lm,m3,ie,m5,t7,bone,un,m2,w4,w9,y2,y3,bzero,j0]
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
theorem wideB128z:JRulesB72 .z .psi 128 ⟨65139127259904,60180629249280,-70167762608896,12036975405080,44974684268520,-57011659673600,-12314768872680,0,3794333761590,84220738755840,1326638673920,-13604539541120,-22397936172735,0,1153437931395,834090361810,610790645565⟩ 1246320281475 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pos;have t8:=h.q.he.1;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w7:=h.q.hr;have w9:=h.q.hX;have m1:=h.limit;have m3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,j1,g1,y6⟩|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
  ·have mixZ:=rootZero73 (by decide) q2 mix (by decide)
   obtain ⟨q1,q5,j3,j5⟩:=mixZ
   rcases splitGap53 h.modT (by decide) (0) with q0|q0
   ·linarith only[q2,ue,w6,w0,erz,w3,m3,ezr,t7,q0,j1,g1,y6,j5,bzero]
   ·linarith only[q2,re,erz,ezr,w3,m3,w6,t7,bone,un,j1,g1,y6,j5,q0]
  ·have mixZ:=rootOne73 (by decide) q2 mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨q1,q5⟩:=mixZ
   rcases h.noGPay with q0|⟨q0,q4⟩|q0
   ·exfalso;linarith only[hz.hw,t8,az,q0,h.b0,w0,w1,h.so,q2]
   ·linarith only[q4,hz.hw,ez,az,w7,w3,m3,erz,w1,bone,ezr,w4,w9,j1,q5,h.pay.floor,q2]
   ·rcases h.zeros60 with ⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩|⟨q3,q7,j7,f1⟩
    ·linarith only[q7,hz.hw,ez,az,w7,w3,m3,erz,w1,bone,w4,w9,j1,q5,ezr,q0,q2]
    ·linarith only[q0,m1,ez,ezr,q3,w3,m3,q7,un,re,w4,w9,j1,q5,w6,bzero,q2]
    ·linarith only[f1,erz,w0,w1,w3,m3,hz.hw,m1,q3,ut,w4,w9,j1,q5,w7,bzero,q2]
    ·linarith only[f1,ezr,ez,erz,w3,m3,w6,q3,un,re,w4,w9,j1,q5,m1,bzero,q2]
    ·linarith only[f1,w1,w0,erz,w3,m3,j7,ez,q3,ut,w4,w9,j1,q5,w7,bzero,q2]
    ·rcases h.zero67 with q6|q6|q6|⟨q6,j2⟩|q6|q6|q6
     ·exfalso;linarith only[q6,q3]
     ·exfalso;linarith only[q6,q7]
     ·linarith only[m1,w0,ez,w3,m3,w7,q6,erz,q3,ut,w4,w9,j1,q5,t8,bzero,q2]
     ·linarith only[j2,erz,w7,t8,w3,m3,m1,ezr,q3,w0,w4,w9,j1,q5,w1,bzero,q2]
     ·linarith only[f1,q6,w0,hz.hw,w3,m3,erz,w7,q3,ut,w4,w9,j1,q5,w1,bzero,q2]
     ·linarith only[q6,w1,hz.hw,w7,w3,m3,erz,m1,q3,ut,w4,w9,j1,q5,w0,bzero,q2]
     ·linarith only[q6,w1,hz.hw,w7,w3,m3,erz,m1,q3,ut,w4,w9,j1,q5,w0,bzero,q2]
    ·rcases h.zero67 with q6|q6|q6|⟨q6,j2⟩|q6|q6|q6
     ·exfalso;linarith only[q6,q3]
     ·exfalso;linarith only[q6,q7]
     ·linarith only[m1,w0,ez,w3,m3,w7,q6,erz,q3,ut,w4,w9,j1,q5,t8,bzero,q2]
     ·linarith only[w1,j2,m1,w7,t8,w3,m3,ezr,erz,q3,w0,w4,w9,j1,q5,bzero,q2]
     ·linarith only[f1,q6,w0,hz.hw,w3,m3,erz,w7,q3,ut,w4,w9,j1,q5,w1,bzero,q2]
     ·linarith only[q6,w7,w0,hz.hw,w3,m3,erz,m1,q3,ut,w4,w9,j1,q5,w1,bzero,q2]
     ·linarith only[q6,w7,w1,hz.hw,w3,m3,erz,m1,q3,ut,w4,w9,j1,q5,w0,bzero,q2]
  ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
   ·exfalso;linarith only[h.so,hz.hw,t8,az,q1,h.b0,w0,w1,q2]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·exfalso;linarith only[q1,q0]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[q5,hz.hw,w7,az,q1,w3,bone,erz,q4,w0,av,w4,w9,j1,q7,m3,q2]
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩
    ·rcases h.cash67 with q3|⟨q3,q7⟩
     ·exfalso;linarith only[q0,q3]
     ·have mixZ:=pickZero73_2 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩
      ·linarith only[q4,hz.hw,bone,az,av,w3,m3,q7,erz,q0,w7,w4,w9,j1,j2,w0,q2]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[q1,m1,ez,ezr,q0,w3,m3,q4,un,re,w4,w9,j1,q7,w6,bzero,q2]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[j9,erz,w0,w1,w3,m3,hz.hw,m1,q0,ut,w4,w9,j1,q7,w7,bzero,q2]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[j9,ezr,ez,erz,w3,m3,w6,q0,un,re,w4,w9,j1,q7,m1,bzero,q2]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[j9,w1,w0,erz,w3,m3,j6,ez,q0,ut,w4,w9,j1,q7,w7,bzero,q2]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[j9,q1,ez,w6,w3,m3,ezr,q0,un,re,w4,w9,j1,q7,m1,bzero,q2]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[j9,q1,ez,w6,w3,m3,ezr,q0,un,re,w4,w9,j1,q7,m1,bzero,q2]
  ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
   ·exfalso;linarith only[h.so,hz.hw,t8,az,q1,h.b0,w0,w1,q2]
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·exfalso;linarith only[q1,q0]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[q5,hz.hw,w7,az,q1,w3,m3,bone,q4,w0,av,w4,w9,j1,q7,erz,q2]
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩|⟨q0,q4,j6,j9⟩
    ·rcases h.cash67 with q3|⟨q3,q7⟩
     ·exfalso;linarith only[q0,q3]
     ·have mixZ:=pickZero73_3 (by decide) q2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,j2⟩
      ·linarith only[q4,hz.hw,q0,az,w0,w3,m3,q7,erz,w7,av,w4,w9,j1,j2,bone,q2]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[q1,m1,ez,ezr,q0,w3,m3,q4,un,re,w4,w9,j1,q7,w6,bzero,q2]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[j9,erz,w0,w1,w3,m3,hz.hw,m1,q0,ut,w4,w9,j1,q7,w7,bzero,q2]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[j9,ezr,ez,erz,w3,m3,w6,q0,un,re,w4,w9,j1,q7,m1,bzero,q2]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[j9,w1,w0,erz,w3,m3,j6,ez,q0,ut,w4,w9,j1,q7,w7,bzero,q2]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[j9,q1,ez,w6,w3,m3,ezr,q0,un,re,w4,w9,j1,q7,m1,bzero,q2]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q7⟩
     ·linarith only[j9,q1,ez,w6,w3,m3,ezr,q0,un,re,w4,w9,j1,q7,m1,bzero,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q1,q5,j3⟩|⟨q1,q5,j3⟩|⟨q1,q5⟩
   ·linarith only[ez,kwz,w3,m3,w6,uk,t7,uv,bone,w4,q5,j1,j3,kz,bzero,q2]
   ·linarith only[ez,kwz,w3,m3,w6,uk,t7,uv,bone,w4,w9,j1,j3,kz,bzero,q2]
   ·linarith only[ez,kwz,w3,m3,w6,uk,t7,uv,bone,w4,w9,j1,q5,kz,bzero,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w9:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1,g1⟩|⟨q2,j1,g1⟩|⟨q2,j1⟩
  ·rcases hf with q1|q1
   ·obtain ⟨q0,q4⟩:=jointFarLeft73 mix q2
    linarith only[w6,q1,ie,t9,w3,h.bi,uk,t7,bone,w4,w9,j1,q4,uv,bzero,hg]
   ·obtain ⟨q0,q4⟩:=jointFarLeft73 mix q2
    linarith only[q2,q1,w6,h.so,h.q.ha,w3,h.b0,t8,h.q.hv.1,t7,av,bone,w4,w9,j1,q4,bzero,hg]
  ·rcases hf with q1|q1
   ·obtain ⟨q0,q4,j6⟩:=jointFarOne73 mix q2 (by decide)
    linarith only[q2,w6,t8,w3,h.b0,ie,q1,t7,uv,bone,w4,w9,j1,j6,h.so,bzero,hg]
   ·obtain ⟨q0,q4,j6⟩:=jointFarOne73 mix q2 (by decide)
    linarith only[h.so,q2,h.q.hv.1,t8,w6,w3,h.b0,av,q1,t7,bone,un,w4,w9,j1,j6,bzero,hg]
  ·rcases jointFarTwo73 mix q2 hp (by decide) with ⟨q1,q5,j3⟩|⟨q1,q5⟩
   ·linarith only[t7,h.so,ie,her,gr,h.b0,w3,t8,w6,bone,q5,w9,g1,j3,um,bzero,q2]
   ·linarith only[hw,t6,ie,her,gr,h.bi,av,cm,w6,uv,bone,w4,w9,g1,q5,t9,bzero,q1]
  ·obtain ⟨q1,q5⟩:=jointFarRest73 mix q2 (by decide) (by decide)
   linarith only[hw,t6,ie,av,her,gr,h.bi,bone,cm,uv,w6,w4,w9,g1,q5,t9,bzero,q2]
  ·obtain ⟨q1,q5⟩:=jointFarRest73 mix q2 (by decide) (by decide)
   linarith only[hw,t6,ie,av,her,gr,h.bi,uv,cm,w6,bone,w4,w9,j1,q5,t9,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pos;have t8:=h.q.he.1;have w0:=h.q.hv.1;have w3:=h.q.hc;have w6:=h.q.hi;have w7:=h.q.hr;have w8:=h.q.ha;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=w7;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j0 cost mix jetCost (by decide) (by decide) (by decide)
   have jlz : L<0 ∨ (2*128≤L ∧ L<4*128) ∨ 6*128≤L:=by
     have hh:=jlog rfl j0
     clear * - hh
     omega
   simp only[TSpec62,psiSpec,JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q1|q1
    ·have q0:=q1
     have q3:=q1
     obtain ⟨q6,j2⟩:=mixCell
     linarith only[hk,t8,m5,w8,q1,w3,m4,w6,w0,t7,av,bone,wax0,hX,wax1,j2,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      have q6:=q1
      obtain ⟨q8,f2⟩:=mixCell
      linarith only[hk,w6,q1,w3,m4,t8,ie,t7,uv,bone,wax0,hX,wax1,f2,lmu,m5,bzero,hg]
     ·have q3:=q1
      have q6:=q1
      obtain ⟨q8,f2⟩:=mixCell
      exfalso;linarith only[q4,wax0,hg]
   ·rcases nu with q1|q1
    ·have q0:=q1
     have q3:=q1
     obtain ⟨q6,j2,j8,f0⟩:=mixCell
     linarith only[hk,t8,m5,w8,q1,w3,m4,w6,w0,t7,av,bone,wax3,wax0,hg,f0,xmu,bzero,wax1]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      have q6:=q1
      obtain ⟨q8,f2,f6,f7⟩:=mixCell
      linarith only[hk,w6,q1,w3,m4,t8,ie,t7,uv,bone,wax3,wax0,hg,f7,xmu,m5,bzero,wax1]
     ·have q3:=q1
      have q6:=q1
      obtain ⟨q8,f2,f6,f7⟩:=mixCell
      exfalso;linarith only[q4,wax0,hg]
   ·rcases nu with q1|q1
    ·have q0:=q1
     have q3:=q1
     obtain ⟨q6,j2,j8,f0⟩:=mixCell
     linarith only[hk,t8,m5,w8,wax0,w3,m4,w6,w0,t7,av,bone,hg,q1,xmu,f0,lmu,bzero,wax3]
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q3:=q1
      have q6:=q1
      obtain ⟨q8,f2,f6,f7⟩:=mixCell
      linarith only[hk,w6,wax0,w3,m4,t8,ie,t7,uv,bone,hg,q1,xmu,f7,lmu,m5,bzero,wax3]
     ·have q3:=q1
      have q6:=q1
      obtain ⟨q8,f2,f6,f7⟩:=mixCell
      exfalso;linarith only[q4,wax0,hg]
   ·rcases nu with q1|q1
    ·have q0:=q1
     have q3:=q1
     obtain ⟨q6,j2,j8⟩:=mixCell
     linarith only[hk,re,m5,ie,q1,j0,m4,w6,uk,t7,av,bone,w7,cm,j8,xmu,lmu,bzero,wax2]
    ·have q0:=q1
     have q3:=q1
     obtain ⟨q6,j2,j8⟩:=mixCell
     rcases jlz with q8|⟨q8,f2⟩|q8
     ·exfalso;linarith only[q8,wax0]
     ·exfalso;linarith only[f2,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with q9|q9
      ·linarith only[m5,hk,w6,j0,m4,t8,ie,t7,ur,q9,wax1,cm,j8,q8,rv,bzero,wax2]
      ·linarith only[h.q.hK,hk,t8,q9,w6,j0,h.bi,h.q.hs,t7,bone,un,wax1,cm,j8,q8,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q1|q1
   ·rcases nu2 with q0|q0
    ·rcases nu with q3|q3
     ·linarith only[hk,t8,m5,w8,q1,w0,m4,w6,cm,t7,av,bone,y2,hX,xmu3,y,lmu3,q3,q0,bzero,j0]
     ·linarith only[cm,hk,q3,w8,q1,m5,m4,t8,un,w6,bone,y,t7,w7,lmu3,xmu3,y2,av,q0,bzero,j0]
    ·rcases nu with q3|q3
     ·linarith only[cm,hk,q0,ie,q1,m5,m4,t8,un,w6,bone,y2,t7,lmu3,w7,y,xmu3,av,q3,bzero,j0]
     ·linarith only[cm,hk,ur,q0,t8,q1,m5,m4,h.q.hs,w6,bone,y2,t7,rv,y,xmu3,q3,av,lmu3,bzero,j0]
   ·rcases nearDiv53 nuq3 with q0|⟨q0,q4⟩
    ·rcases nu2 with q3|q3
     ·rcases nu with q6|q6
      ·linarith only[cm,hk,q1,w8,q3,m5,m4,t8,w0,w6,bone,xmu3,t7,lmu2,y,y2,q6,av,xmu2,bzero,j0]
      ·linarith only[cm,hk,q1,w8,q3,m5,m4,t8,un,w6,bone,y,t7,q0,lmu2,xmu2,y2,av,q6,bzero,j0]
     ·rcases nu with q6|q6
      ·linarith only[cm,hk,q1,ie,q6,m5,m4,t8,un,w6,bone,y2,t7,lmu,q0,y,xmu,av,q3,bzero,j0]
      ·linarith only[hk,w6,q1,ie,m4,t8,cm,t7,uv,bone,y2,q0,xmu3,y,lmu3,q6,m5,q3,bzero,j0]
    ·rcases nu2 with q3|q3
     ·rcases nu with q6|q6
      ·linarith only[q0,t8,lmu2,w8,q3,w0,m4,w6,cm,t7,av,bone,m5,xmu2,y,y2,q6,hk,bzero,j0]
      ·linarith only[cm,w7,q6,w8,q3,m5,m4,t8,lmu2,w6,bone,un,t7,xmu2,y,y2,av,hk,bzero,j0]
     ·rcases nu with q6|q6
      ·linarith only[cm,w7,q3,ie,q6,m5,m4,t8,lmu,w6,bone,un,xmu,t7,y,y2,av,hk,bzero,j0]
      ·linarith only[m5,q0,w6,xmu3,ie,h.q.hK,t8,cm,t7,ur,bone,q4,hk,y2,rv,y,q6,q3,bzero,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pos;have t8:=h.q.he.1;have w0:=h.q.hv.1;have w4:=h.q.hL;have w6:=h.q.hi;have w9:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,f4⟩|⟨j0,f4⟩|⟨j0,f4⟩
  ·have jlz : L<0 ∨ (2*128≤L ∧ L<4*128) ∨ 6*128≤L:=by
     have hh:=jlog rfl j0
     clear * - hh
     omega
   have oneAll:=mainBands73 (by decide) (one j0) (mainY j0) (mainJ j0)
   simp only[JSpec72,zSpec72,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨q1,q5,j3⟩:=mixCell
    linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,h.q.hX,wax2,j3,bzero,wax0]
   ·obtain ⟨q1,q5⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (57) with q3|q3
     ·rcases step53 k (69) with q6|q6
      ·exfalso;linarith only[q6,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,wax0]
      ·linarith only[high.eq,la,h.q.hv.1,h.q.ha,h.pay.pos,h.q.hc,h.b0,q6,hg,q3,av,q0,h.q.hL,h.q.hX,wax1,q5,bzero,wax0]
     ·rcases h.uCases with q6|⟨q6,j2,j8,f0,g9⟩
      ·rcases h.highCash64 high with ⟨q8,f2⟩|q8|⟨q8,f2,f6,f7⟩|⟨q8,f2,f6,f7⟩
       ·exfalso;linarith only[q8,q6,q0]
       ·linarith only[q3,high.eq,h.q.hi,h.q.he.1,j0,h.bi,wax0,h.pay.pos,ie,q0,q6,h.q.hL,h.q.hX,wax1,q5,q8,bzero,cm]
       ·linarith only[wax0,f2,h.so,ie,h.q.hc,h.b0,high.eq,hg,h.pay.pos,q6,q0,h.q.hL,h.q.hX,wax1,q5,h.q.he.1,bzero,h.q.hi]
       ·exfalso;linarith only[h.q.hv.2,high.eq,h.so,h.q.he.2,hw,h.b0,f6,hg,h.q.hv.1,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (58) with q8|q8
       ·rcases step53 r (116) with q9|q9
        ·exfalso;linarith only[h.so,h.q.hv.1,high.eq,q3,j8,ie,h.b0,wax0,q9,hg]
        ·linarith only[hg,h.so,h.q.hv.1,q8,h.pay.pos,h.q.hc,h.b0,wax0,j8,q9,high.eq,q0,h.q.hL,h.q.hX,wax1,q5,uv,bzero]
       ·linarith only[q8,cm,h.so,h.q.he.1,j0,h.b0,wax0,uv,h.q.hi,h.q.hv.1,q0,h.q.hL,h.q.hX,wax1,q5,h.pay.pos,bzero]
    ·rcases splitGap53 h.q.hp (by decide) (57) with q3|q3
     ·linarith only[q0,high.eq,bone,h.b0,h.so,h.q.hc,h.q.ha,h.q.hv.1,hg,h.pay.pos,ie,q3,h.q.hL,h.q.hX,wax1,q5,un,wax0]
     ·linarith only[q0,q3,h.q.hi,bone,j0,h.b0,wax0,h.pay.pos,ie,h.q.he.1,h.q.hL,h.q.hX,wax1,q5,h.so,un,cm]
   ·obtain ⟨q1,q5,j3,j5⟩:=mixCell
    linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,h.q.hv.1,h.pay.pos,hg,av,bone,un,wax1,wax2,wax3,j5,bzero,wax0]
   ·obtain ⟨q1,q5,j3⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (89) with q3|q3
     ·linarith only[h.q.hv.1,h.so,q3,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,q0,h.q.hL,wax1,wax2,j3,bzero,wax0]
     ·rcases h.uCases with q6|⟨q6,j2,j8,f0,g9⟩
      ·rcases h.vCases with q8|⟨q8,f2,f6,f7,y8,o1⟩
       ·rcases step53 k (83) with q9|q9
        ·linarith only[ie,h.pay.pos,h.q.hv.1,q9,j0,h.b0,cm,q3,h.so,q6,q0,h.q.hL,wax1,wax2,j3,bzero,wax0]
        ·linarith only[h.q.he.1,h.q.hi,q3,q6,j0,h.bi,q8,cm,h.pay.pos,q9,q0,h.q.hL,wax1,wax2,j3,bzero,wax0]
       ·linarith only[ie,high.eq,h.q.hi,h.so,f2,h.pay.pos,h.q.hc,q8,h.b0,hg,q6,q0,h.q.hL,wax1,wax2,j3,bzero,wax0]
      ·rcases step53 r (91) with q8|q8
       ·linarith only[high.eq,h.so,j8,h.q.hv.1,h.q.hc,q8,ie,hg,h.b0,um,q0,h.q.hL,wax1,wax2,j3,h.pay.pos,bzero,wax0]
       ·linarith only[q8,h.q.hv.1,h.so,uv,j0,cm,h.q.hi,h.q.he.1,h.b0,q0,h.q.hL,wax1,wax2,j3,h.pay.pos,bzero,wax0]
    ·rcases step53 r (89) with q3|q3
     ·linarith only[h.q.hv.1,h.so,bone,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,q0,un,ie,h.q.hL,wax1,wax2,j3,q3,wax0]
     ·rcases h.vCases with q6|⟨q6,j2,j8,f0,g9,g8⟩
      ·rcases step53 k (83) with q8|q8
       ·linarith only[ie,q0,bone,q8,j0,h.b0,cm,q3,h.so,un,h.pay.pos,h.q.hL,wax1,wax2,j3,h.q.hv.1,wax0]
       ·linarith only[bone,h.q.hi,q3,q8,j0,h.bi,q6,cm,q0,un,h.pay.pos,h.q.hL,wax1,wax2,j3,h.q.he.1,wax0]
      ·exfalso;linarith only[q0,un,g9]
   ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5,f9⟩|⟨q1,q5,j3,j5,f9⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·exfalso;linarith only[q1,q0]
     ·obtain ⟨q3,q7,j7,_⟩:=mixCell
      linarith only[q5,cm,high.eq,ie,bone,j0,h.bi,lm,q4,high.w2,h.q.he.1,av,wax1,h.q.hX,wax2,j7,h.q.hi,wax0]
    ·obtain ⟨q0,q4,j6,_⟩:=mixCell
     rcases jlz with q3|⟨q3,q7⟩|q3
     ·exfalso;linarith only[q3,wax1]
     ·rcases splitGap53 h.q.hp (by decide) (42) with q6|q6
      ·rcases step53 p (373) with q8|q8
       ·exfalso;linarith only[j5,h.q.hv.1,h.q.hv.2,q5,q8,high.eq,j0,h.q.he.2,q6,wax0]
       ·linarith only[av,j3,q6,h.q.ha,high.eq,h.q.hc,h.bi,hg,q8,q3,q1,h.q.hv.1,h.q.hv.2,h.q.hX,wax2,j6,bzero,wax0]
      ·rcases h.vCases with q8|⟨q8,f2,f6,f7,y8,o1⟩
       ·linarith only[j5,high.eq,q8,h.q.he.1,h.q.hi,j0,h.bi,q5,q3,q1,ut,cm,h.q.hX,wax2,j6,q6,bzero,wax0]
       ·linarith only[j5,high.eq,high.w2,q8,h.q.hi,j0,h.bi,ie,q3,uv,q1,cm,h.q.hX,wax2,j6,f2,bzero,wax0]
     ·linarith only[q3,h.q.he.1,h.q.hv.1,q5,lm,high.eq,j0,h.bi,cm,q1,ut,j5,h.q.hX,wax2,j6,high.w2,bzero,wax0]
    ·obtain ⟨q0,q4,j6,_⟩:=mixCell
     rcases h.vCases with q3|⟨q3,q7,j7,f1,g5,g2⟩
     ·rcases jlz with q6|⟨q6,j2⟩|q6
      ·exfalso;linarith only[q6,wax1]
      ·linarith only[j5,cm,h.q.ha,lm,j0,h.bi,h.q.hi,q6,q3,q1,ut,q5,h.q.hX,wax2,j6,high.eq,bzero,wax0]
      ·linarith only[q6,cm,h.q.ha,lm,j0,h.bi,h.q.hi,q5,q3,q1,ut,j5,h.q.hX,wax2,j6,high.eq,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,j3,high.w2,h.q.he.2,q3,q7]
    ·obtain ⟨q0,q4,j6,_⟩:=mixCell
     linarith only[j5,h.q.hv.1,cm,high.eq,lm,q5,j0,h.bi,h.q.he.1,q1,ut,wax1,h.q.hX,wax2,j6,ie,bzero,wax0]
    ·obtain ⟨q0,q4,j6,_⟩:=mixCell
     linarith only[j5,h.q.he.1,h.q.hv.1,q5,high.eq,j0,h.bi,cm,lm,q1,ut,wax1,h.q.hX,wax2,j6,ie,bzero,wax0]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5,f9⟩|⟨q1,q5,j3,j5,f9⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q3,q7⟩:=mixCell
       linarith only[q5,cm,high.eq,ie,bone,j0,h.bi,lm,q4,high.w2,h.q.he.1,av,h.q.hL,h.q.hX,y7,q7,h.q.hi,wax0]
     ·obtain ⟨q0,q4⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (42) with q3|q3
      ·rcases step53 p (1013) with q6|q6
       ·exfalso;linarith only[j5,high.eq,h.q.hv.2,q5,q6,h.q.hv.1,j0,h.q.he.2,q3,wax0]
       ·linarith only[av,j3,q3,h.q.ha,high.eq,h.q.hc,h.bi,hg,h.q.hv.2,wax0,q1,h.q.hv.1,h.q.hL,h.q.hX,y7,q4,bzero,q6]
      ·rcases h.vCases with q6|⟨q6,j2,j8,f0,g9,g8⟩
       ·linarith only[j5,q5,q6,cm,h.q.he.1,j0,h.bi,h.q.hi,high.eq,q1,ut,h.q.hL,h.q.hX,y7,q4,q3,bzero,wax0]
       ·linarith only[j5,ie,high.w2,cm,q6,j0,h.bi,h.q.hi,high.eq,uv,q1,h.q.hL,h.q.hX,y7,q4,j2,bzero,wax0]
     ·obtain ⟨q0,q4⟩:=mixCell
      rcases h.vCases with q3|⟨q3,q7,j7,f1,g5,g2⟩
      ·linarith only[j5,cm,h.q.ha,lm,j0,h.bi,h.q.hi,q5,q3,q1,ut,h.q.hL,h.q.hX,y7,q4,high.eq,bzero,wax0]
      ·exfalso;linarith only[h.q.hi,j3,high.w2,h.q.he.2,q3,q7]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[j5,h.q.hv.1,h.q.he.1,high.eq,lm,j0,h.bi,q5,cm,q1,ut,h.q.hL,h.q.hX,y7,q4,ie,bzero,wax0]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[j5,h.q.hv.1,cm,q5,h.q.he.1,j0,h.bi,high.eq,lm,q1,ut,h.q.hL,h.q.hX,y7,q4,ie,bzero,wax0]
    ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5⟩|⟨q1,q5,j3,j5,f9⟩|⟨q1,q5,j3,j5,f9⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q3,q7⟩:=mixCell
       linarith only[q5,cm,h.q.he.1,ie,high.eq,j0,h.bi,bone,q4,high.w2,lm,av,h.q.hL,h.q.hX,wax1,q7,h.q.hi,ge8]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[j5,high.eq,q5,lm,h.q.he.1,j0,h.bi,cm,h.q.hv.1,high.w2,q1,ut,h.q.hL,h.q.hX,wax1,q4,bzero,ge8]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[j5,ie,cm,high.w5,h.q.hi,j0,h.bi,high.w2,lm,q1,ut,h.q.hL,h.q.hX,wax1,q4,high.eq,bzero,ge8]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[j5,lm,h.q.he.1,high.eq,q5,j0,h.bi,h.q.hv.1,cm,q1,ut,h.q.hL,h.q.hX,wax1,q4,ie,bzero,ge8]
     ·obtain ⟨q0,q4⟩:=mixCell
      linarith only[j5,h.q.hv.1,cm,q5,h.q.he.1,j0,h.bi,high.eq,lm,q1,ut,h.q.hL,h.q.hX,wax1,q4,ie,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j0 with q1|⟨q1,q5⟩|q1
   ·linarith only[w0,high.eq,t8,f4,h.q.ha,q1,h.b0,w6,h.so,t7,av,bone,w4,w9,y,y2,bzero,j0]
   ·linarith only[h.so,w6,av,f4,high.eq,t8,h.b0,t7,j0,w0,bone,un,q5,w9,y,y2,bzero,q1]
   ·linarith only[q1,h.pay.floor,w0,lm,f4,high.eq,ie,h.bi,t8,j0,high.w2,av,bone,w4,w9,y,y2,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j0 with q1|⟨q1,q5,j3⟩|q1
   ·linarith only[w0,f4,t8,q1,h.q.ha,high.eq,h.b0,w6,h.so,t7,av,bone,w4,w9,y,y2,bzero,j0]
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[t7,f4,w6,av,t8,high.eq,high.w2,h.b0,w0,j0,q0,h.so,q5,j3,y,y2,bzero,q1]
    ·linarith only[q0,f4,w6,av,t8,high.eq,high.w2,h.b0,bone,h.so,un,t7,q5,j3,y,y2,w0,j0]
   ·linarith only[q1,j0,w0,lm,ie,high.eq,h.pay.floor,h.bi,t8,cm,high.w2,av,bone,w4,w9,y,y2,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,t8,w6,f4,lm,h.b0,ie,h.so,t7,bone,un,w4,w9,y,y2,bzero,cm]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

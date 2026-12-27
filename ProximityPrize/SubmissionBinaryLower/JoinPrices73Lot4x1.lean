import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.ZeroJoin73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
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
theorem G64Pay73psix265a0n0SB:MixRules62 .psi 64 ⟨891575183270400607817425088096504192,801507020652861986981519752392226944,-773298843841250628586720343577727744,138134837536962151191379188402163080,563240423855310648747056998315955800,-701375261392272799938436186718118880,-123988666790143485335893869835831096,0,26872192284799433427207208519228242,773298843841250628586720343577727744,18671192203362466189302687700059584,26084753813521092470349343110377360,-299260169724106443339440744338840364,0,27745244165088214307818377498573515,0,14311737676920094346154774254083968⟩ 9912258995245456165462377676298432:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.pole.1;have t7:=h.pay.floor;have t8:=h.pay.pos;have t9:=h.q.he.1;have w0:=h.q.he.2;have w1:=h.q.hv.1;have w3:=h.q.hv.2;have w4:=h.q.hc;have w6:=h.q.hL;have w7:=h.q.hi;have w8:=h.q.hr;have m2:=h.limit;have m4:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q2,f9,g9⟩|⟨q1,q2⟩|⟨q1,q2⟩|⟨q1,q2⟩|⟨q1,q2⟩
  ·have mixZ:=rootZero73 (by decide) q1 mix (by decide)
   obtain ⟨q5,q6,j4,j9⟩:=mixZ
   linarith only[q1,re,erz,ezr,w4,m4,w7,t8,t5,w1,q2,g9,j9]
  ·have mixZ:=rootOne73 (by decide) q1 mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨q5,q6⟩:=mixZ
   rcases h.fix with q0|⟨q0,j0,j5⟩
   ·rcases h.noGPay with q4|⟨q4,j3⟩|q4
    ·linarith only[w1,ez,az,hz.hw,w4,m4,q4,w3,t8,q0,ut,w6,q2,q6,q1]
    ·exfalso;linarith only[q4,q0]
    ·rcases h.zeros60 with ⟨q7,f2⟩|⟨q7,f2⟩|⟨q7,f2,g0,f0⟩|⟨q7,f2,g0,f0⟩|⟨q7,f2,g0,f0⟩|⟨q7,f2,g0,f0⟩|⟨q7,f2,g0,f0⟩
     ·exfalso;linarith only[q7,q0]
     ·linarith only[q4,m2,ez,ezr,t5,w4,m4,f2,w0,re,w6,q2,q6,w7,q1]
     ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,f3⟩|q3|q3|q3
      ·exfalso;linarith only[q3,q0]
      ·exfalso;linarith only[q3,f2]
      ·linarith only[f0,ezr,w1,erz,w4,m4,hz.hw,g0,t5,un,w6,q2,q6,q3,q1]
      ·linarith only[q3,erz,w3,w4,m4,hz.hw,w8,t9,q0,ut,w6,q2,q6,m2,q1]
      ·linarith only[q3,w8,erz,w4,m4,ezr,m2,f3,t5,un,w6,q2,q6,w1,q1]
      ·linarith only[q3,w3,w1,ezr,q0,w4,m4,erz,t9,g0,ut,w6,q2,q6,q1]
      ·linarith only[q3,w3,w8,w4,m4,t9,erz,w1,ezr,ut,w6,q2,q6,m2,q1]
      ·linarith only[q3,w8,m2,erz,w3,w4,m4,t9,w1,ut,w6,q2,q6,ezr,q1]
     ·rcases h.zero66 with q3|q3|q3|q3
      ·exfalso;linarith only[q3,q0]
      ·exfalso;linarith only[f2,q3]
      ·rcases h.alignedZero73 q7 f2 with ⟨q8,alignedPay⟩|⟨⟨q8,f8⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
       ·rcases alignedPay with j2|j2
        ·linarith only[f0,w8,t9,erz,w4,m4,ezr,q8,t5,w1,w6,q2,q6,j2,q1]
        ·linarith only[j2,erz,w8,ez,w4,m4,t9,q0,w1,ut,w6,q2,q6,m2,q1]
       ·rcases alignedPay with j2|⟨j2,g5⟩
        ·linarith only[f0,f8,t9,w8,w4,m4,ezr,erz,t5,w1,w6,q2,q6,j2,q1]
        ·linarith only[m2,g5,q0,w8,w4,m4,t9,erz,w1,ut,w6,q2,q6,ez,q1]
       ·linarith only[f0,q8,t9,w4,m4,q0,w3,erz,w1,ut,w6,q2,q6,w8,q1]
       ·rcases alignedPay with j2|j2
        ·linarith only[q8,w8,t9,erz,w4,m4,ezr,f0,t5,w1,w6,q2,q6,j2,q1]
        ·linarith only[j2,erz,w3,w4,m4,w1,m2,t9,ezr,ut,w6,q2,q6,w8,q1]
       ·rcases alignedPay with j2|j2
        ·linarith only[q8,w8,f0,t9,w4,m4,ezr,erz,t5,w1,w6,q2,q6,j2,q1]
        ·linarith only[j2,t9,m2,erz,w4,m4,q0,w3,w1,ut,w6,q2,q6,w8,q1]
      ·rcases h.zero67 with q8|q8|q8|⟨q8,f8⟩|q8|q8|q8
       ·exfalso;linarith only[q8,q0]
       ·exfalso;linarith only[f2,q8]
       ·linarith only[f0,erz,t9,g0,w7,w4,m4,q3,q8,q0,ut,w6,q2,q6,q1]
       ·linarith only[f0,f8,q3,w1,w8,w4,m4,t9,ezr,ut,w6,q2,q6,erz,q1]
       ·linarith only[f0,q8,q3,w8,w4,m4,t9,w1,ezr,ut,w6,q2,q6,erz,q1]
       ·linarith only[q8,q3,ezr,w1,w4,m4,f0,t9,t5,re,w6,q2,q6,erz,q1]
       ·linarith only[q8,q3,w7,w1,g0,w4,m4,q0,w8,ut,w6,q2,q6,erz,q1]
     ·linarith only[f0,q0,ez,w8,g0,w4,m4,erz,w1,t9,ut,w6,q2,q6,q1]
     ·rcases h.neg hz with q3|⟨q3,f3⟩
      ·rcases h.vCases with q8|⟨q8,f8,o1,o2,o3,t0⟩
       ·rcases h.alignedZero73 q7 f2 with ⟨j2,alignedPay⟩|⟨⟨j2,g5⟩,alignedPay⟩|⟨j2,alignedPay⟩|⟨j2,alignedPay⟩|⟨j2,alignedPay⟩
        ·rcases alignedPay with j6|j6
         ·linarith only[f0,hz.hw,ut,t9,w4,m4,j2,w8,q0,erz,w6,q2,q6,j6,q1]
         ·linarith only[m2,j6,w1,w3,w4,m4,t9,w8,q0,ut,w6,q2,q6,erz,q1]
        ·rcases alignedPay with j6|⟨j6,g6⟩
         ·linarith only[g5,w8,j2,t9,w4,m4,ezr,erz,t5,w1,w6,q2,q6,j6,q1]
         ·linarith only[g6,m2,w8,t9,w4,m4,ezr,erz,t5,w1,w6,q2,q6,w3,q1]
        ·linarith only[f0,j2,w1,hz.hw,w4,m4,erz,w8,q0,ut,w6,q2,q6,w3,q1]
        ·rcases alignedPay with j6|j6
         ·linarith only[j2,w8,t9,erz,w4,m4,ezr,f0,t5,w1,w6,q2,q6,j6,q1]
         ·linarith only[j6,hz.hw,w1,w8,w4,m4,erz,m2,q0,ut,w6,q2,q6,w3,q1]
        ·rcases alignedPay with j6|j6
         ·linarith only[j2,w8,t9,erz,w4,m4,ezr,f0,t5,w1,w6,q2,q6,j6,q1]
         ·linarith only[j6,hz.hw,w1,w8,w4,m4,erz,m2,q0,ut,w6,q2,q6,w3,q1]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
        linarith only[f0,ez,w7,w4,m4,av,vr,q3,q0,ut,w6,q2,q6,f8,q1]
      ·rcases h.zero67 with q8|q8|q8|⟨q8,f8⟩|q8|q8|q8
       ·exfalso;linarith only[q0,q8]
       ·exfalso;linarith only[q8,f2]
       ·linarith only[ezr,t5,w7,w8,t9,w4,m4,q8,un,q3,m2,w6,q2,q6,q1]
       ·linarith only[re,f8,ezr,m2,w4,m4,q3,w7,t9,t5,un,w6,q2,q6,q1]
       ·linarith only[w8,q8,t9,q3,w4,m4,av,w7,ezr,t5,un,w6,q2,q6,q1]
       ·linarith only[q8,ezr,w7,q3,w4,m4,m2,re,t9,t5,un,w6,q2,q6,q1]
       ·linarith only[q8,ezr,w7,q3,w4,m4,m2,re,t9,t5,un,w6,q2,q6,q1]
     ·rcases h.alignedZero73 q7 f2 with ⟨q3,alignedPay⟩|⟨⟨q3,f3⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
      ·rcases alignedPay with q8|q8
       ·linarith only[f0,ut,t9,w4,m4,w8,q3,hz.hw,q0,erz,w6,q2,q6,q8,q1]
       ·linarith only[m2,q8,erz,ez,w4,m4,w1,w8,q0,ut,w6,q2,q6,t9,q1]
      ·rcases alignedPay with q8|⟨q8,f8⟩
       ·linarith only[f0,f3,w8,t9,w4,m4,ezr,erz,t5,w1,w6,q2,q6,q8,q1]
       ·linarith only[f8,m2,w8,t9,w4,m4,ezr,erz,t5,w1,w6,q2,q6,w3,q1]
      ·linarith only[f0,q3,w1,hz.hw,w4,m4,erz,w8,q0,ut,w6,q2,q6,w3,q1]
      ·rcases alignedPay with q8|q8
       ·linarith only[q3,erz,t9,w8,w4,m4,ezr,f0,t5,w1,w6,q2,q6,q8,q1]
       ·linarith only[q8,w8,w1,hz.hw,w4,m4,erz,m2,q0,ut,w6,q2,q6,w3,q1]
      ·rcases alignedPay with q8|q8
       ·linarith only[q3,erz,t9,w8,w4,m4,ezr,f0,t5,w1,w6,q2,q6,q8,q1]
       ·linarith only[q8,w8,w3,hz.hw,w4,m4,erz,m2,q0,ut,w6,q2,q6,w1,q1]
   ·rcases h.cash67 with q4|⟨q4,j3⟩
    ·exfalso;linarith only[q0,q4]
    ·rcases splitGap53 h.modT (by decide) (34) with q7|q7
     ·rcases step53 k (15) with q3|q3
      ·linarith only[w1,q7,ezr,w4,m4,erz,j3,q3,av,hz.hw,w6,q2,q6,w8,q1]
      ·linarith only[t7,q3,w1,ezr,w4,m4,av,j3,erz,hz.hw,un,w6,q2,q6,q1]
     ·linarith only[un,t9,w1,w3,w4,m4,h.q.ha,q1,erz,t7,w6,q2,q6,ezr,q7]
  ·have mixZ:=pickZero73_2 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q5,q6⟩
   ·rcases h.fix with q0|⟨q0,j0,j5⟩
    ·rcases h.zeros60 with ⟨q4,j3⟩|⟨q4,j3⟩|⟨q4,j3,f1,j7⟩|⟨q4,j3,f1,j7⟩|⟨q4,j3,f1,j7⟩|⟨q4,j3,f1,j7⟩|⟨q4,j3,f1,j7⟩
     ·exfalso;linarith only[q4,q0]
     ·linarith only[rb,m2,ez,w8,w3,w4,m4,j3,q0,ut,w6,q2,q6,w1,q1]
     ·linarith only[j7,erz,w1,w3,w4,m4,hz.hw,w8,q0,ut,w6,q2,q6,m2,q1]
     ·linarith only[j7,ezr,ez,erz,w4,m4,w7,un,t5,re,w6,q2,q6,m2,q1]
     ·linarith only[j7,q0,ez,w8,f1,w4,m4,erz,w1,t9,ut,w6,q2,q6,q1]
     ·linarith only[j7,rb,ez,ezr,w0,w4,m4,m2,q0,ut,w6,q2,q6,w7,q1]
     ·linarith only[j7,rb,ez,ezr,w0,w4,m4,m2,t5,ut,w6,q2,q6,w7,q1]
    ·rcases h.cash67 with q4|⟨q4,j3⟩
     ·exfalso;linarith only[q0,q4]
     ·linarith only[t7,hz.hw,w8,w3,ezr,w4,m4,erz,j3,w1,av,w6,q2,q6,q1]
  ·have mixZ:=pickZero73_3 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q5,q6⟩
   ·rcases h.noGPay with q0|⟨q0,j0⟩|q0
    ·exfalso;linarith only[h.so,hz.hw,t9,az,q0,h.b0,w1,w3,q1]
    ·rcases h.cash67 with q4|⟨q4,j3⟩
     ·exfalso;linarith only[q0,q4]
     ·linarith only[t7,hz.hw,w8,w3,ezr,w4,m4,erz,j3,w1,av,w6,q2,q6,q1]
    ·linarith only[q0,w8,ez,az,hz.hw,w4,m4,erz,w1,ut,w6,q2,q6,ezr,q1]
  ·have mixZ:=pickZero73_4 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q5,q6,j4⟩|⟨q5,q6,j4⟩|⟨q5,q6⟩
   ·linarith only[ez,kwz,w4,m4,w7,uk,t8,uv,ut,w6,q2,j4,w0,q1]
   ·linarith only[ez,kwz,w4,m4,w7,uk,t8,uv,ut,w6,q2,j4,w0,q1]
   ·linarith only[ez,kwz,w4,m4,w7,uk,t8,uv,ut,w6,q2,q6,w0,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.floor;have t8:=h.pay.pos;have t9:=h.q.he.1;have w0:=h.q.he.2;have w1:=h.q.hv.1;have w3:=h.q.hv.2;have w4:=h.q.hc;have w6:=h.q.hL;have w7:=h.q.hi;have m4:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q2⟩|⟨q1,q2⟩|⟨q1,q2,f9⟩|⟨q1,q2,f9⟩|⟨q1,q2⟩
  ·obtain ⟨q5,q6⟩:=jointFarLeft73 mix q1
   rcases h.cash67 with q0|⟨q0,j0⟩
   ·rcases hf with q4|q4
    ·rcases splitGap53 h.q.hp (by decide) (63) with q7|q7
     ·rcases step53 p (2509) with q3|q3
      ·rcases splitMultiple53 hb0 (by decide) (-49) with q8|q8
       ·exfalso;linarith only[t7,w0,h.q.hK,h.q.ha,w1,q7,w3,q3,q8]
       ·linarith only[h.q.hK,q4,w0,t7,q7,w4,m4,av,w3,q8,q0,ut,w6,q2,q6,hg]
      ·rcases step53 w (-646) with q8|q8
       ·rcases splitMultiple53 hb0 (by decide) (-49) with j2|j2
        ·linarith only[lf,w4,w3,h.q.hK,q7,q4,m4,w1,cm,q0,uk,w6,q2,q6,j2]
        ·linarith only[w1,q4,ie,lf,ut,w3,w4,m4,j2,hg,q8,q0,w6,q2,q6]
       ·rcases splitMultiple53 hb0 (by decide) (-49) with j2|j2
        ·exfalso;linarith only[w0,w1,q7,q8,h.q.hK,w3,j2]
        ·linarith only[h.q.hK,q4,w0,j2,q7,w4,m4,w3,hg,q0,ut,w6,q2,q6,q3]
     ·linarith only[av,cm,q0,w0,ie,q4,m4,t7,w7,lf,h.q.hK,ut,w6,q2,q6,q7]
    ·linarith only[q1,q4,t9,h.so,h.q.ha,w4,h.b0,w7,av,t8,w1,ut,w6,q2,q6,hg]
   ·rcases hf with q4|q4
    ·linarith only[ie,q4,j0,h.so,w0,w4,m4,av,t8,w7,h.q.hK,w6,q2,q6,uk,hg]
    ·linarith only[w1,q4,t9,q1,h.so,q0,w4,h.b0,av,t8,w7,un,w6,q2,q6,hg]
  ·obtain ⟨q5,q6,j4⟩:=jointFarOne73 mix q1 (by decide)
   rcases hf with q0|q0
   ·linarith only[h.so,q1,w7,w4,m4,ie,q0,t8,uv,ut,w6,q2,j4,t9,hg]
   ·linarith only[h.so,q1,t9,w1,w7,w4,h.b0,av,q0,t8,h.pay.pole.1,un,w6,q2,j4,hg]
  ·rcases jointFarTwo73 mix q1 hp (by decide) with ⟨q5,q6,j4⟩|⟨q5,q6⟩
   ·linarith only[t8,h.so,ie,her,gr,m4,t9,w7,uv,ut,q6,f9,j4,w4,q1]
   ·linarith only[hw,t7,ie,w0,her,gr,m4,av,cm,w7,uv,ut,w6,f9,q6,q5]
  ·obtain ⟨q5,q6⟩:=jointFarRest73 mix q1 (by decide) (by decide)
   linarith only[hw,t7,ie,av,w0,her,gr,m4,ut,cm,uv,w7,w6,f9,q6,q1]
  ·obtain ⟨q5,q6⟩:=jointFarRest73 mix q1 (by decide) (by decide)
   linarith only[hw,t7,ie,av,w0,her,gr,m4,uv,cm,w7,ut,w6,q2,q6,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.pay.pos;have t9:=h.q.he.1;have w1:=h.q.hv.1;have w4:=h.q.hc;have w7:=h.q.hi;have w9:=h.q.ha;have m6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q9|q9
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) q9 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨q5,q6⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,t9,m6,w9,q0,w4,h.b0,w1,w7,t8,av,ut,q5,wax1,q6,lmu,hg]
    ·linarith only[m6,hk,w7,q0,w4,h.bi,ie,t8,uv,ut,q5,wax1,q6,lmu,t9,hg]
   ·obtain ⟨q5,q6,j4,j9⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,t9,m6,w9,q0,w4,h.b0,w1,w7,t8,av,ut,wax3,q5,hg,j9,wax1]
    ·linarith only[m6,hk,w7,q0,w4,h.bi,ie,t8,uv,ut,wax3,q5,hg,j9,t9,wax1]
   ·obtain ⟨q5,q6,j4,j9⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,t9,m6,w9,q5,w4,h.b0,w1,w7,t8,av,ut,hg,q0,j9,lmu,wax3]
    ·linarith only[m6,hk,w7,q5,w4,h.bi,ie,t8,uv,ut,hg,q0,j9,lmu,t9,wax3]
   ·obtain ⟨q5,q6,j4⟩:=mixCell
    linarith only[ur,re,hk,ie,q9,h.bi,m6,w7,t8,ue,ut,cm,j4,wax0,wax2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q5|q5
   ·rcases nu with q0|q0
    ·linarith only[hk,t9,m6,w9,q5,w7,h.b0,w1,cm,t8,av,ut,y2,hL,y,lmu2,q0,q9]
    ·linarith only[cm,hk,q0,t9,q5,m6,h.b0,h.pay.pole.1,un,h.q.hr,w9,y,w7,t8,lmu2,y2,av,q9]
   ·rcases nu with q0|q0
    ·linarith only[cm,hk,q5,t9,q0,m6,h.b0,h.pay.pole.1,w1,h.q.hr,w9,y2,w7,lmu,t8,y,av,q9]
    ·linarith only[m6,hk,w7,q5,ie,h.bi,cm,t8,uv,ut,y2,rv,y,lmu2,q0,ur,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.pole.1;have t7:=h.pay.floor;have t8:=h.pay.pos;have t9:=h.q.he.1;have w0:=h.q.he.2;have w1:=h.q.hv.1;have w3:=h.q.hv.2;have w4:=h.q.hc;have w6:=h.q.hL;have w7:=h.q.hi;have w9:=h.q.ha;have m4:=h.bi;have m5:=h.b0;have m6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q9|⟨q9,f4⟩|⟨q9,f4⟩|⟨q9,f4⟩
  ·have paired:=mainBands73 (by decide) (one q9) (mainY q9) (mainY q9)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[hw,high.eq,m5,w3,w1,m6,w9,wax0,hg]
   ·exfalso;linarith only[w1,w9,w3,wax0,m5,hw,m6,high.eq,hg]
   ·obtain ⟨q5,q6,j4⟩:=mixCell
    linarith only[hw,w1,ut,av,ie,m6,w4,m5,w9,hg,high.eq,t8,wax1,wax2,j4,wax0]
   ·obtain ⟨q5,q6⟩:=mixCell
    rcases step53 r (57) with q0|q0
    ·linarith only[ie,high.eq,w1,w9,m6,w4,m5,q0,hg,t8,av,ut,w6,wax1,q6,wax0]
    ·rcases h.vCases with q4|⟨q4,j3,f1,j7,g3,g4⟩
     ·rcases h.uCases with q7|⟨q7,f2,g0,f0,y6⟩
      ·rcases step53 k (35) with q3|q3
       ·linarith only[t8,w1,m6,q7,q3,q0,q9,m5,ie,cm,ut,w6,wax1,q6,wax0]
       ·linarith only[cm,q0,w7,q7,t8,q9,m4,q3,q4,wax0,ut,w6,wax1,q6,ie]
      ·linarith only[w7,m6,f2,q4,wax0,w4,m5,t8,g0,hg,high.eq,um,w6,wax1,q6,t9]
     ·linarith only[av,m6,hg,q4,w7,t8,w4,m5,j3,wax0,high.eq,ut,w6,wax1,q6,ie]
   ·obtain ⟨q5,q6,j4,j9⟩:=mixCell
    linarith only[t9,high.eq,m5,m6,la,w7,w4,av,t8,hg,w1,ut,wax1,wax3,j9,wax0]
   ·obtain ⟨q5,q6,j4⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q4|q4
     ·exfalso;linarith only[w3,w1,m6,q4,w9,high.eq,m5,hg,wax0]
     ·linarith only[la,high.eq,q4,q0,av,w4,m5,w9,hg,t8,t5,w1,w6,wax2,j4,wax0]
    ·linarith only[q0,high.eq,ie,q9,cm,m5,t8,t9,w7,av,ut,w6,wax2,j4,m6,wax0]
   ·obtain ⟨q5,q6,j4,_⟩:=mixCell
    rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j5,j1⟩|⟨q0,j0,j5,j1⟩|⟨q0,j0,j5,j1,g1⟩|⟨q0,j0,j5,j1,g1⟩
    ·rcases h.cash67 with q4|⟨q4,j3⟩
     ·exfalso;linarith only[q0,q4]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q7|q7
      ·rcases splitGap53 h.modT (by decide) (23) with q3|q3
       ·rcases step53 r (42) with q8|q8
        ·exfalso;linarith only[ie,hg,w9,w1,lm,q8,w3]
        ·rcases h.vCases with j2|⟨j2,g5,t1,t2,o4,t3⟩
         ·rcases h.uCases with j6|⟨j6,g6,y0,y8,g7⟩
          ·rcases step53 k (53) with j8|j8
           ·linarith only[j2,cm,j8,q8,lm,q9,m4,q3,j3,high.eq,q7,j6,wax1,wax2,j4,wax0]
           ·linarith only[q3,w7,q7,wax0,j2,q9,m4,w9,j3,high.eq,j8,av,wax1,wax2,j4,cm]
          ·exfalso;linarith only[w3,hg,q7,lm,w1,y0,w0]
         ·exfalso;linarith only[q0,o4]
       ·rcases step53 p (27) with q8|q8
        ·rcases step53 r (42) with j2|j2
         ·exfalso;linarith only[w1,w9,j2,hg,lm,w3,ie]
         ·rcases h.vCases with j6|⟨j6,g6,y0,y8,g7,o5⟩
          ·rcases h.uCases with j8|⟨j8,o6,y1,o7,o8⟩
           ·rcases step53 T (99) with g2|g2
            ·rcases splitGap53 h.modT (by decide) (24) with f5|f5
             ·exfalso;linarith only[j2,f5,ie,high.eq,lm,q9,w1,j3,q8,un,q7,wax0]
             ·exfalso;linarith only[f5,g2,un]
            ·rcases step53 k (52) with f5|f5
             ·exfalso;linarith only[w3,ie,lm,q9,w1,f5,high.eq,wax0]
             ·rcases step53 b (0) with f6|f6
              ·rcases step53 i (0) with f7|f7
               ·exfalso;linarith only[q8,high.w5,high.eq,q9,f7,q7,t7,wax0,f5]
               ·linarith only[f7,cm,ie,high.eq,f5,j6,q9,f6,wax0,j3,t7,j2,wax1,wax2,j4,j8]
              ·linarith only[w3,cm,ie,high.eq,f5,m4,q9,wax0,f6,j3,t7,j2,wax1,wax2,j4,j8]
           ·exfalso;linarith only[y1,hg,w0,lm,w3,q7,w1]
          ·exfalso;linarith only[g7,q3,un]
        ·rcases step53 r (42) with j2|j2
         ·exfalso;linarith only[hg,ie,w3,w9,lm,j2,w1]
         ·rcases h.vCases with j6|⟨j6,g6,y0,y8,g7,o5⟩
          ·rcases h.uCases with j8|⟨j8,o6,y1,o7,o8⟩
           ·rcases step53 T (96) with g2|g2
            ·rcases step53 p (30) with f5|f5
             ·rcases step53 b (0) with f6|f6
              ·rcases step53 i (0) with f7|f7
               ·exfalso;linarith only[q7,f7,f5,lm,q9,j2,high.eq,t7,wax0]
               ·linarith only[q8,q3,ie,f7,q9,f6,w3,lm,j2,cm,j8,wax1,wax2,j4,high.eq,wax0]
              ·rcases step53 k (52) with f7|f7
               ·exfalso;linarith only[w3,lm,q9,f7,w1,high.eq,ie,wax0]
               ·exfalso;linarith only[f5,g2,f6,m4,high.eq,q9,w0,j3,f7,un,q7,wax0]
             ·rcases step53 b (0) with f6|f6
              ·rcases step53 i (0) with f7|f7
               ·rcases step53 k (53) with y3|y3
                ·exfalso;linarith only[high.eq,q7,y3,f7,lm,q9,j2,wax0]
                ·linarith only[cm,q3,high.eq,w7,j6,q9,m4,j8,j2,t7,y3,wax1,wax2,j4,q7,wax0]
               ·linarith only[f5,q3,ie,f7,q9,f6,w3,lm,j2,high.eq,j8,wax1,wax2,j4,cm,wax0]
              ·linarith only[f5,q3,f6,m4,high.eq,q9,ie,w3,lm,j2,j8,wax1,wax2,j4,cm,wax0]
            ·rcases step53 b (0) with f5|f5
             ·rcases step53 i (0) with f6|f6
              ·rcases step53 k (53) with f7|f7
               ·exfalso;linarith only[f7,high.eq,lm,q9,q7,j2,f6,wax0]
               ·linarith only[cm,j6,high.eq,w7,j8,q9,m4,f7,q7,t7,j2,wax1,wax2,j4,g2,wax0]
              ·linarith only[q8,g2,high.eq,j6,f6,q9,f5,lm,j2,j8,ie,wax1,wax2,j4,cm,wax0]
             ·rcases step53 k (52) with f6|f6
              ·exfalso;linarith only[w3,w1,ie,lm,q9,f6,high.eq,wax0]
              ·linarith only[q8,high.eq,m4,j6,cm,q9,wax0,j8,j3,ie,f6,f5,wax1,wax2,j4,j2]
           ·exfalso;linarith only[hg,w0,lm,w1,y1,w3,q7]
          ·exfalso;linarith only[q3,g7,un]
      ·rcases h.vCases with q3|⟨q3,f3,g8,y9,y4,o9⟩
       ·rcases h.uCases with q8|⟨q8,f8,o1,o2,o3⟩
        ·rcases step53 k (53) with j2|j2
         ·linarith only[w1,cm,j2,ie,high.eq,q9,m4,q7,j3,t7,q8,wax1,wax2,j4,lm,wax0]
         ·linarith only[t7,w7,wax0,high.eq,q9,m4,q3,j3,t9,j2,q8,wax1,wax2,j4,q7,cm]
        ·rcases step53 k (53) with j2|j2
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j6|j6
          ·exfalso;linarith only[w1,j2,lm,high.eq,q9,ay,j6,q7,ie,wax0]
          ·rcases step53 r (44) with j8|j8
           ·exfalso;linarith only[w1,ie,j6,lm,ya,j8,hg,q7]
           ·linarith only[uv,cm,high.w5,t7,high.eq,q9,m4,j2,j3,ie,um,wax1,wax2,j4,j8,wax0]
         ·linarith only[t7,w7,wax0,high.eq,q9,m4,uv,j3,j2,av,q8,wax1,wax2,j4,t9,cm]
       ·exfalso;linarith only[q0,y4]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
     ·rcases step53 r (42) with q7|q7
      ·exfalso;linarith only[w1,w3,j0,q7,lm,hg,high.eq,w9]
      ·rcases h.vCases with q3|⟨q3,f3,g8,y9,y4,o9⟩
       ·rcases step53 p (158) with q8|q8
        ·exfalso;linarith only[j1,high.eq,w3,w1,q9,j0,w0,q8,q4,wax0]
        ·rcases step53 k (53) with j2|j2
         ·linarith only[high.eq,q4,j2,w3,q7,q9,m4,cm,q8,j5,q0,ut,wax1,wax2,j4,wax0]
         ·linarith only[j1,q4,w7,av,w0,hg,w4,m4,j2,high.eq,t5,un,wax1,wax2,j4,wax0]
       ·exfalso;linarith only[high.eq,q3,q4,high.w2,hg,w3,f3,w0]
     ·linarith only[j1,j0,w7,j5,q4,q9,m4,cm,high.eq,q0,ut,wax1,wax2,j4,ie,wax0]
    ·rcases h.vCases with q4|⟨q4,j3,f1,j7,g3,g4⟩
     ·rcases step53 b (0) with q7|q7
      ·rcases step53 i (0) with q3|q3
       ·rcases step53 k (53) with q8|q8
        ·exfalso;linarith only[q3,j0,q9,high.eq,lm,q4,q8,wax0]
        ·linarith only[j1,w7,high.eq,w9,q8,q9,m4,q4,w0,q0,ut,wax1,wax2,j4,cm,wax0]
       ·exfalso;linarith only[q3,w0,j0,q4]
      ·exfalso;linarith only[m4,w0,j0,q4,q7]
     ·exfalso;linarith only[w7,q4,j5,w0,high.w2,j3]
    ·linarith only[j1,lm,w1,high.eq,j0,q9,m4,cm,ie,t9,q0,ut,wax1,wax2,j4,wax0]
    ·linarith only[j1,cm,t9,j0,ie,high.eq,q9,m4,w1,lm,q0,ut,wax1,wax2,j4,wax0]
   ·rcases se q9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q5,q6⟩:=mixCell
     rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j5,j1⟩|⟨q0,j0,j5,j1⟩|⟨q0,j0,j5,j1,g1⟩|⟨q0,j0,j5,j1,g1⟩
     ·rcases h.cash67 with q4|⟨q4,j3⟩
      ·exfalso;linarith only[q0,q4]
      ·rcases splitGap53 h.q.hp (by decide) (21) with q7|q7
       ·linarith only[t7,cm,av,high.w2,q7,q9,m4,w1,j3,lm,high.eq,ie,w6,y7,q6,wax0]
       ·linarith only[t7,cm,high.eq,ie,w7,q9,m4,q7,j3,av,uv,w6,y7,q6,lm,wax0]
     ·linarith only[j1,high.eq,w1,j0,lm,t9,q9,m4,cm,q0,ut,w6,y7,q6,high.w2,wax0]
     ·linarith only[j1,w3,cm,high.w5,high.w2,q9,m4,w0,q0,lm,ut,w6,y7,q6,high.eq,wax0]
     ·linarith only[j1,w1,cm,high.eq,j0,q9,m4,t9,lm,q0,ut,w6,y7,q6,ie,wax0]
     ·linarith only[j1,t9,cm,j0,high.eq,q9,m4,w1,lm,q0,ut,w6,y7,q6,ie,wax0]
    ·obtain ⟨q5,q6⟩:=mixCell
     rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j5,j1⟩|⟨q0,j0,j5,j1⟩|⟨q0,j0,j5,j1,g1⟩|⟨q0,j0,j5,j1,g1⟩
     ·rcases h.cash67 with q4|⟨q4,j3⟩
      ·exfalso;linarith only[q0,q4]
      ·linarith only[t7,cm,high.eq,ie,w7,q9,m4,lm,j3,high.w2,t9,av,w6,wax1,q6,ge8]
     ·linarith only[j1,high.eq,high.w2,j0,lm,t9,q9,m4,cm,w1,q0,ut,w6,wax1,q6,ge8]
     ·linarith only[j1,w0,cm,high.w5,w3,q9,m4,high.w2,q0,lm,ut,w6,wax1,q6,high.eq,ge8]
     ·linarith only[j1,lm,t9,high.eq,j0,q9,m4,w1,cm,q0,ut,w6,wax1,q6,ie,ge8]
     ·linarith only[j1,w1,cm,j0,t9,q9,m4,high.eq,lm,q0,ut,w6,wax1,q6,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q9 with q5|⟨q5,q6⟩|q5
   ·linarith only[av,high.eq,la,f4,w7,q5,m5,t9,m6,t8,w1,ut,w6,y,y2,q9]
   ·linarith only[m6,w7,av,f4,high.eq,la,m5,t8,q9,t9,w1,ut,q6,y,y2,q5]
   ·rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j5,j1⟩|⟨q0,j0,j5,j1⟩|⟨q0,j0,j5,j1,g1⟩|⟨q0,j0,j5,j1,g1⟩
    ·rcases h.cash67 with q4|⟨q4,j3⟩
     ·exfalso;linarith only[q0,q4]
     ·linarith only[t7,f4,t9,ie,high.eq,q9,m4,lm,j3,w7,high.w2,av,w6,y,y2,q5]
    ·linarith only[j1,t9,w1,f4,lm,high.eq,j0,m4,q9,q0,ut,w6,y,y2,high.w2,q5]
    ·linarith only[j1,f4,q9,high.w5,w3,m4,w0,high.w2,lm,q0,ut,w6,y,y2,high.eq,q5]
    ·linarith only[j1,lm,w1,high.eq,ie,j0,m4,f4,q9,t9,q0,ut,w6,y,y2,q5]
    ·linarith only[j1,f4,q9,t9,high.eq,w1,m4,ie,j0,lm,q0,ut,w6,y,y2,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q9 with q5|⟨q5,q6,j4⟩|q5
   ·linarith only[av,f4,la,q5,w7,high.eq,m5,t9,m6,t8,w1,ut,w6,y,y2,q9]
   ·linarith only[t8,f4,w7,av,la,high.eq,w1,m5,t9,q9,t5,m6,q6,y,y2,q5]
   ·linarith only[q5,q9,w1,lm,ie,high.eq,t7,m4,w0,cm,high.w2,av,ut,w6,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,t9,high.w2,f4,lm,m4,w7,m6,t8,t5,un,w6,y,y2,q9]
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
theorem G32Pay73skipx252a0n0SB:MixRules62 .skip 32 ⟨3297687331909360588969451136,3297687331909360588969451136,-5898310685107628602897352064,598910973725664814630120208,2350244368828149486818555824,-2949155342553814301448676032,-749657815183310835617470384,0,333228165618609309934891216,5898310685107628602897352064,80029327682241932560054272,117900348817588561360794240,-1104317287239461175327752672,0,86191401389950028096441960,2919884197939389348948247,83421336565093654988348899⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.pole.1;have t7:=h.pay.floor;have t8:=h.pay.pos;have t9:=h.q.he.1;have w1:=h.q.hv.1;have w3:=h.q.hv.2;have w4:=h.q.hc;have w6:=h.q.hL;have w7:=h.q.hi;have w8:=h.q.hr;have m0:=h.q.hX;have m2:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q2,f9,g9⟩|⟨q1,q2⟩|⟨q1,q2⟩|⟨q1,q2⟩|⟨q1,q2⟩
  ·linarith only[q1,erz,ezr,w4,w7,t8,t5,un,q2,f9,g9]
  ·rcases h.noGPay with q5|⟨q5,q6⟩|q5
   ·rcases h.zeros60 with ⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0,j5,j1⟩|⟨q0,j0,j5,j1⟩|⟨q0,j0,j5,j1⟩|⟨q0,j0,j5,j1⟩|⟨q0,j0,j5,j1⟩
    ·rcases h.cash67 with q4|⟨q4,j3⟩
     ·exfalso;linarith only[q4,q0]
     ·linarith only[ezr,w8,t9,az,q5,w4,hz.hw,j3,erz,w6,m0,q2,t8,q1]
    ·linarith only[w1,h.so,m2,w3,w4,h.b0,j0,t8,q0,ut,w6,m0,q2,q5,q1]
    ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j3⟩|q4|q4|q4
     ·exfalso;linarith only[q4,q0]
     ·exfalso;linarith only[q4,j0]
     ·linarith only[j1,ezr,t9,erz,w4,hz.hw,j5,t5,un,w6,m0,q2,q4,q1]
     ·linarith only[q4,erz,w3,w4,hz.hw,t9,q0,ut,w6,m0,q2,m2,q1]
     ·linarith only[m2,w3,w1,w4,ezr,erz,j3,w8,ut,w6,m0,q2,t9,q1]
     ·linarith only[q4,w3,w1,ezr,erz,w4,t9,j5,q0,ut,w6,m0,q2,q1]
     ·linarith only[q4,erz,ezr,m2,w4,t9,t5,w3,w6,m0,q2,w1,q1]
     ·linarith only[q4,erz,ezr,m2,w4,t9,w1,t5,w6,m0,q2,w3,q1]
    ·rcases h.vCases with q4|⟨q4,j3,f1,j7,g3,g4⟩
     ·rcases h.zero66 with q7|q7|q7|q7
      ·exfalso;linarith only[q7,q0]
      ·exfalso;linarith only[j0,q7]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,f3⟩|q3|q3|q3
       ·exfalso;linarith only[q3,q0]
       ·exfalso;linarith only[j0,q3]
       ·linarith only[j1,w8,t5,w4,ezr,erz,un,q5,t9,w6,m0,q2,q3,q1]
       ·linarith only[q3,hz.hw,m2,ut,w4,w3,q0,erz,w6,m0,q2,t9,q1]
       ·linarith only[m2,f3,w3,t9,w4,ezr,erz,q0,ut,w6,m0,q2,w8,q1]
       ·linarith only[q3,t9,j1,w8,w4,q4,erz,q0,ut,w6,m0,q2,w3,q1]
       ·linarith only[q3,t9,erz,w8,w4,ezr,m2,q0,ut,w6,m0,q2,w3,q1]
       ·linarith only[q3,t9,m2,w8,w4,ezr,erz,q0,ut,w6,m0,q2,w3,q1]
      ·linarith only[j1,q7,ez,q5,w4,w3,j5,q4,q0,ut,w6,m0,q2,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      exfalso;linarith only[vr,t9,q5,j5,q4,w3,vw,q1]
    ·linarith only[j1,w3,ez,w1,w4,erz,j5,q0,ut,w6,m0,q2,w8,q1]
    ·rcases h.vCases with q4|⟨q4,j3,f1,j7,g3,g4⟩
     ·rcases h.alignedZero73 q0 j0 with ⟨q7,alignedPay⟩|⟨⟨q7,f2⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
      ·rcases alignedPay with q3|q3
       ·linarith only[j1,q7,re,q3,w4,ezr,q4,q5,ut,w6,m0,q2,w8,q1]
       ·linarith only[q3,t9,w1,m2,w4,q0,erz,ut,w6,m0,q2,w3,q1]
      ·rcases alignedPay with q3|⟨q3,f3⟩
       ·linarith only[j1,q3,q5,q7,t9,w4,ezr,t5,un,w6,m0,q2,w8,q1]
       ·linarith only[erz,w3,m2,t9,w4,ezr,f3,w8,w1,w6,m0,q2,ut,q1]
      ·linarith only[j1,q7,t9,ezr,w4,erz,w3,w8,q0,ut,w6,m0,q2,q1]
      ·rcases alignedPay with q3|q3
       ·linarith only[j1,q7,t9,w8,w4,ezr,q5,t5,un,w6,m0,q2,q3,q1]
       ·linarith only[q3,ezr,t9,w3,w4,erz,m2,w8,q0,ut,w6,m0,q2,q1]
      ·rcases alignedPay with q3|q3
       ·linarith only[j1,q7,t5,un,w4,t9,q5,ezr,w8,w6,m0,q2,q3,q1]
       ·linarith only[q3,ezr,w3,w4,erz,m2,w8,q0,ut,w6,m0,q2,t9,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      exfalso;linarith only[vw,t9,q5,q4,vr,j5,w3,q1]
    ·rcases h.vCases with q4|⟨q4,j3,f1,j7,g3,g4⟩
     ·rcases h.zero66 with q7|q7|q7|q7
      ·exfalso;linarith only[q7,q0]
      ·exfalso;linarith only[j0,q7]
      ·rcases h.alignedZero73 q0 j0 with ⟨q3,alignedPay⟩|⟨⟨q3,f3⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
       ·rcases alignedPay with q8|q8
        ·linarith only[j1,erz,q8,q4,w4,ut,re,q5,ezr,w6,m0,q2,w8,q1]
        ·linarith only[q8,ut,m2,w4,q0,erz,w1,t9,w6,m0,q2,w3,q1]
       ·rcases alignedPay with q8|⟨q8,f8⟩
        ·linarith only[j1,erz,w8,t9,w4,ezr,q5,t5,un,w6,m0,q2,q8,q1]
        ·linarith only[f8,ut,m2,t9,w4,ezr,w3,w8,w1,w6,m0,q2,erz,q1]
       ·linarith only[j1,q3,t9,w4,erz,w3,w8,q0,ut,w6,m0,q2,hz.hw,q1]
       ·rcases alignedPay with q8|q8
        ·linarith only[j1,erz,t9,w8,w4,ezr,q5,t5,un,w6,m0,q2,q8,q1]
        ·linarith only[m2,q8,t9,w4,erz,w3,w8,q0,ut,w6,m0,q2,ezr,q1]
       ·rcases alignedPay with q8|q8
        ·linarith only[j1,erz,t9,w8,w4,ezr,q5,t5,un,w6,m0,q2,q8,q1]
        ·linarith only[m2,q8,t9,w4,erz,w3,w8,q0,ut,w6,m0,q2,ezr,q1]
      ·linarith only[j1,ez,j5,q5,w4,q4,q7,erz,q0,ut,w6,m0,q2,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      exfalso;linarith only[t9,q5,q4,vr,vw,j5,w3,q1]
   ·rcases h.cash67 with q0|⟨q0,j0⟩
    ·exfalso;linarith only[q0,q5]
    ·linarith only[t7,w8,t9,ezr,w4,hz.hw,j0,erz,t8,w6,m0,q2,av,q1]
   ·rcases h.zeros60 with ⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0,j5,j1⟩|⟨q0,j0,j5,j1⟩|⟨q0,j0,j5,j1⟩|⟨q0,j0,j5,j1⟩|⟨q0,j0,j5,j1⟩
    ·rcases h.cash67 with q4|⟨q4,j3⟩
     ·exfalso;linarith only[q4,q0]
     ·linarith only[q5,ezr,w1,az,w4,hz.hw,j3,erz,w3,w6,m0,q2,av,q1]
    ·linarith only[q5,m2,ez,ezr,w3,w4,j0,t5,w6,m0,q2,w7,q1]
    ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j3⟩|q4|q4|q4
     ·exfalso;linarith only[q4,q0]
     ·exfalso;linarith only[j0,q4]
     ·linarith only[j1,ezr,t9,erz,w4,hz.hw,j5,t5,un,w6,m0,q2,q4,q1]
     ·linarith only[q4,erz,w3,w4,hz.hw,t9,q0,ut,w6,m0,q2,m2,q1]
     ·linarith only[q4,erz,w3,w4,t5,m2,j3,ezr,un,w6,m0,q2,t9,q1]
     ·linarith only[q4,w3,w1,ezr,erz,w4,t9,j5,q0,ut,w6,m0,q2,q1]
     ·linarith only[q4,w3,t5,w4,t9,w1,erz,ezr,w6,m0,q2,m2,q1]
     ·linarith only[q4,w3,m2,erz,w1,w4,t9,t5,w6,m0,q2,ezr,q1]
    ·rcases h.vCases with q4|⟨q4,j3,f1,j7,g3,g4⟩
     ·rcases h.zero66 with q7|q7|q7|q7
      ·exfalso;linarith only[q7,q0]
      ·exfalso;linarith only[j0,q7]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,f3⟩|q3|q3|q3
       ·exfalso;linarith only[q3,q0]
       ·exfalso;linarith only[j0,q3]
       ·rcases h.zero67 with q8|q8|q8|⟨q8,f8⟩|q8|q8|q8
        ·exfalso;linarith only[q8,q0]
        ·exfalso;linarith only[q8,j0]
        ·linarith only[j1,w8,t9,erz,w4,ezr,q8,t5,w1,w6,m0,q2,q3,q1]
        ·linarith only[j1,f8,t9,w8,w4,ezr,erz,t5,un,w6,m0,q2,q3,q1]
        ·linarith only[j1,q8,t9,w8,w4,ezr,erz,t5,un,w6,m0,q2,q3,q1]
        ·linarith only[q8,w8,t9,erz,w4,ezr,j1,t5,un,w6,m0,q2,q3,q1]
        ·linarith only[q8,t9,j1,w8,w4,ezr,erz,t5,un,w6,m0,q2,q3,q1]
       ·linarith only[q3,w1,t9,w4,erz,m2,q0,ut,w6,m0,q2,w3,q1]
       ·linarith only[m2,f3,erz,t9,w4,ezr,w3,q0,ut,w6,m0,q2,w8,q1]
       ·linarith only[q3,erz,t9,j1,w4,ezr,w3,w1,ut,w6,m0,q2,w8,q1]
       ·linarith only[q3,erz,t9,w3,w4,ezr,m2,q0,ut,w6,m0,q2,w8,q1]
       ·linarith only[q3,t9,m2,erz,w4,ezr,w3,q0,ut,w6,m0,q2,w8,q1]
      ·linarith only[j1,q7,h.q.he.2,erz,w4,q4,w7,q0,ut,w6,m0,q2,re,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[j1,vr,ez,erz,w4,w7,w3,uv,ut,w6,m0,q2,j3,q1]
    ·linarith only[j1,w3,ez,w1,w4,erz,j5,q0,ut,w6,m0,q2,w8,q1]
    ·rcases h.vCases with q4|⟨q4,j3,f1,j7,g3,g4⟩
     ·rcases h.alignedZero73 q0 j0 with ⟨q7,alignedPay⟩|⟨⟨q7,f2⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
      ·rcases alignedPay with q3|q3
       ·linarith only[j1,ezr,ut,t9,w4,q7,w8,q0,erz,w6,m0,q2,q3,q1]
       ·linarith only[q3,m2,ez,t9,w4,w1,erz,q0,ut,w6,m0,q2,q1]
      ·rcases alignedPay with q3|⟨q3,f3⟩
       ·linarith only[q3,f2,w8,q7,erz,w4,ezr,t5,un,w6,m0,q2,t9,q1]
       ·linarith only[w3,f3,m2,erz,w4,ezr,t5,w1,w6,m0,q2,t9,q1]
      ·linarith only[j1,q7,t9,ezr,w4,erz,w3,w8,q0,ut,w6,m0,q2,q1]
      ·rcases alignedPay with q3|q3
       ·linarith only[j1,q7,t9,w8,w4,ezr,erz,t5,un,w6,m0,q2,q3,q1]
       ·linarith only[q3,ezr,t9,w3,w4,erz,m2,w8,q0,ut,w6,m0,q2,q1]
      ·rcases alignedPay with q3|q3
       ·linarith only[j1,q7,t5,un,w4,t9,erz,ezr,w8,w6,m0,q2,q3,q1]
       ·linarith only[q3,ezr,w3,w4,erz,m2,w8,q0,ut,w6,m0,q2,t9,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[j1,q5,ez,w3,w4,w7,vr,uv,ut,w6,m0,q2,j3,q1]
    ·rcases h.vCases with q4|⟨q4,j3,f1,j7,g3,g4⟩
     ·rcases h.alignedZero73 q0 j0 with ⟨q7,alignedPay⟩|⟨⟨q7,f2⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
      ·rcases alignedPay with q3|q3
       ·linarith only[j1,ezr,ut,t9,w4,q7,w8,q0,erz,w6,m0,q2,q3,q1]
       ·linarith only[q3,m2,ez,t9,w4,w1,erz,q0,ut,w6,m0,q2,q1]
      ·rcases alignedPay with q3|⟨q3,f3⟩
       ·linarith only[j1,f2,w8,t9,w4,ezr,erz,t5,un,w6,m0,q2,q3,q1]
       ·linarith only[f3,m2,t9,w4,ezr,erz,t5,w1,w6,m0,q2,w3,q1]
      ·linarith only[j1,q7,t9,w4,erz,w3,w8,q0,ut,w6,m0,q2,hz.hw,q1]
      ·rcases alignedPay with q3|q3
       ·linarith only[j1,q7,t9,w8,w4,ezr,erz,t5,un,w6,m0,q2,q3,q1]
       ·linarith only[m2,q3,t9,w4,erz,w3,w8,q0,ut,w6,m0,q2,ezr,q1]
      ·rcases alignedPay with q3|q3
       ·linarith only[j1,q7,t9,w8,w4,ezr,erz,t5,un,w6,m0,q2,q3,q1]
       ·linarith only[m2,q3,t9,w4,erz,w3,w8,q0,ut,w6,m0,q2,ezr,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[j1,q5,ez,w3,w4,w7,vr,uv,ut,w6,m0,q2,j3,q1]
  ·rcases h.fix with q5|⟨q5,q6,j4⟩
   ·rcases h.noGPay with q0|⟨q0,j0⟩|q0
    ·linarith only[w1,ez,az,hz.hw,w4,q0,w3,t8,q5,ut,w6,m0,q2,q1]
    ·exfalso;linarith only[q0,q5]
    ·rcases h.zeros60 with ⟨q4,j3⟩|⟨q4,j3⟩|⟨q4,j3,f1,j7⟩|⟨q4,j3,f1,j7⟩|⟨q4,j3,f1,j7⟩|⟨q4,j3,f1,j7⟩|⟨q4,j3,f1,j7⟩
     ·exfalso;linarith only[q4,q5]
     ·linarith only[q0,m2,ez,ezr,w3,w4,j3,t5,w6,m0,q2,w7,q1]
     ·linarith only[j7,erz,t9,w3,w4,hz.hw,m2,q5,ut,w6,m0,q2,q1]
     ·linarith only[j7,ezr,ez,erz,w4,w7,w3,t5,un,w6,m0,q2,m2,q1]
     ·linarith only[j7,w3,ez,erz,w4,f1,q5,w1,ut,w6,m0,q2,w8,q1]
     ·linarith only[j7,q0,ez,erz,w4,ezr,w3,t5,w6,m0,q2,m2,q1]
     ·linarith only[j7,q0,ez,w7,w4,ezr,w3,t5,w6,m0,q2,m2,q1]
   ·rcases h.cash67 with q0|⟨q0,j0⟩
    ·exfalso;linarith only[q5,q0]
    ·linarith only[t7,w1,w3,ezr,w4,erz,j0,av,hz.hw,w6,m0,q2,w8,q1]
  ·rcases h.fix with q5|⟨q5,q6,j4⟩
   ·rcases h.noGPay with q0|⟨q0,j0⟩|q0
    ·exfalso;linarith only[az,t9,q0,hz.hw,h.b0,w1,w3,h.so,q1]
    ·exfalso;linarith only[q0,q5]
    ·linarith only[q0,w8,w1,az,ez,w4,erz,w3,q5,ut,w6,m0,q2,q1]
   ·rcases h.cash67 with q0|⟨q0,j0⟩
    ·exfalso;linarith only[q5,q0]
    ·linarith only[t7,hz.hw,w8,ezr,w3,w4,erz,j0,w1,av,w6,m0,q2,q1]
  ·linarith only[kz,kwz,ez,w4,w7,t8,uk,ut,w6,m0,q2,uv,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.pole.1;have t7:=h.pay.floor;have t8:=h.pay.pos;have t9:=h.q.he.1;have w0:=h.q.he.2;have w4:=h.q.hc;have w6:=h.q.hL;have w7:=h.q.hi;have m0:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q2⟩|⟨q1,q2⟩|⟨q1,q2,f9⟩|⟨q1,q2,f9⟩|⟨q1,q2⟩
  ·rcases hf with q5|q5
   ·linarith only[w7,q5,ie,uk,t7,w4,av,t8,h.q.hK,ut,w6,m0,q2,w0,hg]
   ·linarith only[q1,q5,ie,h.so,w7,w4,h.b0,t9,av,t8,t5,un,w6,m0,q2,hg]
  ·rcases h.far1 hg more q1 with q5|q5
   ·rcases hf with q0|q0
    ·linarith only[h.so,q1,w7,w4,h.b0,ie,q0,t8,uv,ut,w6,q5,q2,t9,hg]
    ·rcases splitGap53 h.q.hp (by decide) (17) with q4|q4
     ·linarith only[h.so,q1,ie,h.q.ha,h.q.hv.1,w4,h.b0,av,q0,t8,t5,q4,w6,q5,q2,hg]
     ·linarith only[cm,q1,w7,ie,q4,h.so,h.b0,av,q0,t8,ut,w6,q5,q2,w4,t9]
   ·linarith only[h.so,q1,w7,gr,ie,h.b0,cm,t8,uv,ut,w6,m0,q2,t9,q5]
  ·rcases id hp with q5|⟨q5,q6⟩|q5
   ·exfalso;linarith only[q5,q1]
   ·rcases hf with q0|q0
    ·linarith only[t8,h.so,q0,ie,w7,w4,h.b0,hg,uv,ut,q6,m0,f9,t9,q1]
    ·linarith only[t8,h.so,q0,ie,t9,w7,w4,h.b0,av,hg,un,t5,q6,m0,f9,q5]
   ·linarith only[hw,t7,ie,w0,her,gr,av,cm,w7,uv,ut,w6,m0,f9,q5]
  ·linarith only[hw,t7,ie,av,w0,her,gr,ut,cm,uv,w7,w6,m0,f9,q1]
  ·linarith only[hw,t7,ie,av,w0,her,gr,uv,cm,w7,ut,w6,m0,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.pay.pos;have t9:=h.q.he.1;have w4:=h.q.hc;have w7:=h.q.hi;have m5:=h.b0;have m6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q9|q9
  ·specialize eqn q9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q5|q5
    ·linarith only[hk,t9,m6,h.q.ha,q5,w4,m5,ie,w7,t8,av,ut,wax0,hX,wax1,lmu,hg]
    ·linarith only[m6,hk,w7,q5,w4,m5,ie,t8,uv,ut,wax0,hX,wax1,lmu,t9,hg]
   ·rcases nu with q5|q5
    ·linarith only[hk,t9,m6,h.q.ha,q5,w4,m5,ie,w7,t8,av,ut,wax3,wax0,hg,xmu,wax1]
    ·linarith only[m6,hk,w7,q5,w4,m5,ie,t8,uv,ut,wax3,wax0,hg,xmu,t9,wax1]
   ·rcases nu with q5|q5
    ·linarith only[hk,t9,m6,h.q.ha,wax0,w4,m5,ie,w7,t8,av,ut,hg,q5,xmu,lmu,wax3]
    ·linarith only[m6,hk,w7,wax0,w4,m5,ie,t8,uv,ut,hg,q5,xmu,lmu,t9,wax3]
   ·linarith only[ur,re,h.q.hs,ie,q9,m5,m6,w7,t8,hk,ut,wax1,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q5|q5
   ·linarith only[hk,t9,m6,h.q.ha,q5,w7,m5,ie,cm,t8,av,ut,y,hX,hL,lmu,q9]
   ·linarith only[m6,hk,w7,q5,ie,m5,t9,cm,t8,ut,y,rv,xmu,lmu,ur,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.pole.1;have t7:=h.pay.floor;have t8:=h.pay.pos;have t9:=h.q.he.1;have w0:=h.q.he.2;have w1:=h.q.hv.1;have w3:=h.q.hv.2;have w4:=h.q.hc;have w6:=h.q.hL;have w7:=h.q.hi;have w9:=h.q.ha;have m0:=h.q.hX;have m5:=h.b0;have m6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q9|⟨q9,f4⟩|⟨q9,f4⟩|⟨q9,f4⟩
  ·have extra:=mainY q9
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one q9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,m5,w3,w1,m6,w9,wax0,hg]
   ·exfalso;linarith only[w1,hw,w3,w9,m6,m5,wax0,high.eq,hg]
   ·linarith only[hw,high.eq,ut,w1,w9,m6,w4,m5,av,hg,ie,t8,wax1,m0,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (14) with q5|q5
    ·rcases step53 r (28) with q0|q0
     ·exfalso;linarith only[m6,high.eq,w1,w9,q0,m5,w3,hg,wax0]
     ·linarith only[hg,t8,t5,av,q0,w4,m5,wax0,q5,w3,high.eq,un,w6,m0,wax1,la]
    ·rcases h.uCases with q0|⟨q0,j0,j5,j1,g1⟩
     ·linarith only[q5,q9,m6,w7,cm,m5,wax0,t8,t9,ut,w6,m0,wax1,q0,ie]
     ·rcases step53 r (30) with q4|q4
      ·exfalso;linarith only[hg,m6,high.eq,q5,j5,ie,m5,q4,w1,wax0]
      ·linarith only[w7,q4,t9,q0,cm,uv,q9,m5,wax0,m6,t8,j0,w6,m0,wax1]
   ·rcases step53 r (25) with q5|q5
    ·linarith only[q5,high.eq,m5,w1,w9,w4,m6,t8,hg,ie,av,ut,wax1,wax2,wax3,wax0]
    ·rcases h.vCases with q0|⟨q0,j0,j5,j1,g1,o0⟩
     ·rcases h.uCases with q4|⟨q4,j3,f1,j7,g3⟩
      ·linarith only[t9,q5,w7,m6,q4,q9,m5,q0,cm,t8,ut,wax1,wax2,wax3,wax0]
      ·linarith only[w7,m6,wax0,j3,f1,w4,t8,q0,hg,m5,high.eq,um,wax1,wax2,wax3,t9]
     ·linarith only[ie,m6,w7,q0,j0,t8,w4,av,m5,hg,high.eq,ut,wax1,wax2,wax3,wax0]
   ·rcases step53 r (22) with q5|q5
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·exfalso;linarith only[w3,w1,q0,w9,high.eq,w0,m5,hg,m6,wax0]
     ·exfalso;linarith only[ie,high.eq,w1,q5,w9,m6,m5,hg,q0,wax0]
    ·rcases h.vCases with q0|⟨q0,j0,j5,j1,g1,o0⟩
     ·rcases h.uCases with q4|⟨q4,j3,f1,j7,g3⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with q7|q7
       ·linarith only[w7,t8,m6,cm,q9,m5,q0,q7,q5,q4,ut,w6,wax1,wax2,wax0]
       ·rcases step53 k (21) with q3|q3
        ·linarith only[cm,q4,t8,ie,q9,m6,q7,m5,q3,ut,w6,wax1,wax2,w1,wax0]
        ·linarith only[cm,q7,t8,w7,q9,q0,t9,q4,ut,w6,wax1,wax2,q3,wax0]
      ·rcases step53 k (21) with q7|q7
       ·rcases step53 e (0) with q3|q3
        ·exfalso;linarith only[high.eq,q3,q7,w1,m6,m5,hg,f1,ie,wax0]
        ·linarith only[high.eq,q3,q7,uv,t8,m5,w4,m6,hg,f1,j3,um,w6,wax1,wax2,wax0]
       ·rcases h.fix with q3|⟨q3,f3,g8⟩
        ·exfalso;linarith only[j3,q3]
        ·rcases h.cash67 with q8|⟨q8,f8⟩
         ·exfalso;linarith only[j3,q8]
         ·rcases step53 r (24) with j2|j2
          ·exfalso;linarith only[high.eq,q7,f1,hg,j2,wax0]
          ·linarith only[t8,j2,t9,high.eq,q4,q9,uv,f8,q7,w7,w6,wax1,wax2,cm,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (11) with q4|q4
      ·exfalso;linarith only[high.eq,j0,w0,j1,hg,q4,wax0]
      ·linarith only[high.eq,t7,q0,uv,cm,w7,q9,q4,ie,ut,w6,wax1,wax2,j0,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se q9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q5,q6⟩|⟨q5,q6,j4,j9⟩|⟨q5,q6,j4,j9⟩|⟨q5,q6,j4,j9,y5⟩|⟨q5,q6,j4,j9,y5⟩
     ·rcases h.cash67 with q0|⟨q0,j0⟩
      ·exfalso;linarith only[q5,q0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q4|q4
       ·linarith only[w1,q4,w0,t7,lm,w4,w9,j0,high.w2,w3,av,w6,m0,y7,wax0]
       ·rcases h.vCases with q7|⟨q7,f2,g0,f0,y6,t4⟩
        ·rcases h.uCases with q3|⟨q3,f3,g8,y9,y4⟩
         ·rcases splitGap53 h.modT (by decide) (26) with q8|q8
          ·rcases step53 k (34) with j2|j2
           ·linarith only[w1,cm,high.eq,j2,ie,q4,q9,lm,j0,q8,q3,w6,m0,y7,wax0]
           ·linarith only[q8,w7,t9,eq7,q4,high.eq,q9,q7,j0,j2,q3,w6,m0,y7,cm]
          ·rcases step53 k (34) with j2|j2
           ·linarith only[lm,q3,high.eq,j0,q9,cm,j2,ie,t7,q4,w6,m0,y7,w1,wax0]
           ·rcases step53 T (110) with j6|j6
            ·rcases splitGap53 h.modT (by decide) (27) with j8|j8
             ·linarith only[t9,q3,j2,j8,q7,j0,q9,cm,w7,high.eq,q4,w6,m0,y7,eq7]
             ·exfalso;linarith only[j8,un,j6]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j8|j8
             ·rcases splitGap53 h.modT (by decide) (27) with g2|g2
              ·exfalso;linarith only[j6,g2,q3]
              ·linarith only[q7,t7,t9,cm,high.eq,q9,q3,g2,q4,ay,w7,w6,m0,y7,j8,wax0]
             ·linarith only[q7,t7,j2,j6,j8,w4,q3,ya,w7,t9,hg,w6,m0,y7,high.eq,eq7]
         ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
          ·linarith only[high.eq,cm,ie,q8,lm,q9,g8,j0,t7,um,w6,m0,y7,q7,wax0]
          ·linarith only[t7,cm,high.eq,high.w5,w7,ie,q9,j0,t9,um,w6,m0,y7,q8,wax0]
        ·exfalso;linarith only[q5,y6]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
      ·linarith only[j9,av,w3,lm,q6,w4,hg,w0,t5,un,w6,m0,y7,q0,wax0]
      ·rcases h.vCases with q4|⟨q4,j3,f1,j7,g3,g4⟩
       ·rcases step53 p (239) with q7|q7
        ·linarith only[j9,q7,q4,high.eq,ie,q9,q6,cm,q5,ut,w6,m0,y7,q0,wax0]
        ·linarith only[high.eq,t9,q4,q0,q9,cm,w7,wax0,q5,ut,w6,m0,y7,q6,q7]
       ·linarith only[j9,high.eq,high.w2,w7,q4,q9,ie,cm,uv,ut,w6,m0,y7,j3,wax0]
     ·rcases h.vCases with q0|⟨q0,j0,j5,j1,g1,o0⟩
      ·linarith only[j9,cm,lm,q9,w7,q6,q0,q5,ut,w6,m0,y7,high.eq,wax0]
      ·exfalso;linarith only[w7,j4,high.w2,w0,q0,j0]
     ·linarith only[j9,w7,cm,high.eq,ie,q6,q9,t9,lm,q5,ut,w6,m0,y7,wax0]
     ·linarith only[j9,cm,t9,q6,high.eq,q9,w7,lm,q5,ut,w6,m0,y7,ie,wax0]
    ·rcases h.mains60 high with ⟨q5,q6⟩|⟨q5,q6,j4,j9⟩|⟨q5,q6,j4,j9⟩|⟨q5,q6,j4,j9,y5⟩|⟨q5,q6,j4,j9,y5⟩
     ·rcases h.cash67 with q0|⟨q0,j0⟩
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t7,cm,high.eq,ie,w7,q9,lm,j0,high.w2,t9,av,w6,m0,wax1,ge8]
     ·linarith only[j9,high.eq,ie,q6,t9,q9,cm,w7,high.w2,q5,ut,w6,m0,wax1,ge8]
     ·linarith only[j9,ie,cm,high.w5,w7,q9,high.w2,q5,uv,ut,w6,m0,wax1,high.eq,ge8]
     ·linarith only[j9,lm,t9,high.eq,ie,q6,q9,w7,cm,q5,ut,w6,m0,wax1,ge8]
     ·linarith only[j9,w7,cm,q6,t9,q9,high.eq,lm,q5,ut,w6,m0,wax1,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,t9,f4,high.w2,ie,m5,w7,m6,t8,w9,ut,w6,m0,y,q9]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q9 with q5|⟨q5,q6,j4⟩|q5
   ·linarith only[av,f4,t9,q5,w7,high.eq,m5,ie,m6,t8,t5,un,w6,m0,y,q9]
   ·linarith only[t8,f4,w7,av,t9,high.eq,high.w2,m5,ie,q9,t5,m6,q6,j4,y,q5]
   ·linarith only[q5,q9,w7,lm,ie,high.eq,t7,t9,cm,high.w2,av,ut,w6,m0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,t9,high.w2,f4,ie,m5,w7,m6,t8,w9,ut,w6,m0,y,cm]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

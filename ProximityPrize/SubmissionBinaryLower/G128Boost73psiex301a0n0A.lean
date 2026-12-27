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
theorem G128Boost73psiex301a0n0A:JRulesB72 .e .psi 128 ⟨460243698796677891797356032,401659211230596238787586048,-488169554507109085612280320,93889029897730847827130032,301719619306241613754181968,-395608649203972461581312000,-63306924998111206419882320,0,14419069405871779357761473,0,9557110079854927063654400,3025281013311888603137024,-170857105445011305902343058,0,16989184748563437097989398,0,1593790350071462440159182⟩ 11045360199313414284493034 5571023026058477460498656:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t1:=h.pay.pos;have t2:=h.q.he.1;have t4:=h.q.hv.1;have t5:=h.q.hv.2;have t6:=h.q.hc;have t7:=h.q.hL;have t8:=h.q.hi;have t9:=h.q.hr;have w4:=h.limit;have w7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q6,g6,g7⟩|⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6⟩
  ·have mixZ:=pickZero73_0 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q2,j2,j7,j9⟩|⟨q2,j2,j7,j9,g0⟩
   ·have jetCostZ:=pickZero73_0 (by decide) q1 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q3,q0,j3,j6⟩|⟨q3,q0,j3,j6,g2⟩
    ·linarith only[q1,re,erz,ezr,t6,w7,t8,t1,o8,t4,q6,g7,j9,j6,bzero]
    ·linarith only[q1,re,erz,ezr,t6,w7,t8,t1,o8,t4,q6,g7,j9,g2,bzero]
   ·have jetCostZ:=pickZero73_0 (by decide) q1 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q3,q0,j3,j6⟩|⟨q3,q0,j3,j6,g2⟩
    ·linarith only[q1,re,erz,ezr,t6,w7,t8,t1,o8,t4,q6,g7,g0,j6,bzero]
    ·linarith only[q1,re,erz,ezr,t6,w7,t8,t1,o8,t4,q6,g7,g0,g2,bzero]
  ·rcases h.noGPay with q2|⟨q2,j2⟩|q2
   ·exfalso;linarith only[hz.hw,t2,az,q2,h.b0,t4,t5,h.so,q1]
   ·rcases h.cash67 with q3|⟨q3,q0⟩
    ·exfalso;linarith only[q2,q3]
    ·have mixZ:=pickZero73_1 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q9⟩|⟨q4,q9,j8⟩
     ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩|⟨q5,q7,f1⟩
      ·linarith only[j2,hz.hw,t9,az,q2,t6,bone,erz,q0,t4,av,t7,q6,q9,q7,w7,q1]
      ·linarith only[hz.hw,t9,az,q2,t6,bone,erz,q0,t4,av,j2,t7,q6,q9,f1,w7,q1]
     ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩|⟨q5,q7,f1⟩
      ·linarith only[hz.hw,t9,az,q2,t6,bone,erz,q0,t4,av,j2,t7,q6,j8,q7,w7,q1]
      ·linarith only[hz.hw,t9,az,q2,t6,bone,erz,q0,t4,av,j2,t7,q6,j8,f1,w7,q1]
   ·have mixZ:=pickZero73_1 (by decide) q1 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q3,q0⟩|⟨q3,q0,j3⟩
    ·rcases h.zeros60 with ⟨q4,q9⟩|⟨q4,q9⟩|⟨q4,q9,j8,f0⟩|⟨q4,q9,j8,f0⟩|⟨q4,q9,j8,f0⟩|⟨q4,q9,j8,f0⟩|⟨q4,q9,j8,f0⟩
     ·rcases h.cash67 with q5|⟨q5,q7⟩
      ·exfalso;linarith only[q4,q5]
      ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨j0,j4⟩|⟨j0,j4,f2⟩
       ·linarith only[q9,hz.hw,q4,az,av,t6,w7,q7,erz,t4,t9,t7,q6,q0,bone,j4,q1]
       ·linarith only[hz.hw,q4,az,av,t6,w7,q7,erz,t4,t9,q9,t7,q6,q0,bone,f2,q1]
     ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩|⟨q5,q7,f1⟩
      ·linarith only[q2,w4,ez,ezr,o8,t6,w7,q9,un,re,t7,q6,q0,t8,q7,bzero,q1]
      ·linarith only[w4,ez,ezr,o8,t6,w7,q9,un,re,q2,t7,q6,q0,t8,f1,bzero,q1]
     ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩|⟨q5,q7,f1⟩
      ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,j4⟩|j0|j0|j0
       ·exfalso;linarith only[j0,q4]
       ·exfalso;linarith only[j0,q9]
       ·linarith only[f0,ezr,t4,erz,t6,w7,hz.hw,j8,o8,un,t7,q6,q0,j0,q7,bzero,q1]
       ·linarith only[j0,erz,t5,t6,w7,hz.hw,t9,t2,q4,ut,t7,q6,q0,w4,q7,bzero,q1]
       ·linarith only[j0,o8,erz,t6,w7,ezr,w4,t5,t9,un,t7,q6,q0,t4,q7,bzero,q1]
       ·linarith only[j0,t5,t4,ezr,q4,t6,w7,erz,t2,j8,ut,t7,q6,q0,q7,bzero,q1]
       ·linarith only[j0,t5,t9,t6,w7,t2,erz,o8,ezr,t4,t7,q6,q0,w4,q7,bzero,q1]
       ·linarith only[j0,t5,w4,erz,t4,t6,w7,t2,o8,t9,t7,q6,q0,ezr,q7,bzero,q1]
      ·linarith only[erz,t4,t5,t6,w7,hz.hw,w4,q4,ut,f0,t7,q6,q0,t9,f1,bzero,q1]
     ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩|⟨q5,q7,f1⟩
      ·rcases h.zero66 with j0|j0|j0|j0
       ·exfalso;linarith only[j0,q4]
       ·exfalso;linarith only[q9,j0]
       ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f3⟩|q8|q8|q8
        ·exfalso;linarith only[q8,q4]
        ·exfalso;linarith only[q9,q8]
        ·rcases h.zero67 with j5|j5|j5|⟨j5,f4⟩|j5|j5|j5
         ·exfalso;linarith only[j5,q4]
         ·exfalso;linarith only[j5,q9]
         ·linarith only[f0,t9,t2,erz,t6,w7,ezr,j5,o8,t4,t7,q6,q0,q8,q7,bzero,q1]
         ·linarith only[f0,f4,t2,t9,t6,w7,ezr,erz,o8,t4,t7,q6,q0,q8,q7,bzero,q1]
         ·linarith only[f0,j5,t2,t9,t6,w7,ezr,erz,o8,t4,t7,q6,q0,q8,q7,bzero,q1]
         ·linarith only[j5,t9,t2,erz,t6,w7,ezr,f0,o8,t4,t7,q6,q0,q8,q7,bzero,q1]
         ·linarith only[j5,t9,f0,t2,t6,w7,ezr,erz,o8,t4,t7,q6,q0,q8,q7,bzero,q1]
        ·linarith only[q8,erz,ez,t9,t2,t6,w7,q4,t4,ut,t7,q6,q0,w4,q7,bzero,q1]
        ·linarith only[w4,f3,q4,t9,t6,w7,t2,erz,t4,ut,t7,q6,q0,ez,q7,bzero,q1]
        ·linarith only[q8,re,f0,t6,w7,q4,t5,erz,t4,ut,t7,q6,q0,t9,q7,bzero,q1]
        ·linarith only[q8,erz,t5,t6,w7,t4,w4,t2,ezr,ut,t7,q6,q0,t9,q7,bzero,q1]
        ·linarith only[q8,t2,w4,erz,t6,w7,q4,t5,t4,ut,t7,q6,q0,t9,q7,bzero,q1]
       ·linarith only[f0,j0,ez,erz,t6,w7,t8,o8,un,re,t7,q6,q0,ezr,q7,bzero,q1]
      ·linarith only[ezr,ez,erz,t6,w7,t8,o8,un,re,f0,t7,q6,q0,w4,f1,bzero,q1]
     ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩|⟨q5,q7,f1⟩
      ·linarith only[f0,q4,t2,j8,t6,w7,erz,ez,t4,ut,t7,q6,q0,t9,q7,bzero,q1]
      ·linarith only[q4,t2,j8,t6,w7,erz,ez,t4,ut,f0,t7,q6,q0,t9,f1,bzero,q1]
     ·rcases h.alignedZero73 q4 q9 with ⟨q5,alignedPay⟩|⟨⟨q5,q7⟩,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩
      ·rcases h.vCases with j0|⟨j0,j4,f2,f5,g8,g9⟩
       ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨q8,f3⟩|⟨q8,f3,f6⟩
        ·rcases alignedPay with j5|j5
         ·linarith only[f0,t9,ezr,t2,t6,w7,hz.hw,q5,ut,erz,t7,q6,q0,j5,f3,bzero,q1]
         ·linarith only[w4,j5,ez,t4,t2,t6,w7,t9,q4,ut,t7,q6,q0,erz,f3,bzero,q1]
        ·linarith only[t4,t5,t6,w7,t9,q5,t2,q4,ut,w4,t7,q6,q0,erz,f6,bzero,q1]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j0
        have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨q8,f3⟩|⟨q8,f3,f6⟩
        ·linarith only[f0,t8,ez,ezr,t6,w7,vr,q5,un,o8,t7,q6,q0,j4,f3,bzero,q1]
        ·linarith only[t8,ez,ezr,t6,w7,vr,q5,un,o8,f0,t7,q6,q0,j4,f6,bzero,q1]
      ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨j0,j4⟩|⟨j0,j4,f2⟩
       ·rcases alignedPay with q8|⟨q8,f3⟩
        ·linarith only[q7,erz,q5,t2,t6,w7,t9,ezr,o8,t4,t7,q6,q0,q8,j4,bzero,q1]
        ·linarith only[f3,erz,t9,t2,t6,w7,w4,ezr,o8,t4,t7,q6,q0,t5,j4,bzero,q1]
       ·linarith only[q7,erz,t9,t2,t6,w7,w4,ezr,o8,t4,t7,q6,q0,t5,f2,bzero,q1]
      ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨j0,j4⟩|⟨j0,j4,f2⟩
       ·linarith only[f0,q5,t4,hz.hw,t6,w7,erz,t9,q4,ut,t7,q6,q0,t5,j4,bzero,q1]
       ·linarith only[q5,t4,hz.hw,t6,w7,erz,t9,q4,ut,f0,t7,q6,q0,t5,f2,bzero,q1]
      ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨j0,j4⟩|⟨j0,j4,f2⟩
       ·rcases alignedPay with q8|q8
        ·linarith only[q5,t9,t2,erz,t6,w7,ezr,f0,o8,t4,t7,q6,q0,q8,j4,bzero,q1]
        ·linarith only[q8,t9,hz.hw,t5,t6,w7,erz,w4,q4,ut,t7,q6,q0,t4,j4,bzero,q1]
       ·linarith only[t9,hz.hw,t5,t6,w7,erz,w4,q4,ut,q5,t7,q6,q0,t4,f2,bzero,q1]
      ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨j0,j4⟩|⟨j0,j4,f2⟩
       ·rcases alignedPay with q8|q8
        ·linarith only[q5,t9,t2,erz,t6,w7,ezr,f0,o8,t4,t7,q6,q0,q8,j4,bzero,q1]
        ·linarith only[q8,t9,hz.hw,erz,t6,w7,w4,t5,q4,ut,t7,q6,q0,t4,j4,bzero,q1]
       ·linarith only[t9,hz.hw,t5,t6,w7,erz,w4,q4,ut,q5,t7,q6,q0,t4,f2,bzero,q1]
     ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩|⟨q5,q7,f1⟩
      ·rcases h.alignedZero73 q4 q9 with ⟨j0,alignedPay⟩|⟨⟨j0,j4⟩,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩
       ·rcases alignedPay with q8|q8
        ·linarith only[f0,t9,ezr,t2,t6,w7,hz.hw,j0,ut,erz,t7,q6,q0,q8,q7,bzero,q1]
        ·linarith only[w4,q8,ez,erz,t4,t6,w7,t9,q4,ut,t7,q6,q0,t2,q7,bzero,q1]
       ·rcases alignedPay with q8|⟨q8,f3⟩
        ·linarith only[f0,j4,t9,t2,t6,w7,ezr,erz,o8,t4,t7,q6,q0,q8,q7,bzero,q1]
        ·linarith only[f3,t2,t9,w4,t6,w7,ezr,erz,o8,t4,t7,q6,q0,t5,q7,bzero,q1]
       ·linarith only[f0,j0,t4,hz.hw,t6,w7,erz,t9,q4,ut,t7,q6,q0,t5,q7,bzero,q1]
       ·rcases alignedPay with q8|q8
        ·linarith only[j0,erz,t2,t9,t6,w7,ezr,f0,o8,t4,t7,q6,q0,q8,q7,bzero,q1]
        ·linarith only[q8,t9,t4,hz.hw,t6,w7,erz,w4,q4,ut,t7,q6,q0,t5,q7,bzero,q1]
       ·rcases alignedPay with q8|q8
        ·linarith only[j0,erz,t2,t9,t6,w7,ezr,f0,o8,t4,t7,q6,q0,q8,q7,bzero,q1]
        ·linarith only[q8,t9,t5,hz.hw,t6,w7,erz,w4,q4,ut,t7,q6,q0,t4,q7,bzero,q1]
      ·linarith only[q2,ez,t8,t6,w7,ezr,o8,un,re,f0,t7,q6,q0,w4,f1,bzero,q1]
    ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨q4,q9⟩|⟨q4,q9,j8⟩
     ·linarith only[t9,ez,az,hz.hw,t6,w7,erz,t4,ut,q2,t7,q6,j3,ezr,q9,bzero,q1]
     ·linarith only[t9,ez,az,hz.hw,t6,w7,erz,t4,ut,q2,t7,q6,j3,ezr,j8,bzero,q1]
  ·rcases h.noGPay with q2|⟨q2,j2⟩|q2
   ·exfalso;linarith only[h.so,hz.hw,t2,az,q2,h.b0,t4,t5,q1]
   ·rcases h.cash67 with q3|⟨q3,q0⟩
    ·exfalso;linarith only[q2,q3]
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q9⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩
      ·linarith only[j2,hz.hw,t9,az,q2,t6,bone,erz,q0,t4,av,t7,q6,q9,q7,w7,q1]
   ·rcases h.zeros60 with ⟨q3,q0⟩|⟨q3,q0⟩|⟨q3,q0,j3,j6⟩|⟨q3,q0,j3,j6⟩|⟨q3,q0,j3,j6⟩|⟨q3,q0,j3,j6⟩|⟨q3,q0,j3,j6⟩
    ·rcases h.cash67 with q4|⟨q4,q9⟩
     ·exfalso;linarith only[q3,q4]
     ·have mixZ:=pickZero73_2 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q7⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨j0,j4⟩
       ·linarith only[q0,hz.hw,bone,az,av,t6,w7,q9,erz,q3,t9,t7,q6,q7,t4,j4,q1]
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q9⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩
      ·linarith only[q2,w4,ez,ezr,o8,t6,w7,q0,un,re,t7,q6,q9,t8,q7,bzero,q1]
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q9⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩
      ·linarith only[j6,erz,t4,t5,t6,w7,hz.hw,w4,q3,ut,t7,q6,q9,t9,q7,bzero,q1]
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q9⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩
      ·linarith only[j6,ezr,ez,erz,t6,w7,t8,o8,un,re,t7,q6,q9,w4,q7,bzero,q1]
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q9⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩
      ·linarith only[j6,q3,t2,j3,t6,w7,erz,ez,t4,ut,t7,q6,q9,t9,q7,bzero,q1]
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q9⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩
      ·linarith only[j6,q2,ez,t8,t6,w7,ezr,o8,un,re,t7,q6,q9,w4,q7,bzero,q1]
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q9⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩
      ·linarith only[j6,q2,ez,t8,t6,w7,ezr,o8,un,re,t7,q6,q9,w4,q7,bzero,q1]
  ·rcases h.noGPay with q2|⟨q2,j2⟩|q2
   ·exfalso;linarith only[h.so,hz.hw,t2,az,q2,h.b0,t4,t5,q1]
   ·rcases h.cash67 with q3|⟨q3,q0⟩
    ·exfalso;linarith only[q2,q3]
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q9⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩
      ·linarith only[j2,hz.hw,t9,az,q2,t6,w7,bone,q0,t4,av,t7,q6,q9,q7,erz,q1]
   ·rcases h.zeros60 with ⟨q3,q0⟩|⟨q3,q0⟩|⟨q3,q0,j3,j6⟩|⟨q3,q0,j3,j6⟩|⟨q3,q0,j3,j6⟩|⟨q3,q0,j3,j6⟩|⟨q3,q0,j3,j6⟩
    ·rcases h.cash67 with q4|⟨q4,q9⟩
     ·exfalso;linarith only[q3,q4]
     ·have mixZ:=pickZero73_3 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q7⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨j0,j4⟩
       ·linarith only[q0,hz.hw,q3,az,t4,t6,w7,q9,erz,t9,av,t7,q6,q7,bone,j4,q1]
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q9⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩
      ·linarith only[q2,w4,ez,ezr,o8,t6,w7,q0,un,re,t7,q6,q9,t8,q7,bzero,q1]
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q9⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩
      ·linarith only[j6,erz,t4,t5,t6,w7,hz.hw,w4,q3,ut,t7,q6,q9,t9,q7,bzero,q1]
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q9⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩
      ·linarith only[j6,ezr,ez,erz,t6,w7,t8,o8,un,re,t7,q6,q9,w4,q7,bzero,q1]
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q9⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩
      ·linarith only[j6,q3,t2,j3,t6,w7,erz,ez,t4,ut,t7,q6,q9,t9,q7,bzero,q1]
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q9⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩
      ·linarith only[j6,q2,ez,t8,t6,w7,ezr,o8,un,re,t7,q6,q9,w4,q7,bzero,q1]
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,q9⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q7⟩
      ·linarith only[j6,q2,ez,t8,t6,w7,ezr,o8,un,re,t7,q6,q9,w4,q7,bzero,q1]
  ·have mixZ:=pickZero73_4 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q2,j2,j7⟩|⟨q2,j2,j7⟩|⟨q2,j2⟩
   ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q3,q0,j3⟩|⟨q3,q0,j3⟩|⟨q3,q0⟩
    ·linarith only[ez,kwz,t6,w7,t8,uk,t1,uv,ut,t7,q6,j7,kz,j3,bzero,q1]
    ·linarith only[ez,kwz,t6,w7,t8,uk,t1,uv,ut,t7,q6,j7,kz,j3,bzero,q1]
    ·exfalso;linarith only[q2,q3]
   ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q3,q0,j3⟩|⟨q3,q0,j3⟩|⟨q3,q0⟩
    ·linarith only[ez,kwz,t6,w7,t8,uk,t1,uv,ut,t7,q6,j7,kz,j3,bzero,q1]
    ·linarith only[ez,kwz,t6,w7,t8,uk,t1,uv,ut,t7,q6,j7,kz,j3,bzero,q1]
    ·exfalso;linarith only[q2,q3]
   ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q3,q0,j3⟩|⟨q3,q0,j3⟩|⟨q3,q0⟩
    ·exfalso;linarith only[q3,q2]
    ·exfalso;linarith only[q3,q2]
    ·linarith only[ez,kwz,t6,w7,t8,uk,t1,uv,ut,t7,q6,j2,kz,q0,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t0:=h.pay.floor;have t1:=h.pay.pos;have t3:=h.q.he.2;have t6:=h.q.hc;have t7:=h.q.hL;have t8:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,g6⟩|⟨q1,q6,g6⟩|⟨q1,q6⟩
  ·rcases hf with q2|q2
   ·rcases costs53 mix hp with ⟨q3,q0⟩|⟨q3,q0,j3⟩|⟨q3,q0,j3⟩|⟨q3,q0⟩
    ·linarith only[t8,q2,t3,h.q.hK,t6,h.bi,h.q.hv.2,t1,ut,t7,q6,q0,uv,jetCost,bzero,hg]
    ·linarith only[h.so,q3,t3,t8,h.q.hv.2,t6,h.bi,q2,t1,uv,ut,t7,q6,j3,jetCost,bzero,hg]
    ·exfalso;linarith only[q1,q3]
    ·exfalso;linarith only[q1,q3]
   ·rcases costs53 mix hp with ⟨q3,q0⟩|⟨q3,q0,j3⟩|⟨q3,q0,j3⟩|⟨q3,q0⟩
    ·linarith only[q1,q2,t3,h.so,h.q.ha,t6,h.b0,t8,av,t1,o8,h.q.hv.1,t7,q6,q0,jetCost,bzero,hg]
    ·linarith only[h.so,q1,t3,h.q.hv.1,t8,t6,h.b0,av,q2,t1,o8,un,t7,q6,j3,jetCost,bzero,hg]
    ·exfalso;linarith only[q1,q3]
    ·exfalso;linarith only[q1,q3]
  ·rcases hf with q2|q2
   ·rcases costs53 mix hp with ⟨q3,q0⟩|⟨q3,q0,j3⟩|⟨q3,q0,j3⟩|⟨q3,q0⟩
    ·exfalso;linarith only[q1,q3]
    ·linarith only[h.so,q1,h.q.hv.2,t8,t6,h.bi,t3,q2,t1,uv,ut,t7,q6,j3,jetCost,bzero,hg]
    ·exfalso;linarith only[q1,q3]
    ·exfalso;linarith only[q1,q3]
   ·rcases costs53 mix hp with ⟨q3,q0⟩|⟨q3,q0,j3⟩|⟨q3,q0,j3⟩|⟨q3,q0⟩
    ·exfalso;linarith only[q1,q3]
    ·linarith only[h.so,q1,t3,h.q.hv.1,t8,t6,h.b0,av,q2,t1,o8,un,t7,q6,j3,jetCost,bzero,hg]
    ·exfalso;linarith only[q1,q3]
    ·exfalso;linarith only[q1,q3]
  ·rcases id hp with q2|⟨q2,j2⟩|q2
   ·exfalso;linarith only[q2,q1]
   ·rcases costs53 mix hp with ⟨q3,q0⟩|⟨q3,q0,j3⟩|⟨q3,q0,j3⟩|⟨q3,q0⟩
    ·exfalso;linarith only[q3,q1]
    ·exfalso;linarith only[q0,q1]
    ·linarith only[t1,h.so,ie,t3,her,gr,h.bi,cm,t8,uv,ut,j2,g6,j3,jetCost,bzero,q1]
    ·exfalso;linarith only[q2,q3]
   ·rcases costs53 mix hp with ⟨q3,q0⟩|⟨q3,q0,j3⟩|⟨q3,q0,j3⟩|⟨q3,q0⟩
    ·exfalso;linarith only[q3,q2]
    ·exfalso;linarith only[q0,q2]
    ·exfalso;linarith only[q3,q2]
    ·linarith only[hw,t0,ie,t3,her,gr,h.bi,av,cm,t8,uv,ut,t7,g6,q0,jetCost,bzero,q2]
  ·rcases costs53 mix hp with ⟨q2,j2⟩|⟨q2,j2,j7⟩|⟨q2,j2,j7⟩|⟨q2,j2⟩
   ·exfalso;linarith only[q2,q1]
   ·exfalso;linarith only[j2,q1]
   ·exfalso;linarith only[q2,q1]
   ·linarith only[hw,t0,ie,av,t3,her,gr,h.bi,ut,cm,uv,t8,t7,g6,j2,jetCost,bzero,q1]
  ·rcases costs53 mix hp with ⟨q2,j2⟩|⟨q2,j2,j7⟩|⟨q2,j2,j7⟩|⟨q2,j2⟩
   ·exfalso;linarith only[q2,q1]
   ·exfalso;linarith only[j2,q1]
   ·exfalso;linarith only[q2,q1]
   ·linarith only[hw,t0,ie,av,t3,her,gr,h.bi,uv,cm,t8,ut,t7,q6,j2,jetCost,bzero,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t1:=h.pay.pos;have t3:=h.q.he.2;have t4:=h.q.hv.1;have t5:=h.q.hv.2;have t6:=h.q.hc;have t8:=h.q.hi;have w0:=h.q.ha;have w7:=h.bi;have w8:=h.b0;have w9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j1|j1
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j1 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q2|q2
    ·have q3:=q2
     have q4:=q2
     obtain ⟨q5,q7⟩:=mixCell
     obtain ⟨j0,j4⟩:=jetCell
     linarith only[hk,t8,w9,w0,q2,t6,w8,t3,av,t1,o8,t4,wax0,wax1,q7,lmu,j4,bzero,hg]
    ·rcases nearDiv53 nuq with q3|⟨q3,q0⟩
     ·have q4:=q2
      have q5:=q2
      obtain ⟨j0,j4⟩:=mixCell
      obtain ⟨q8,f3⟩:=jetCell
      linarith only[w9,hk,t5,t8,q2,t6,w7,t3,t1,uv,ut,wax0,wax1,j4,lmu,f3,bzero,hg]
     ·have q4:=q2
      have q5:=q2
      obtain ⟨j0,j4⟩:=mixCell
      obtain ⟨q8,f3⟩:=jetCell
      exfalso;linarith only[q8,q0,hg]
   ·rcases nu with q2|q2
    ·have q3:=q2
     have q4:=q2
     obtain ⟨q5,q7,f1,y0⟩:=mixCell
     obtain ⟨j0,j4,f2,f5⟩:=jetCell
     linarith only[hk,t8,w9,w0,t6,w8,t3,av,t1,o8,t4,wax3,wax0,hg,y0,q4,f5,bzero,wax1]
    ·rcases nearDiv53 nuq with q3|⟨q3,q0⟩
     ·have q4:=q2
      have q5:=q2
      obtain ⟨j0,j4,f2,f5⟩:=mixCell
      obtain ⟨q8,f3,f6,g1⟩:=jetCell
      linarith only[w9,hk,t5,t8,t6,w7,t3,t1,uv,ut,wax3,wax0,hg,f5,q5,g1,bzero,wax1]
     ·have q4:=q2
      have q5:=q2
      obtain ⟨j0,j4,f2,f5⟩:=mixCell
      obtain ⟨q8,f3,f6,g1⟩:=jetCell
      exfalso;linarith only[q0,q8,hg]
   ·rcases nu with q2|q2
    ·have q3:=q2
     have q4:=q2
     obtain ⟨q5,q7,f1,y0⟩:=mixCell
     obtain ⟨j0,j4,f2,f5⟩:=jetCell
     linarith only[hk,t8,w9,w0,wax0,t6,w8,t3,av,t1,o8,t4,hg,q2,y0,lmu,f5,bzero,wax3]
    ·rcases nearDiv53 nuq with q3|⟨q3,q0⟩
     ·have q4:=q2
      have q5:=q2
      obtain ⟨j0,j4,f2,f5⟩:=mixCell
      obtain ⟨q8,f3,f6,g1⟩:=jetCell
      linarith only[w9,hk,t5,t8,wax0,t6,w7,t3,t1,uv,ut,hg,q2,f5,lmu,g1,bzero,wax3]
     ·have q4:=q2
      have q5:=q2
      obtain ⟨j0,j4,f2,f5⟩:=mixCell
      obtain ⟨q8,f3,f6,g1⟩:=jetCell
      exfalso;linarith only[q0,hg,q8]
   ·rcases nu with q2|q2
    ·have q3:=q2
     have q4:=q2
     obtain ⟨q5,q7,f1⟩:=mixCell
     obtain ⟨j0,j4,f2⟩:=jetCell
     linarith only[hk,t8,w9,rv,q2,j1,w8,t3,av,t1,ue,ut,f2,cm,f1,lmu,re,bzero,wax2]
    ·have q3:=q2
     have q4:=q2
     obtain ⟨q5,q7,f1⟩:=mixCell
     obtain ⟨j0,j4,f2⟩:=jetCell
     rcases h.vCases with q8|⟨q8,f3,f6,g1,y5,y6⟩
     ·rcases nearDiv53 nuq with j5|⟨j5,f4⟩
      ·linarith only[w9,hk,t8,q8,q2,j1,w7,t3,t1,ut,f2,cm,f1,wax0,j5,um,bzero,wax2]
      ·have g4:=j5
       have g3:=f4
       have f9:=j5
       have y8:=f4
       rcases step53 k (0) with f7|f7
       ·rcases h.uCases with g5|⟨g5,y9,o6,o0,o1⟩
        ·rcases step53 i (0) with y1|y1
         ·linarith only[re,t4,y1,j1,hk,w9,g5,t1,ut,f2,cm,f1,wax0,f7,w8,bzero,wax2]
         ·linarith only[w9,re,g5,ie,j1,w7,hk,t1,ut,f2,cm,f1,wax0,y1,t3,bzero,wax2]
        ·linarith only[um,o1,y9,j1,w7,t3,ie,t1,o0,f7,f2,cm,f1,wax0,hk,bzero,wax2]
       ·linarith only[hk,re,q8,j1,w7,t8,t1,ut,f2,cm,f1,wax0,f7,t3,ue,bzero,wax2]
     ·have vr:=hv q8
      rcases nearDiv53 nuq with j5|⟨j5,f4⟩
      ·linarith only[w9,hk,t5,q2,j1,w7,t8,t3,t1,uv,ut,f2,cm,f1,wax0,j5,bzero,wax2]
      ·have g4:=j5
       have g3:=f4
       have f9:=j5
       have y8:=f4
       rcases splitGap53 h.q.hp (by decide) (0) with f7|f7
       ·exfalso;linarith only[vr,t3,f7]
       ·linarith only[f7,ie,t8,j1,w7,w9,t1,uv,ut,f2,cm,f1,wax0,hk,t3,bzero,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q2|q2
   ·rcases nu2 with q3|q3
    ·rcases nu with q4|q4
     ·linarith only[hk,t8,w9,w0,q2,av,w8,t3,cm,t1,o8,t4,y2,hL,y,lmu3,q4,y3,q3,bzero,j1]
     ·linarith only[cm,hk,q4,t4,q2,w9,w8,o8,t3,t8,un,y,t1,re,lmu3,y2,av,y3,q3,bzero,j1]
    ·rcases nu with q4|q4
     ·linarith only[cm,hk,q3,rv,q2,w9,w8,o8,t3,t8,un,y2,t1,lmu3,re,y,av,y3,q4,bzero,j1]
     ·linarith only[cm,hk,q3,rv,q2,w9,w8,ue,t3,t8,ut,y2,t1,re,y,q4,av,y3,lmu3,bzero,j1]
   ·rcases nearDiv53 nuq3 with q3|⟨q3,q0⟩
    ·rcases nu2 with q4|q4
     ·rcases nu with q5|q5
      ·linarith only[cm,hk,q2,t4,q4,w9,w8,t8,t3,o8,un,t1,lmu2,y,y2,q5,av,y3,lmu3,bzero,j1]
      ·linarith only[cm,hk,q2,t4,q4,w9,w8,o8,t3,t8,un,y,t1,q3,lmu2,y2,av,y3,q5,bzero,j1]
     ·rcases nu with q5|q5
      ·linarith only[cm,hk,q2,t5,q5,w9,w8,o8,t3,t8,un,y2,t1,lmu,q3,y,av,y3,q4,bzero,j1]
      ·linarith only[w9,hk,t5,t8,q2,t3,w7,cm,t1,uv,ut,y2,q3,y,lmu3,q5,y3,q4,bzero,j1]
    ·rcases nu2 with q4|q4
     ·rcases nu with q5|q5
      ·linarith only[q3,t8,lmu2,w0,q4,av,w8,t3,cm,t1,o8,t4,w9,y,y2,q5,y3,hk,bzero,j1]
      ·linarith only[cm,re,q5,t4,q4,w9,w8,o8,lmu2,t8,un,t3,t1,y,y2,av,y3,hk,bzero,j1]
     ·rcases nu with q5|q5
      ·linarith only[cm,re,q4,rv,q5,w9,w8,o8,lmu,t8,un,t3,t1,y,y2,av,y3,hk,bzero,j1]
      ·rcases h.bucket hg with j0|⟨j0,j4⟩|⟨j0,j4⟩|⟨j0,j4⟩
       ·exfalso;linarith only[j0,j1]
       ·rcases h.vCases with q8|⟨q8,f3,f6,g1,y5,y6⟩
        ·rcases nearDiv53 nuq2 with j5|⟨j5,f4⟩
         ·linarith only[w9,q3,t8,q8,hk,w7,t3,t1,ut,j4,y2,j5,y,q5,um,y3,q4,bzero,j1]
         ·rcases nearDiv53 nuq with g4|⟨g4,g3⟩
          ·linarith only[w9,q3,t8,q8,f4,hk,w7,t3,t1,ut,j4,g4,y,q5,um,y3,y2,bzero,j1]
          ·rcases step53 k (0) with f9|f9
           ·rcases h.uCases with f7|⟨f7,o2,o7,o3,o4⟩
            ·rcases step53 i (0) with g5|g5
             ·linarith only[q3,re,f9,t4,f4,hk,w9,f7,t1,w8,ut,j4,y2,y,g5,y3,g3,bzero,j1]
             ·linarith only[w9,q3,re,f7,f4,g5,w7,t3,hk,t1,ut,j4,y2,y,ie,y3,g3,bzero,j1]
            ·linarith only[um,q3,o4,o2,f4,w7,t3,ie,t1,o3,f9,j4,y2,y,hk,y3,g3,bzero,j1]
           ·linarith only[hk,q3,re,q8,f4,f9,w7,t8,t1,ue,ut,j4,y2,y,t3,y3,g3,bzero,j1]
        ·have vr:=hv q8
         rcases nearDiv53 nuq2 with j5|⟨j5,f4⟩
         ·linarith only[w9,q3,t5,hk,w7,t8,t3,t1,uv,ut,j4,y2,j5,y,q5,y3,q4,bzero,j1]
         ·rcases nearDiv53 nuq with g4|⟨g4,g3⟩
          ·linarith only[w9,q3,t5,f4,hk,w7,t8,t3,t1,uv,ut,j4,g4,y,q5,y3,y2,bzero,j1]
          ·rcases splitGap53 h.q.hp (by decide) (0) with f9|f9
           ·exfalso;linarith only[vr,t3,f9]
           ·linarith only[q3,f9,ie,t8,f4,hk,w7,w9,t1,uv,ut,j4,y2,y,t3,y3,g3,bzero,j1]
       ·linarith only[w9,q3,t8,j4,w7,t3,t1,uv,ut,hk,y2,rv,y,q5,ue,y3,q4,bzero,j0]
       ·linarith only[w9,q3,t8,j4,w7,t3,t1,uv,ut,hk,y2,rv,y,q5,ue,y3,q4,bzero,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pos;have t3:=h.q.he.2;have t4:=h.q.hv.1;have t5:=h.q.hv.2;have t6:=h.q.hc;have t7:=h.q.hL;have t8:=h.q.hi;have w0:=h.q.ha;have w7:=h.bi;have w8:=h.b0;have w9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j1|⟨j1,f8⟩|⟨j1,f8⟩|⟨j1,f8⟩
  ·have oneAll:=mainBands73 (by decide) (one j1) (mainY j1) (mainJ j1)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,w8,t5,t4,w9,w0,wax0,hg]
   ·exfalso;linarith only[t4,w0,t5,wax0,w8,hw,w9,high.eq,hg]
   ·obtain ⟨q2,j2,j7⟩:=mixCell
    obtain ⟨q3,q0,j3⟩:=jetCell
    linarith only[hw,t4,ut,av,la,t3,t6,w8,w9,hg,high.eq,t1,wax1,wax2,j7,j3,bzero,wax0]
   ·obtain ⟨q2,j2⟩:=mixCell
    obtain ⟨q3,q0⟩:=jetCell
    rcases h.uCases with q4|⟨q4,q9,j8,f0,o5⟩
    ·rcases step53 r (115) with q5|q5
     ·rcases step53 i (0) with j0|j0
      ·exfalso;linarith only[high.eq,t4,j0,w0,w9,w8,q5,hg,wax0]
      ·rcases step53 r (114) with q8|q8
       ·exfalso;linarith only[high.eq,t4,w8,w0,w9,t5,q8,hg,wax0]
       ·rcases step53 k (69) with j5|j5
        ·exfalso;linarith only[w9,j5,q8,w8,t4,t5,wax0]
        ·linarith only[t1,j0,j5,t5,la,j1,q8,wax0,q4,cm,high.eq,ut,t7,wax1,j2,q0,bzero,t3]
     ·rcases h.vCases with j0|⟨j0,j4,f2,f5,g8,g9⟩
      ·rcases h.highCash64 high with ⟨q8,f3⟩|q8|⟨q8,f3,f6,g1⟩|⟨q8,f3,f6,g1⟩
       ·rcases splitGap53 h.q.hp (by decide) (57) with j5|j5
        ·exfalso;linarith only[j5,q5,t3]
        ·linarith only[w9,w7,t3,j1,j5,cm,t8,t1,q4,bone,t7,wax1,j2,q8,q0,j0,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (57) with j5|j5
        ·exfalso;linarith only[j5,q5,t3]
        ·linarith only[t1,t8,q4,j5,j1,w7,h.q.he.1,j0,wax0,high.eq,ut,t7,wax1,j2,q8,q0,bzero,cm]
       ·linarith only[t8,t3,w9,wax0,t6,w8,high.eq,hg,t1,q4,ut,t7,wax1,j2,j0,q0,bzero,f3]
       ·exfalso;linarith only[w9,t5,high.eq,t3,t4,w8,f6,hg,hw,wax0]
      ·rcases step53 r (116) with q8|q8
       ·exfalso;linarith only[f5,q8,wax0,j4,hg,high.eq]
       ·linarith only[cm,q8,t8,uv,t1,t3,j1,w7,wax0,high.eq,ut,t7,wax1,j2,j4,q0,bzero,ie]
    ·linarith only[t3,high.eq,w9,j8,t8,t6,t1,hg,uv,q9,t4,t7,wax1,j2,w8,q0,bzero,wax0]
   ·obtain ⟨q2,j2,j7,j9⟩:=mixCell
    obtain ⟨q3,q0,j3,j6⟩:=jetCell
    rcases h.uCases with q4|⟨q4,q9,j8,f0,o5⟩
    ·rcases step53 r (102) with q5|q5
     ·rcases splitGap53 h.q.hp (by decide) (50) with j0|j0
      ·exfalso;linarith only[w8,high.eq,t5,t4,w0,w9,j0,hg,t3,wax0]
      ·exfalso;linarith only[q5,j0,high.eq,w8,w0,t4,w9,hg,ie,wax0]
     ·rcases h.vCases with j0|⟨j0,j4,f2,f5,g8,g9⟩
      ·linarith only[t3,q5,t8,w9,q4,j1,w7,j0,cm,t1,ut,wax1,wax3,j9,j6,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (51) with q8|q8
       ·exfalso;linarith only[t3,j4,q8,f5,hg,high.eq,wax0]
       ·linarith only[high.eq,h.pay.floor,q8,uv,av,j1,w7,t8,ie,cm,ut,wax1,wax3,j9,j4,j6,bzero,wax0]
    ·linarith only[t3,high.eq,uv,w9,j8,t6,t1,hg,t8,q9,t4,wax1,wax3,j9,w8,j6,bzero,wax0]
   ·rcases h.uCases with q2|⟨q2,j2,j7,j9,g0⟩
    ·obtain ⟨q3,q0,j3⟩:=mixCell
     obtain ⟨q4,q9,j8⟩:=jetCell
     rcases splitGap53 h.q.hp (by decide) (44) with q5|q5
     ·linarith only[la,t4,t3,t5,high.eq,t6,w8,t1,hg,q5,av,ut,t7,wax2,j3,j8,bzero,wax0]
     ·linarith only[hg,high.eq,q5,t3,av,la,t6,t8,w8,t1,q2,ut,t7,wax2,j3,j8,bzero,wax0]
    ·obtain ⟨q3,q0,j3⟩:=mixCell
     obtain ⟨q4,q9,j8⟩:=jetCell
     linarith only[uv,w9,t1,t8,j7,high.eq,t6,hg,t3,j2,t4,t7,wax2,j3,w8,j8,bzero,wax0]
   ·rcases h.mains60 high with ⟨q2,j2⟩|⟨q2,j2,j7,j9⟩|⟨q2,j2,j7,j9⟩|⟨q2,j2,j7,j9,g0⟩|⟨q2,j2,j7,j9,g0⟩
    ·rcases h.cash67 with q3|⟨q3,q0⟩
     ·exfalso;linarith only[q2,q3]
     ·obtain ⟨q4,q9,j8,_⟩:=mixCell
      obtain ⟨q5,q7,f1,_⟩:=jetCell
      linarith only[j2,cm,high.eq,t3,bone,j1,w7,lm,q0,high.w2,q2,wax1,wax2,j8,uv,f1,av,wax0]
    ·obtain ⟨q3,q0,j3,_⟩:=mixCell
     obtain ⟨q4,q9,j8,_⟩:=jetCell
     rcases step53 p (373) with q5|q5
     ·linarith only[j9,t4,j2,t3,high.eq,j1,w7,cm,ie,q2,ut,wax1,wax2,j3,q5,j8,bzero,wax0]
     ·rcases h.vCases with j0|⟨j0,j4,f2,f5,g8,g9⟩
      ·rcases step53 k (106) with q8|q8
       ·linarith only[q8,lm,high.w2,t5,t3,j1,w7,cm,q5,high.eq,av,ut,wax1,wax2,j3,j8,bzero,wax0]
       ·linarith only[j9,j0,j7,q8,w0,high.eq,j1,w7,cm,t3,q2,ut,wax1,wax2,j3,j8,bzero,wax0]
      ·linarith only[j9,j0,cm,high.eq,high.w2,t5,j1,w7,t3,uv,ut,wax1,wax2,j3,j4,j8,bzero,wax0]
    ·rcases h.vCases with q3|⟨q3,q0,j3,j6,g2,y4⟩
     ·obtain ⟨q4,q9,j8,_⟩:=mixCell
      obtain ⟨q5,q7,f1,_⟩:=jetCell
      linarith only[j9,cm,w0,lm,j1,w7,t3,j2,q3,q2,ut,wax1,wax2,j8,high.eq,f1,bzero,wax0]
     ·exfalso;linarith only[t8,j7,high.w2,t3,q3,q0]
    ·obtain ⟨q3,q0,j3,_⟩:=mixCell
     obtain ⟨q4,q9,j8,_⟩:=jetCell
     linarith only[j9,t4,cm,high.eq,lm,j2,j1,w7,t3,q2,ut,wax1,wax2,j3,ie,j8,bzero,wax0]
    ·obtain ⟨q3,q0,j3,_⟩:=mixCell
     obtain ⟨q4,q9,j8,_⟩:=jetCell
     linarith only[j9,t3,t4,j2,high.eq,j1,w7,cm,lm,q2,ut,wax1,wax2,j3,ie,j8,bzero,wax0]
   ·rcases se j1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,j2⟩|⟨q2,j2,j7,j9⟩|⟨q2,j2,j7,j9⟩|⟨q2,j2,j7,j9,g0⟩|⟨q2,j2,j7,j9,g0⟩
     ·rcases h.cash67 with q3|⟨q3,q0⟩
      ·exfalso;linarith only[q2,q3]
      ·obtain ⟨q4,q9⟩:=mixCell
       obtain ⟨q5,q7⟩:=jetCell
       linarith only[j2,cm,high.eq,t3,bone,j1,w7,lm,q0,high.w2,q2,t7,y7,q9,uv,q7,av,wax0]
     ·obtain ⟨q3,q0⟩:=mixCell
      obtain ⟨q4,q9⟩:=jetCell
      linarith only[j9,high.eq,j2,t3,j7,j1,w7,cm,t4,q2,ut,t7,y7,q0,high.w2,q9,bzero,wax0]
     ·rcases h.vCases with q3|⟨q3,q0,j3,j6,g2,y4⟩
      ·obtain ⟨q4,q9⟩:=mixCell
       obtain ⟨q5,q7⟩:=jetCell
       linarith only[j9,cm,w0,lm,j1,w7,t3,j2,q3,q2,ut,t7,y7,q9,high.eq,q7,bzero,wax0]
      ·exfalso;linarith only[t8,j7,high.w2,t3,q3,q0]
     ·obtain ⟨q3,q0⟩:=mixCell
      obtain ⟨q4,q9⟩:=jetCell
      linarith only[j9,t4,t3,high.eq,lm,j1,w7,j2,cm,q2,ut,t7,y7,q0,ie,q9,bzero,wax0]
     ·obtain ⟨q3,q0⟩:=mixCell
      obtain ⟨q4,q9⟩:=jetCell
      linarith only[j9,t4,cm,j2,t3,j1,w7,high.eq,lm,q2,ut,t7,y7,q0,ie,q9,bzero,wax0]
    ·rcases h.mains60 high with ⟨q2,j2⟩|⟨q2,j2,j7,j9⟩|⟨q2,j2,j7,j9⟩|⟨q2,j2,j7,j9,g0⟩|⟨q2,j2,j7,j9,g0⟩
     ·rcases h.cash67 with q3|⟨q3,q0⟩
      ·exfalso;linarith only[q2,q3]
      ·obtain ⟨q4,q9⟩:=mixCell
       obtain ⟨q5,q7⟩:=jetCell
       linarith only[j2,cm,q2,t3,high.eq,j1,w7,bone,q0,high.w2,lm,t7,wax1,q9,uv,q7,av,ge8]
     ·obtain ⟨q3,q0⟩:=mixCell
      obtain ⟨q4,q9⟩:=jetCell
      linarith only[j9,high.eq,high.w2,j2,t3,j7,j1,w7,cm,t4,av,ut,t7,wax1,q0,q9,bzero,ge8]
     ·rcases h.vCases with q3|⟨q3,q0,j3,j6,g2,y4⟩
      ·obtain ⟨q4,q9⟩:=mixCell
       obtain ⟨q5,q7⟩:=jetCell
       linarith only[j9,t3,cm,w0,j1,w7,lm,j2,q3,q2,ut,t7,wax1,q9,high.eq,q7,bzero,ge8]
      ·exfalso;linarith only[high.w2,j7,t8,t3,q3,q0]
     ·obtain ⟨q3,q0⟩:=mixCell
      obtain ⟨q4,q9⟩:=jetCell
      linarith only[j9,lm,t3,high.eq,j2,j1,w7,t4,cm,q2,ut,t7,wax1,q0,ie,q9,bzero,ge8]
     ·obtain ⟨q3,q0⟩:=mixCell
      obtain ⟨q4,q9⟩:=jetCell
      linarith only[j9,t4,cm,j2,t3,j1,w7,high.eq,lm,q2,ut,t7,wax1,q0,ie,q9,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j1 with q2|⟨q2,j2⟩|q2
   ·linarith only[av,high.eq,la,f8,ut,q2,w8,t3,w9,t1,t8,t4,t7,y,y2,y3,bzero,j1]
   ·linarith only[w9,t8,av,f8,high.eq,la,w8,t1,j1,t3,t4,ut,j2,y,y2,y3,bzero,q2]
   ·rcases h.mains60 high with ⟨q3,q0⟩|⟨q3,q0,j3,j6⟩|⟨q3,q0,j3,j6⟩|⟨q3,q0,j3,j6,g2⟩|⟨q3,q0,j3,j6,g2⟩
    ·linarith only[q0,f8,t5,q3,t4,lm,high.w2,w7,t3,j1,bone,av,t7,y,y2,y3,high.eq,q2]
    ·linarith only[j6,j3,f8,t3,high.eq,q0,w7,j1,t4,q3,ut,t7,y,y2,high.w2,y3,bzero,q2]
    ·linarith only[j6,f8,j1,high.w5,high.w2,t5,w7,t3,q3,lm,ut,t7,y,y2,high.eq,y3,bzero,q2]
    ·linarith only[j6,lm,t4,high.eq,q0,j1,w7,f8,ie,t3,q3,ut,t7,y,y2,y3,bzero,q2]
    ·linarith only[j6,f8,t3,q0,ie,high.eq,j1,w7,t4,lm,q3,ut,t7,y,y2,y3,bzero,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j1 with q2|⟨q2,j2,j7⟩|q2
   ·linarith only[av,f8,la,q2,ut,high.eq,w8,t3,w9,t1,t8,t4,t7,y,y2,y3,bzero,j1]
   ·linarith only[t1,f8,t8,av,la,high.eq,lm,w8,t3,j1,w9,ut,j2,y,y2,y3,bzero,q2]
   ·linarith only[q2,j1,t4,lm,t3,ut,h.pay.floor,w7,av,cm,high.w2,high.eq,t5,t7,y,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,high.w2,f8,lm,w8,t3,w9,t1,t8,ut,t7,y,y2,y3,bzero,j1]

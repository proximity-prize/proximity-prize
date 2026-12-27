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
theorem G128Boost73psiex301a0n0LowY0J1:JRulesB72 .e .psi 128 ⟨4745463180837683751070041816405760,4745463180837683751070041816405760,-9122924469753917789858383135416320,1089332683663153139037841445112736,3472129551213805755891350122595424,-4561462234876958894929191567708160,-784540449583377459161286176835680,0,3899710055687003787020698724944994,9122924469753917789858383135416320,107675235126176629608557944389632,-1343794550815214148365031972879872,-1949855027843501893510349362472497,0,188909740954206883744546630248871,0,30247748962775220388043024434183⟩ 105391865507518703626192470906371 72408782579146288320655199032785:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o6:=h.pay.pos;have o7:=h.q.he.1;have o8:=h.q.he.2;have o9:=h.q.hv.1;have t0:=h.q.hv.2;have t1:=h.q.hc;have t2:=h.q.hL;have t3:=h.q.hi;have t4:=h.q.hr;have t8:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q7,g6,f9⟩|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
  ·have mixZ:=pickZero73_0 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,j2,f0,j8⟩|⟨q3,j2,f0,j8,f7⟩
   ·have jetCostZ:=pickZero73_0 (by decide) q1 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q4,q2,j3,j5⟩|⟨q4,q2,j3,j5,g0⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q1,erz,ezr,t1,t3,o6,q0,q7,f9,j8,j5,bzero]
     ·linarith only[q1,erz,ezr,t1,t3,o6,bone,un,q7,f9,j8,j5,q0]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q1,erz,ezr,t1,t3,o6,q0,q7,f9,j8,g0,bzero]
     ·linarith only[q1,erz,ezr,t1,t3,o6,bone,un,q0,q7,f9,j8,g0]
   ·have jetCostZ:=pickZero73_0 (by decide) q1 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q4,q2,j3,j5⟩|⟨q4,q2,j3,j5,g0⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q1,erz,ezr,t1,t3,o6,q0,q7,f9,f7,j5,bzero]
     ·linarith only[q1,erz,ezr,t1,t3,o6,bone,un,q0,q7,f9,f7,j5]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q1,erz,ezr,t1,t3,o6,q0,q7,f9,f7,g0,bzero]
     ·linarith only[q1,erz,ezr,t1,t3,o6,bone,un,q0,q7,f9,f7,g0]
  ·rcases h.noGPay with q3|⟨q3,j2⟩|q3
   ·exfalso;linarith only[hz.hw,o7,az,q3,h.b0,o9,t0,h.so,q1]
   ·rcases h.cash67 with q4|⟨q4,q2⟩
    ·exfalso;linarith only[q3,q4]
    ·have mixZ:=pickZero73_1 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,j1⟩|⟨q0,j1,f1⟩
     ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩|⟨q5,q9,f3⟩
      ·linarith only[j2,hz.hw,t4,az,q3,t1,bone,erz,q2,o7,av,t2,q7,j1,q9,q1]
      ·linarith only[hz.hw,t4,az,q3,t1,bone,erz,q2,o7,av,j2,t2,q7,j1,f3,q1]
     ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩|⟨q5,q9,f3⟩
      ·linarith only[hz.hw,t4,az,q3,t1,bone,erz,q2,o7,av,j2,t2,q7,f1,q9,q1]
      ·linarith only[hz.hw,t4,az,q3,t1,bone,erz,q2,o7,av,j2,t2,q7,f1,f3,q1]
   ·have mixZ:=pickZero73_1 (by decide) q1 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q4,q2⟩|⟨q4,q2,j3⟩
    ·rcases h.zeros60 with ⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1,f1,j6⟩|⟨q0,j1,f1,j6⟩|⟨q0,j1,f1,j6⟩|⟨q0,j1,f1,j6⟩|⟨q0,j1,f1,j6⟩
     ·rcases h.cash67 with q5|⟨q5,q9⟩
      ·exfalso;linarith only[q0,q5]
      ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩|⟨q8,q6,j9⟩
       ·linarith only[j1,hz.hw,q0,az,av,t1,q9,erz,o7,t4,t2,q7,q2,bone,q6,q1]
       ·linarith only[hz.hw,q0,az,av,t1,q9,erz,o7,t4,j1,t2,q7,q2,bone,j9,q1]
     ·rcases h.vCases with q5|⟨q5,q9,f3,g2,g8,g9⟩
      ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩|⟨q8,q6,j9⟩
       ·linarith only[q3,t8,ez,re,o8,t1,j1,q0,ut,t2,q7,q2,q5,q6,bzero,q1]
       ·linarith only[t8,ez,re,o8,t1,j1,q0,ut,q3,t2,q7,q2,q5,j9,bzero,q1]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
       have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩|⟨q8,q6,j9⟩
       ·linarith only[q3,vr,ez,t0,t1,t3,j1,uv,q0,t2,q7,q2,q9,q6,bzero,q1]
       ·linarith only[vr,ez,t0,t1,t3,j1,uv,q0,q3,t2,q7,q2,q9,j9,bzero,q1]
     ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩|⟨q5,q9,f3⟩
      ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,q6⟩|q8|q8|q8
       ·exfalso;linarith only[q8,q0]
       ·exfalso;linarith only[q8,j1]
       ·linarith only[j6,ezr,o7,erz,t1,hz.hw,f1,q0,un,t2,q7,q2,q8,q9,bzero,q1]
       ·linarith only[q8,erz,t0,t1,hz.hw,t4,o7,q0,ut,t2,q7,q2,t8,q9,bzero,q1]
       ·linarith only[q8,erz,t0,t1,q0,t8,q6,ezr,un,t2,q7,q2,o7,q9,bzero,q1]
       ·linarith only[q8,ut,o9,ezr,f1,t1,erz,o7,q0,t2,q7,q2,t0,q9,bzero,q1]
       ·linarith only[q8,t0,un,t1,o7,o9,erz,ezr,q0,t2,q7,q2,t8,q9,bzero,q1]
       ·linarith only[q8,t0,t8,erz,o9,t1,o7,un,q0,t2,q7,q2,ezr,q9,bzero,q1]
      ·linarith only[erz,o7,t0,t1,hz.hw,t8,q0,ut,j6,t2,q7,q2,t4,f3,bzero,q1]
     ·rcases h.vCases with q5|⟨q5,q9,f3,g2,g8,g9⟩
      ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩|⟨q8,q6,j9⟩
       ·rcases h.zero66 with j0|j0|j0|j0
        ·exfalso;linarith only[j0,q0]
        ·exfalso;linarith only[j1,j0]
        ·rcases h.alignedZero73 q0 j1 with ⟨j4,alignedPay⟩|⟨⟨j4,g1⟩,alignedPay⟩|⟨j4,alignedPay⟩|⟨j4,alignedPay⟩|⟨j4,alignedPay⟩
         ·rcases alignedPay with f2|f2
          ·linarith only[j6,t4,o7,erz,t1,ezr,j4,q0,o9,t2,q7,q2,f2,q6,bzero,q1]
          ·linarith only[f2,o9,o7,t4,erz,t1,t8,q0,ut,t2,q7,q2,t0,q6,bzero,q1]
         ·rcases alignedPay with f2|⟨f2,y9⟩
          ·linarith only[j6,g1,o7,t4,t1,ezr,erz,q0,un,t2,q7,q2,f2,q6,bzero,q1]
          ·linarith only[t8,y9,t4,t0,t1,ezr,erz,q0,ut,t2,q7,q2,o7,q6,bzero,q1]
         ·linarith only[j6,j4,o7,t1,ezr,t4,erz,q0,un,t2,q7,q2,t0,q6,bzero,q1]
         ·rcases alignedPay with f2|f2
          ·linarith only[j4,t4,o7,erz,t1,ezr,j6,q0,un,t2,q7,q2,f2,q6,bzero,q1]
          ·linarith only[f2,erz,t0,t1,ezr,t8,o7,q0,ut,t2,q7,q2,t4,q6,bzero,q1]
         ·rcases alignedPay with f2|f2
          ·linarith only[j4,t4,j6,o7,t1,ezr,erz,q0,un,t2,q7,q2,f2,q6,bzero,q1]
          ·linarith only[f2,o7,t8,erz,t1,ezr,t0,q0,ut,t2,q7,q2,t4,q6,bzero,q1]
        ·linarith only[j6,j0,o8,erz,t1,q5,t3,q0,ut,t2,q7,q2,re,q6,bzero,q1]
       ·linarith only[re,t3,erz,t1,q5,o8,q0,ut,j6,t2,q7,q2,t8,j9,bzero,q1]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
       have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩|⟨q8,q6,j9⟩
       ·linarith only[j6,vr,ez,erz,t1,t3,t0,uv,q0,t2,q7,q2,q9,q6,bzero,q1]
       ·linarith only[vr,ez,erz,t1,t3,t0,uv,q0,j6,t2,q7,q2,q9,j9,bzero,q1]
     ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩|⟨q5,q9,f3⟩
      ·linarith only[j6,t0,ezr,erz,t1,f1,q0,ut,t2,q7,q2,o9,q9,bzero,q1]
      ·linarith only[t0,ezr,erz,t1,f1,q0,ut,j6,t2,q7,q2,o9,f3,bzero,q1]
     ·rcases h.vCases with q5|⟨q5,q9,f3,g2,g8,g9⟩
      ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩|⟨q8,q6,j9⟩
       ·rcases h.alignedZero73 q0 j1 with ⟨j0,alignedPay⟩|⟨⟨j0,f4⟩,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩
        ·rcases alignedPay with j4|j4
         ·linarith only[j6,q0,ezr,o7,t1,hz.hw,j0,t4,erz,t2,q7,q2,j4,q6,bzero,q1]
         ·linarith only[t8,j4,t4,o9,o7,t1,t0,q0,ut,t2,q7,q2,erz,q6,bzero,q1]
        ·rcases alignedPay with j4|⟨j4,g1⟩
         ·linarith only[f4,erz,j0,o7,t1,t4,ezr,q0,un,t2,q7,q2,j4,q6,bzero,q1]
         ·linarith only[g1,erz,t4,o7,t1,t8,ezr,q0,o9,t2,q7,q2,t0,q6,bzero,q1]
        ·linarith only[j6,j0,o7,q5,t1,erz,t4,q0,ut,t2,q7,q2,t0,q6,bzero,q1]
        ·rcases alignedPay with j4|j4
         ·linarith only[j0,t4,o7,erz,t1,ezr,j6,q0,un,t2,q7,q2,j4,q6,bzero,q1]
         ·linarith only[j4,t4,q5,t0,t1,erz,t8,q0,ut,t2,q7,q2,o7,q6,bzero,q1]
        ·rcases alignedPay with j4|j4
         ·linarith only[j0,t4,o7,erz,t1,ezr,j6,q0,un,t2,q7,q2,j4,q6,bzero,q1]
         ·linarith only[j4,t4,q5,erz,t1,t8,t0,q0,ut,t2,q7,q2,o7,q6,bzero,q1]
       ·linarith only[q3,ez,q5,t1,re,o8,q0,ut,j6,t2,q7,q2,t8,j9,bzero,q1]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
       have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩|⟨q8,q6,j9⟩
       ·rcases h.zero67 with j0|j0|j0|⟨j0,f4⟩|j0|j0|j0
        ·exfalso;linarith only[j0,q0]
        ·exfalso;linarith only[j0,j1]
        ·linarith only[j6,t3,q5,ezr,t1,vr,j0,un,q0,t2,q7,q2,q9,q6,bzero,q1]
        ·linarith only[j6,f4,vr,ez,t1,t3,o7,uv,q0,t2,q7,q2,q9,q6,bzero,q1]
        ·linarith only[j6,j0,ez,vr,t1,t3,t0,uv,q0,t2,q7,q2,q9,q6,bzero,q1]
        ·linarith only[j0,vr,ez,t0,t1,t3,j6,uv,q0,t2,q7,q2,q9,q6,bzero,q1]
        ·linarith only[j0,vr,ez,t0,t1,t3,j6,uv,q0,t2,q7,q2,q9,q6,bzero,q1]
       ·linarith only[q3,ez,t3,t1,vr,t0,uv,q0,j6,t2,q7,q2,q9,j9,bzero,q1]
     ·rcases h.vCases with q5|⟨q5,q9,f3,g2,g8,g9⟩
      ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩|⟨q8,q6,j9⟩
       ·rcases h.alignedZero73 q0 j1 with ⟨j0,alignedPay⟩|⟨⟨j0,f4⟩,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩
        ·rcases alignedPay with j4|j4
         ·linarith only[j6,q0,ezr,hz.hw,t1,j4,j0,t4,o7,t2,q7,q2,erz,q6,bzero,q1]
         ·linarith only[t8,j4,ez,o9,o7,t1,t4,q0,ut,t2,q7,q2,erz,q6,bzero,q1]
        ·rcases alignedPay with j4|⟨j4,g1⟩
         ·linarith only[j6,f4,t4,o7,t1,ezr,erz,q0,un,t2,q7,q2,j4,q6,bzero,q1]
         ·linarith only[g1,o7,t4,t8,t1,ezr,erz,q0,o9,t2,q7,q2,t0,q6,bzero,q1]
        ·linarith only[j6,j0,o7,q5,t1,erz,t4,q0,ut,t2,q7,q2,t0,q6,bzero,q1]
        ·rcases alignedPay with j4|j4
         ·linarith only[j0,erz,o7,t4,t1,ezr,j6,q0,un,t2,q7,q2,j4,q6,bzero,q1]
         ·linarith only[j4,t4,o7,q5,t1,erz,t8,q0,ut,t2,q7,q2,t0,q6,bzero,q1]
        ·rcases alignedPay with j4|j4
         ·linarith only[j0,erz,o7,t4,t1,ezr,j6,q0,un,t2,q7,q2,j4,q6,bzero,q1]
         ·linarith only[j4,t4,t0,q5,t1,erz,t8,q0,ut,t2,q7,q2,o7,q6,bzero,q1]
       ·linarith only[q3,ez,q5,t1,re,o8,q0,ut,j6,t2,q7,q2,t8,j9,bzero,q1]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
       have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩|⟨q8,q6,j9⟩
       ·linarith only[j6,q3,ez,t3,t1,vr,t0,uv,q0,t2,q7,q2,q9,q6,bzero,q1]
       ·linarith only[q3,ez,t3,t1,vr,t0,uv,q0,j6,t2,q7,q2,q9,j9,bzero,q1]
    ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨q0,j1⟩|⟨q0,j1,f1⟩
     ·linarith only[t4,o9,az,h.q.ha,t1,erz,t0,bone,q3,t2,q7,j3,ezr,j1,bzero,q1]
     ·linarith only[t4,o9,az,h.q.ha,t1,erz,t0,bone,q3,t2,q7,j3,ezr,f1,bzero,q1]
  ·rcases h.noGPay with q3|⟨q3,j2⟩|q3
   ·exfalso;linarith only[h.so,hz.hw,o7,az,q3,h.b0,o9,t0,q1]
   ·rcases h.cash67 with q4|⟨q4,q2⟩
    ·exfalso;linarith only[q3,q4]
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,j1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩
      ·linarith only[j2,hz.hw,t4,az,q3,t1,bone,erz,q2,o7,av,t2,q7,j1,q9,q1]
   ·rcases h.zeros60 with ⟨q4,q2⟩|⟨q4,q2⟩|⟨q4,q2,j3,j5⟩|⟨q4,q2,j3,j5⟩|⟨q4,q2,j3,j5⟩|⟨q4,q2,j3,j5⟩|⟨q4,q2,j3,j5⟩
    ·rcases h.cash67 with q0|⟨q0,j1⟩
     ·exfalso;linarith only[q4,q0]
     ·have mixZ:=pickZero73_2 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩
       ·linarith only[q2,hz.hw,bone,az,av,t1,j1,erz,q4,t4,t2,q7,q9,o7,q6,q1]
    ·rcases h.vCases with q0|⟨q0,j1,f1,j6,g3,g4⟩
     ·have mixZ:=pickZero73_2 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩
       ·linarith only[q3,t8,ez,re,o8,t1,q2,q4,ut,t2,q7,q9,q0,q6,bzero,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_2 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩
       ·linarith only[q3,t3,ez,vr,t0,t1,q2,uv,q4,t2,q7,q9,j1,q6,bzero,q1]
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,j1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩
      ·linarith only[j5,erz,o7,t0,t1,hz.hw,t8,q4,ut,t2,q7,j1,t4,q9,bzero,q1]
    ·rcases h.vCases with q0|⟨q0,j1,f1,j6,g3,g4⟩
     ·have mixZ:=pickZero73_2 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩
       ·linarith only[j5,re,t3,erz,t1,q0,o8,q4,ut,t2,q7,q9,t8,q6,bzero,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_2 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩
       ·linarith only[j5,vr,ez,erz,t1,t3,t0,uv,q4,t2,q7,q9,j1,q6,bzero,q1]
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,j1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩
      ·linarith only[j5,t0,ezr,erz,t1,j3,q4,ut,t2,q7,j1,o9,q9,bzero,q1]
    ·rcases h.vCases with q0|⟨q0,j1,f1,j6,g3,g4⟩
     ·have mixZ:=pickZero73_2 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩
       ·linarith only[j5,q3,ez,q0,t1,re,o8,q4,ut,t2,q7,q9,t8,q6,bzero,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_2 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩
       ·linarith only[j5,q3,ez,t3,t1,vr,t0,uv,q4,t2,q7,q9,j1,q6,bzero,q1]
    ·rcases h.vCases with q0|⟨q0,j1,f1,j6,g3,g4⟩
     ·have mixZ:=pickZero73_2 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩
       ·linarith only[j5,q3,ez,q0,t1,re,o8,q4,ut,t2,q7,q9,t8,q6,bzero,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_2 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q9⟩
      ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩
       ·linarith only[j5,q3,ez,t3,t1,vr,t0,uv,q4,t2,q7,q9,j1,q6,bzero,q1]
  ·rcases h.noGPay with q3|⟨q3,j2⟩|q3
   ·exfalso;linarith only[h.so,hz.hw,o7,az,q3,h.b0,o9,t0,q1]
   ·rcases h.cash67 with q4|⟨q4,q2⟩
    ·exfalso;linarith only[q3,q4]
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,j1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩
      ·linarith only[j2,hz.hw,t4,az,q3,t1,bone,q2,o7,av,t2,q7,j1,q9,erz,q1]
   ·rcases h.zeros60 with ⟨q4,q2⟩|⟨q4,q2⟩|⟨q4,q2,j3,j5⟩|⟨q4,q2,j3,j5⟩|⟨q4,q2,j3,j5⟩|⟨q4,q2,j3,j5⟩|⟨q4,q2,j3,j5⟩
    ·rcases h.cash67 with q0|⟨q0,j1⟩
     ·exfalso;linarith only[q4,q0]
     ·have mixZ:=pickZero73_3 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩
       ·linarith only[q2,hz.hw,q4,az,o7,t1,j1,erz,t4,av,t2,q7,q9,bone,q6,q1]
    ·rcases h.vCases with q0|⟨q0,j1,f1,j6,g3,g4⟩
     ·have mixZ:=pickZero73_3 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩
       ·linarith only[q3,t8,ez,re,o8,t1,q2,q4,ut,t2,q7,q9,q0,q6,bzero,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_3 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩
       ·linarith only[q3,t3,ez,vr,t0,t1,q2,uv,q4,t2,q7,q9,j1,q6,bzero,q1]
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,j1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩
      ·linarith only[j5,erz,o7,t0,t1,hz.hw,t8,q4,ut,t2,q7,j1,t4,q9,bzero,q1]
    ·rcases h.vCases with q0|⟨q0,j1,f1,j6,g3,g4⟩
     ·have mixZ:=pickZero73_3 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩
       ·linarith only[j5,re,t3,erz,t1,q0,o8,q4,ut,t2,q7,q9,t8,q6,bzero,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_3 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩
       ·linarith only[j5,vr,ez,erz,t1,t3,t0,uv,q4,t2,q7,q9,j1,q6,bzero,q1]
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,j1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q5,q9⟩
      ·linarith only[j5,t0,ezr,erz,t1,j3,q4,ut,t2,q7,j1,o9,q9,bzero,q1]
    ·rcases h.vCases with q0|⟨q0,j1,f1,j6,g3,g4⟩
     ·have mixZ:=pickZero73_3 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩
       ·linarith only[j5,q3,ez,q0,t1,re,o8,q4,ut,t2,q7,q9,t8,q6,bzero,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_3 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩
       ·linarith only[j5,q3,ez,t3,t1,vr,t0,uv,q4,t2,q7,q9,j1,q6,bzero,q1]
    ·rcases h.vCases with q0|⟨q0,j1,f1,j6,g3,g4⟩
     ·have mixZ:=pickZero73_3 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩
       ·linarith only[j5,q3,ez,q0,t1,re,o8,q4,ut,t2,q7,q9,t8,q6,bzero,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have mixZ:=pickZero73_3 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q9⟩
      ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨q8,q6⟩
       ·linarith only[j5,q3,ez,t3,t1,vr,t0,uv,q4,t2,q7,q9,j1,q6,bzero,q1]
  ·have mixZ:=pickZero73_4 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,j2,f0⟩|⟨q3,j2,f0⟩|⟨q3,j2⟩
   ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q4,q2,j3⟩|⟨q4,q2,j3⟩|⟨q4,q2⟩
    ·linarith only[ez,kwz,t1,t3,kz,o6,uv,bone,t2,q7,f0,uk,j3,bzero,q1]
    ·linarith only[ez,kwz,t1,t3,kz,o6,uv,bone,t2,q7,f0,uk,j3,bzero,q1]
    ·exfalso;linarith only[q3,q4]
   ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q4,q2,j3⟩|⟨q4,q2,j3⟩|⟨q4,q2⟩
    ·linarith only[ez,kwz,t1,t3,kz,o6,uv,bone,t2,q7,f0,uk,j3,bzero,q1]
    ·linarith only[ez,kwz,t1,t3,kz,o6,uv,bone,t2,q7,f0,uk,j3,bzero,q1]
    ·exfalso;linarith only[q3,q4]
   ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q4,q2,j3⟩|⟨q4,q2,j3⟩|⟨q4,q2⟩
    ·exfalso;linarith only[q4,q3]
    ·exfalso;linarith only[q4,q3]
    ·linarith only[ez,kwz,t1,t3,kz,o6,uv,bone,t2,q7,j2,uk,q2,bzero,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.floor;have o6:=h.pay.pos;have o7:=h.q.he.1;have t1:=h.q.hc;have t2:=h.q.hL;have t3:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,g6⟩|⟨q1,q7,g6⟩|⟨q1,q7⟩
  ·rcases hf with q3|q3
   ·rcases costs53 mix hp with ⟨q4,q2⟩|⟨q4,q2,j3⟩|⟨q4,q2,j3⟩|⟨q4,q2⟩
    ·linarith only[t3,q3,ie,h.q.he.2,t1,uk,o6,bone,t2,q7,q2,uv,jetCost,bzero,hg]
    ·linarith only[h.so,q4,ie,t3,t1,h.b0,q3,o6,uv,bone,t2,q7,j3,o7,jetCost,bzero,hg]
    ·exfalso;linarith only[q1,q4]
    ·exfalso;linarith only[q1,q4]
   ·rcases costs53 mix hp with ⟨q4,q2⟩|⟨q4,q2,j3⟩|⟨q4,q2,j3⟩|⟨q4,q2⟩
    ·linarith only[q1,q3,ie,h.so,t3,t1,h.b0,o7,av,o6,bone,un,t2,q7,q2,jetCost,bzero,hg]
    ·linarith only[h.so,q1,ie,o7,t3,t1,h.b0,av,q3,o6,bone,un,t2,q7,j3,jetCost,bzero,hg]
    ·exfalso;linarith only[q1,q4]
    ·exfalso;linarith only[q1,q4]
  ·rcases hf with q3|q3
   ·rcases costs53 mix hp with ⟨q4,q2⟩|⟨q4,q2,j3⟩|⟨q4,q2,j3⟩|⟨q4,q2⟩
    ·exfalso;linarith only[q1,q4]
    ·linarith only[h.so,q1,t3,t1,h.b0,ie,q3,o6,uv,bone,t2,q7,j3,o7,jetCost,bzero,hg]
    ·exfalso;linarith only[q1,q4]
    ·exfalso;linarith only[q1,q4]
   ·rcases costs53 mix hp with ⟨q4,q2⟩|⟨q4,q2,j3⟩|⟨q4,q2,j3⟩|⟨q4,q2⟩
    ·exfalso;linarith only[q1,q4]
    ·linarith only[h.so,q1,ie,o7,t3,t1,h.b0,av,q3,o6,bone,un,t2,q7,j3,jetCost,bzero,hg]
    ·exfalso;linarith only[q1,q4]
    ·exfalso;linarith only[q1,q4]
  ·rcases id hp with q3|⟨q3,j2⟩|q3
   ·exfalso;linarith only[q3,q1]
   ·rcases costs53 mix hp with ⟨q4,q2⟩|⟨q4,q2,j3⟩|⟨q4,q2,j3⟩|⟨q4,q2⟩
    ·exfalso;linarith only[q4,q1]
    ·exfalso;linarith only[q2,q1]
    ·linarith only[o6,h.so,ie,her,t1,h.b0,o7,cm,t3,bone,j2,g6,j3,um,jetCost,bzero,q1]
    ·exfalso;linarith only[q3,q4]
   ·rcases costs53 mix hp with ⟨q4,q2⟩|⟨q4,q2,j3⟩|⟨q4,q2,j3⟩|⟨q4,q2⟩
    ·exfalso;linarith only[q4,q3]
    ·exfalso;linarith only[q2,q3]
    ·exfalso;linarith only[q4,q3]
    ·linarith only[hw,o5,ie,her,t1,uv,cm,t3,av,bone,t2,g6,q2,um,jetCost,bzero,q3]
  ·rcases costs53 mix hp with ⟨q3,j2⟩|⟨q3,j2,f0⟩|⟨q3,j2,f0⟩|⟨q3,j2⟩
   ·exfalso;linarith only[q3,q1]
   ·exfalso;linarith only[j2,q1]
   ·exfalso;linarith only[q3,q1]
   ·linarith only[hw,o5,ie,uv,her,t1,bone,cm,av,t3,t2,g6,j2,um,jetCost,bzero,q1]
  ·rcases costs53 mix hp with ⟨q3,j2⟩|⟨q3,j2,f0⟩|⟨q3,j2,f0⟩|⟨q3,j2⟩
   ·exfalso;linarith only[q3,q1]
   ·exfalso;linarith only[j2,q1]
   ·exfalso;linarith only[q3,q1]
   ·linarith only[hw,o5,ie,uv,her,t1,av,cm,t3,bone,t2,q7,j2,um,jetCost,bzero,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o6:=h.pay.pos;have o7:=h.q.he.1;have t1:=h.q.hc;have t3:=h.q.hi;have t4:=h.q.hr;have t5:=h.q.ha;have w1:=h.b0;have w3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=t4;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j7|j7
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j7 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q3|q3
    ·have q4:=q3
     have q0:=q3
     obtain ⟨q5,q9⟩:=mixCell
     obtain ⟨q8,q6⟩:=jetCell
     linarith only[hk,o7,w3,t5,q3,t1,w1,ie,t3,o6,av,bone,wax0,wax1,q9,lmu,q6,bzero,hg]
    ·rcases nearDiv53 nuq with q4|⟨q4,q2⟩
     ·have q0:=q3
      have q5:=q3
      obtain ⟨q8,q6⟩:=mixCell
      obtain ⟨j0,f4⟩:=jetCell
      linarith only[w3,hk,t3,q3,t1,w1,ie,o6,uv,bone,wax0,wax1,q6,lmu,o7,f4,bzero,hg]
     ·have q0:=q3
      have q5:=q3
      obtain ⟨q8,q6⟩:=mixCell
      obtain ⟨j0,f4⟩:=jetCell
      exfalso;linarith only[j0,q2,hg]
   ·rcases nu with q3|q3
    ·have q4:=q3
     have q0:=q3
     obtain ⟨q5,q9,f3,g2⟩:=mixCell
     obtain ⟨q8,q6,j9,f5⟩:=jetCell
     linarith only[hk,o7,w3,t5,t1,w1,ie,t3,o6,av,bone,wax3,wax0,hg,g2,q0,f5,bzero,wax1]
    ·rcases nearDiv53 nuq with q4|⟨q4,q2⟩
     ·have q0:=q3
      have q5:=q3
      obtain ⟨q8,q6,j9,f5⟩:=mixCell
      obtain ⟨j0,f4,f8,f6⟩:=jetCell
      linarith only[w3,hk,t3,t1,w1,ie,o6,uv,bone,wax3,wax0,hg,f5,q5,o7,f6,bzero,wax1]
     ·have q0:=q3
      have q5:=q3
      obtain ⟨q8,q6,j9,f5⟩:=mixCell
      obtain ⟨j0,f4,f8,f6⟩:=jetCell
      exfalso;linarith only[q2,j0,hg]
   ·rcases nu with q3|q3
    ·have q4:=q3
     have q0:=q3
     obtain ⟨q5,q9,f3,g2⟩:=mixCell
     obtain ⟨q8,q6,j9,f5⟩:=jetCell
     linarith only[hk,o7,w3,t5,wax0,t1,w1,ie,t3,o6,av,bone,hg,q3,g2,lmu,f5,bzero,wax3]
    ·rcases nearDiv53 nuq with q4|⟨q4,q2⟩
     ·have q0:=q3
      have q5:=q3
      obtain ⟨q8,q6,j9,f5⟩:=mixCell
      obtain ⟨j0,f4,f8,f6⟩:=jetCell
      linarith only[w3,hk,t3,wax0,t1,w1,ie,o6,uv,bone,hg,q3,f5,lmu,o7,f6,bzero,wax3]
     ·have q0:=q3
      have q5:=q3
      obtain ⟨q8,q6,j9,f5⟩:=mixCell
      obtain ⟨j0,f4,f8,f6⟩:=jetCell
      exfalso;linarith only[q2,hg,j0]
   ·rcases nu with q3|q3
    ·have q4:=q3
     have q0:=q3
     obtain ⟨q5,q9,f3⟩:=mixCell
     obtain ⟨q8,q6,j9⟩:=jetCell
     linarith only[hk,re,w3,uk,q3,t1,w1,ie,t3,o6,av,bone,j9,cm,f3,lmu,t4,bzero,wax2]
    ·have q4:=q3
     have q0:=q3
     obtain ⟨q5,q9,f3⟩:=mixCell
     obtain ⟨q8,q6,j9⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with j0|j0
     ·rcases h.vCases with j4|⟨j4,g1,y0,o0,o1,o2⟩
      ·linarith only[h.q.hK,hk,o7,j4,t1,t3,o6,j0,j9,cm,f3,wax0,ur,bzero,wax2]
      ·have vr:=hv j4
       linarith only[w3,hk,uv,t1,w1,t3,ie,o6,j4,j0,j9,cm,f3,wax0,rv,bzero,wax2]
     ·linarith only[h.q.hK,hk,o7,j0,t3,t1,un,ie,o6,bone,j9,cm,f3,wax0,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q3|q3
   ·rcases nu2 with q4|q4
    ·rcases nu with q0|q0
     ·linarith only[hk,o7,w3,t5,q3,t3,w1,ie,cm,o6,av,bone,y2,t4,y,lmu3,q0,y3,q4,bzero,j7]
     ·linarith only[cm,hk,q0,t5,q3,w3,w1,o7,ie,t3,bone,y,o6,t4,lmu3,y2,av,y3,q4,bzero,j7]
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,q4,t5,q3,w3,w1,o7,ie,t3,bone,y2,o6,lmu3,t4,y,av,y3,q0,bzero,j7]
     ·linarith only[cm,hk,q4,uk,q3,w3,w1,re,ie,t3,bone,y2,o6,t4,y,q0,av,y3,lmu3,bzero,j7]
   ·rcases nearDiv53 nuq3 with q4|⟨q4,q2⟩
    ·rcases nu2 with q0|q0
     ·rcases nu with q5|q5
      ·linarith only[cm,hk,q3,t5,q0,w3,w1,o7,ie,t3,bone,q4,o6,lmu2,y,y2,q5,av,y3,bzero,j7]
      ·linarith only[cm,hk,q3,t5,q0,w3,w1,o7,ie,t3,bone,y,o6,q4,lmu2,y2,av,y3,q5,bzero,j7]
     ·rcases nu with q5|q5
      ·linarith only[cm,hk,q3,t5,q5,w3,w1,o7,ie,t3,bone,y2,o6,lmu,q4,y,av,y3,q0,bzero,j7]
      ·linarith only[w3,hk,t3,q3,ie,w1,cm,o6,uv,bone,y2,q4,y,lmu3,q5,o7,y3,q0,bzero,j7]
    ·rcases nu2 with q0|q0
     ·rcases nu with q5|q5
      ·linarith only[t4,o7,lmu2,t5,q0,t3,w1,ie,cm,o6,av,bone,w3,y,y2,q5,y3,hk,bzero,j7]
      ·linarith only[cm,t4,q5,t5,q0,w3,w1,o7,lmu2,t3,bone,ie,o6,y,y2,av,y3,hk,bzero,j7]
     ·rcases nu with q5|q5
      ·linarith only[cm,t4,q0,t5,q5,w3,w1,o7,lmu,t3,bone,ie,o6,y,y2,av,y3,hk,bzero,j7]
      ·linarith only[w3,q4,t3,ie,w1,o7,cm,o6,ur,bone,hk,y2,rv,y,q5,y3,q0,bzero,j7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o6:=h.pay.pos;have o7:=h.q.he.1;have o8:=h.q.he.2;have o9:=h.q.hv.1;have t0:=h.q.hv.2;have t1:=h.q.hc;have t2:=h.q.hL;have t3:=h.q.hi;have t5:=h.q.ha;have w1:=h.b0;have w3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j7|⟨j7,g7⟩|⟨j7,g7⟩|⟨j7,g7⟩
  ·have oneAll:=mainBands73 (by decide) (one j7) (mainY j7) (mainJ j7)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,w1,t0,o9,w3,t5,wax0,hg]
   ·exfalso;linarith only[o9,t5,t0,wax0,w1,hw,w3,high.eq,hg]
   ·obtain ⟨q3,j2,f0⟩:=mixCell
    obtain ⟨q4,q2,j3⟩:=jetCell
    linarith only[hw,o9,bone,av,ie,w3,t1,w1,t5,hg,high.eq,o6,wax1,wax2,f0,j3,bzero,wax0]
   ·obtain ⟨q3,j2⟩:=mixCell
    obtain ⟨q4,q2⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (57) with q5|q5
     ·linarith only[q5,high.eq,ie,w1,w3,t1,t5,av,hg,o6,o9,q0,t2,wax1,j2,q2,bzero,wax0]
     ·rcases h.uCases with q8|⟨q8,q6,j9,f5,g5⟩
      ·rcases h.highCash64 high with ⟨j0,f4⟩|j0|⟨j0,f4,f8,f6⟩|⟨j0,f4,f8,f6⟩
       ·exfalso;linarith only[j0,q8,q0]
       ·linarith only[q5,high.eq,t3,j0,j7,wax0,o6,ie,q0,o7,t2,wax1,j2,q8,q2,bzero,cm]
       ·linarith only[wax0,f4,w3,ie,t1,w1,high.eq,hg,o6,q8,q0,t2,wax1,j2,o7,q2,bzero,t3]
       ·exfalso;linarith only[t0,high.eq,w3,o8,hw,w1,f8,hg,o9,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (58) with j0|j0
       ·linarith only[hg,high.eq,j0,j9,uv,t1,w1,wax0,w3,ie,o9,q0,t2,wax1,j2,o6,q2,bzero]
       ·linarith only[j0,cm,w3,o7,t1,w1,wax0,uv,t3,q6,q0,t2,wax1,j2,o6,q2,bzero]
    ·rcases splitGap53 h.q.hp (by decide) (57) with q5|q5
     ·linarith only[q0,high.eq,bone,w1,w3,t1,t5,un,hg,o6,ie,q5,t2,wax1,j2,q2,av,wax0]
     ·rcases step53 k (70) with q8|q8
      ·linarith only[q5,bone,ie,w3,q8,t1,q0,o9,un,o6,t2,wax1,j2,w1,q2,cm,wax0]
      ·rcases h.vCases with j0|⟨j0,f4,f8,f6,y1,y5⟩
       ·linarith only[q0,q5,t3,wax0,t1,j0,o6,bone,un,o7,t2,wax1,j2,q8,q2,cm]
       ·exfalso;linarith only[q0,y1,un]
   ·obtain ⟨q3,j2,f0,j8⟩:=mixCell
    obtain ⟨q4,q2,j3,j5⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (102) with q5|q5
     ·rcases splitGap53 h.q.hp (by decide) (50) with q8|q8
      ·exfalso;linarith only[w1,high.eq,t0,o9,t5,w3,q8,hg,o8,wax0]
      ·exfalso;linarith only[q5,q8,high.eq,w1,t5,o9,w3,hg,ie,wax0]
     ·rcases h.uCases with q8|⟨q8,q6,j9,f5,g5⟩
      ·rcases h.vCases with j0|⟨j0,f4,f8,f6,y1,y5⟩
       ·rcases splitGap53 h.q.hp (by decide) (51) with j4|j4
        ·linarith only[t3,o6,w3,q8,cm,t1,w1,j0,j4,q5,q0,wax1,wax3,j8,j5,bzero,wax0]
        ·rcases step53 k (77) with f2|f2
         ·linarith only[w1,o6,q8,f2,t1,w3,ie,cm,j4,q0,wax1,wax3,j8,o9,j5,bzero,wax0]
         ·linarith only[cm,j4,o6,q8,t3,t1,j0,o7,q0,wax1,wax3,j8,f2,j5,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (51) with j4|j4
        ·exfalso;linarith only[o8,f4,j4,f6,hg,high.eq,wax0]
        ·linarith only[high.eq,h.pay.floor,j4,uv,t3,j7,j0,ie,cm,q0,wax1,wax3,j8,f4,j5,bzero,wax0]
      ·rcases step53 k (77) with j0|j0
       ·rcases step53 e (0) with j4|j4
        ·exfalso;linarith only[w3,o9,hg,j0,j4,w1,j9,high.eq,ie,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (51) with f2|f2
         ·exfalso;linarith only[w3,f2,o9,o8,hg,w1,j9,high.eq,t0,wax0]
         ·linarith only[w3,cm,j4,o9,j0,o6,t1,w1,f2,uv,q0,wax1,wax3,j8,j5,bzero,wax0]
       ·rcases h.fix with j4|⟨j4,g1,y0⟩
        ·exfalso;linarith only[q6,j4]
        ·rcases step53 r (104) with f2|f2
         ·exfalso;linarith only[j9,f2,high.eq,j0,hg,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (52) with y4|y4
          ·linarith only[y0,f2,j0,high.eq,t3,cm,t1,y4,g1,uv,wax0,wax1,wax3,j8,bone,j5,q0]
          ·linarith only[y0,t3,high.eq,y4,ie,t1,o7,cm,uv,bone,wax1,wax3,j8,j0,j5,q0,wax0]
    ·rcases step53 r (102) with q5|q5
     ·rcases splitGap53 h.q.hp (by decide) (50) with q8|q8
      ·exfalso;linarith only[w1,high.eq,t0,t5,w3,hg,o8,q8,o9,wax0]
      ·exfalso;linarith only[q5,q8,high.eq,w1,t5,o9,hg,ie,w3,wax0]
     ·rcases h.vCases with q8|⟨q8,q6,j9,f5,g5,y6⟩
      ·rcases splitGap53 h.q.hp (by decide) (51) with j0|j0
       ·linarith only[t3,o6,un,w3,bone,t1,w1,q8,j0,q0,q5,wax1,wax3,j8,j5,cm,wax0]
       ·rcases step53 k (77) with j4|j4
        ·linarith only[w1,o6,un,j4,t1,w3,ie,bone,q0,j0,wax1,wax3,j8,o9,j5,cm,wax0]
        ·linarith only[cm,j0,o6,un,t3,t1,q8,bone,q0,o7,wax1,wax3,j8,j4,j5,wax0]
      ·exfalso;linarith only[un,q0,g5]
   ·obtain ⟨q3,j2,f0⟩:=mixCell
    obtain ⟨q4,q2,j3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (89) with q5|q5
     ·linarith only[o9,w3,q5,t5,high.eq,t1,w1,o6,hg,ie,av,q0,t2,wax2,f0,j3,bzero,wax0]
     ·rcases h.uCases with q8|⟨q8,q6,j9,f5,g5⟩
      ·rcases h.vCases with j0|⟨j0,f4,f8,f6,y1,y5⟩
       ·rcases step53 k (83) with j4|j4
        ·linarith only[ie,o6,o9,j4,t1,w1,cm,q5,w3,q8,q0,t2,wax2,f0,j3,bzero,wax0]
        ·linarith only[o7,t3,q5,q8,t1,j0,cm,o6,j4,q0,t2,wax2,f0,j3,bzero,wax0]
       ·linarith only[ie,high.eq,t3,w3,f4,o6,t1,j0,w1,hg,q8,q0,t2,wax2,f0,j3,bzero,wax0]
      ·rcases step53 r (91) with j0|j0
       ·linarith only[high.eq,w3,j9,o9,t1,j0,ie,hg,w1,um,q0,t2,wax2,f0,o6,j3,bzero,wax0]
       ·linarith only[j0,q6,w3,uv,t1,cm,t3,o7,w1,q0,t2,wax2,f0,o6,j3,bzero,wax0]
    ·rcases step53 r (89) with q5|q5
     ·linarith only[o9,w3,bone,t5,high.eq,t1,w1,o6,hg,q0,un,ie,t2,wax2,f0,j3,q5,wax0]
     ·rcases h.vCases with q8|⟨q8,q6,j9,f5,g5,y6⟩
      ·rcases step53 k (83) with j0|j0
       ·linarith only[ie,q0,bone,j0,t1,w1,cm,q5,w3,un,o6,t2,wax2,f0,j3,o9,wax0]
       ·linarith only[bone,t3,q5,j0,t1,q8,cm,q0,un,o6,t2,wax2,f0,j3,o7,wax0]
      ·exfalso;linarith only[q0,un,g5]
   ·rcases h.mains60 high with ⟨q3,j2⟩|⟨q3,j2,f0,j8⟩|⟨q3,j2,f0,j8⟩|⟨q3,j2,f0,j8,f7⟩|⟨q3,j2,f0,j8,f7⟩
    ·rcases h.cash67 with q4|⟨q4,q2⟩
     ·exfalso;linarith only[q3,q4]
     ·obtain ⟨q0,j1,f1,_⟩:=mixCell
      obtain ⟨q5,q9,f3,_⟩:=jetCell
      linarith only[j2,cm,high.eq,ie,bone,j7,lm,q2,high.w2,o7,av,wax1,wax2,f1,f3,t3,wax0]
    ·obtain ⟨q4,q2,j3,_⟩:=mixCell
     obtain ⟨q0,j1,f1,_⟩:=jetCell
     rcases splitGap53 h.q.hp (by decide) (42) with q5|q5
     ·linarith only[j8,av,t0,j2,lm,t1,hg,o8,q3,un,wax1,wax2,j3,q5,f1,bzero,wax0]
     ·rcases h.vCases with q8|⟨q8,q6,j9,f5,g5,y6⟩
      ·rcases step53 p (399) with j0|j0
       ·linarith only[j8,high.eq,q8,j0,ie,j7,j2,cm,q3,ut,wax1,wax2,j3,q5,f1,bzero,wax0]
       ·linarith only[high.eq,o7,q8,q5,t1,cm,j0,t3,q3,ut,wax1,wax2,j3,j2,f1,bzero,wax0]
      ·linarith only[j8,high.eq,high.w2,q8,t3,j7,ie,cm,uv,q3,wax1,wax2,j3,q6,f1,bzero,wax0]
    ·rcases h.vCases with q4|⟨q4,q2,j3,j5,g0,y8⟩
     ·obtain ⟨q0,j1,f1,_⟩:=mixCell
      obtain ⟨q5,q9,f3,_⟩:=jetCell
      linarith only[j8,cm,t5,lm,j7,t3,j2,q4,q3,ut,wax1,wax2,f1,high.eq,f3,bzero,wax0]
     ·exfalso;linarith only[t3,f0,high.w2,o8,q4,q2]
    ·obtain ⟨q4,q2,j3,_⟩:=mixCell
     obtain ⟨q0,j1,f1,_⟩:=jetCell
     linarith only[j8,t3,cm,high.eq,lm,j2,j7,o7,q3,ut,wax1,wax2,j3,ie,f1,bzero,wax0]
    ·obtain ⟨q4,q2,j3,_⟩:=mixCell
     obtain ⟨q0,j1,f1,_⟩:=jetCell
     linarith only[j8,o7,t3,j2,high.eq,j7,cm,lm,q3,ut,wax1,wax2,j3,ie,f1,bzero,wax0]
   ·rcases se j7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,j2⟩|⟨q3,j2,f0,j8⟩|⟨q3,j2,f0,j8⟩|⟨q3,j2,f0,j8,f7⟩|⟨q3,j2,f0,j8,f7⟩
     ·rcases h.cash67 with q4|⟨q4,q2⟩
      ·exfalso;linarith only[q3,q4]
      ·obtain ⟨q0,j1⟩:=mixCell
       obtain ⟨q5,q9⟩:=jetCell
       linarith only[j2,cm,high.eq,ie,bone,j7,lm,q2,high.w2,o7,av,t2,y7,j1,q9,t3,wax0]
     ·obtain ⟨q4,q2⟩:=mixCell
      obtain ⟨q0,j1⟩:=jetCell
      linarith only[j8,high.eq,t3,j2,o7,j7,cm,ie,q3,ut,t2,y7,q2,high.w2,j1,bzero,wax0]
     ·rcases h.vCases with q4|⟨q4,q2,j3,j5,g0,y8⟩
      ·obtain ⟨q0,j1⟩:=mixCell
       obtain ⟨q5,q9⟩:=jetCell
       linarith only[j8,cm,t5,lm,j7,t3,j2,q4,q3,ut,t2,y7,j1,high.eq,q9,bzero,wax0]
      ·exfalso;linarith only[t3,f0,high.w2,o8,q4,q2]
     ·obtain ⟨q4,q2⟩:=mixCell
      obtain ⟨q0,j1⟩:=jetCell
      linarith only[j8,t3,o7,high.eq,lm,j7,j2,cm,q3,ut,t2,y7,q2,ie,j1,bzero,wax0]
     ·obtain ⟨q4,q2⟩:=mixCell
      obtain ⟨q0,j1⟩:=jetCell
      linarith only[j8,t3,cm,j2,o7,j7,high.eq,lm,q3,ut,t2,y7,q2,ie,j1,bzero,wax0]
    ·rcases h.mains60 high with ⟨q3,j2⟩|⟨q3,j2,f0,j8⟩|⟨q3,j2,f0,j8⟩|⟨q3,j2,f0,j8,f7⟩|⟨q3,j2,f0,j8,f7⟩
     ·rcases h.cash67 with q4|⟨q4,q2⟩
      ·exfalso;linarith only[q3,q4]
      ·obtain ⟨q0,j1⟩:=mixCell
       obtain ⟨q5,q9⟩:=jetCell
       linarith only[j2,cm,o7,ie,high.eq,j7,bone,q2,high.w2,lm,av,t2,wax1,j1,q9,t3,ge8]
     ·obtain ⟨q4,q2⟩:=mixCell
      obtain ⟨q0,j1⟩:=jetCell
      linarith only[j8,high.eq,ie,j2,o7,j7,cm,t3,high.w2,q3,ut,t2,wax1,q2,j1,bzero,ge8]
     ·rcases h.vCases with q4|⟨q4,q2,j3,j5,g0,y8⟩
      ·obtain ⟨q0,j1⟩:=mixCell
       obtain ⟨q5,q9⟩:=jetCell
       linarith only[j8,t3,cm,t5,j7,lm,j2,q4,q3,ut,t2,wax1,j1,high.eq,q9,bzero,ge8]
      ·exfalso;linarith only[high.w2,f0,t3,o8,q4,q2]
     ·obtain ⟨q4,q2⟩:=mixCell
      obtain ⟨q0,j1⟩:=jetCell
      linarith only[j8,lm,o7,high.eq,j2,j7,t3,cm,q3,ut,t2,wax1,q2,ie,j1,bzero,ge8]
     ·obtain ⟨q4,q2⟩:=mixCell
      obtain ⟨q0,j1⟩:=jetCell
      linarith only[j8,t3,cm,j2,o7,j7,high.eq,lm,q3,ut,t2,wax1,q2,ie,j1,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,o7,g7,high.w2,ie,w1,t3,w3,o6,bone,un,t2,y,y2,y3,bzero,j7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,g7,o7,high.w2,ie,high.eq,w1,t3,w3,o6,bone,un,t2,y,y2,y3,bzero,j7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,o7,high.w2,g7,ie,w1,t3,w3,o6,bone,un,t2,y,y2,y3,bzero,j7]

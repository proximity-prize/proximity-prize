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
private theorem geFarG32Psi73psizx169a0n0sb {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G32Psi73psizx169a0n0sb:JRulesB72 .z .psi 32 ⟨202275698848728067244357285105842840912,202275698848728067244357285105842840912,-228686512142865547133891578635909981008,44525439286942101202320439913048874798,141165284715180068715699561228915547602,-185690724002122169918020001141964422400,-1280815456417484348818949325672026546,0,30787766844133961968997397681132479230,282818720392537298220985601009799613008,5253659547366532648123828971219404160,-16000991156885705432976136761473057392,-118011557018359837932445474496175180885,0,14024990503384114922629177835971507905,0,1631115037671684551276843983765293283⟩ 3196929776501664572529801937743082318 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pos;have y4:=h.q.he.1;have y5:=h.q.he.2;have y6:=h.q.hv.1;have y8:=h.q.hv.2;have y9:=h.q.hc;have o0:=h.q.hL;have o1:=h.q.hi;have o2:=h.q.hr;have o6:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q3,f4,f6⟩|⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1,j0,j7⟩|⟨q8,q1,j0,j7,g0⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[q2,y6,re,erz,o1,y9,ezr,y1,q0,q3,f6,j7,bzero]
    ·linarith only[q2,re,erz,ezr,y9,o1,y1,bone,un,q3,f6,j7,q0]
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[q2,y6,re,erz,o1,y9,ezr,y1,q0,q3,f6,g0,bzero]
    ·linarith only[q2,re,erz,ezr,y9,o1,y1,bone,un,q0,q3,f6,g0]
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩|⟨q8,q1,j0⟩
   ·rcases h.fix with q0|⟨q0,j5,f1⟩
    ·rcases h.noGPay with q6|⟨q6,g3⟩|q6
     ·rcases h.zeros60 with ⟨q9,j1⟩|⟨q9,j1⟩|⟨q9,j1,j4,q7⟩|⟨q9,j1,j4,q7⟩|⟨q9,j1,j4,q7⟩|⟨q9,j1,j4,q7⟩|⟨q9,j1,j4,q7⟩
      ·exfalso;linarith only[q0,q9]
      ·linarith only[y6,h.so,o6,y8,y9,h.b0,j1,y1,q0,ut,o0,q3,q1,q6,bzero,q2]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j6⟩|q5|q5|q5
       ·exfalso;linarith only[q5,q0]
       ·exfalso;linarith only[q5,j1]
       ·linarith only[q7,ezr,y6,erz,y9,hz.hw,j4,q0,un,o0,q3,q1,q5,bzero,q2]
       ·linarith only[q5,erz,y8,y9,hz.hw,y4,o2,q0,ut,o0,q3,q1,o6,bzero,q2]
       ·linarith only[o6,y8,y6,y9,ezr,erz,j6,q0,o2,o0,q3,q1,y4,bzero,q2]
       ·linarith only[q5,y8,y6,ezr,erz,y9,y4,j4,q0,ut,o0,q3,q1,bzero,q2]
       ·linarith only[q5,y6,ezr,o6,y9,y4,erz,q0,o2,o0,q3,q1,y8,bzero,q2]
       ·linarith only[q5,y6,ezr,o6,y9,y4,erz,q0,o2,o0,q3,q1,y8,bzero,q2]
      ·rcases h.zero66 with q5|q5|q5|q5
       ·exfalso;linarith only[q5,q0]
       ·exfalso;linarith only[j1,q5]
       ·rcases h.alignedZero73 q9 j1 with ⟨q4,alignedPay⟩|⟨⟨q4,f0⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
        ·rcases alignedPay with j3|j3
         ·linarith only[q7,o2,y6,q6,y9,ezr,erz,q0,un,o0,q3,q1,j3,bzero,q2]
         ·linarith only[j3,hz.hw,o6,o2,ut,y9,y8,erz,q0,o0,q3,q1,y4,bzero,q2]
        ·rcases alignedPay with j3|⟨j3,f2⟩
         ·linarith only[q7,erz,y6,o2,y9,ezr,q6,q0,un,o0,q3,q1,j3,bzero,q2]
         ·linarith only[o6,f2,y8,re,y9,erz,y6,q0,ut,o0,q3,q1,o2,bzero,q2]
        ·linarith only[q7,q4,y6,o2,y9,erz,ezr,q0,ut,o0,q3,q1,y8,bzero,q2]
        ·rcases alignedPay with j3|j3
         ·linarith only[erz,o2,y6,q6,y9,ezr,q7,q0,un,o0,q3,q1,j3,bzero,q2]
         ·linarith only[j3,y4,y6,o2,y9,erz,o6,q0,ut,o0,q3,q1,y8,bzero,q2]
        ·rcases alignedPay with j3|j3
         ·linarith only[erz,y6,q7,o2,y9,ezr,q6,q0,un,o0,q3,q1,j3,bzero,q2]
         ·linarith only[j3,y4,o6,o2,y9,erz,y6,q0,ut,o0,q3,q1,y8,bzero,q2]
       ·linarith only[q7,q5,y6,q6,y9,ez,j4,ezr,q0,un,o0,q3,q1,bzero,q2]
      ·linarith only[q7,re,ez,y6,y9,erz,j4,q0,ut,o0,q3,q1,o2,bzero,q2]
      ·rcases h.alignedZero73 q9 j1 with ⟨q5,alignedPay⟩|⟨⟨q5,j6⟩,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩
       ·rcases alignedPay with q4|q4
        ·linarith only[q7,q5,y6,q4,y9,q0,ezr,q6,un,o0,q3,q1,o2,bzero,q2]
        ·linarith only[o6,q4,y4,y9,q0,o2,y6,ut,erz,o0,q3,q1,y8,bzero,q2]
       ·rcases alignedPay with q4|⟨q4,f0⟩
        ·linarith only[q7,q4,q6,q5,y6,y9,ezr,q0,un,o0,q3,q1,o2,bzero,q2]
        ·linarith only[erz,y8,o6,y4,y9,ezr,f0,q0,y6,o0,q3,q1,o2,bzero,q2]
       ·linarith only[q7,q5,y4,hz.hw,y9,ezr,y8,erz,q0,un,o0,q3,q1,bzero,q2]
       ·rcases alignedPay with q4|q4
        ·linarith only[q7,q5,y6,o2,y9,ezr,q6,q0,un,o0,q3,q1,q4,bzero,q2]
        ·linarith only[q4,hz.hw,y6,y8,y9,ezr,o6,erz,q0,un,o0,q3,q1,bzero,q2]
       ·rcases alignedPay with q4|q4
        ·linarith only[q7,q5,q0,un,y9,y6,q6,ezr,o2,o0,q3,q1,q4,bzero,q2]
        ·linarith only[q4,hz.hw,y8,y9,ezr,o6,erz,q0,un,o0,q3,q1,y6,bzero,q2]
      ·rcases h.alignedZero73 q9 j1 with ⟨q5,alignedPay⟩|⟨⟨q5,j6⟩,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩
       ·rcases alignedPay with q4|q4
        ·linarith only[q7,q5,y6,q4,y9,un,ezr,q6,q0,o0,q3,q1,o2,bzero,q2]
        ·linarith only[o6,q4,y4,y6,y9,q0,o2,erz,ut,o0,q3,q1,y8,bzero,q2]
       ·rcases alignedPay with q4|⟨q4,f0⟩
        ·linarith only[q7,j6,o2,re,y9,ezr,q6,q0,un,o0,q3,q1,q4,bzero,q2]
        ·linarith only[f0,o2,o6,y4,y9,ezr,y8,q0,y6,o0,q3,q1,erz,bzero,q2]
       ·linarith only[q7,q5,y4,y9,ezr,y8,erz,q0,un,o0,q3,q1,hz.hw,bzero,q2]
       ·rcases alignedPay with q4|q4
        ·linarith only[q7,q5,y6,o2,y9,ezr,q6,q0,un,o0,q3,q1,q4,bzero,q2]
        ·linarith only[o6,q4,y6,y9,ezr,y8,erz,q0,un,o0,q3,q1,hz.hw,bzero,q2]
       ·rcases alignedPay with q4|q4
        ·linarith only[q7,q5,y6,o2,y9,ezr,q6,q0,un,o0,q3,q1,q4,bzero,q2]
        ·linarith only[o6,q4,y6,y9,ezr,y8,erz,q0,un,o0,q3,q1,hz.hw,bzero,q2]
     ·exfalso;linarith only[q0,q6]
     ·rcases h.zeros60 with ⟨q9,j1⟩|⟨q9,j1⟩|⟨q9,j1,j4,q7⟩|⟨q9,j1,j4,q7⟩|⟨q9,j1,j4,q7⟩|⟨q9,j1,j4,q7⟩|⟨q9,j1,j4,q7⟩
      ·exfalso;linarith only[q0,q9]
      ·linarith only[q6,o6,ez,ezr,q0,y9,j1,y5,re,o0,q3,q1,o1,bzero,q2]
      ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j6⟩|q5|q5|q5
       ·exfalso;linarith only[q5,q0]
       ·exfalso;linarith only[j1,q5]
       ·linarith only[q7,ezr,y6,erz,y9,hz.hw,j4,q0,un,o0,q3,q1,q5,bzero,q2]
       ·linarith only[q5,erz,y8,y9,hz.hw,y4,o2,q0,ut,o0,q3,q1,o6,bzero,q2]
       ·linarith only[q5,un,erz,y9,ezr,o6,j6,q0,o2,o0,q3,q1,y4,bzero,q2]
       ·linarith only[q5,y8,y6,ezr,erz,y9,y4,j4,q0,ut,o0,q3,q1,bzero,q2]
       ·linarith only[q5,o2,q0,y9,y4,erz,y6,ezr,y8,o0,q3,q1,o6,bzero,q2]
       ·linarith only[q5,q0,o6,erz,y8,y9,y4,y6,o2,o0,q3,q1,ezr,bzero,q2]
      ·rcases h.neg hz with q5|⟨q5,j6⟩
       ·rcases h.zero66 with q4|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[j1,q4]
        ·rcases h.alignedZero73 q9 j1 with ⟨j3,alignedPay⟩|⟨⟨j3,f2⟩,alignedPay⟩|⟨j3,alignedPay⟩|⟨j3,alignedPay⟩|⟨j3,alignedPay⟩
         ·rcases alignedPay with j8|j8
          ·linarith only[q7,o2,y4,erz,y9,ezr,j3,q0,y6,o0,q3,q1,j8,bzero,q2]
          ·linarith only[j8,erz,o2,ez,y9,y4,y6,q0,ut,o0,q3,q1,o6,bzero,q2]
         ·rcases alignedPay with j8|⟨j8,g4⟩
          ·linarith only[q7,f2,y4,o2,y9,ezr,erz,q0,y6,o0,q3,q1,j8,bzero,q2]
          ·linarith only[o6,g4,erz,ez,y9,y4,o2,y6,q0,o0,q3,q1,ut,bzero,q2]
         ·linarith only[q7,j3,y4,erz,y9,y6,y8,ezr,q0,o0,q3,q1,o2,bzero,q2]
         ·rcases alignedPay with j8|j8
          ·linarith only[j3,o2,y4,erz,y9,ezr,q7,q0,y6,o0,q3,q1,j8,bzero,q2]
          ·linarith only[j8,erz,y4,y8,y9,ut,o6,y6,q0,o0,q3,q1,o2,bzero,q2]
         ·rcases alignedPay with j8|j8
          ·linarith only[j3,y4,q7,o2,y9,ezr,erz,q0,y6,o0,q3,q1,j8,bzero,q2]
          ·linarith only[j8,y4,o6,erz,y9,q0,y8,y6,ut,o0,q3,q1,o2,bzero,q2]
        ·rcases h.zero67 with j3|j3|j3|⟨j3,f2⟩|j3|j3|j3
         ·exfalso;linarith only[j3,q0]
         ·exfalso;linarith only[j3,j1]
         ·linarith only[q7,erz,y6,o2,y9,q4,j3,q0,ut,o0,q3,q1,y4,bzero,q2]
         ·linarith only[q7,f2,q4,ezr,o2,y9,y4,q0,y6,o0,q3,q1,erz,bzero,q2]
         ·linarith only[q7,j3,q4,y4,o2,y9,ezr,erz,q0,y6,o0,q3,q1,bzero,q2]
         ·linarith only[j3,q4,ezr,y6,y9,q7,y4,q0,re,o0,q3,q1,erz,bzero,q2]
         ·linarith only[j3,q4,o1,y4,j4,y9,q0,ezr,ut,o0,q3,q1,erz,bzero,q2]
       ·rcases h.zero67 with q4|q4|q4|⟨q4,f0⟩|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[q4,j1]
        ·linarith only[ezr,o2,y4,o1,un,y9,q5,q4,o6,q0,o0,q3,q1,bzero,q2]
        ·linarith only[ezr,f0,q5,y4,y9,o6,y6,o1,q0,un,o0,q3,q1,bzero,q2]
        ·linarith only[ezr,q4,y4,q5,y9,av,y6,o1,q0,un,o0,q3,q1,bzero,q2]
        ·linarith only[q4,q5,y6,y4,y9,o6,ezr,o1,q0,un,o0,q3,q1,bzero,q2]
        ·linarith only[q4,y4,ezr,q5,y9,o6,y6,o1,q0,un,o0,q3,q1,bzero,q2]
      ·linarith only[q7,re,ez,y6,y9,erz,j4,q0,ut,o0,q3,q1,o2,bzero,q2]
      ·rcases h.alignedZero73 q9 j1 with ⟨q5,alignedPay⟩|⟨⟨q5,j6⟩,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩
       ·rcases alignedPay with q4|q4
        ·linarith only[q7,hz.hw,ut,y4,y9,q5,o2,q0,erz,o0,q3,q1,q4,bzero,q2]
        ·linarith only[o6,q4,o2,y6,y4,y9,y8,erz,q0,ut,o0,q3,q1,bzero,q2]
       ·rcases alignedPay with q4|⟨q4,f0⟩
        ·linarith only[q4,j6,o2,q5,erz,y9,ezr,q0,y6,o0,q3,q1,y4,bzero,q2]
        ·linarith only[y8,f0,o6,o2,erz,y9,ezr,q0,y6,o0,q3,q1,y4,bzero,q2]
       ·linarith only[q7,q5,y4,hz.hw,y9,ezr,y8,erz,q0,un,o0,q3,q1,bzero,q2]
       ·rcases alignedPay with q4|q4
        ·linarith only[q7,q5,y4,o2,y9,ezr,erz,q0,y6,o0,q3,q1,q4,bzero,q2]
        ·linarith only[q4,hz.hw,y6,y8,y9,ezr,o6,erz,q0,un,o0,q3,q1,bzero,q2]
       ·rcases alignedPay with q4|q4
        ·linarith only[q7,q5,q0,ut,y9,y4,erz,ezr,o2,o0,q3,q1,q4,bzero,q2]
        ·linarith only[q4,hz.hw,y8,y9,ezr,o6,erz,q0,un,o0,q3,q1,y6,bzero,q2]
      ·rcases h.alignedZero73 q9 j1 with ⟨q5,alignedPay⟩|⟨⟨q5,j6⟩,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩
       ·rcases alignedPay with q4|q4
        ·linarith only[q7,hz.hw,ut,y4,y9,q5,o2,q0,erz,o0,q3,q1,q4,bzero,q2]
        ·linarith only[o6,q4,o2,y6,y4,y9,y8,erz,q0,ut,o0,q3,q1,bzero,q2]
       ·rcases alignedPay with q4|⟨q4,f0⟩
        ·linarith only[q7,j6,o2,y4,y9,ezr,erz,q0,y6,o0,q3,q1,q4,bzero,q2]
        ·linarith only[f0,o6,o2,y4,y9,ezr,erz,q0,y6,o0,q3,q1,y8,bzero,q2]
       ·linarith only[q7,q5,y4,y9,ezr,y8,erz,q0,un,o0,q3,q1,hz.hw,bzero,q2]
       ·rcases alignedPay with q4|q4
        ·linarith only[q7,q5,y4,o2,y9,ezr,erz,q0,y6,o0,q3,q1,q4,bzero,q2]
        ·linarith only[o6,q4,y6,y9,ezr,y8,erz,q0,un,o0,q3,q1,hz.hw,bzero,q2]
       ·rcases alignedPay with q4|q4
        ·linarith only[q7,q5,y4,o2,y9,ezr,erz,q0,y6,o0,q3,q1,q4,bzero,q2]
        ·linarith only[o6,q4,y6,y9,ezr,y8,erz,q0,un,o0,q3,q1,hz.hw,bzero,q2]
    ·linarith only[f1,hz.hw,re,y4,ez,y9,bone,ezr,q0,un,av,o0,q3,q1,q2]
   ·rcases h.fix with q0|⟨q0,j5,f1⟩
    ·rcases h.noGPay with q6|⟨q6,g3⟩|q6
     ·rcases h.zeros60 with ⟨q9,j1⟩|⟨q9,j1⟩|⟨q9,j1,j4,q7⟩|⟨q9,j1,j4,q7⟩|⟨q9,j1,j4,q7⟩|⟨q9,j1,j4,q7⟩|⟨q9,j1,j4,q7⟩
      ·exfalso;linarith only[q0,q9]
      ·linarith only[y6,h.so,o6,y8,y9,h.b0,j1,y1,q0,ut,o0,q3,j0,q6,bzero,q2]
      ·linarith only[erz,y6,y8,y9,hz.hw,o2,q0,ut,q7,o0,q3,j0,o6,bzero,q2]
      ·linarith only[q6,y6,y9,ezr,erz,ez,q0,un,q7,o0,q3,j0,o6,bzero,q2]
      ·linarith only[re,ez,y6,y9,erz,j4,q0,ut,q7,o0,q3,j0,o2,bzero,q2]
      ·linarith only[o6,ez,y6,q6,y9,q0,o2,y8,ut,q7,o0,q3,j0,bzero,q2]
      ·linarith only[ez,o6,y8,y9,q6,o2,q0,y6,q7,o0,q3,j0,ut,bzero,q2]
     ·exfalso;linarith only[q0,q6]
     ·rcases h.zeros60 with ⟨q9,j1⟩|⟨q9,j1⟩|⟨q9,j1,j4,q7⟩|⟨q9,j1,j4,q7⟩|⟨q9,j1,j4,q7⟩|⟨q9,j1,j4,q7⟩|⟨q9,j1,j4,q7⟩
      ·exfalso;linarith only[q0,q9]
      ·linarith only[o6,ez,ezr,q0,y9,j1,y5,re,q6,o0,q3,j0,o1,bzero,q2]
      ·linarith only[erz,y6,y8,y9,hz.hw,o2,q0,ut,q7,o0,q3,j0,o6,bzero,q2]
      ·linarith only[y5,y6,q6,y9,o1,q0,ezr,un,q7,o0,q3,j0,o6,bzero,q2]
      ·linarith only[re,ez,y6,y9,erz,j4,q0,ut,q7,o0,q3,j0,o2,bzero,q2]
      ·linarith only[q6,ez,y6,y9,ezr,erz,q0,re,q7,o0,q3,j0,o6,bzero,q2]
      ·linarith only[q6,ez,y6,y9,ezr,erz,q0,re,q7,o0,q3,j0,o6,bzero,q2]
    ·linarith only[hz.hw,re,y4,ez,y9,bone,ezr,q0,un,av,f1,o0,q3,j0,q2]
  ·have mixZ:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩
   ·rcases h.noGPay with q0|⟨q0,j5⟩|q0
    ·linarith only[y6,ez,az,hz.hw,y9,q0,y8,y1,um,bone,o0,q3,q1,bzero,q2]
    ·linarith only[j5,hz.hw,ez,az,o2,y9,y6,y8,bone,ezr,o0,q3,q1,q0,q2]
    ·linarith only[q0,o2,ez,az,hz.hw,y9,y6,y8,bone,o0,q3,q1,ezr,bzero,q2]
  ·have mixZ:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩
   ·linarith only[rb,hz.hw,ez,ezr,y9,y6,y8,um,bone,o0,q3,q1,bzero,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1,j0⟩|⟨q8,q1,j0⟩|⟨q8,q1⟩
   ·linarith only[y5,kwz,ez,y9,o1,uk,y1,bone,o0,q3,j0,uv,bzero,q2]
   ·linarith only[y5,kwz,ez,y9,o1,uk,y1,bone,o0,q3,j0,uv,bzero,q2]
   ·linarith only[ez,kwz,y9,o1,uk,y1,uv,bone,o0,q3,q1,y5,bzero,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y0:=h.pay.floor;have y1:=h.pay.pos;have y4:=h.q.he.1;have y6:=h.q.hv.1;have y9:=h.q.hc;have o0:=h.q.hL;have o1:=h.q.hi;have o9:=h.b0;have t0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3,f4⟩|⟨q2,q3,f4⟩|⟨q2,q3⟩
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j0⟩|⟨q8,q1,j0⟩|⟨q8,q1⟩
   ·rcases geFarG32Psi73psizx169a0n0sb more with q0|q0|q0
    ·rcases hf with q6|q6
     ·linarith only[t0,q0,ie,o1,y9,o9,q6,y1,uv,bone,o0,q3,q1,y4,bzero,hg]
     ·linarith only[t0,q2,y6,y4,o1,y9,o9,av,q6,y1,bone,un,o0,q3,q1,bzero,hg]
    ·linarith only[q2,q0,y6,t0,h.q.ha,y9,o9,y4,av,y1,bone,o1,o0,q3,q1,bzero,hg]
    ·linarith only[t0,q0,o1,y9,o9,ie,q2,y1,uv,bone,o0,q3,q1,y4,bzero,hg]
   ·rcases hf with q0|q0
    ·linarith only[t0,q8,ie,o1,y9,o9,q0,y1,uv,bone,o0,q3,j0,y4,bzero,hg]
    ·linarith only[t0,q2,y6,y4,o1,y9,o9,av,q0,y1,bone,un,o0,q3,j0,bzero,hg]
   ·exfalso;linarith only[q2,q8]
   ·exfalso;linarith only[q2,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j0⟩|⟨q8,q1,j0⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q2,q8]
   ·rcases hf with q0|q0
    ·linarith only[t0,q2,o1,y9,o9,ie,q0,y1,uv,bone,o0,q3,j0,y4,bzero,hg]
    ·linarith only[t0,q2,y6,y4,o1,y9,o9,av,q0,y1,bone,un,o0,q3,j0,bzero,hg]
   ·exfalso;linarith only[q2,q8]
   ·exfalso;linarith only[q2,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j0⟩|⟨q8,q1,j0⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·linarith only[y1,t0,ie,her,gr,o9,uv,cm,o1,bone,q1,f4,j0,um,bzero,q2]
   ·linarith only[hw,y0,ie,her,gr,av,y4,o1,uv,bone,o0,f4,q1,y9,bzero,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j0⟩|⟨q8,q1,j0⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q8,q2]
   ·linarith only[hw,y0,ie,av,her,gr,bone,y4,uv,o1,o0,f4,q1,y9,bzero,q2]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j0⟩|⟨q8,q1,j0⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q8,q2]
   ·linarith only[hw,y0,ie,av,her,gr,uv,y4,o1,bone,o0,q3,q1,y9,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pos;have y4:=h.q.he.1;have y6:=h.q.hv.1;have y9:=h.q.hc;have o1:=h.q.hi;have o2:=h.q.hr;have o3:=h.q.ha;have o9:=h.b0;have t0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=o2;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j2|j2
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j2 cost mix jetCost (by decide) (by decide) (by decide)
   have jlz : L<0 ∨ (2*32≤L ∧ L<4*32) ∨ 6*32≤L:=by
     have hh:=jlog rfl j2
     clear * - hh
     omega
   simp only[TSpec62,psiSpec,JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q8,q1⟩:=mixCell
    rcases nu with q0|q0
    ·have q6:=q0
     linarith only[hk,y4,t0,o3,q0,y9,o9,y6,o1,y1,av,bone,q8,wax1,q1,lmu,bzero,hg]
    ·have q6:=q0
     linarith only[t0,hk,o1,q0,y9,o9,ie,y1,uv,bone,q8,wax1,q1,lmu,y4,bzero,hg]
   ·obtain ⟨q8,q1,j0,j7⟩:=mixCell
    rcases nu with q0|q0
    ·have q6:=q0
     linarith only[hk,y4,t0,o3,y9,o9,y6,o1,y1,av,bone,wax3,q8,hg,j7,q6,bzero,wax1]
    ·have q6:=q0
     linarith only[t0,hk,o1,y9,o9,ie,y1,uv,bone,wax3,q8,hg,j7,y4,q6,bzero,wax1]
   ·obtain ⟨q8,q1,j0,j7⟩:=mixCell
    rcases nu with q0|q0
    ·have q6:=q0
     linarith only[hk,y4,t0,o3,q8,y9,o9,y6,o1,y1,av,bone,hg,q0,j7,lmu,bzero,wax3]
    ·have q6:=q0
     have q9:=q0
     rcases step53 k (5) with q5|q5
     ·rcases h.fix with q4|⟨q4,f0,f7⟩
      ·linarith only[hk,ie,t0,wax0,y9,q5,lmu,y1,q4,ut,hg,q0,j7,o9,y6,bzero,wax3]
      ·rcases h.cash67 with j3|⟨j3,f2⟩
       ·exfalso;linarith only[q4,j3]
       ·rcases step53 a (5) with j8|j8
        ·rcases splitGap53 h.q.hp (by decide) (7) with f3|f3
         ·linarith only[um,hk,h.q.he.2,lmu,wax0,y9,o9,h.q.hv.2,t0,y1,hg,q0,j7,bone,f3,bzero,wax3]
         ·linarith only[y6,hk,ie,q5,j2,o9,t0,y1,um,f3,cm,wax1,j7,bone,bzero,wax3]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with f3|f3
         ·exfalso;linarith only[ay,j8,f3]
         ·rcases splitGap53 h.q.hp (by decide) (7) with f8|f8
          ·linarith only[hk,h.q.he.2,f8,wax0,y9,o9,h.q.hv.2,y1,lmu,um,hg,q0,j7,t0,bone,bzero,wax3]
          ·linarith only[f3,hk,y6,ie,o9,j2,ya,f8,f2,um,bone,cm,wax1,j7,q5,t0,bzero,wax3]
     ·rcases h.fix with q4|⟨q4,f0,f7⟩
      ·linarith only[t0,hk,o1,wax0,y9,o9,ie,y1,uv,ut,hg,q0,j7,lmu,q4,bzero,wax3]
      ·linarith only[f7,hk,f0,bone,ie,wax0,j2,av,o1,q4,cm,q0,j7,q5,um,lmu,wax3]
   ·obtain ⟨q8,q1,j0⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,y4,t0,o3,q0,y9,o9,ie,o1,y1,av,bone,o2,cm,j0,lmu,bzero,wax2]
    ·have q6:=q0
     have q9:=q0
     rcases jlz with q5|⟨q5,j6⟩|q5
     ·exfalso;linarith only[q5,wax0]
     ·exfalso;linarith only[j6,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·linarith only[t0,hk,o1,j2,o9,h.q.hs,ie,y1,ur,q4,cm,j0,q5,rv,bzero,wax2]
      ·linarith only[h.q.hK,h.q.hs,y4,q4,o1,j2,y6,y1,bone,un,cm,j0,q5,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q8|q8
   ·rcases nu2 with q0|q0
    ·rcases nu with q6|q6
     ·linarith only[hk,y4,t0,o3,q8,o1,o9,y6,cm,y1,av,bone,y2,y,hL,lmu3,q6,q0,bzero,j2]
     ·linarith only[cm,hk,o1,q6,o3,q8,t0,o9,y4,ie,bone,y,o2,lmu3,y1,y2,av,q0,bzero,j2]
    ·rcases nu with q6|q6
     ·linarith only[cm,hk,o1,q0,o3,q8,t0,o9,y4,ie,bone,y2,lmu3,o2,y,y1,av,q6,bzero,j2]
     ·linarith only[cm,hk,o1,q0,o3,q8,t0,o9,y4,ie,bone,y2,o2,y,y1,q6,av,lmu3,bzero,j2]
   ·rcases nu2 with q0|q0
    ·rcases nu with q6|q6
     ·linarith only[cm,hk,o1,q8,o3,q0,t0,o9,bone,ie,lmu3,y4,lmu2,y,y2,q6,av,y1,bzero,j2]
     ·linarith only[cm,hk,o1,o3,q0,t0,o9,y4,ie,bone,y,o2,lmu2,y1,y2,av,q6,bzero,j2]
    ·rcases nu with q6|q6
     ·linarith only[cm,hk,o1,o3,q6,t0,o9,y4,ie,bone,y2,lmu,o2,y,y1,av,q0,bzero,j2]
     ·rcases h.bucket hg with q9|⟨q9,j1⟩|⟨q9,j1⟩|⟨q9,j1⟩
      ·exfalso;linarith only[q9,j2]
      ·linarith only[t0,hk,o1,q8,ie,o9,j1,y1,uv,bone,y2,ur,y,lmu3,q6,ue,q0,bzero,j2]
      ·rcases nearDiv53 nuq3 with q5|⟨q5,j6⟩
       ·linarith only[t0,j1,o1,q8,hk,o9,ie,y1,uv,bone,y2,q5,y,lmu3,q6,y4,q0,bzero,q9]
       ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
        ·linarith only[t0,q5,o1,j1,o9,y4,ie,y1,ur,q4,hk,y2,rv,y,q6,q0,bzero,q9]
        ·linarith only[h.q.hK,q5,y4,q4,o1,j1,y6,y1,bone,un,h.q.hs,y2,rv,y,q6,q0,q9]
      ·linarith only[t0,hk,o1,j1,q8,o9,ie,y1,uv,bone,y2,ur,y,lmu3,q6,ue,q0,bzero,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j2|⟨j2,f5⟩|⟨j2,f5⟩|⟨j2,f5⟩
  ·have jlz : L<0 ∨ (2*32≤L ∧ L<4*32) ∨ 6*32≤L:=by
     have hh:=jlog rfl j2
     clear * - hh
     omega
   have oneAll:=mainBands73 (by decide) (one j2) (mainY j2) (mainJ j2)
   simp only[JSpec72,zSpec72,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·obtain ⟨q8,q1,j0⟩:=mixCell
    linarith only[hw,high.eq,bone,h.q.hv.1,h.q.ha,h.so,h.q.hc,h.b0,av,hg,ie,h.pay.pos,wax1,wax2,j0,bzero,wax0]
   ·obtain ⟨q8,q1⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (14) with q6|q6
     ·rcases step53 r (28) with q9|q9
      ·exfalso;linarith only[h.so,high.eq,h.q.hv.1,h.q.ha,q9,h.b0,h.q.hv.2,hg,wax0]
      ·rcases h.uCases with q5|⟨q5,j6,g1,g2,g5⟩
       ·linarith only[hg,h.pay.pos,q0,av,q9,h.q.hc,h.b0,wax0,q6,q5,high.eq,h.q.hv.1,h.q.hL,wax1,q1,bzero,la]
       ·exfalso;linarith only[h.so,h.q.hv.1,h.q.hv.2,q6,h.b0,wax0,g1,hg,high.eq,h.q.he.2]
     ·rcases h.uCases with q9|⟨q9,j1,j4,q7,g6⟩
      ·linarith only[q6,cm,h.q.he.1,h.q.hi,h.so,j2,h.b0,wax0,h.pay.pos,q0,h.q.hL,wax1,q1,q9,bzero,ie]
      ·rcases step53 r (30) with q5|q5
       ·exfalso;linarith only[hg,h.so,high.eq,q6,j4,ie,h.b0,q5,h.q.hv.1,wax0]
       ·linarith only[h.q.hi,q5,h.q.he.1,q0,cm,uv,j2,h.b0,wax0,h.so,h.pay.pos,h.q.hv.1,h.q.hL,wax1,q1,bzero]
    ·linarith only[q0,high.eq,bone,h.so,h.q.he.1,h.q.hi,h.q.hc,h.b0,un,hg,h.pay.pos,h.q.hv.1,h.q.hL,wax1,q1,av,wax0]
   ·obtain ⟨q8,q1,j0,j7⟩:=mixCell
    linarith only[av,high.eq,h.b0,h.so,h.q.he.1,h.q.hi,h.q.hc,h.q.hv.1,h.pay.pos,hg,bone,un,wax1,wax3,j7,bzero,wax0]
   ·obtain ⟨q8,q1,j0⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (22) with q6|q6
     ·rcases splitGap53 h.q.hp (by decide) (10) with q9|q9
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,q9,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
      ·exfalso;linarith only[ie,high.eq,h.q.hv.1,q6,h.q.ha,h.so,h.b0,hg,q9,wax0]
     ·rcases h.uCases with q9|⟨q9,j1,j4,q7,g6⟩
      ·rcases h.vCases with q5|⟨q5,j6,g1,g2,g5,g7⟩
       ·rcases splitGap53 h.q.hp (by decide) (11) with q4|q4
        ·linarith only[h.q.hi,high.eq,h.pay.pos,q9,cm,j2,h.b0,q5,q4,q6,h.so,q0,h.q.hL,wax2,j0,bzero,la]
        ·linarith only[cm,q4,h.pay.pos,h.q.hi,j2,h.b0,q5,h.q.he.1,q9,q0,h.q.hL,wax2,j0,h.so,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with q4|q4
        ·exfalso;linarith only[high.eq,j6,h.q.he.2,g2,hg,q4,wax0]
        ·linarith only[high.eq,h.pay.floor,q5,uv,cm,h.q.hi,j2,q4,ie,q0,h.q.hL,wax2,j0,j6,bzero,wax0]
      ·rcases step53 k (21) with q5|q5
       ·rcases step53 e (0) with q4|q4
        ·exfalso;linarith only[high.eq,q4,q5,h.q.hv.1,h.so,h.b0,hg,j4,ie,wax0]
        ·linarith only[high.eq,q4,q5,h.q.hv.1,h.pay.pos,h.b0,h.q.hc,h.so,hg,j4,um,q0,h.q.hL,wax2,j0,bzero,wax0]
       ·rcases h.fix with q4|⟨q4,f0,f7⟩
        ·exfalso;linarith only[j1,q4]
        ·linarith only[f7,q9,bone,q5,high.eq,j2,h.q.hi,cm,uv,ie,h.q.hL,wax2,j0,wax0,av,ut]
    ·linarith only[q0,h.so,h.q.hi,bone,h.q.he.1,high.eq,h.q.hc,h.b0,h.pay.pos,hg,h.q.hv.1,un,h.q.hL,wax2,j0,av,wax0]
   ·obtain ⟨q8,q1,j0,_⟩:=mixCell
    rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,f1,j9⟩|⟨q0,j5,f1,j9⟩|⟨q0,j5,f1,j9,f9⟩|⟨q0,j5,f1,j9,f9⟩
    ·linarith only[j5,high.w2,q0,h.q.hv.1,lm,j2,ie,bone,h.q.he.1,cm,av,wax1,wax2,j0,high.eq,wax0]
    ·linarith only[j9,h.q.he.1,h.q.hv.1,j5,h.q.ha,high.eq,j2,cm,q0,ut,wax1,wax2,j0,high.w2,bzero,wax0]
    ·linarith only[j9,lm,cm,high.w5,j2,ie,high.w2,h.q.hi,q0,ut,wax1,wax2,j0,high.eq,bzero,wax0]
    ·linarith only[j9,h.q.hv.1,j5,high.eq,ie,j2,lm,cm,h.q.he.1,q0,ut,wax1,wax2,j0,bzero,wax0]
    ·linarith only[j9,h.q.hv.1,cm,h.q.he.1,high.eq,j2,ie,j5,lm,q0,ut,wax1,wax2,j0,bzero,wax0]
   ·rcases se j2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q8,q1⟩:=mixCell
     rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,f1,j9⟩|⟨q0,j5,f1,j9⟩|⟨q0,j5,f1,j9,f9⟩|⟨q0,j5,f1,j9,f9⟩
     ·linarith only[j5,h.q.hi,h.q.he.1,q0,ie,j2,lm,cm,h.q.ha,bone,av,h.q.hL,y7,q1,high.eq,wax0]
     ·linarith only[j9,h.q.he.1,h.q.hv.1,high.eq,h.q.ha,j5,j2,cm,q0,ut,h.q.hL,y7,q1,high.w2,bzero,wax0]
     ·linarith only[j9,h.q.hi,cm,high.w5,high.w2,j2,ie,lm,q0,ut,h.q.hL,y7,q1,high.eq,bzero,wax0]
     ·linarith only[j9,h.q.hv.1,cm,high.eq,ie,j5,j2,h.q.he.1,lm,q0,ut,h.q.hL,y7,q1,bzero,wax0]
     ·linarith only[j9,cm,h.q.he.1,j5,high.eq,j2,h.q.hv.1,lm,q0,ut,h.q.hL,y7,q1,ie,bzero,wax0]
    ·obtain ⟨q8,q1⟩:=mixCell
     linarith only[ge8,h.pay.floor,ie,lm,h.q.hv.1,high.eq,j2,h.q.he.1,cm,high.w2,av,bone,h.q.hL,wax1,q1,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,f5,h.q.hi,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,bzero,j2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,f5,h.q.he.1,h.q.hi,lm,high.eq,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,bzero,j2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,h.q.hi,f5,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,bzero,j2]

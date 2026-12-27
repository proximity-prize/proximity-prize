import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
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
theorem G512Psi73psidx403a0n0R:JRulesB72 .d .psi 512 ⟨13216705900070920192,13216705900070920192,-25025195410026618880,3690387290815539688,8822210414197769752,-12512597705013309440,-1874461231053845016,0,296537171689680400,0,290972062260973568,-3473874591571962368,-5580062858459101758,290136225532455874,543313565274687240,193928627267759976,0⟩ 468615307763461254 6665434488152673:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w7:=h.q.hr;have w9:=h.q.hX;have m1:=h.limit;have m2:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 512≤z ∨ 4*(k-r+w)≤ -3*512 ∨ (4*(k-r+w)= -2*512 ∧ 4*512≤yJ ∧ -4*512≤yW) ∨ (4*(k-r+w)= -512 ∧ 2*512≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q7,g4,g2⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1,j2,f1⟩|⟨q8,q1,j2,f1,g8⟩
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6,f9⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,erz,ezr,w3,w6,t7,q0,m2,q7,g4,f1,j6,bzero]
     ·linarith only[q2,erz,ezr,w3,w6,t7,bone,un,m2,q7,g4,f1,j6,q0]
    ·linarith only[q2,erz,ezr,w3,w6,t7,bone,un,q7,g4,f1,f9,bzero,j6]
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6,f9⟩
    ·linarith only[q2,erz,ezr,w3,w6,t7,bone,un,q7,g4,g8,j6,bzero,f1]
    ·linarith only[q2,erz,ezr,w3,w6,t7,bone,un,q7,g4,g8,f9,bzero,f1]
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩|⟨q8,q1,j2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3⟩|⟨q5,q3,j3⟩
    ·rcases h.zeros60 with ⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩
     ·linarith only[j5,hz.hw,w0,az,w7,w3,erz,w1,bone,ezr,m2,w4,w9,q1,q3,t6,q2]
     ·linarith only[rb,m1,ez,ezr,w1,w3,j5,uv,w6,m2,w4,w9,q1,q0,q3,bzero,q2]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
      ·exfalso;linarith only[q6,q0]
      ·exfalso;linarith only[j5,q6]
      ·linarith only[j4,ezr,t8,erz,w3,hz.hw,j8,q0,un,m2,w4,w9,q1,q6,q3,bzero,q2]
      ·linarith only[q6,erz,w1,w3,hz.hw,w7,t8,q0,ut,m2,w4,w9,q1,m1,q3,bzero,q2]
      ·linarith only[q6,erz,w1,w3,un,m1,f2,ezr,q0,m2,w4,w9,q1,t8,q3,bzero,q2]
      ·linarith only[q6,ut,w0,ezr,j8,w3,erz,t8,q0,m2,w4,w9,q1,w1,q3,bzero,q2]
      ·linarith only[q6,w1,erz,un,w3,t8,w0,ezr,q0,m2,w4,w9,q1,m1,q3,bzero,q2]
      ·linarith only[q6,w1,m1,erz,w3,t8,w0,un,q0,m2,w4,w9,q1,ezr,q3,bzero,q2]
     ·rcases h.vCases with q6|⟨q6,f2,g1,f8,g9,y1⟩
      ·rcases h.zero66 with j0|j0|j0|j0
       ·exfalso;linarith only[j0,q0]
       ·exfalso;linarith only[j5,j0]
       ·rcases h.alignedZero73 q0 j5 with ⟨q4,alignedPay⟩|⟨⟨q4,f4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
        ·rcases alignedPay with q9|q9
         ·linarith only[j4,w7,t8,erz,w3,ezr,q4,q0,w0,m2,w4,w9,q1,q9,q3,bzero,q2]
         ·linarith only[q9,erz,t8,w7,w3,m1,w0,q0,ut,m2,w4,w9,q1,w1,q3,bzero,q2]
        ·rcases alignedPay with q9|⟨q9,f7⟩
         ·linarith only[j4,f4,t8,w7,w3,ezr,erz,q0,un,m2,w4,w9,q1,q9,q3,bzero,q2]
         ·linarith only[m1,f7,erz,w3,ezr,w1,t8,q0,ut,m2,w4,w9,q1,w7,q3,bzero,q2]
        ·linarith only[j4,q4,erz,w3,ezr,w7,t8,q0,w0,m2,w4,w9,q1,w1,q3,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[q4,w7,t8,erz,w3,ezr,j4,q0,un,m2,w4,w9,q1,q9,q3,bzero,q2]
         ·linarith only[q9,erz,t8,w1,w3,ezr,m1,q0,ut,m2,w4,w9,q1,w7,q3,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[q4,w7,j4,t8,w3,ezr,erz,q0,un,m2,w4,w9,q1,q9,q3,bzero,q2]
         ·linarith only[q9,erz,m1,t8,w3,ezr,w1,q0,ut,m2,w4,w9,q1,w7,q3,bzero,q2]
       ·linarith only[j4,j0,erz,re,w3,q6,t9,q0,ut,m2,w4,w9,q1,w6,q3,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       linarith only[j4,vr,ez,erz,w3,w6,w1,q0,ut,m2,w4,w9,q1,f2,q3,bzero,q2]
     ·linarith only[j4,w1,ezr,erz,w3,j8,q0,ut,m2,w4,w9,q1,w0,q3,bzero,q2]
     ·rcases h.vCases with q6|⟨q6,f2,g1,f8,g9,y1⟩
      ·rcases h.noGPay with j0|⟨j0,j7⟩|j0
       ·exfalso;linarith only[h.so,hz.hw,t8,j0,w1,h.b0,az,w0,q2]
       ·exfalso;linarith only[j0,q0]
       ·rcases h.alignedZero73 q0 j5 with ⟨q4,alignedPay⟩|⟨⟨q4,f4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
        ·rcases alignedPay with q9|q9
         ·linarith only[j4,q0,t8,ezr,w3,hz.hw,q4,erz,w7,m2,w4,w9,q1,q9,q3,bzero,q2]
         ·linarith only[m1,q9,ez,w0,w3,t8,w7,q0,ut,m2,w4,w9,q1,erz,q3,bzero,q2]
        ·rcases alignedPay with q9|⟨q9,f7⟩
         ·linarith only[f4,erz,q4,t8,w3,w7,ezr,q0,un,m2,w4,w9,q1,q9,q3,bzero,q2]
         ·linarith only[f7,erz,w7,t8,w3,m1,ezr,q0,w0,m2,w4,w9,q1,w1,q3,bzero,q2]
        ·linarith only[j4,q4,t8,w1,w3,erz,w7,q6,q0,ut,m2,w4,w9,q1,q3,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[q4,w7,t8,erz,w3,ezr,j4,q0,un,m2,w4,w9,q1,q9,q3,bzero,q2]
         ·linarith only[q9,w7,t8,w1,w3,erz,m1,q6,q0,ut,m2,w4,w9,q1,q3,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[q4,w7,j4,t8,w3,ezr,erz,q0,un,m2,w4,w9,q1,q9,q3,bzero,q2]
         ·linarith only[q9,w7,m1,t8,w3,erz,w1,ezr,q0,ut,m2,w4,w9,q1,q3,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       rcases h.noGPay with j0|⟨j0,j7⟩|j0
       ·exfalso;linarith only[vw,vr,w1,j8,q6,t8,j0,q2]
       ·exfalso;linarith only[j0,q0]
       ·rcases h.zero67 with q4|q4|q4|⟨q4,f4⟩|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[q4,j5]
        ·linarith only[j4,w6,q6,ezr,w3,vr,q4,un,q0,m2,w4,w9,q1,f2,q3,bzero,q2]
        ·linarith only[j4,f4,t8,ez,w3,vr,w6,uv,q0,m2,w4,w9,q1,f2,q3,bzero,q2]
        ·linarith only[j4,q4,ez,vr,w3,w6,w1,uv,q0,m2,w4,w9,q1,f2,q3,bzero,q2]
        ·linarith only[q4,vr,ez,w1,w3,w6,j4,uv,q0,m2,w4,w9,q1,f2,q3,bzero,q2]
        ·linarith only[q4,j4,ez,w3,w6,w1,f2,uv,q0,m2,w4,w9,q1,vr,q3,bzero,q2]
     ·rcases h.vCases with q6|⟨q6,f2,g1,f8,g9,y1⟩
      ·rcases h.noGPay with j0|⟨j0,j7⟩|j0
       ·exfalso;linarith only[h.so,hz.hw,t8,j0,w1,h.b0,az,w0,q2]
       ·exfalso;linarith only[j0,q0]
       ·rcases h.alignedZero73 q0 j5 with ⟨q4,alignedPay⟩|⟨⟨q4,f4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
        ·rcases alignedPay with q9|q9
         ·linarith only[j4,w7,t8,ut,w3,q4,erz,q0,ezr,m2,w4,w9,q1,q9,q3,bzero,q2]
         ·linarith only[m1,q9,ez,w0,w3,t8,w7,q0,ut,m2,w4,w9,q1,erz,q3,bzero,q2]
        ·rcases alignedPay with q9|⟨q9,f7⟩
         ·linarith only[j4,f4,t8,w7,w3,ezr,erz,q0,un,m2,w4,w9,q1,q9,q3,bzero,q2]
         ·linarith only[f7,t8,w7,m1,w3,ezr,erz,q0,w0,m2,w4,w9,q1,w1,q3,bzero,q2]
        ·linarith only[j4,q4,q6,w7,w3,erz,w1,q0,ut,m2,w4,w9,q1,t8,q3,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[q4,erz,t8,w7,w3,ezr,j4,q0,un,m2,w4,w9,q1,q9,q3,bzero,q2]
         ·linarith only[q9,w1,q6,w7,w3,erz,m1,q0,ut,m2,w4,w9,q1,t8,q3,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[q4,t8,j4,w7,w3,ezr,erz,q0,un,m2,w4,w9,q1,q9,q3,bzero,q2]
         ·linarith only[q9,q6,m1,w7,w3,erz,w1,q0,ut,m2,w4,w9,q1,t8,q3,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       linarith only[j4,rb,ut,vr,w1,w3,w6,q0,ez,m2,w4,w9,q1,f2,q3,bzero,q2]
    ·rcases h.zeros60 with ⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩
     ·linarith only[q3,hz.hw,w0,az,w7,w3,erz,w1,bone,ezr,j5,w4,w9,q1,j3,t6,q2]
     ·linarith only[q3,m1,ez,ezr,w1,w3,j5,uv,w6,rb,w4,w9,q1,q0,j3,bzero,q2]
     ·linarith only[q3,erz,t8,w1,w3,hz.hw,w7,q0,ut,j4,w4,w9,q1,m1,j3,bzero,q2]
     ·linarith only[q3,ezr,ez,erz,w3,w6,q0,un,t8,j4,w4,w9,q1,m1,j3,bzero,q2]
     ·linarith only[q3,w1,ezr,erz,w3,j8,q0,ut,j4,w4,w9,q1,w0,j3,bzero,q2]
     ·linarith only[q3,rb,ez,ezr,q0,w3,m1,uv,t8,j4,w4,w9,q1,w6,j3,bzero,q2]
     ·linarith only[q3,rb,ez,ezr,w1,w3,m1,un,q0,j4,w4,w9,q1,w6,j3,bzero,q2]
   ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3⟩|⟨q5,q3,j3⟩
    ·linarith only[q1,hz.hw,ezr,w3,erz,w1,um,bone,rb,w4,w9,j2,ez,q3,bzero,q2]
    ·linarith only[q1,hz.hw,ezr,w3,erz,w1,um,bone,rb,w4,w9,j2,ez,j3,bzero,q2]
  ·have mixZ:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3⟩
    ·rcases h.zeros60 with ⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩
     ·linarith only[j5,hz.hw,w0,az,w7,w3,erz,w1,bone,ezr,m2,w4,w9,q1,q3,t6,q2]
     ·linarith only[rb,m1,ez,ezr,w1,w3,j5,uv,w6,m2,w4,w9,q1,q0,q3,bzero,q2]
     ·linarith only[j4,erz,t8,w1,w3,hz.hw,w7,q0,ut,m2,w4,w9,q1,m1,q3,bzero,q2]
     ·linarith only[j4,ezr,ez,erz,w3,w6,q0,un,t8,m2,w4,w9,q1,m1,q3,bzero,q2]
     ·linarith only[j4,w1,ezr,erz,w3,j8,q0,ut,m2,w4,w9,q1,w0,q3,bzero,q2]
     ·linarith only[j4,rb,ez,ezr,q0,w3,m1,uv,t8,m2,w4,w9,q1,w6,q3,bzero,q2]
     ·linarith only[j4,rb,ez,ezr,w1,w3,m1,un,q0,m2,w4,w9,q1,w6,q3,bzero,q2]
  ·have mixZ:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3⟩
    ·linarith only[rb,hz.hw,ezr,w3,erz,w1,um,bone,m2,w4,w9,q1,ez,q3,bzero,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3⟩|⟨q5,q3,j3⟩|⟨q5,q3⟩
    ·linarith only[ez,kwz,w3,w6,kz,t7,uv,bone,m2,w4,q1,j2,uk,j3,bzero,q2]
    ·linarith only[q3,ez,kwz,w3,w6,kz,t7,uv,bone,w4,q1,j2,uk,j3,bzero,q2]
    ·exfalso;linarith only[q8,q5]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3⟩|⟨q5,q3,j3⟩|⟨q5,q3⟩
    ·linarith only[q1,ez,kwz,w3,w6,kz,t7,uv,bone,w4,q3,j2,uk,j3,bzero,q2]
    ·linarith only[q1,ez,kwz,w3,w6,kz,t7,uv,bone,w4,w9,j2,uk,j3,bzero,q2]
    ·exfalso;linarith only[q8,q5]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3⟩|⟨q5,q3,j3⟩|⟨q5,q3⟩
    ·exfalso;linarith only[q5,q8]
    ·exfalso;linarith only[q5,q8]
    ·rcases cashZ with q0|q0|⟨q0,j5,j8⟩|⟨q0,j5⟩|q0
     ·rcases h.vCases with q6|⟨q6,f2,g1,f8,g9,y1⟩
      ·rcases h.fix with j0|⟨j0,j7,f3⟩
       ·rcases splitGap53 h.q.hp (by decide) (127) with q4|q4
        ·exfalso;linarith only[kwz,q4,w0,ez,q8]
        ·rcases splitMultiple53 hb0 (by decide) (-3) with q9|q9
         ·linarith only[t9,q0,ut,w3,w6,h.q.hK,t7,j0,q6,kwz,w4,w9,q1,q3,bzero,q9]
         ·linarith only[j0,q0,q6,w3,h.b0,h.so,w6,t7,ut,q4,w4,w9,q1,t9,q3,bzero,q9]
       ·rcases h.uCases with q4|⟨q4,f4,g0,g3,g6⟩
        ·rcases splitGap53 h.q.hp (by decide) (127) with q9|q9
         ·exfalso;linarith only[kwz,w0,q9,ez,q8]
         ·rcases splitGap53 h.modT (by decide) (0) with j9|j9
          ·exfalso;linarith only[j0,q4,j9]
          ·rcases splitMultiple53 hb0 (by decide) (-3) with f5|f5
           ·linarith only[q6,t9,q0,w3,w6,j9,t7,bone,kwz,w4,w9,q1,h.q.hK,q3,un,f5]
           ·linarith only[j9,un,q0,q6,w3,h.b0,h.so,w6,t7,bone,q9,w4,w9,q1,t9,q3,f5]
        ·rcases h.cash67 with q9|⟨q9,f7⟩
         ·exfalso;linarith only[j0,q9]
         ·rcases splitGap53 h.q.hp (by decide) (127) with j9|j9
          ·exfalso;linarith only[kwz,w0,ez,j9,q8]
          ·linarith only[t9,f7,j9,q0,w6,w3,g6,bone,av,q6,w4,w9,q1,q4,q3,bzero,q8]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       rcases h.neg hz with j0|⟨j0,j7⟩
       ·linarith only[j0,ut,ez,q0,w6,w3,h.b0,h.so,t7,q6,g9,w4,w9,q1,q3,bzero,q8]
       ·rcases splitGap53 h.q.hp (by decide) (128) with q4|q4
        ·exfalso;linarith only[q6,j7,ve,q4,q8]
        ·linarith only[ez,ut,q0,w6,w3,q6,t7,g9,q4,w4,w9,q1,q3,bzero,kz]
     ·linarith only[ez,kwz,w3,w6,kz,t7,uv,bone,m2,w4,w9,q1,uk,q3,bzero,q0]
     ·linarith only[ez,kwz,w3,w6,kz,t7,uv,bone,m2,w4,w9,j8,uk,q8,bzero,j5]
     ·exfalso;linarith only[q0,q8]
     ·exfalso;linarith only[q0,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.floor;have t7:=h.pay.pos;have t9:=h.q.he.2;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w9:=h.q.hX;have m2:=h.cz;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,g4⟩|⟨q2,q7,g4⟩|⟨q2,q7⟩
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·rcases hf with q5|q5
    ·linarith only[w6,q5,t9,h.q.hK,w3,w1,t7,bone,m2,w4,w9,q1,uv,jetCost,bzero,hg]
    ·linarith only[q2,q5,t9,m5,w6,w3,m4,w1,av,t7,bone,un,m2,w4,w9,q1,jetCost,bzero,hg]
   ·rcases hf with q5|q5
    ·linarith only[m5,q2,t9,w6,w1,w3,m4,q5,t7,uv,bone,m2,w4,w9,j2,jetCost,bzero,hg]
    ·linarith only[m5,q2,t9,w1,w6,w3,m4,av,q5,t7,bone,un,m2,w4,w9,j2,jetCost,bzero,hg]
   ·exfalso;linarith only[q2,q8]
   ·exfalso;linarith only[q2,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q2,q8]
   ·rcases hf with q5|q5
    ·linarith only[m5,q2,w1,w6,w3,m4,t9,q5,t7,uv,bone,m2,w4,w9,j2,jetCost,bzero,hg]
    ·linarith only[m5,q2,t9,w1,w6,w3,m4,av,q5,t7,bone,un,m2,w4,w9,j2,jetCost,bzero,hg]
   ·exfalso;linarith only[q2,q8]
   ·exfalso;linarith only[q2,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·rcases h.vCases with q5|⟨q5,q3,j3,j6,f9,o9⟩
    ·rcases hf with q0|q0
     ·linarith only[t7,m5,q0,t9,q5,w3,m4,hg,w1,bone,m2,q1,w9,j2,um,jetCost,bzero,q8]
     ·rcases h.bucket hg with q6|⟨q6,f2⟩|⟨q6,f2⟩|⟨q6,f2⟩
      ·rcases h.uCases with j0|⟨j0,j7,f3,f0,g5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
        ·rcases step53 k (256) with q9|q9
         ·linarith only[t7,her,cm,q9,ef,w6,q6,j0,q5,m4,q4,m2,q1,w9,j2,jetCost,bzero,q2]
         ·linarith only[t7,her,q5,q9,w6,q6,j0,cm,t9,q4,m2,q1,w9,j2,jetCost,bzero,q8]
        ·rcases step53 k (256) with q9|q9
         ·linarith only[q4,bone,her,un,q9,ef,m4,q6,cm,q5,q2,t7,m2,q1,w9,j2,jetCost,w6]
         ·linarith only[q4,her,q5,q9,w6,q6,t9,cm,bone,un,t7,m2,q1,w9,j2,jetCost,q8]
       ·rcases splitGap53 h.q.hp (by decide) (256) with q4|q4
        ·exfalso;linarith only[q4,q0,hw,f3,hg,t9]
        ·linarith only[cm,m5,q5,t9,q4,q6,m4,w6,bone,um,m2,q1,w9,j2,t7,jetCost,bzero,q8]
      ·linarith only[q6,m5,q5,w6,f2,t7,h.q.ha,m4,t9,q0,av,bone,m2,q1,w9,j2,jetCost,bzero,q8]
      ·linarith only[q0,f2,t9,q5,q8,m5,m4,av,w6,t7,bone,un,m2,q1,w9,j2,jetCost,bzero,q6]
      ·linarith only[av,q8,t9,q5,f2,q0,m4,m5,w6,t7,bone,un,m2,q1,w9,j2,jetCost,bzero,q6]
    ·rcases hf with q0|q0
     ·linarith only[t7,m5,q0,t9,w3,m4,w6,hg,w1,uv,f9,m2,q1,w9,j2,jetCost,bzero,q8]
     ·rcases step53 r (513) with q6|q6
      ·exfalso;linarith only[q0,j6,q3,hg,q6,q8]
      ·rcases h.bucket hg with j0|⟨j0,j7⟩|⟨j0,j7⟩|⟨j0,j7⟩
       ·rcases splitGap53 h.q.hp (by decide) (256) with q4|q4
        ·exfalso;linarith only[q4,t9,q6]
        ·rcases step53 k (258) with q9|q9
         ·exfalso;linarith only[ie,j6,w6,q9,q4,q5,q2]
         ·linarith only[t9,cm,t7,ie,q9,j0,q4,w6,uv,f9,m2,q1,w9,j2,jetCost,bzero,q8]
       ·linarith only[j0,m5,q5,w6,j7,t9,q3,m4,t7,q0,uv,f9,m2,q1,w9,j2,jetCost,bzero,q8]
       ·linarith only[q0,j7,w1,q3,q8,m5,m4,w6,t9,t7,uv,f9,m2,q1,w9,j2,jetCost,bzero,j0]
       ·linarith only[q8,m5,t9,w6,j7,q0,m4,av,q3,t7,f9,q5,m2,q1,w9,j2,jetCost,bzero,j0]
   ·linarith only[hw,t6,ie,t9,her,gr,av,cm,w6,uv,bone,m2,w4,w9,q1,jetCost,bzero,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q8,q2]
   ·linarith only[hw,t6,ie,av,t9,her,gr,bone,cm,uv,w6,m2,w4,w9,q1,jetCost,bzero,q2]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q8,q2]
   ·linarith only[hw,t6,ie,av,t9,her,gr,uv,cm,w6,bone,m2,w4,w9,q1,jetCost,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pos;have t9:=h.q.he.2;have w1:=h.q.hv.2;have w3:=h.q.hc;have w6:=h.q.hi;have m2:=h.cz;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j1|j1
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j1 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q8,q1⟩:=mixCell
    obtain ⟨q5,q3⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,w1,m5,w6,q0,w3,m4,t9,av,t7,bone,un,m2,q5,hX,q1,hg,lmu,bzero,q3]
    ·linarith only[m5,hk,w1,w6,q0,w3,m4,t9,t7,uv,bone,m2,q5,hX,q1,hg,lmu,bzero,q3]
   ·obtain ⟨q8,q1,j2,f1⟩:=mixCell
    obtain ⟨q5,q3,j3,j6⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,w1,m5,w6,q0,w3,m4,t9,av,t7,bone,un,m2,q5,j6,f1,hg,xmu,bzero,wax1]
    ·linarith only[m5,hk,w1,w6,q0,w3,m4,t9,t7,uv,bone,m2,q5,j6,f1,hg,xmu,bzero,wax1]
   ·obtain ⟨q8,q1,j2,f1⟩:=mixCell
    obtain ⟨q5,q3,j3,j6⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,w1,m5,w6,q5,w3,m4,t9,av,t7,bone,un,m2,j6,q0,xmu,f1,hg,lmu,bzero]
    ·linarith only[m5,hk,w1,w6,q5,w3,m4,t9,t7,uv,bone,m2,j6,q0,xmu,f1,hg,lmu,bzero]
   ·obtain ⟨q8,q1,j2⟩:=mixCell
    obtain ⟨q5,q3,j3⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,w1,m5,w6,q0,w3,m4,t9,av,t7,bone,un,m2,rv,j3,j2,xmu,hg,lmu,bzero]
    ·have q6:=q0
     have j0:=q0
     rcases h.vCases with q4|⟨q4,f4,g0,g3,g6,y5⟩
     ·rcases nearDiv53 nuq with q9|⟨q9,f7⟩
      ·linarith only[m5,hk,w1,q4,q0,j1,m4,t9,t7,bone,m2,wax1,j3,j2,wax0,q9,um,cm,bzero]
      ·have j9:=q9
       have y4:=f7
       have f5:=q9
       have o2:=f7
       rcases splitGap53 h.modT (by decide) (0) with o0|o0
       ·rcases h.fix with y6|⟨y6,t0,t1⟩
        ·rcases step53 k (0) with o3|o3
         ·rcases step53 i (0) with o5|o5
          ·linarith only[re,m4,h.q.he.1,o5,j1,hk,m5,t7,o3,ut,m2,wax1,j3,j2,wax0,y6,cm,bzero]
          ·linarith only[m5,re,y6,ie,j1,m4,hk,t7,ut,m2,wax1,j3,j2,wax0,o5,t9,cm,bzero]
         ·linarith only[hk,q4,ue,j1,w6,t7,t9,m2,wax1,j3,j2,wax0,o3,y6,cm,bzero]
        ·rcases h.cash67 with o3|⟨o3,o7⟩
         ·exfalso;linarith only[o3,y6]
         ·rcases splitGap53 h.q.hp (by decide) (0) with o5|o5
          ·linarith only[hk,o5,t9,j1,uv,o7,o0,av,m2,wax1,j3,j2,wax0,y6,uk,ur,cm,bzero]
          ·linarith only[m5,q4,um,o0,j1,m4,hk,t7,t9,m2,wax1,j3,j2,wax0,w6,o5,cm,bzero]
       ·rcases step53 k (0) with y6|y6
        ·rcases step53 i (0) with o3|o3
         ·linarith only[re,q4,hk,j1,m4,m5,o3,t7,bone,un,m2,wax1,j3,j2,wax0,o0,y6,cm]
         ·linarith only[m5,re,ie,j1,m4,hk,t7,o3,un,m2,wax1,j3,j2,wax0,o0,bone,cm,t9]
        ·linarith only[hk,re,bone,q4,j1,w6,t7,y6,un,m2,wax1,j3,j2,wax0,o0,t9,cm]
     ·have vr:=hv q4
      rcases nearDiv53 nuq with q9|⟨q9,f7⟩
      ·linarith only[m5,hk,w1,q0,j1,m4,w6,t9,t7,uv,g6,m2,wax1,j3,j2,wax0,q9,cm,bzero]
      ·have j9:=q9
       have y4:=f7
       have f5:=q9
       have o2:=f7
       rcases splitGap53 h.q.hp (by decide) (0) with o0|o0
       ·exfalso;linarith only[vr,t9,o0]
       ·rcases step53 k (2) with y6|y6
        ·exfalso;linarith only[g3,o0,y6,w6,ie,hk,q4]
        ·linarith only[o0,t9,j1,hk,q4,t7,g6,w6,m2,wax1,j3,j2,wax0,y6,ut,cm,bzero]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q8|q8
   ·rcases nu2 with q5|q5
    ·linarith only[hk,w1,m5,w6,q8,av,m4,t9,cm,t7,bone,un,m2,y2,hX,hL,lmu3,y3,q5,bzero,j1]
    ·linarith only[cm,hk,w1,q5,q8,m5,m4,un,t9,w6,bone,m2,y2,t7,rv,xmu3,av,y3,lmu3,bzero,j1]
   ·rcases nu2 with q5|q5
    ·linarith only[cm,hk,w1,q8,q5,m5,m4,un,t9,w6,bone,m2,xmu3,t7,lmu2,y2,av,y3,lmu3,bzero,j1]
    ·linarith only[m5,hk,w6,q8,t9,m4,cm,t7,uv,bone,m2,y2,rv,xmu3,lmu3,ue,y3,q5,bzero,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pos;have t9:=h.q.he.2;have w1:=h.q.hv.2;have w4:=h.q.hL;have w6:=h.q.hi;have w9:=h.q.hX;have m2:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j1|⟨j1,f6⟩|⟨j1,f6⟩|⟨j1,f6⟩
  ·have fresh73:4*(k-r+w)≤2*512 ∨ 4*(k-r+w)=3*512 ∧ -3*512≤yW ∨ 4*512≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl j1
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one j1) (mainY j1) (mainJ j1)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨q8,q1,j2⟩:=mixCell
    obtain ⟨q5,q3,j3⟩:=jetCell
    rcases h.vCases with q0|⟨q0,j5,j8,j4,g7,o6⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
     ·rcases h.uCases with j0|⟨j0,j7,f3,f0,g5⟩
      ·rcases step53 r (511) with q4|q4
       ·exfalso;linarith only[h.so,h.q.hv.1,h.q.hv.2,h.b0,h.q.ha,hg,q4,high.eq,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (255) with q9|q9
        ·exfalso;linarith only[q9,h.q.he.2,q4]
        ·exfalso;linarith only[h.q.hv.1,h.so,ie,h.b0,q9,hw,h.q.hv.2,wax0]
      ·exfalso;linarith only[h.b0,h.q.hv.1,h.so,f3,hg,h.q.hv.2,high.eq,hw,wax0]
     ·rcases step53 r (511) with j0|j0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.q.ha,hg,high.eq,h.so,j0,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (255) with q4|q4
       ·exfalso;linarith only[j0,q4,h.q.he.2]
       ·exfalso;linarith only[h.q.hv.1,ie,h.b0,q4,hw,h.q.hv.2,h.so,wax0]
    ·exfalso;linarith only[j4,j5,hg,high.eq,hw,wax0]
   ·obtain ⟨q8,q1⟩:=mixCell
    obtain ⟨q5,q3⟩:=jetCell
    rcases fresh73 with q0|⟨q0,j5⟩|q0
    ·exfalso;linarith only[q0,wax0]
    ·rcases h.vCases with q6|⟨q6,f2,g1,f8,g9,y1⟩
     ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
      ·rcases h.uCases with q4|⟨q4,f4,g0,g3,g6⟩
       ·rcases splitGap53 h.q.hp (by decide) (229) with q9|q9
        ·exfalso;linarith only[q9,high.eq,h.q.he.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,h.q.hv.2,wax0]
        ·linarith only[h.pay.pos,la,high.eq,q9,q4,wax0,h.q.hc,h.b0,q6,h.q.he.2,hg,av,j0,h.cz,h.q.hL,h.q.hX,j5,bzero,q3]
       ·rcases step53 r (462) with q9|q9
        ·linarith only[h.q.he.2,high.eq,h.so,g0,h.q.hv.2,h.q.hc,q9,h.pay.pos,hg,h.b0,um,j0,h.cz,h.q.hL,h.q.hX,j5,wax0,bzero,q3]
        ·linarith only[q9,h.q.hi,f4,wax0,j1,h.b0,uv,h.so,cm,j0,h.cz,h.q.hL,h.q.hX,j5,h.pay.pos,h.q.he.2,bzero,q3]
      ·rcases splitGap53 h.q.hp (by decide) (229) with q4|q4
       ·exfalso;linarith only[high.eq,h.q.he.2,h.q.ha,h.so,h.b0,hg,h.q.hv.2,q4,wax0,h.q.hv.1]
       ·linarith only[j0,la,high.eq,q4,h.q.ha,wax0,h.q.hc,h.b0,q6,h.q.he.2,hg,un,h.pay.pos,h.cz,h.q.hL,h.q.hX,j5,bone,q3]
     ·rcases splitGap53 h.q.hp (by decide) (230) with j0|j0
      ·exfalso;linarith only[high.eq,j0,f2,f8,h.q.he.2,hg,wax0]
      ·linarith only[q6,high.eq,h.q.hi,ie,wax0,j1,j0,h.pay.pos,uv,g9,h.cz,h.q.hL,h.q.hX,j5,f2,cm,bzero,q3]
    ·exfalso;linarith only[wax0,q0]
   ·obtain ⟨q8,q1,j2,f1⟩:=mixCell
    obtain ⟨q5,q3,j3,j6⟩:=jetCell
    linarith only[h.b0,high.eq,h.so,h.q.hv.2,h.q.hi,h.q.hc,h.q.he.2,h.pay.pos,j6,av,bone,un,h.cz,wax1,wax2,f1,hg,bzero,wax0]
   ·obtain ⟨q8,q1,j2⟩:=mixCell
    obtain ⟨q5,q3,j3⟩:=jetCell
    rcases h.vCases with q0|⟨q0,j5,j8,j4,g7,o6⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
     ·rcases h.uCases with j0|⟨j0,j7,f3,f0,g5⟩
      ·rcases splitGap53 h.q.hp (by decide) (178) with q4|q4
       ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,q4,wax0]
       ·linarith only[cm,high.eq,q4,la,j0,q0,h.q.hc,h.q.hi,h.b0,h.pay.pos,h.q.he.2,q6,h.cz,h.q.hL,wax1,j2,j3,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (179) with q4|q4
       ·exfalso;linarith only[h.q.hv.1,h.so,h.q.hv.2,f3,high.eq,q4,hg,h.q.he.2,h.b0,wax0]
       ·linarith only[h.pay.pos,q4,h.q.he.2,h.b0,j1,h.so,q6,h.q.hi,um,q0,h.cz,h.q.hL,wax1,j2,cm,j3,bzero,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (178) with j0|j0
      ·exfalso;linarith only[h.q.hv.2,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,j0,h.q.hv.1,wax0]
      ·linarith only[cm,high.eq,j0,bone,h.q.he.2,q0,h.q.hc,h.q.hi,h.b0,q6,un,h.pay.pos,h.cz,h.q.hL,wax1,j2,j3,la,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (179) with q6|q6
     ·exfalso;linarith only[j5,high.eq,j4,h.q.he.2,hg,q6,wax0]
     ·linarith only[ie,h.pay.floor,cm,j1,q6,h.q.hi,uv,h.q.hv.2,high.eq,g7,h.cz,h.q.hL,wax1,j2,j5,j3,bzero,wax0]
   ·obtain ⟨q8,q1,j2,_⟩:=mixCell
    obtain ⟨q5,q3,j3,_⟩:=jetCell
    rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4,g7⟩|⟨q0,j5,j8,j4,g7⟩
    ·linarith only[j5,av,h.q.hv.2,high.w2,lm,j1,h.q.he.2,cm,high.eq,bone,h.cz,wax1,h.q.hX,j2,uv,j3,h.pay.floor,wax0]
    ·rcases step53 p (1653) with q6|q6
     ·linarith only[j4,j8,h.q.he.2,h.q.hv.1,high.eq,j1,cm,ie,q0,ut,h.cz,wax1,h.q.hX,j2,q6,j3,bzero,wax0]
     ·rcases h.vCases with j0|⟨j0,j7,f3,f0,g5,o1⟩
      ·rcases step53 k (426) with q4|q4
       ·linarith only[q4,lm,high.w2,h.q.hv.2,h.q.he.2,j1,cm,q6,high.eq,av,q0,h.cz,wax1,h.q.hX,j2,j3,bzero,wax0]
       ·linarith only[j4,j0,j8,q4,h.q.ha,high.eq,j1,cm,h.q.he.2,q0,ut,h.cz,wax1,h.q.hX,j2,j3,bzero,wax0]
      ·linarith only[j4,j0,cm,high.eq,high.w2,h.q.hv.2,j1,h.q.he.2,uv,q0,h.cz,wax1,h.q.hX,j2,j7,j3,bzero,wax0]
    ·rcases h.vCases with q6|⟨q6,f2,g1,f8,g9,y1⟩
     ·linarith only[j4,cm,h.q.ha,lm,j1,h.q.he.2,j5,q6,q0,ut,h.cz,wax1,h.q.hX,j2,high.eq,j3,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,j8,high.w2,h.q.he.2,q6,f2]
    ·linarith only[j4,j8,h.q.he.2,high.eq,lm,j1,j5,cm,q0,ut,h.cz,wax1,h.q.hX,j2,ie,j3,bzero,wax0]
    ·linarith only[j4,h.q.he.2,cm,j5,high.eq,j1,j8,lm,q0,ut,h.cz,wax1,h.q.hX,j2,ie,j3,bzero,wax0]
   ·rcases se j1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q8,q1⟩:=mixCell
     obtain ⟨q5,q3⟩:=jetCell
     rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4,g7⟩|⟨q0,j5,j8,j4,g7⟩
     ·linarith only[j5,av,h.q.hv.2,high.w2,h.q.he.2,j1,lm,cm,high.eq,bone,h.cz,h.q.hL,h.q.hX,q1,uv,q3,h.pay.floor,wax0]
     ·linarith only[j4,high.eq,h.q.he.2,h.q.hv.1,j8,j1,cm,ie,q0,ut,h.cz,h.q.hL,h.q.hX,q1,high.w2,q3,bzero,wax0]
     ·linarith only[j4,h.q.hv.2,cm,high.w5,high.w2,j1,h.q.he.2,h.q.hi,uv,q0,h.cz,h.q.hL,h.q.hX,q1,high.eq,q3,bzero,wax0]
     ·linarith only[j4,j8,h.q.he.2,high.eq,lm,j1,j5,cm,q0,ut,h.cz,h.q.hL,h.q.hX,q1,ie,q3,bzero,wax0]
     ·linarith only[j4,j8,cm,j5,h.q.he.2,j1,high.eq,lm,q0,ut,h.cz,h.q.hL,h.q.hX,q1,ie,q3,bzero,wax0]
    ·obtain ⟨q8,q1⟩:=mixCell
     obtain ⟨q5,q3⟩:=jetCell
     linarith only[ge8,h.pay.floor,lm,bone,h.q.hv.2,j1,h.q.he.2,cm,high.w2,av,high.eq,h.cz,h.q.hL,h.q.hX,q1,uv,q3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j1 with q8|⟨q8,q1⟩|q8
   ·linarith only[av,high.eq,w1,f6,w6,q8,h.b0,t9,h.so,t7,bone,un,m2,w4,w9,y2,y3,bzero,j1]
   ·linarith only[h.so,w6,av,f6,high.eq,w1,h.b0,t7,j1,t9,bone,un,m2,q1,w9,y2,y3,bzero,q8]
   ·rcases h.mains60 high with ⟨q5,q3⟩|⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6,f9⟩|⟨q5,q3,j3,j6,f9⟩
    ·linarith only[q3,f6,w1,high.w2,lm,av,t9,j1,high.eq,bone,m2,w4,w9,y2,uv,y3,h.pay.floor,q8]
    ·rcases splitGap53 h.q.hp (by decide) (340) with q0|q0
     ·exfalso;linarith only[h.q.hv.1,w1,h.q.ha,lm,j1,t9,q0]
     ·rcases h.vCases with q6|⟨q6,f2,g1,f8,g9,y1⟩
      ·rcases step53 a (0) with j0|j0
       ·linarith only[j6,lm,f6,j0,high.eq,av,j3,j1,q0,q5,un,m2,w4,w9,y2,y3,bzero,q8]
       ·rcases step53 p (798) with q4|q4
        ·linarith only[j6,t9,h.q.hv.1,f6,high.eq,w1,q3,j1,q5,ut,m2,w4,w9,y2,q4,y3,bzero,q8]
        ·rcases step53 k (725) with q9|q9
         ·linarith only[high.eq,w1,f6,j1,q4,q9,j0,j3,q3,q5,ut,m2,w4,w9,y2,y3,bzero,q8]
         ·linarith only[j6,high.eq,j3,f6,q9,q6,j0,t9,j1,q5,ut,m2,w4,w9,y2,y3,bzero,q8]
      ·rcases splitGap53 h.q.hp (by decide) (341) with j0|j0
       ·exfalso;linarith only[j0,high.w2,f2,high.eq,q6,w1,j1,t9]
       ·linarith only[j6,ie,f6,high.eq,t9,w6,j1,j0,uv,q5,m2,w4,w9,y2,f2,y3,bzero,q8]
    ·rcases h.vCases with q0|⟨q0,j5,j8,j4,g7,o6⟩
     ·rcases step53 i (0) with q6|q6
      ·rcases step53 k (725) with j0|j0
       ·exfalso;linarith only[j1,q0,lm,q6,q3,j0,high.eq,q8]
       ·linarith only[j6,f6,high.eq,h.q.ha,j0,w6,q0,t9,q5,ut,m2,w4,w9,y2,j1,y3,bzero,lm]
      ·exfalso;linarith only[q6,t9,q3,q0]
     ·exfalso;linarith only[j3,w6,high.w2,t9,q0,j5]
    ·linarith only[j6,j3,t9,high.eq,lm,q3,f6,j1,q5,ut,m2,w4,w9,y2,ie,y3,bzero,q8]
    ·linarith only[j6,f6,j1,q3,high.eq,t9,j3,lm,q5,ut,m2,w4,w9,y2,ie,y3,bzero,q8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j1 with q8|⟨q8,q1,j2⟩|q8
   ·linarith only[av,f6,w1,q8,w6,high.eq,h.b0,t9,h.so,t7,bone,un,m2,w4,w9,y2,y3,bzero,j1]
   ·linarith only[t7,j1,w6,av,high.eq,high.w2,h.b0,t9,cm,bone,uv,m2,q1,j2,y2,h.so,y3,bzero,q8]
   ·linarith only[q8,j1,w1,lm,t9,high.eq,h.pay.floor,av,cm,high.w2,bone,m2,w4,w9,y2,uv,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,high.w2,f6,w1,h.b0,t9,h.so,t7,w6,bone,m2,w4,w9,y2,y3,bzero,j1]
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
theorem G32Psi73psiex199a0n0sbL:JRulesB72 .e .psi 32 ⟨2424145445351126966355003038149760,2424145445351126966355003038149760,-2887678510194728286262914332259904,754361603010239140050815990233120,1594745596447080304967723745498240,-2349107199457319445018539735731360,-503361465835491441008143059240640,0,153552809189033244147565347026420,4698214398914638890037079471462720,46419324929874438049857172344640,-545692065305794431979790343128800,-938382191216938801114240638035605,0,115638684278828320073300399120005,0,7518751124500212343246794034345⟩ 49908020064139230938733315280090 27177643399072056024854500891485:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w7:=h.q.hr;have m1:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q7,g4,g2⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1,j2,f1⟩|⟨q8,q1,j2,f1,g8⟩
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6,f9⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q0,q2,erz,ezr,w3,w6,t7,w0,q7,g2,f1,j6,bzero]
     ·linarith only[q2,re,erz,ezr,w3,w6,t7,bone,un,q7,g2,f1,j6,q0]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q0,q2,erz,ezr,w3,w6,t7,w0,q7,g2,f1,f9,bzero]
     ·linarith only[q2,re,erz,ezr,w3,w6,t7,bone,un,q0,q7,g2,f1,f9]
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6,f9⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q0,q2,erz,ezr,w3,w6,t7,w0,q7,g2,g8,j6,bzero]
     ·linarith only[q2,re,erz,ezr,w3,w6,t7,bone,un,q0,q7,g2,g8,j6]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q0,q2,erz,ezr,w3,w6,t7,w0,q7,g2,g8,f9,bzero]
     ·linarith only[q2,re,erz,ezr,w3,w6,t7,bone,un,q0,q7,g2,g8,f9]
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩|⟨q8,q1,j2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3⟩|⟨q5,q3,j3⟩
    ·rcases h.fix with q0|⟨q0,j5,j8⟩
     ·rcases h.noGPay with q6|⟨q6,f2⟩|q6
      ·rcases h.zeros60 with ⟨j0,j7⟩|⟨j0,j7⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩
       ·exfalso;linarith only[q0,j0]
       ·linarith only[w0,h.so,m1,w1,w3,h.b0,j7,t7,q0,ut,w4,q7,q1,q6,q3,bzero,q2]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f4⟩|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[q4,j7]
        ·linarith only[f0,ezr,w0,erz,w3,hz.hw,f3,q0,un,w4,q7,q1,q4,q3,bzero,q2]
        ·linarith only[q4,erz,w1,w3,hz.hw,t8,w7,q0,ut,w4,q7,q1,m1,q3,bzero,q2]
        ·linarith only[m1,w1,w0,w3,ezr,erz,f4,q0,w7,w4,q7,q1,t8,q3,bzero,q2]
        ·linarith only[q4,w1,w0,ezr,erz,w3,t8,f3,q0,ut,w4,q7,q1,q3,bzero,q2]
        ·linarith only[q4,w0,ezr,m1,w3,t8,erz,q0,un,w4,q7,q1,w1,q3,bzero,q2]
        ·linarith only[q4,w0,ezr,m1,w3,t8,erz,q0,un,w4,q7,q1,w1,q3,bzero,q2]
       ·rcases h.zero66 with q4|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[j7,q4]
        ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f7⟩|q9|q9|q9
         ·exfalso;linarith only[q9,q0]
         ·exfalso;linarith only[j7,q9]
         ·linarith only[f0,w7,q0,w3,ezr,erz,un,q6,w0,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[q9,hz.hw,m1,w7,ut,w3,w1,erz,q0,w4,q7,q1,t8,q3,bzero,q2]
         ·linarith only[m1,f7,w1,t8,w3,erz,w0,q0,ut,w4,q7,q1,w7,q3,bzero,q2]
         ·linarith only[q9,t8,f0,w7,w3,erz,w0,q0,ut,w4,q7,q1,w1,q3,bzero,q2]
         ·linarith only[q9,t8,w0,w7,w3,erz,m1,q0,ut,w4,q7,q1,w1,q3,bzero,q2]
         ·linarith only[q9,t8,m1,w7,w3,erz,w0,q0,ut,w4,q7,q1,w1,q3,bzero,q2]
        ·linarith only[f0,q4,ez,q6,w3,w1,f3,q0,ut,w4,q7,q1,erz,q3,bzero,q2]
       ·linarith only[f0,w1,ez,w0,w3,erz,f3,q0,ut,w4,q7,q1,w7,q3,bzero,q2]
       ·rcases h.zero66 with q4|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[j7,q4]
        ·rcases h.vCases with q9|⟨q9,f7,y0,y8,y9,o4⟩
         ·rcases h.alignedZero73 j0 j7 with ⟨j9,alignedPay⟩|⟨⟨j9,y4⟩,alignedPay⟩|⟨j9,alignedPay⟩|⟨j9,alignedPay⟩|⟨j9,alignedPay⟩
          ·rcases alignedPay with f5|f5
           ·linarith only[f0,erz,re,f5,w3,ezr,q9,q6,q0,w4,q7,q1,w7,q3,bzero,q2]
           ·linarith only[m1,f5,t8,w0,w3,q0,w7,erz,ut,w4,q7,q1,w1,q3,bzero,q2]
          ·rcases alignedPay with f5|⟨f5,o2⟩
           ·linarith only[f0,f5,q6,erz,w0,w3,ezr,q0,un,w4,q7,q1,w7,q3,bzero,q2]
           ·linarith only[erz,w1,m1,t8,w3,ezr,o2,q0,w0,w4,q7,q1,w7,q3,bzero,q2]
          ·linarith only[f0,j9,ez,hz.hw,w3,erz,w1,w7,q0,ut,w4,q7,q1,q3,bzero,q2]
          ·rcases alignedPay with f5|f5
           ·linarith only[f0,erz,w0,w7,w3,ezr,q6,q0,un,w4,q7,q1,f5,q3,bzero,q2]
           ·linarith only[f5,hz.hw,ez,w1,w3,erz,m1,w7,q0,ut,w4,q7,q1,q3,bzero,q2]
          ·rcases alignedPay with f5|f5
           ·linarith only[f0,erz,q0,un,w3,w0,q6,ezr,w7,w4,q7,q1,f5,q3,bzero,q2]
           ·linarith only[f5,hz.hw,w1,w3,erz,m1,w7,q0,ut,w4,q7,q1,ez,q3,bzero,q2]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q9
          exfalso;linarith only[vw,t8,q6,q9,vr,f3,w1,q2]
        ·linarith only[f0,ez,w1,q6,w3,f3,q4,erz,q0,ut,w4,q7,q1,q3,bzero,q2]
       ·rcases h.zero66 with q4|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[j7,q4]
        ·rcases h.vCases with q9|⟨q9,f7,y0,y8,y9,o4⟩
         ·rcases h.alignedZero73 j0 j7 with ⟨j9,alignedPay⟩|⟨⟨j9,y4⟩,alignedPay⟩|⟨j9,alignedPay⟩|⟨j9,alignedPay⟩|⟨j9,alignedPay⟩
          ·rcases alignedPay with f5|f5
           ·linarith only[f0,erz,f5,q9,w3,q0,re,q6,ezr,w4,q7,q1,w7,q3,bzero,q2]
           ·linarith only[m1,f5,ut,w3,q0,w7,erz,w0,t8,w4,q7,q1,w1,q3,bzero,q2]
          ·rcases alignedPay with f5|⟨f5,o2⟩
           ·linarith only[f0,erz,w7,re,w3,ezr,q6,q0,un,w4,q7,q1,f5,q3,bzero,q2]
           ·linarith only[o2,w7,m1,t8,w3,ezr,w1,q0,w0,w4,q7,q1,erz,q3,bzero,q2]
          ·linarith only[f0,j9,ez,w3,erz,w1,w7,q0,ut,w4,q7,q1,hz.hw,q3,bzero,q2]
          ·rcases alignedPay with f5|f5
           ·linarith only[f0,erz,w0,w7,w3,ezr,q6,q0,un,w4,q7,q1,f5,q3,bzero,q2]
           ·linarith only[m1,f5,ez,w3,erz,w1,w7,q0,ut,w4,q7,q1,hz.hw,q3,bzero,q2]
          ·rcases alignedPay with f5|f5
           ·linarith only[f0,erz,w0,w7,w3,ezr,q6,q0,un,w4,q7,q1,f5,q3,bzero,q2]
           ·linarith only[m1,f5,ez,w3,erz,w1,w7,q0,ut,w4,q7,q1,hz.hw,q3,bzero,q2]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q9
          exfalso;linarith only[t8,q6,q9,vr,vw,f3,w1,q2]
        ·linarith only[f0,ez,w1,q6,w3,erz,q4,f3,q0,ut,w4,q7,q1,q3,bzero,q2]
      ·exfalso;linarith only[q0,q6]
      ·rcases h.zeros60 with ⟨j0,j7⟩|⟨j0,j7⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩
       ·exfalso;linarith only[q0,j0]
       ·linarith only[q6,m1,ez,ezr,q0,w3,j7,un,t9,w4,q7,q1,w6,q3,bzero,q2]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f4⟩|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[j7,q4]
        ·linarith only[f0,ezr,w0,erz,w3,hz.hw,f3,q0,un,w4,q7,q1,q4,q3,bzero,q2]
        ·linarith only[q4,erz,w1,w3,hz.hw,t8,w7,q0,ut,w4,q7,q1,m1,q3,bzero,q2]
        ·linarith only[q4,un,erz,w3,ezr,m1,w1,q0,w7,w4,q7,q1,w0,q3,bzero,q2]
        ·linarith only[q4,w1,w0,ezr,erz,w3,t8,f3,q0,ut,w4,q7,q1,q3,bzero,q2]
        ·linarith only[q4,w7,q0,w3,t8,erz,w0,ezr,w1,w4,q7,q1,m1,q3,bzero,q2]
        ·linarith only[q4,q0,ezr,m1,w1,w3,t8,erz,w7,w4,q7,q1,w0,q3,bzero,q2]
       ·rcases h.zero66 with q4|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[j7,q4]
        ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f7⟩|q9|q9|q9
         ·exfalso;linarith only[q9,q0]
         ·exfalso;linarith only[j7,q9]
         ·rcases h.zero67 with j9|j9|j9|⟨j9,y4⟩|j9|j9|j9
          ·exfalso;linarith only[j9,q0]
          ·exfalso;linarith only[j9,j7]
          ·linarith only[f0,w7,t8,erz,w3,ezr,j9,q0,w0,w4,q7,q1,q9,q3,bzero,q2]
          ·linarith only[f0,y4,t8,w7,w3,ezr,erz,q0,w0,w4,q7,q1,q9,q3,bzero,q2]
          ·linarith only[f0,j9,t8,w7,w3,ezr,erz,q0,w0,w4,q7,q1,q9,q3,bzero,q2]
          ·linarith only[j9,w7,t8,erz,w3,ezr,f0,q0,w0,w4,q7,q1,q9,q3,bzero,q2]
          ·linarith only[j9,t8,f0,w7,w3,ezr,erz,q0,w0,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[q9,erz,w7,ez,w3,t8,w0,q0,ut,w4,q7,q1,m1,q3,bzero,q2]
         ·linarith only[m1,f7,erz,ez,w3,t8,w7,w0,q0,w4,q7,q1,ut,q3,bzero,q2]
         ·linarith only[q9,erz,t8,f0,w3,w0,w1,ezr,q0,w4,q7,q1,w7,q3,bzero,q2]
         ·linarith only[q9,erz,t8,w1,w3,ut,m1,w0,q0,w4,q7,q1,w7,q3,bzero,q2]
         ·linarith only[q9,t8,m1,erz,w3,ut,w1,w0,q0,w4,q7,q1,w7,q3,bzero,q2]
        ·linarith only[f0,q4,ez,erz,w3,w6,q0,t9,re,w4,q7,q1,ezr,q3,bzero,q2]
       ·linarith only[f0,w1,ez,w0,w3,erz,f3,q0,ut,w4,q7,q1,w7,q3,bzero,q2]
       ·rcases h.alignedZero73 j0 j7 with ⟨q4,alignedPay⟩|⟨⟨q4,f4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
        ·rcases alignedPay with q9|q9
         ·linarith only[f0,hz.hw,ut,t8,w3,q4,w7,q0,erz,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[m1,q9,w0,t8,w3,w1,w7,erz,q0,ut,w4,q7,q1,q3,bzero,q2]
        ·rcases alignedPay with q9|⟨q9,f7⟩
         ·linarith only[q9,f4,w7,q4,erz,w3,ezr,q0,w0,w4,q7,q1,t8,q3,bzero,q2]
         ·linarith only[w1,f7,m1,w7,erz,w3,ezr,q0,w0,w4,q7,q1,t8,q3,bzero,q2]
        ·linarith only[f0,q4,ez,hz.hw,w3,erz,w1,w7,q0,ut,w4,q7,q1,q3,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[f0,q4,t8,w7,w3,ezr,erz,q0,w0,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[q9,hz.hw,ez,w1,w3,erz,m1,w7,q0,ut,w4,q7,q1,q3,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[f0,q4,q0,w0,w3,t8,erz,ezr,w7,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[q9,hz.hw,w1,w3,erz,m1,w7,q0,ut,w4,q7,q1,ez,q3,bzero,q2]
       ·rcases h.alignedZero73 j0 j7 with ⟨q4,alignedPay⟩|⟨⟨q4,f4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
        ·rcases alignedPay with q9|q9
         ·linarith only[f0,hz.hw,ut,t8,w3,q4,w7,q0,erz,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[m1,q9,w0,t8,w3,w1,w7,erz,q0,ut,w4,q7,q1,q3,bzero,q2]
        ·rcases alignedPay with q9|⟨q9,f7⟩
         ·linarith only[f0,f4,w7,t8,w3,ezr,erz,q0,w0,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[f7,m1,w7,t8,w3,ezr,erz,q0,w0,w4,q7,q1,w1,q3,bzero,q2]
        ·linarith only[f0,q4,ez,w3,erz,w1,w7,q0,ut,w4,q7,q1,hz.hw,q3,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[f0,q4,t8,w7,w3,ezr,erz,q0,w0,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[m1,q9,ez,w3,erz,w1,w7,q0,ut,w4,q7,q1,hz.hw,q3,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[f0,q4,t8,w7,w3,ezr,erz,q0,w0,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[m1,q9,ez,w3,erz,w1,w7,q0,ut,w4,q7,q1,hz.hw,q3,bzero,q2]
     ·linarith only[j8,hz.hw,re,az,ez,w3,bone,ezr,t7,erz,un,w4,q7,q1,q3,q2]
    ·rcases h.fix with q0|⟨q0,j5,j8⟩
     ·rcases h.noGPay with q6|⟨q6,f2⟩|q6
      ·rcases h.zeros60 with ⟨j0,j7⟩|⟨j0,j7⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩
       ·exfalso;linarith only[q0,j0]
       ·linarith only[w0,h.so,m1,w1,w3,h.b0,j7,t7,q0,ut,w4,q7,q1,q6,j3,bzero,q2]
       ·linarith only[erz,w0,w1,w3,hz.hw,w7,q0,ut,f0,w4,q7,q1,m1,j3,bzero,q2]
       ·linarith only[q6,w0,w3,ezr,erz,ez,q0,un,f0,w4,q7,q1,m1,j3,bzero,q2]
       ·linarith only[w1,ez,w0,w3,erz,f3,q0,ut,f0,w4,q7,q1,w7,j3,bzero,q2]
       ·linarith only[m1,ez,q6,w3,ezr,q0,erz,w0,un,f0,w4,q7,q1,j3,bzero,q2]
       ·linarith only[ez,m1,w0,w3,ezr,q6,erz,q0,f0,w4,q7,q1,un,j3,bzero,q2]
      ·exfalso;linarith only[q0,q6]
      ·rcases h.zeros60 with ⟨j0,j7⟩|⟨j0,j7⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩
       ·exfalso;linarith only[q0,j0]
       ·linarith only[m1,ez,ezr,q0,w3,j7,un,t9,q6,w4,q7,q1,w6,j3,bzero,q2]
       ·linarith only[erz,w0,w1,w3,hz.hw,w7,q0,ut,f0,w4,q7,q1,m1,j3,bzero,q2]
       ·linarith only[t9,ez,erz,w3,w0,q0,ezr,un,f0,w4,q7,q1,m1,j3,bzero,q2]
       ·linarith only[w1,ez,w0,w3,erz,f3,q0,ut,f0,w4,q7,q1,w7,j3,bzero,q2]
       ·linarith only[q6,ez,w0,w3,erz,ezr,q0,re,f0,w4,q7,q1,m1,j3,bzero,q2]
       ·linarith only[q6,ez,w0,w3,ezr,erz,q0,un,f0,w4,q7,q1,m1,j3,bzero,q2]
     ·linarith only[hz.hw,re,az,ez,w3,bone,ezr,t7,erz,un,j8,w4,q7,q1,j3,q2]
   ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3⟩|⟨q5,q3,j3⟩
    ·rcases h.fix with q0|⟨q0,j5,j8⟩
     ·linarith only[w7,ut,erz,t6,w3,av,re,q0,w0,t7,w4,q7,j2,q3,bzero,q2]
     ·linarith only[hz.hw,re,az,ez,w3,bone,ezr,t7,erz,un,j8,w4,q7,j2,q3,q2]
    ·linarith only[w7,ezr,erz,t6,w3,av,re,bone,w0,t7,w4,q7,j2,j3,bzero,q2]
  ·have mixZ:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3⟩
    ·rcases h.noGPay with q0|⟨q0,j5⟩|q0
     ·linarith only[w0,ez,az,hz.hw,w3,q0,w1,t7,um,bone,w4,q7,q1,q3,bzero,q2]
     ·linarith only[j5,hz.hw,ez,az,w7,w3,erz,w0,bone,ezr,w4,q7,q1,q3,t6,q2]
     ·rcases h.fix with q6|⟨q6,f2,g1⟩
      ·linarith only[q0,w7,ez,az,hz.hw,w3,erz,w0,q6,ut,w4,q7,q1,q3,bzero,q2]
      ·linarith only[g1,hz.hw,ez,az,w7,w3,erz,w1,bone,w4,q7,q1,ezr,q3,q0,q2]
  ·have mixZ:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3⟩
    ·linarith only[rb,hz.hw,ez,ezr,w3,uv,erz,um,bone,w4,q7,q1,q3,bzero,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3⟩|⟨q5,q3,j3⟩|⟨q5,q3⟩
    ·rcases h.vCases with q0|⟨q0,j5,j8,j4,g7,o6⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with q6|q6
      ·exfalso;linarith only[q6,w0,kwz,ez,q2]
      ·rcases h.uCases with j0|⟨j0,j7,f3,f0,g5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
        ·linarith only[j0,q6,q0,w3,h.b0,h.so,w6,t7,q4,w4,q7,j2,t9,j3,bzero,q8]
        ·linarith only[un,q6,q0,w3,h.b0,q4,w6,t7,bone,h.so,w4,q7,j2,t9,j3,q8]
       ·rcases h.fix with q4|⟨q4,f4,g0⟩
        ·exfalso;linarith only[j7,q4]
        ·linarith only[bone,f3,q6,w3,g5,g0,t7,q0,ez,w4,q7,j2,um,j3,t9,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[kz,ez,w6,w3,kwz,t7,uv,g7,w4,q7,j2,q0,j3,bzero,q2]
    ·linarith only[kz,kwz,ez,w3,w6,uk,t7,bone,w4,q7,j2,uv,j3,bzero,q2]
    ·exfalso;linarith only[q8,q5]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3⟩|⟨q5,q3,j3⟩|⟨q5,q3⟩
    ·linarith only[kz,kwz,ez,w3,w6,uk,t7,bone,w4,q7,j2,uv,j3,bzero,q2]
    ·linarith only[kz,kwz,ez,w3,w6,uk,t7,bone,w4,q7,j2,uv,j3,bzero,q2]
    ·exfalso;linarith only[q8,q5]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3⟩|⟨q5,q3,j3⟩|⟨q5,q3⟩
    ·exfalso;linarith only[q5,q8]
    ·exfalso;linarith only[q5,q8]
    ·linarith only[ez,kwz,w3,w6,uk,t7,uv,bone,w4,q7,q1,kz,q3,bzero,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have w0:=h.q.hv.1;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,g4⟩|⟨q2,q7,g4⟩|⟨q2,q7⟩
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·rcases hf with q5|q5
    ·linarith only[w6,q5,ie,t8,m5,w3,m4,t7,uk,bone,w4,q7,q1,um,jetCost,bzero,hg]
    ·linarith only[q2,q5,w6,m5,h.q.ha,w3,m4,t8,w0,t7,av,bone,w4,q7,q1,jetCost,bzero,hg]
   ·rcases hf with q5|q5
    ·linarith only[m5,q8,ie,w0,w3,m4,q5,t7,uv,bone,w4,q7,j2,t8,jetCost,bzero,hg]
    ·linarith only[m5,q2,w0,t8,w6,w3,m4,av,q5,t7,bone,un,w4,q7,j2,jetCost,bzero,hg]
   ·exfalso;linarith only[q2,q8]
   ·exfalso;linarith only[q2,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q2,q8]
   ·rcases hf with q5|q5
    ·linarith only[m5,q2,w0,w3,m4,ie,q5,t7,uv,bone,w4,q7,j2,t8,jetCost,bzero,hg]
    ·linarith only[m5,q2,w0,t8,w6,w3,m4,av,q5,t7,bone,un,w4,q7,j2,jetCost,bzero,hg]
   ·exfalso;linarith only[q2,q8]
   ·exfalso;linarith only[q2,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·rcases hf with q5|q5
    ·linarith only[t7,m5,q5,ie,w0,w3,m4,hg,uv,bone,q1,g4,j2,t8,jetCost,bzero,q2]
    ·linarith only[t7,m5,q5,w0,t8,w6,w3,m4,av,hg,un,bone,q1,g4,j2,jetCost,bzero,q8]
   ·linarith only[hw,t6,ie,her,gr,uv,cm,w6,av,bone,w4,g4,q1,um,jetCost,bzero,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q8,q2]
   ·linarith only[hw,t6,ie,uv,her,gr,bone,cm,av,w6,w4,g4,q1,um,jetCost,bzero,q2]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q8,q2]
   ·linarith only[hw,t6,ie,uv,her,gr,av,cm,w6,bone,w4,q7,q1,um,jetCost,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pos;have t8:=h.q.he.1;have w0:=h.q.hv.1;have w3:=h.q.hc;have w6:=h.q.hi;have w7:=h.q.hr;have w8:=h.q.ha;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=w7;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j1|j1
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j1 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q8,q1⟩:=mixCell
    obtain ⟨q5,q3⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t8,m5,w8,q0,w3,m4,w6,w0,t7,av,bone,q5,wax1,q1,q3,lmu,bzero,hg]
    ·linarith only[m5,hk,w0,q0,w3,m4,ie,t7,uv,bone,q5,wax1,q1,t8,q3,lmu,bzero,hg]
   ·obtain ⟨q8,q1,j2,f1⟩:=mixCell
    obtain ⟨q5,q3,j3,j6⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t8,m5,w8,q0,w3,m4,w6,w0,t7,av,bone,wax3,q5,hg,f1,j6,bzero,wax1]
    ·linarith only[m5,hk,w0,q0,w3,m4,ie,t7,uv,bone,wax3,q5,hg,f1,t8,j6,bzero,wax1]
   ·obtain ⟨q8,q1,j2,f1⟩:=mixCell
    obtain ⟨q5,q3,j3,j6⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t8,m5,w8,q5,w3,m4,w6,w0,t7,av,bone,hg,q0,f1,j6,lmu,bzero,wax3]
    ·have q6:=q0
     have j0:=q0
     rcases step53 k (5) with q4|q4
     ·linarith only[hk,ie,m5,wax0,w3,q4,lmu,t7,um,bone,hg,q0,f1,m4,w0,j6,bzero,wax3]
     ·linarith only[q4,hk,w6,wax0,w3,ie,t7,uv,bone,hg,q0,f1,lmu,t8,j6,bzero,wax3]
   ·obtain ⟨q8,q1,j2⟩:=mixCell
    obtain ⟨q5,q3,j3⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t8,m5,ie,q0,w3,m4,w6,un,t7,av,bone,j3,cm,j2,w7,lmu,bzero,wax2]
    ·have q6:=q0
     have j0:=q0
     rcases splitGap53 h.modT (by decide) (0) with q4|q4
     ·linarith only[m5,t8,w6,j1,hk,m4,ie,t7,q4,j3,cm,j2,wax0,ur,w7,bzero,wax2]
     ·linarith only[hk,h.q.hs,t8,q4,w6,j1,un,ie,t7,bone,j3,cm,j2,wax0,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q8|q8
   ·rcases nu2 with q5|q5
    ·rcases nu with q0|q0
     ·linarith only[hk,t8,m5,w8,q8,w0,m4,w6,cm,t7,av,bone,y2,y,hL,lmu3,q0,y3,q5,bzero,j1]
     ·linarith only[cm,hk,w6,q0,w8,q8,m5,m4,t8,w0,bone,y,w7,lmu3,t7,y2,av,y3,q5,bzero,j1]
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,w6,q5,w8,q8,m5,m4,t8,un,bone,y2,lmu3,w7,y,t7,av,y3,q0,bzero,j1]
     ·linarith only[cm,hk,w6,q5,ie,q8,m5,m4,t8,un,bone,y2,w7,y,t7,q0,av,y3,lmu3,bzero,j1]
   ·rcases nu2 with q5|q5
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,w6,q8,w8,q5,m5,m4,t8,w0,lmu3,bone,lmu2,y,y2,q0,av,y3,t7,bzero,j1]
     ·linarith only[cm,hk,w6,w8,q5,m5,m4,t8,w0,bone,y,w7,lmu2,t7,y2,av,y3,q0,bzero,j1]
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,w6,w8,q0,m5,m4,t8,un,bone,y2,lmu,w7,y,t7,av,y3,q5,bzero,j1]
     ·rcases h.bucket hg with q6|⟨q6,f2⟩|⟨q6,f2⟩|⟨q6,f2⟩
      ·exfalso;linarith only[q6,j1]
      ·linarith only[m5,t8,w6,q8,ie,hk,m4,f2,t7,bone,y2,ur,y,lmu3,q0,w7,y3,q5,bzero,j1]
      ·linarith only[m5,f2,w6,q8,t8,hk,m4,ie,t7,bone,y2,ur,y,lmu3,q0,w7,y3,q5,bzero,q6]
      ·linarith only[m5,t8,w6,f2,q8,hk,m4,ie,t7,bone,y2,ur,y,lmu3,q0,w7,y3,q5,bzero,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w8:=h.q.ha;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j1|⟨j1,f6⟩|⟨j1,f6⟩|⟨j1,f6⟩
  ·have oneAll:=mainBands73 (by decide) (one j1) (mainY j1) (mainJ j1)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,m4,w1,w0,m5,w8,wax0,hg]
   ·exfalso;linarith only[w0,hw,w1,w8,m5,m4,wax0,high.eq,hg]
   ·obtain ⟨q8,q1,j2⟩:=mixCell
    obtain ⟨q5,q3,j3⟩:=jetCell
    linarith only[hw,high.eq,bone,w0,w8,m5,w3,m4,av,hg,ie,t7,wax1,wax2,j2,j3,bzero,wax0]
   ·obtain ⟨q8,q1⟩:=mixCell
    obtain ⟨q5,q3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (14) with q6|q6
     ·rcases step53 r (28) with j0|j0
      ·exfalso;linarith only[m5,high.eq,w0,w8,j0,m4,w1,hg,wax0]
      ·linarith only[hg,t7,q0,av,j0,w3,m4,wax0,q6,m5,high.eq,w0,w4,wax1,q1,q3,bzero,la]
     ·rcases h.uCases with j0|⟨j0,j7,f3,f0,g5⟩
      ·linarith only[q6,j0,t8,w6,cm,j1,m4,wax0,t7,q0,w4,wax1,q1,m5,q3,bzero,ie]
      ·rcases step53 r (30) with q4|q4
       ·exfalso;linarith only[hg,m5,high.eq,q6,f3,ie,m4,q4,w0,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (15) with q9|q9
        ·linarith only[w6,q4,q0,cm,uv,j1,m4,wax0,m5,t7,w0,w4,wax1,q1,q9,q3,bzero]
        ·linarith only[w6,q9,t8,q0,m5,cm,j1,m4,wax0,uv,w0,w4,wax1,q1,t7,q3,bzero]
    ·rcases splitGap53 h.q.hp (by decide) (14) with q6|q6
     ·rcases step53 r (28) with j0|j0
      ·exfalso;linarith only[high.eq,w1,w8,j0,m4,hg,m5,w0,wax0]
      ·linarith only[hg,t7,un,av,q0,w3,m4,wax0,bone,w1,high.eq,j0,w4,wax1,q1,q3,q6,la]
     ·linarith only[q0,t8,un,w6,j1,bone,m4,wax0,t7,q6,w4,wax1,q1,m5,q3,cm,ie]
   ·obtain ⟨q8,q1,j2,f1⟩:=mixCell
    obtain ⟨q5,q3,j3,j6⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (25) with q6|q6
     ·linarith only[q6,high.eq,m4,w0,w8,w3,m5,t7,hg,ie,av,q0,wax1,wax3,f1,j6,bzero,wax0]
     ·rcases h.uCases with j0|⟨j0,j7,f3,f0,g5⟩
      ·rcases step53 k (19) with q4|q4
       ·linarith only[t7,w0,m5,j0,q4,q6,j1,m4,ie,cm,q0,wax1,wax3,f1,j6,bzero,wax0]
       ·linarith only[ie,t8,q4,q0,w6,av,w3,hg,t7,high.eq,j0,wax1,wax3,f1,j6,bzero,wax0]
      ·rcases step53 r (27) with q4|q4
       ·linarith only[m5,wax0,um,f3,w3,ie,w0,hg,m4,high.eq,q0,wax1,wax3,f1,t7,j6,bzero,q4]
       ·linarith only[q4,ie,um,t7,w6,j1,m4,t8,m5,cm,q0,wax1,wax3,f1,j6,bzero,wax0]
    ·rcases step53 r (25) with q6|q6
     ·linarith only[bone,high.eq,m4,w0,w8,q0,w3,m5,t7,hg,ie,un,wax1,wax3,f1,j6,q6,wax0]
     ·rcases step53 k (19) with j0|j0
      ·linarith only[q0,bone,m5,un,j0,q6,j1,m4,ie,cm,t7,wax1,wax3,f1,j6,w0,wax0]
      ·linarith only[ie,t8,j0,un,bone,av,w3,hg,q0,high.eq,t7,wax1,wax3,f1,j6,w6,wax0]
   ·obtain ⟨q8,q1,j2⟩:=mixCell
    obtain ⟨q5,q3,j3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (22) with q6|q6
     ·rcases splitGap53 h.q.hp (by decide) (10) with j0|j0
      ·exfalso;linarith only[w1,w0,j0,w8,high.eq,t9,m4,hg,m5,wax0]
      ·exfalso;linarith only[ie,high.eq,w0,q6,w8,m5,m4,hg,j0,wax0]
     ·rcases h.uCases with j0|⟨j0,j7,f3,f0,g5⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with q4|q4
       ·rcases h.vCases with q9|⟨q9,f7,y0,y8,y9,o4⟩
        ·linarith only[w6,t7,m5,cm,j1,m4,q9,q4,q6,j0,q0,w4,wax2,j2,j3,bzero,wax0]
        ·exfalso;linarith only[high.eq,y8,f7,t9,q4,hg,wax0]
       ·rcases step53 k (21) with q9|q9
        ·linarith only[cm,j0,t7,ie,j1,m5,q4,m4,q9,q0,w4,wax2,j2,w0,j3,bzero,wax0]
        ·linarith only[ie,t8,q9,t7,w6,j1,q4,cm,q0,w4,wax2,j2,j0,j3,bzero,wax0]
      ·rcases step53 k (21) with q4|q4
       ·rcases step53 e (0) with q9|q9
        ·exfalso;linarith only[high.eq,q9,q4,w0,m5,m4,hg,f3,ie,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (11) with j9|j9
         ·exfalso;linarith only[high.eq,t9,w0,j9,m4,m5,hg,f3,w1,wax0]
         ·linarith only[cm,q4,um,j9,j1,m5,q9,w0,t7,m4,q0,w4,wax2,j2,j3,bzero,wax0]
       ·rcases h.fix with q9|⟨q9,f7,y0⟩
        ·exfalso;linarith only[j7,q9]
        ·rcases step53 r (24) with j9|j9
         ·exfalso;linarith only[high.eq,j9,q4,f3,hg,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (12) with f5|f5
          ·linarith only[y0,high.eq,q0,bone,cm,j1,j9,q4,uv,f5,w6,w4,wax2,j2,f7,j3,wax0]
          ·linarith only[y0,high.eq,bone,q0,f5,ie,j1,w6,uv,q4,w4,wax2,j2,cm,j3,t8,wax0]
    ·rcases step53 r (22) with q6|q6
     ·rcases splitGap53 h.q.hp (by decide) (10) with j0|j0
      ·exfalso;linarith only[j0,w8,high.eq,t9,m4,hg,m5,w1,w0,wax0]
      ·exfalso;linarith only[high.eq,w0,w8,m5,m4,hg,j0,ie,q6,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (11) with j0|j0
      ·rcases h.vCases with q4|⟨q4,f4,g0,g3,g6,y5⟩
       ·linarith only[q0,t7,m5,bone,j1,m4,q4,j0,q6,un,w6,w4,wax2,j2,j3,cm,wax0]
       ·exfalso;linarith only[q0,g6,un]
      ·rcases step53 k (21) with q4|q4
       ·linarith only[bone,un,t7,q0,j1,m5,j0,m4,q4,ie,w4,wax2,j2,w0,j3,cm,wax0]
       ·linarith only[q0,t8,t7,w6,j1,j0,un,bone,ie,w4,wax2,j2,q4,j3,cm,wax0]
   ·obtain ⟨q8,q1,j2,_⟩:=mixCell
    obtain ⟨q5,q3,j3,_⟩:=jetCell
    rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4,g7⟩|⟨q0,j5,j8,j4,g7⟩
    ·linarith only[j5,w6,t6,w8,lm,j1,ie,bone,t8,cm,av,wax1,wax2,j2,j3,high.eq,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q6|q6
     ·linarith only[j4,av,lm,j5,q6,high.eq,w3,w1,t9,q0,un,wax1,wax2,j2,j3,bzero,wax0]
     ·rcases step53 p (79) with j0|j0
      ·rcases h.vCases with q4|⟨q4,f4,g0,g3,g6,y5⟩
       ·linarith only[j4,high.eq,q4,j0,q6,j1,cm,ie,q0,ut,wax1,wax2,j2,j5,j3,bzero,wax0]
       ·exfalso;linarith only[j4,j0,high.w2,q4,high.eq,j1,w1,f4,wax0]
      ·linarith only[t8,high.eq,w6,q6,j1,cm,j0,ie,q0,ut,wax1,wax2,j2,j5,j3,bzero,wax0]
    ·rcases h.vCases with q6|⟨q6,f2,g1,f8,g9,y1⟩
     ·linarith only[j4,high.eq,cm,w8,j1,w6,j5,lm,q0,ut,wax1,wax2,j2,q6,j3,bzero,wax0]
     ·exfalso;linarith only[high.w2,w6,q6,t9,j8,f2]
    ·linarith only[j4,w0,j5,high.eq,ie,j1,lm,cm,t8,q0,ut,wax1,wax2,j2,j3,bzero,wax0]
    ·linarith only[j4,w0,cm,t8,high.eq,j1,ie,j5,lm,q0,ut,wax1,wax2,j2,j3,bzero,wax0]
   ·rcases se j1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q8,q1⟩:=mixCell
     obtain ⟨q5,q3⟩:=jetCell
     rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4,g7⟩|⟨q0,j5,j8,j4,g7⟩
     ·linarith only[j5,w6,t8,t6,ie,j1,lm,cm,w8,bone,av,w4,y7,q1,q3,high.eq,wax0]
     ·linarith only[j4,w6,high.eq,t8,j5,j1,cm,w0,q0,ut,w4,y7,q1,high.w2,q3,bzero,wax0]
     ·linarith only[j4,w6,cm,high.w5,high.w2,j1,ie,lm,q0,ut,w4,y7,q1,high.eq,q3,bzero,wax0]
     ·linarith only[j4,w0,cm,high.eq,ie,j5,j1,t8,lm,q0,ut,w4,y7,q1,q3,bzero,wax0]
     ·linarith only[j4,cm,t8,j5,high.eq,j1,w0,lm,q0,ut,w4,y7,q1,ie,q3,bzero,wax0]
    ·obtain ⟨q8,q1⟩:=mixCell
     obtain ⟨q5,q3⟩:=jetCell
     linarith only[ge8,t6,high.eq,lm,w6,ie,j1,t8,cm,high.w2,av,bone,w4,wax1,q1,q3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j1 with q8|⟨q8,q1⟩|q8
   ·linarith only[w0,high.eq,t8,f6,w8,q8,m4,w6,m5,t7,av,bone,w4,y,y2,y3,bzero,j1]
   ·linarith only[m5,w6,av,f6,high.eq,t8,m4,t7,j1,w0,bone,un,q1,y,y2,y3,bzero,q8]
   ·rcases h.fix with q5|⟨q5,q3,j3⟩
    ·rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4,g7⟩|⟨q0,j5,j8,j4,g7⟩
     ·exfalso;linarith only[q0,q5]
     ·linarith only[j4,av,t8,f6,high.eq,w6,j1,ie,lm,q5,ut,w4,y,y2,y3,bzero,q8]
     ·linarith only[j4,f6,j1,lm,high.w2,high.eq,j5,t7,q5,ut,w4,y,y2,w6,y3,bzero,q8]
     ·linarith only[j4,w0,j1,t8,ie,lm,f6,high.eq,q5,ut,w4,y,y2,j5,y3,bzero,q8]
     ·linarith only[j4,f6,high.eq,j1,lm,w0,ie,j5,t8,q5,ut,w4,y,y2,y3,bzero,q8]
    ·linarith only[j3,f6,t8,j1,w6,lm,high.w2,ie,bone,t7,high.eq,av,w4,y,y2,y3,q8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j1 with q8|⟨q8,q1,j2⟩|q8
   ·linarith only[w0,f6,t8,q8,w8,high.eq,m4,w6,m5,t7,av,bone,w4,y,y2,y3,bzero,j1]
   ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
    ·linarith only[t7,f6,w6,av,t8,high.eq,high.w2,m4,w0,j1,q5,m5,q1,y,y2,y3,bzero,q8]
    ·linarith only[q5,f6,w6,av,t8,high.eq,high.w2,m4,bone,m5,un,t7,q1,y,y2,y3,w0,j1]
   ·linarith only[q8,j1,w6,lm,high.eq,ie,t6,t8,cm,high.w2,av,bone,w4,y,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[w6,high.eq,t8,w8,f6,lm,m4,ie,m5,t7,av,bone,w4,y,y2,y3,bzero,cm]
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
theorem G64Psi73psiex324a0n0sb:JRulesB72 .e .psi 64 ⟨113129272713454912,113129272713454912,-166863613703488512,26371911888789996,80740689150353684,-107112601039143680,-20989676486008852,0,5390488457454489,166863613703488512,2491070810199296,-29875506332172416,-43683178215048341,0,4106808900900186,0,1078257479862881⟩ 2012646681913570 1368936300300062:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w7:=h.q.hr;have m1:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q7,g4,g2⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1,j2,f1⟩|⟨q8,q1,j2,f1,g8⟩
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6,f9⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,w6,erz,w0,w3,ezr,t7,q0,q7,g2,f1,j6,bzero]
     ·linarith only[q2,re,erz,ezr,w3,w6,t7,bone,un,q7,g2,f1,j6,q0]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,w6,erz,w0,w3,ezr,t7,q0,q7,g2,f1,f9,bzero]
     ·linarith only[q2,re,erz,ezr,w3,w6,t7,bone,un,q0,q7,g2,f1,f9]
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6,f9⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,w6,erz,w0,w3,ezr,t7,q0,q7,g2,g8,j6,bzero]
     ·linarith only[q2,re,erz,ezr,w3,w6,t7,bone,un,q0,q7,g2,g8,j6]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,w6,erz,w0,w3,ezr,t7,q0,q7,g2,g8,f9,bzero]
     ·linarith only[q2,re,erz,ezr,w3,w6,t7,bone,un,q0,q7,g2,g8,f9]
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩|⟨q8,q1,j2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3⟩|⟨q5,q3,j3⟩
    ·rcases h.noGPay with q0|⟨q0,j5⟩|q0
     ·linarith only[w0,ez,az,hz.hw,w3,q0,w1,t7,um,bone,w4,q7,q1,q3,bzero,q2]
     ·linarith only[j5,hz.hw,ez,az,w7,w3,erz,w1,bone,ezr,w4,q7,q1,q3,t6,q2]
     ·rcases h.fix with q6|⟨q6,f2,g1⟩
      ·rcases h.zeros60 with ⟨j0,j7⟩|⟨j0,j7⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩
       ·exfalso;linarith only[j0,q6]
       ·linarith only[q0,m1,ez,ezr,q6,w3,j7,un,t8,w4,q7,q1,w6,q3,bzero,q2]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f4⟩|q4|q4|q4
        ·exfalso;linarith only[q4,q6]
        ·exfalso;linarith only[q4,j7]
        ·linarith only[f0,ezr,w0,erz,w3,hz.hw,f3,q6,un,w4,q7,q1,q4,q3,bzero,q2]
        ·linarith only[q4,erz,w1,w3,hz.hw,w7,t8,q6,ut,w4,q7,q1,m1,q3,bzero,q2]
        ·linarith only[q4,un,w1,w3,ezr,m1,f4,q6,erz,w4,q7,q1,t8,q3,bzero,q2]
        ·linarith only[q4,w1,w0,ezr,q6,w3,erz,t8,f3,ut,w4,q7,q1,q3,bzero,q2]
        ·linarith only[q4,w1,un,w3,t8,erz,w0,ezr,q6,w4,q7,q1,m1,q3,bzero,q2]
        ·linarith only[q4,q6,m1,erz,w0,w3,t8,un,w1,w4,q7,q1,ezr,q3,bzero,q2]
       ·rcases h.zero66 with q4|q4|q4|q4
        ·exfalso;linarith only[q4,q6]
        ·exfalso;linarith only[j7,q4]
        ·rcases h.vCases with q9|⟨q9,f7,y0,y8,y9,o4⟩
         ·rcases h.alignedZero73 j0 j7 with ⟨j9,alignedPay⟩|⟨⟨j9,y4⟩,alignedPay⟩|⟨j9,alignedPay⟩|⟨j9,alignedPay⟩|⟨j9,alignedPay⟩
          ·rcases alignedPay with f5|f5
           ·linarith only[f0,w7,t8,erz,w3,ezr,j9,q6,w0,w4,q7,q1,f5,q3,bzero,q2]
           ·linarith only[f5,w0,w7,t8,w3,erz,m1,q6,ut,w4,q7,q1,w1,q3,bzero,q2]
          ·rcases alignedPay with f5|⟨f5,o2⟩
           ·linarith only[f0,y4,t8,w7,w3,ezr,erz,q6,w0,w4,q7,q1,f5,q3,bzero,q2]
           ·linarith only[m1,o2,w7,w1,w3,w0,erz,q6,ut,w4,q7,q1,t8,q3,bzero,q2]
          ·linarith only[f0,j9,t8,w3,ezr,w7,erz,q6,ut,w4,q7,q1,w1,q3,bzero,q2]
          ·rcases alignedPay with f5|f5
           ·linarith only[j9,w7,t8,erz,w3,ezr,f0,q6,w0,w4,q7,q1,f5,q3,bzero,q2]
           ·linarith only[f5,erz,w1,w3,w0,m1,t8,q6,ut,w4,q7,q1,w7,q3,bzero,q2]
          ·rcases alignedPay with f5|f5
           ·linarith only[j9,w7,f0,t8,w3,ezr,erz,q6,w0,w4,q7,q1,f5,q3,bzero,q2]
           ·linarith only[f5,t8,m1,erz,w3,w0,w1,q6,ut,w4,q7,q1,w7,q3,bzero,q2]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q9
          linarith only[f0,vr,ez,erz,w3,w6,ut,uv,q6,w4,q7,q1,f7,q3,bzero,q2]
        ·linarith only[f0,q4,ez,erz,w3,w6,q6,un,h.q.he.2,w4,q7,q1,ezr,q3,bzero,q2]
       ·linarith only[f0,w1,w0,erz,w3,f3,ez,q6,ut,w4,q7,q1,w7,q3,bzero,q2]
       ·rcases h.vCases with q4|⟨q4,f4,g0,g3,g6,y5⟩
        ·rcases h.neg hz with q9|⟨q9,f7⟩
         ·rcases h.alignedZero73 j0 j7 with ⟨j9,alignedPay⟩|⟨⟨j9,y4⟩,alignedPay⟩|⟨j9,alignedPay⟩|⟨j9,alignedPay⟩|⟨j9,alignedPay⟩
          ·rcases alignedPay with f5|f5
           ·linarith only[f0,hz.hw,ut,t8,w3,j9,w7,q6,erz,w4,q7,q1,f5,q3,bzero,q2]
           ·linarith only[m1,f5,w0,ez,w3,t8,w7,q6,ut,w4,q7,q1,erz,q3,bzero,q2]
          ·rcases alignedPay with f5|⟨f5,o2⟩
           ·linarith only[y4,w7,j9,t8,w3,ezr,erz,q6,w0,w4,q7,q1,f5,q3,bzero,q2]
           ·linarith only[o2,m1,w7,t8,w3,ezr,erz,q6,w0,w4,q7,q1,w1,q3,bzero,q2]
          ·linarith only[f0,j9,t8,w0,w3,erz,w7,q6,ut,w4,q7,q1,w1,q3,bzero,q2]
          ·rcases alignedPay with f5|f5
           ·linarith only[j9,w7,t8,erz,w3,ezr,f0,q6,w0,w4,q7,q1,f5,q3,bzero,q2]
           ·linarith only[f5,hz.hw,t8,w1,w3,erz,m1,q6,ut,w4,q7,q1,w7,q3,bzero,q2]
          ·rcases alignedPay with f5|f5
           ·linarith only[j9,w7,t8,erz,w3,ezr,f0,q6,w0,w4,q7,q1,f5,q3,bzero,q2]
           ·linarith only[f5,hz.hw,t8,w1,w3,erz,m1,q6,ut,w4,q7,q1,w7,q3,bzero,q2]
         ·rcases h.zero67 with j9|j9|j9|⟨j9,y4⟩|j9|j9|j9
          ·exfalso;linarith only[q6,j9]
          ·exfalso;linarith only[j9,j7]
          ·linarith only[m1,q6,w6,re,ut,w3,q4,j9,w7,q9,w4,q7,q1,q3,bzero,q2]
          ·linarith only[re,y4,t8,m1,w3,q9,w6,q4,q6,ut,w4,q7,q1,q3,bzero,q2]
          ·linarith only[re,j9,t8,q9,w3,av,w6,q4,q6,un,w4,q7,q1,q3,bzero,q2]
          ·linarith only[j9,t8,w6,q9,w3,m1,re,q4,q6,ut,w4,q7,q1,q3,bzero,q2]
          ·linarith only[j9,t8,w6,q9,w3,m1,re,q4,q6,ut,w4,q7,q1,q3,bzero,q2]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
         linarith only[f0,q0,ez,t8,w3,w6,vr,uv,q6,w4,q7,q1,f4,q3,bzero,q2]
       ·rcases h.vCases with q4|⟨q4,f4,g0,g3,g6,y5⟩
        ·rcases h.alignedZero73 j0 j7 with ⟨q9,alignedPay⟩|⟨⟨q9,f7⟩,alignedPay⟩|⟨q9,alignedPay⟩|⟨q9,alignedPay⟩|⟨q9,alignedPay⟩
         ·rcases alignedPay with j9|j9
          ·linarith only[f0,erz,ut,w7,w3,q9,hz.hw,q6,t8,w4,q7,q1,j9,q3,bzero,q2]
          ·linarith only[m1,j9,w0,ez,w3,t8,w7,q6,ut,w4,q7,q1,erz,q3,bzero,q2]
         ·rcases alignedPay with j9|⟨j9,y4⟩
          ·linarith only[f0,f7,w7,t8,w3,ezr,erz,q6,w0,w4,q7,q1,j9,q3,bzero,q2]
          ·linarith only[y4,m1,w7,t8,w3,ezr,erz,q6,w0,w4,q7,q1,w1,q3,bzero,q2]
         ·linarith only[f0,q9,t8,hz.hw,w3,erz,w1,q6,ut,w4,q7,q1,w7,q3,bzero,q2]
         ·rcases alignedPay with j9|j9
          ·linarith only[q9,erz,t8,w7,w3,ezr,f0,q6,w0,w4,q7,q1,j9,q3,bzero,q2]
          ·linarith only[j9,w1,t8,hz.hw,w3,erz,m1,q6,ut,w4,q7,q1,w7,q3,bzero,q2]
         ·rcases alignedPay with j9|j9
          ·linarith only[q9,erz,t8,w7,w3,ezr,f0,q6,w0,w4,q7,q1,j9,q3,bzero,q2]
          ·linarith only[j9,w1,w7,hz.hw,w3,erz,m1,q6,ut,w4,q7,q1,t8,q3,bzero,q2]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
         linarith only[f0,q0,ez,t8,w3,w6,vr,uv,q6,w4,q7,q1,f4,q3,bzero,q2]
      ·linarith only[g1,hz.hw,ez,az,w7,w3,erz,w1,bone,w4,q7,q1,ezr,q3,q0,q2]
    ·rcases h.noGPay with q0|⟨q0,j5⟩|q0
     ·linarith only[w0,ez,az,hz.hw,w3,q0,w1,t7,um,bone,w4,q7,q1,j3,bzero,q2]
     ·linarith only[hz.hw,ez,az,w7,w3,erz,w1,bone,ezr,j5,w4,q7,q1,j3,t6,q2]
     ·rcases h.fix with q6|⟨q6,f2,g1⟩
      ·rcases h.zeros60 with ⟨j0,j7⟩|⟨j0,j7⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩|⟨j0,j7,f3,f0⟩
       ·exfalso;linarith only[j0,q6]
       ·linarith only[m1,ez,ezr,q6,w3,j7,un,t8,q0,w4,q7,q1,w6,j3,bzero,q2]
       ·linarith only[erz,w0,w1,w3,hz.hw,m1,q6,ut,f0,w4,q7,q1,w7,j3,bzero,q2]
       ·linarith only[ezr,ez,erz,w3,w6,q6,un,h.q.he.2,f0,w4,q7,q1,m1,j3,bzero,q2]
       ·linarith only[w1,w0,erz,w3,f3,ez,q6,ut,f0,w4,q7,q1,w7,j3,bzero,q2]
       ·linarith only[q0,ez,erz,w3,ezr,w6,q6,un,f0,w4,q7,q1,m1,j3,bzero,q2]
       ·linarith only[q0,ez,w6,w3,ezr,q6,un,t8,f0,w4,q7,q1,m1,j3,bzero,q2]
      ·linarith only[hz.hw,ez,az,w7,w3,erz,w1,bone,g1,w4,q7,q1,ezr,j3,q0,q2]
   ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3⟩|⟨q5,q3,j3⟩
    ·rcases h.noGPay with q0|⟨q0,j5⟩|q0
     ·linarith only[w0,ez,az,hz.hw,w3,q0,w1,t7,um,bone,w4,q7,j2,q3,bzero,q2]
     ·linarith only[hz.hw,ez,az,w7,w3,erz,w1,bone,ezr,j5,w4,q7,j2,q3,t6,q2]
     ·linarith only[w7,ez,az,hz.hw,w3,erz,w1,bone,q0,w4,q7,j2,ezr,q3,bzero,q2]
    ·linarith only[hz.hw,ez,az,t6,w3,erz,w1,ezr,bone,rb,w4,q7,j2,j3,bzero,q2]
  ·have mixZ:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3⟩
    ·rcases h.noGPay with q0|⟨q0,j5⟩|q0
     ·exfalso;linarith only[hz.hw,t8,az,q0,h.b0,w0,w1,h.so,q2]
     ·linarith only[j5,hz.hw,ez,az,w7,w3,erz,w1,bone,ezr,w4,q7,q1,q3,t6,q2]
     ·rcases h.zeros60 with ⟨q6,f2⟩|⟨q6,f2⟩|⟨q6,f2,g1,f8⟩|⟨q6,f2,g1,f8⟩|⟨q6,f2,g1,f8⟩|⟨q6,f2,g1,f8⟩|⟨q6,f2,g1,f8⟩
      ·linarith only[f2,hz.hw,ez,az,w7,w3,erz,w1,bone,w4,q7,q1,ezr,q3,q0,q2]
      ·linarith only[q0,m1,ez,ezr,q6,w3,f2,un,t8,w4,q7,q1,w6,q3,bzero,q2]
      ·linarith only[f8,erz,w0,w1,w3,hz.hw,m1,q6,ut,w4,q7,q1,w7,q3,bzero,q2]
      ·linarith only[f8,ezr,ez,erz,w3,w6,q6,un,h.q.he.2,w4,q7,q1,m1,q3,bzero,q2]
      ·linarith only[f8,w1,w0,erz,w3,g1,ez,q6,ut,w4,q7,q1,w7,q3,bzero,q2]
      ·linarith only[f8,q0,ez,w6,w3,ezr,q6,un,t8,w4,q7,q1,m1,q3,bzero,q2]
      ·linarith only[f8,q0,ez,w6,w3,ezr,q6,un,t8,w4,q7,q1,m1,q3,bzero,q2]
  ·have mixZ:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3⟩
    ·linarith only[rb,hz.hw,ez,ezr,w3,uv,w1,um,bone,w4,q7,q1,q3,bzero,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3⟩|⟨q5,q3,j3⟩|⟨q5,q3⟩
    ·linarith only[ez,kwz,w3,w6,uk,t7,uv,bone,w4,q7,j2,kz,j3,bzero,q2]
    ·linarith only[ez,kwz,w3,w6,uk,t7,uv,bone,w4,q7,j2,kz,j3,bzero,q2]
    ·exfalso;linarith only[q8,q5]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3⟩|⟨q5,q3,j3⟩|⟨q5,q3⟩
    ·linarith only[ez,kwz,w3,w6,uk,t7,uv,bone,w4,q7,j2,kz,j3,bzero,q2]
    ·linarith only[ez,kwz,w3,w6,uk,t7,uv,bone,w4,q7,j2,kz,j3,bzero,q2]
    ·exfalso;linarith only[q8,q5]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3⟩|⟨q5,q3,j3⟩|⟨q5,q3⟩
    ·exfalso;linarith only[q5,q8]
    ·exfalso;linarith only[q5,q8]
    ·linarith only[ez,kwz,w3,w6,uk,t7,uv,bone,w4,q7,q1,kz,q3,bzero,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,g4⟩|⟨q2,q7,g4⟩|⟨q2,q7⟩
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·rcases hf with q5|q5
    ·linarith only[w6,q5,ie,t9,w3,uk,t7,bone,w4,q7,q1,uv,jetCost,bzero,hg]
    ·linarith only[q2,q5,w6,h.so,h.q.hv.1,w3,h.b0,t8,av,t7,bone,un,w4,q7,q1,jetCost,bzero,hg]
   ·rcases hf with q5|q5
    ·linarith only[h.so,q8,ie,w6,w3,h.b0,q5,t7,uv,bone,w4,q7,j2,t8,jetCost,bzero,hg]
    ·linarith only[h.so,q2,h.q.hv.1,t8,w6,w3,h.b0,av,q5,t7,bone,un,w4,q7,j2,jetCost,bzero,hg]
   ·exfalso;linarith only[q2,q8]
   ·exfalso;linarith only[q2,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q2,q8]
   ·rcases hf with q5|q5
    ·linarith only[h.so,q2,w6,w3,h.b0,ie,q5,t7,uv,bone,w4,q7,j2,t8,jetCost,bzero,hg]
    ·linarith only[h.so,q2,h.q.hv.1,t8,w6,w3,h.b0,av,q5,t7,bone,un,w4,q7,j2,jetCost,bzero,hg]
   ·exfalso;linarith only[q2,q8]
   ·exfalso;linarith only[q2,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·linarith only[t7,ie,her,gr,h.b0,w3,t8,w6,uv,bone,q1,g4,j2,h.so,jetCost,bzero,q2]
   ·linarith only[hw,t6,ie,t9,her,gr,av,cm,w6,uv,bone,w4,g4,q1,jetCost,bzero,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q8,q2]
   ·linarith only[hw,t6,ie,av,t9,her,gr,bone,cm,uv,w6,w4,g4,q1,jetCost,bzero,q2]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q8,q2]
   ·linarith only[hw,t6,ie,av,t9,her,gr,uv,cm,w6,bone,w4,q7,q1,jetCost,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pos;have t8:=h.q.he.1;have w3:=h.q.hc;have w6:=h.q.hi;have w7:=h.q.hr;have w8:=h.q.ha;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=w7;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j1|j1
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j1 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q8,q1⟩:=mixCell
    obtain ⟨q5,q3⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t8,m5,w8,q0,w3,m4,ie,w6,t7,av,bone,q5,wax1,q1,q3,lmu,bzero,hg]
    ·linarith only[m5,hk,w6,q0,w3,m4,ie,t7,uv,bone,q5,wax1,q1,t8,q3,lmu,bzero,hg]
   ·obtain ⟨q8,q1,j2,f1⟩:=mixCell
    obtain ⟨q5,q3,j3,j6⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t8,m5,w8,q0,w3,m4,ie,w6,t7,av,bone,wax3,q5,hg,f1,j6,bzero,wax1]
    ·linarith only[m5,hk,w6,q0,w3,m4,ie,t7,uv,bone,wax3,q5,hg,f1,t8,j6,bzero,wax1]
   ·obtain ⟨q8,q1,j2,f1⟩:=mixCell
    obtain ⟨q5,q3,j3,j6⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t8,m5,w8,q5,w3,m4,ie,w6,t7,av,bone,hg,q0,f1,j6,lmu,bzero,wax3]
    ·linarith only[m5,hk,w6,q5,w3,m4,ie,t7,uv,bone,hg,q0,f1,t8,j6,lmu,bzero,wax3]
   ·obtain ⟨q8,q1,j2⟩:=mixCell
    obtain ⟨q5,q3,j3⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,re,m5,uk,q0,j1,m4,ie,w6,t7,av,bone,j3,cm,j2,w7,lmu,bzero,wax2]
    ·have q6:=q0
     have j0:=q0
     rcases splitGap53 h.modT (by decide) (0) with q4|q4
     ·rcases h.vCases with q9|⟨q9,f7,y0,y8,y9,o4⟩
      ·linarith only[h.q.hK,hk,t8,q9,j1,w6,t7,q4,j3,cm,j2,wax0,ur,bzero,wax2]
      ·have vr:=hv q9
       linarith only[m5,hk,uv,j1,m4,w6,ie,t7,q9,q4,j3,cm,j2,wax0,rv,bzero,wax2]
     ·linarith only[h.q.hK,hk,t8,q4,w6,j1,un,ie,t7,bone,j3,cm,j2,wax0,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q8|q8
   ·rcases nu2 with q5|q5
    ·rcases nu with q0|q0
     ·linarith only[hk,t8,m5,w8,q8,w6,m4,ie,cm,t7,av,bone,y2,hL,y,lmu3,q0,y3,q5,bzero,j1]
     ·linarith only[cm,hk,q0,w8,q8,m5,m4,t8,ie,w7,bone,y,w6,t7,lmu3,y2,av,y3,q5,bzero,j1]
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,q5,w8,q8,m5,m4,t8,ie,w7,bone,y2,w6,lmu3,t7,y,av,y3,q0,bzero,j1]
     ·linarith only[cm,hk,q5,uk,q8,m5,m4,re,ie,w7,bone,y2,w6,t7,y,q0,av,y3,lmu3,bzero,j1]
   ·rcases nu2 with q5|q5
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,w6,q8,w8,q5,m5,m4,t8,ie,bone,t7,lmu2,y,y2,q0,av,y3,lmu3,bzero,j1]
     ·linarith only[cm,hk,w8,q5,m5,m4,t8,ie,w7,bone,y,w6,t7,lmu2,y2,av,y3,q0,bzero,j1]
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,w8,q0,m5,m4,t8,ie,w7,bone,y2,w6,lmu,t7,y,av,y3,q5,bzero,j1]
     ·rcases nearDiv53 nuq3 with q6|⟨q6,f2⟩
      ·linarith only[m5,hk,w6,q8,ie,m4,cm,t7,uv,bone,y2,q6,y,lmu3,q0,t8,y3,q5,bzero,j1]
      ·rcases h.bucket hg with j0|⟨j0,j7⟩|⟨j0,j7⟩|⟨j0,j7⟩
       ·exfalso;linarith only[j0,j1]
       ·linarith only[m5,q6,w6,hk,m4,t8,ie,t7,ur,bone,j7,y2,rv,y,q0,y3,q5,bzero,j1]
       ·linarith only[m5,q6,w6,j7,m4,t8,ie,t7,ur,bone,hk,y2,rv,y,q0,y3,q5,bzero,j0]
       ·linarith only[m5,q6,w6,j7,m4,t8,ie,t7,ur,bone,hk,y2,rv,y,q0,y3,q5,bzero,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w8:=h.q.ha;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j1|⟨j1,f6⟩|⟨j1,f6⟩|⟨j1,f6⟩
  ·have oneAll:=mainBands73 (by decide) (one j1) (mainY j1) (mainJ j1)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,m4,w1,w0,m5,w8,wax0,hg]
   ·exfalso;linarith only[w0,w8,w1,wax0,m4,hw,m5,high.eq,hg]
   ·obtain ⟨q8,q1,j2⟩:=mixCell
    obtain ⟨q5,q3,j3⟩:=jetCell
    linarith only[hw,w0,bone,av,ie,m5,w3,m4,w8,hg,high.eq,t7,wax1,wax2,j2,j3,bzero,wax0]
   ·obtain ⟨q8,q1⟩:=mixCell
    obtain ⟨q5,q3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (57) with q6|q6
     ·linarith only[ie,high.eq,w0,w8,m5,w3,m4,q6,hg,t7,av,q0,w4,wax1,q1,q3,bzero,wax0]
     ·rcases h.uCases with j0|⟨j0,j7,f3,f0,g5⟩
      ·rcases h.vCases with q4|⟨q4,f4,g0,g3,g6,y5⟩
       ·rcases step53 k (35) with q9|q9
        ·linarith only[t7,w0,m5,j0,q9,q6,j1,m4,ie,cm,q0,w4,wax1,q1,q3,bzero,wax0]
        ·linarith only[cm,q6,w6,q0,t7,j1,q9,q4,wax0,j0,w4,wax1,q1,q3,bzero,ie]
       ·linarith only[q4,m5,hg,j0,w6,t7,w3,m4,f4,wax0,high.eq,q0,w4,wax1,q1,q3,bzero,ie]
      ·rcases step53 r (59) with q4|q4
       ·linarith only[t7,m5,q4,um,ie,w3,m4,wax0,f3,hg,high.eq,q0,w4,wax1,q1,w0,q3,bzero]
       ·linarith only[t8,q4,q0,cm,uv,j1,m4,wax0,m5,w6,w0,w4,wax1,q1,t7,q3,bzero]
    ·rcases step53 r (57) with q6|q6
     ·linarith only[q0,high.eq,bone,w8,m5,w3,m4,un,hg,t7,w0,ie,w4,wax1,q1,q3,q6,wax0]
     ·rcases h.vCases with j0|⟨j0,j7,f3,f0,g5,o1⟩
      ·rcases step53 k (35) with q4|q4
       ·linarith only[q0,bone,m5,un,q4,q6,j1,m4,ie,cm,t7,w4,wax1,q1,q3,w0,wax0]
       ·linarith only[cm,q6,w6,q4,t7,q0,w8,un,j0,wax0,high.eq,bone,w4,wax1,q1,q3,ie]
      ·exfalso;linarith only[q0,un,g5]
   ·obtain ⟨q8,q1,j2,f1⟩:=mixCell
    obtain ⟨q5,q3,j3,j6⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (25) with q6|q6
     ·rcases step53 k (37) with j0|j0
      ·exfalso;linarith only[j0,high.eq,m4,w0,w8,m5,hg,w1,wax0]
      ·linarith only[high.eq,av,m4,q6,t7,w3,w8,j0,hg,la,h.pay.pole.1,q0,wax1,wax3,f1,j6,bzero,wax0]
     ·rcases h.uCases with j0|⟨j0,j7,f3,f0,g5⟩
      ·rcases h.highCash64 high with ⟨q4,f4⟩|q4|⟨q4,f4,g0,g3⟩|⟨q4,f4,g0,g3⟩
       ·exfalso;linarith only[q4,j0,q0]
       ·linarith only[q6,high.eq,ie,q4,j1,t7,q0,w6,cm,t8,wax1,wax3,f1,j0,j6,bzero,wax0]
       ·linarith only[w6,ie,m5,q0,w3,m4,high.eq,hg,t7,j0,f4,wax1,wax3,f1,t8,j6,bzero,wax0]
       ·linarith only[t6,t9,g0,m5,w1,w3,m4,high.eq,hg,j0,q0,wax1,wax3,f1,w0,j6,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (26) with q4|q4
       ·rcases step53 r (52) with q9|q9
        ·exfalso;linarith only[m5,w0,high.eq,hg,f3,m4,ie,q6,q9,wax0]
        ·linarith only[q4,q9,w0,f3,uv,w3,t7,m5,hg,high.eq,q0,wax1,wax3,f1,m4,j6,bzero,wax0]
       ·linarith only[t8,q4,uv,m5,w6,j1,w0,cm,m4,q0,wax1,wax3,f1,t7,j6,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (25) with q6|q6
     ·rcases step53 k (37) with j0|j0
      ·exfalso;linarith only[m4,high.eq,w1,w0,w8,hg,j0,m5,wax0]
      ·linarith only[w8,high.eq,la,m4,j0,q0,w3,av,t7,hg,bone,un,wax1,wax3,f1,j6,q6,wax0]
     ·rcases step53 k (38) with j0|j0
      ·linarith only[q6,bone,cm,m5,w0,j1,m4,q0,un,j0,t7,wax1,wax3,f1,ie,j6,wax0]
      ·rcases h.vCases with q4|⟨q4,f4,g0,g3,g6,y5⟩
       ·linarith only[q6,bone,t8,q4,j1,t7,un,q0,w6,cm,wax1,wax3,f1,j0,j6,wax0]
       ·exfalso;linarith only[un,q0,g6]
   ·obtain ⟨q8,q1,j2⟩:=mixCell
    obtain ⟨q5,q3,j3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (22) with q6|q6
     ·rcases step53 r (44) with j0|j0
      ·exfalso;linarith only[w1,w0,m5,j0,w8,high.eq,m4,hg,wax0]
      ·rcases h.uCases with q4|⟨q4,f4,g0,g3,g6⟩
       ·rcases h.vCases with q9|⟨q9,f7,y0,y8,y9,o4⟩
        ·linarith only[j0,high.eq,t7,q4,la,w3,m4,q9,q6,hg,av,q0,w4,wax2,j2,j3,bzero,wax0]
        ·exfalso;linarith only[t9,high.eq,f7,y8,hg,q6,wax0]
       ·exfalso;linarith only[m5,high.eq,t9,w0,g0,m4,hg,w1,q6,wax0]
     ·rcases h.uCases with j0|⟨j0,j7,f3,f0,g5⟩
      ·linarith only[q6,j0,ie,j1,m4,t7,t8,w6,m5,q0,w4,wax2,j2,cm,j3,bzero,wax0]
      ·rcases step53 r (46) with q4|q4
       ·exfalso;linarith only[m4,high.eq,m5,f3,ie,q4,q6,w0,hg,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (23) with q9|q9
        ·linarith only[t7,w0,m5,q4,j1,uv,cm,w6,m4,q0,w4,wax2,j2,q9,j3,bzero,wax0]
        ·linarith only[q9,w0,uv,cm,j1,w6,t8,m5,m4,q0,w4,wax2,j2,t7,j3,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (22) with q6|q6
     ·rcases step53 r (44) with j0|j0
      ·exfalso;linarith only[w1,w0,m5,w8,high.eq,hg,m4,j0,wax0]
      ·rcases h.vCases with q4|⟨q4,f4,g0,g3,g6,y5⟩
       ·linarith only[j0,high.eq,t7,w8,la,w3,m4,q4,q6,q0,un,bone,w4,wax2,j2,j3,hg,wax0]
       ·exfalso;linarith only[q0,g6,un]
     ·linarith only[q6,q0,j1,bone,m4,t7,un,w6,t8,ie,w4,wax2,j2,m5,j3,cm,wax0]
   ·obtain ⟨q8,q1,j2,_⟩:=mixCell
    obtain ⟨q5,q3,j3,_⟩:=jetCell
    rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4,g7⟩|⟨q0,j5,j8,j4,g7⟩
    ·linarith only[j5,high.w2,w6,t6,t8,lm,j1,ie,cm,bone,av,wax1,wax2,j2,j3,high.eq,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q6|q6
     ·rcases step53 r (42) with j0|j0
      ·exfalso;linarith only[w0,w1,j5,j0,lm,hg,high.eq,w8]
      ·rcases h.vCases with q4|⟨q4,f4,g0,g3,g6,y5⟩
       ·rcases step53 p (158) with q9|q9
        ·exfalso;linarith only[j4,high.eq,w1,w0,j1,j5,t9,q9,q6,wax0]
        ·rcases step53 k (53) with j9|j9
         ·linarith only[high.eq,q6,j9,w1,j0,j1,cm,q9,j8,q0,ut,wax1,wax2,j2,j3,bzero,wax0]
         ·linarith only[j4,q6,w6,av,t9,hg,w3,j9,high.eq,q0,un,wax1,wax2,j2,j3,bzero,wax0]
       ·exfalso;linarith only[high.eq,q4,q6,high.w2,hg,w1,f4,t9]
     ·rcases h.vCases with j0|⟨j0,j7,f3,f0,g5,o1⟩
      ·rcases h.highCash64 high with ⟨q4,f4⟩|q4|⟨q4,f4,g0,g3⟩|⟨q4,f4,g0,g3⟩
       ·exfalso;linarith only[q4,q0]
       ·linarith only[j4,t8,w6,q6,j1,cm,high.eq,ie,q0,ut,wax1,wax2,j2,q4,j3,bzero,wax0]
       ·linarith only[g3,j5,j0,t8,high.eq,q6,j1,cm,q0,ut,wax1,wax2,j2,w6,j3,bzero,wax0]
       ·linarith only[g3,cm,j5,high.eq,q6,j1,j0,g0,q0,ut,wax1,wax2,j2,w6,j3,bzero,wax0]
      ·linarith only[j4,high.eq,j0,q6,j1,w6,cm,ie,uv,q0,wax1,wax2,j2,j7,j3,bzero,wax0]
    ·rcases h.vCases with q6|⟨q6,f2,g1,f8,g9,y1⟩
     ·rcases step53 k (53) with j0|j0
      ·exfalso;linarith only[lm,j0,j1,t9,j5,q6,high.eq,wax0]
      ·linarith only[j4,w8,j8,t9,w6,w3,j0,q6,q0,ut,wax1,wax2,j2,high.eq,j3,bzero,wax0]
     ·exfalso;linarith only[w6,q6,j8,t9,high.w2,f2]
    ·linarith only[j4,lm,w0,high.eq,j5,j1,cm,ie,t8,q0,ut,wax1,wax2,j2,j3,bzero,wax0]
    ·linarith only[j4,cm,t8,j5,ie,high.eq,j1,w0,lm,q0,ut,wax1,wax2,j2,j3,bzero,wax0]
   ·rcases se j1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q8,q1⟩:=mixCell
     obtain ⟨q5,q3⟩:=jetCell
     rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4,g7⟩|⟨q0,j5,j8,j4,g7⟩
     ·linarith only[j5,av,t8,high.w2,ie,j1,lm,cm,high.eq,bone,w6,w4,y7,q1,q3,t6,wax0]
     ·linarith only[j4,high.eq,w6,j5,t8,j1,cm,w0,q0,ut,w4,y7,q1,high.w2,q3,bzero,wax0]
     ·rcases h.vCases with q6|⟨q6,f2,g1,f8,g9,y1⟩
      ·linarith only[j4,cm,w8,lm,j1,w6,j5,q6,q0,ut,w4,y7,q1,high.eq,q3,bzero,wax0]
      ·exfalso;linarith only[w6,j8,high.w2,t9,q6,f2]
     ·linarith only[j4,w0,cm,high.eq,j5,j1,t8,lm,q0,ut,w4,y7,q1,ie,q3,bzero,wax0]
     ·linarith only[j4,t8,cm,j5,high.eq,j1,w0,lm,q0,ut,w4,y7,q1,ie,q3,bzero,wax0]
    ·obtain ⟨q8,q1⟩:=mixCell
     obtain ⟨q5,q3⟩:=jetCell
     rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4,g7⟩|⟨q0,j5,j8,j4,g7⟩
     ·linarith only[j5,av,t8,high.w2,ie,j1,cm,high.eq,lm,bone,w6,w4,wax1,q1,q3,t6,ge8]
     ·linarith only[j4,high.eq,w0,j5,t8,j1,cm,w6,high.w2,q0,ut,w4,wax1,q1,q3,bzero,ge8]
     ·linarith only[j4,ie,cm,high.w5,w6,j1,high.w2,t9,q0,ut,w4,wax1,q1,high.eq,q3,bzero,ge8]
     ·linarith only[j4,lm,t8,high.eq,j5,j1,w0,cm,q0,ut,w4,wax1,q1,ie,q3,bzero,ge8]
     ·linarith only[j4,w0,cm,j5,t8,j1,high.eq,lm,q0,ut,w4,wax1,q1,ie,q3,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j1 with q8|⟨q8,q1⟩|q8
   ·linarith only[av,high.eq,t8,f6,w0,q8,m4,w6,m5,t7,bone,un,w4,y,y2,y3,bzero,j1]
   ·linarith only[m5,w6,av,f6,high.eq,t8,m4,t7,j1,w0,bone,un,q1,y,y2,y3,bzero,q8]
   ·rcases h.mains60 high with ⟨q5,q3⟩|⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6,f9⟩|⟨q5,q3,j3,j6,f9⟩
    ·linarith only[q3,f6,t6,w6,lm,high.w2,ie,bone,t8,j1,av,w4,y,y2,y3,high.eq,q8]
    ·linarith only[j6,w6,f6,t8,high.eq,q3,j1,w0,q5,ut,w4,y,y2,high.w2,y3,bzero,q8]
    ·linarith only[j6,f6,j1,high.w5,w1,ie,high.w2,w6,q5,ut,w4,y,y2,high.eq,y3,bzero,q8]
    ·linarith only[j6,lm,w0,high.eq,ie,q3,f6,j1,t8,q5,ut,w4,y,y2,y3,bzero,q8]
    ·linarith only[j6,f6,j1,t8,high.eq,w0,ie,q3,lm,q5,ut,w4,y,y2,y3,bzero,q8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j1 with q8|⟨q8,q1,j2⟩|q8
   ·linarith only[av,f6,t8,q8,w0,high.eq,m4,w6,m5,t7,bone,un,w4,y,y2,y3,bzero,j1]
   ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
    ·linarith only[t7,f6,w6,av,w8,high.eq,t8,m4,ie,j1,q5,m5,q1,y,y2,y3,bzero,q8]
    ·linarith only[q5,f6,w6,av,t8,high.eq,high.w2,m4,bone,m5,un,t7,q1,y,y2,y3,w0,j1]
   ·linarith only[q8,j1,w6,lm,ie,high.eq,t6,t8,cm,high.w2,av,bone,w4,y,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,t8,high.w2,f6,lm,m4,w6,m5,t7,bone,un,w4,y,y2,y3,bzero,cm]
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
theorem G256Psi73psiex319a0n0R:JRulesB72 .e .psi 256 ⟨370434520901101539349650432,370434520901101539349650432,-737525885835465171097763840,81837055780788221056932544,286925887136944364491949376,-368762942917732585548881920,-61572185266519167560704320,0,12374666410609747876568705,645971327516850755260777472,8996127825241520113311744,-112451597815519001416396800,-159705985464197731561330374,0,15332726669750454873607454,0,1587977381997497165446250⟩ 10629114170637300393837330 5077149330848658803715082:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w7:=h.q.hr;have m1:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q7,g4,g2⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1,j2,f1⟩|⟨q8,q1,j2,f1,g8⟩
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6,f9⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,erz,ezr,w3,w6,t7,q0,un,q7,g2,f1,j6,bzero]
     ·linarith only[q2,erz,ezr,w3,w6,t7,bone,un,q7,g2,f1,j6,q0]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,erz,ezr,w3,w6,t7,q0,un,q7,g2,f1,f9,bzero]
     ·linarith only[q2,erz,ezr,w3,w6,t7,bone,un,q0,q7,g2,f1,f9]
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6,f9⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,erz,ezr,w3,w6,t7,q0,un,q7,g2,g8,j6,bzero]
     ·linarith only[q2,erz,ezr,w3,w6,t7,bone,un,q0,q7,g2,g8,j6]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,erz,ezr,w3,w6,t7,q0,un,q7,g2,g8,f9,bzero]
     ·linarith only[q2,erz,ezr,w3,w6,t7,bone,un,q0,q7,g2,g8,f9]
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩|⟨q8,q1,j2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3⟩|⟨q5,q3,j3⟩
    ·rcases h.zeros60 with ⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩
     ·linarith only[j5,hz.hw,w0,az,w7,w3,erz,w1,bone,ezr,w4,q7,q1,q3,t6,q2]
     ·linarith only[rb,m1,ez,ezr,w1,w3,j5,q0,ut,w4,q7,q1,w6,q3,bzero,q2]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
      ·exfalso;linarith only[q6,q0]
      ·exfalso;linarith only[j5,q6]
      ·linarith only[j4,ezr,t8,erz,w3,hz.hw,j8,q0,un,w4,q7,q1,q6,q3,bzero,q2]
      ·linarith only[q6,erz,w1,w3,hz.hw,w7,t8,q0,ut,w4,q7,q1,m1,q3,bzero,q2]
      ·linarith only[q6,erz,w1,w3,q0,m1,f2,ezr,un,w4,q7,q1,t8,q3,bzero,q2]
      ·linarith only[q6,ut,w0,ezr,j8,w3,erz,t8,q0,w4,q7,q1,w1,q3,bzero,q2]
      ·linarith only[q6,w1,erz,un,w3,t8,w0,ezr,q0,w4,q7,q1,m1,q3,bzero,q2]
      ·linarith only[q6,w1,m1,erz,w0,w3,t8,un,q0,w4,q7,q1,ezr,q3,bzero,q2]
     ·rcases h.vCases with q6|⟨q6,f2,g1,f8,g9,y1⟩
      ·rcases h.zero66 with j0|j0|j0|j0
       ·exfalso;linarith only[j0,q0]
       ·exfalso;linarith only[j5,j0]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f4⟩|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[j5,q4]
        ·rcases h.zero67 with q9|q9|q9|⟨q9,f7⟩|q9|q9|q9
         ·exfalso;linarith only[q9,q0]
         ·exfalso;linarith only[j5,q9]
         ·linarith only[j4,w7,t8,erz,w3,ezr,q9,q0,w0,w4,q7,q1,q4,q3,bzero,q2]
         ·linarith only[j4,f7,t8,w7,w3,ezr,erz,q0,un,w4,q7,q1,q4,q3,bzero,q2]
         ·linarith only[j4,q9,t8,w7,w3,ezr,erz,q0,un,w4,q7,q1,q4,q3,bzero,q2]
         ·linarith only[q9,w7,t8,erz,w3,ezr,j4,q0,un,w4,q7,q1,q4,q3,bzero,q2]
         ·linarith only[q9,w7,j4,t8,w3,ezr,erz,q0,un,w4,q7,q1,q4,q3,bzero,q2]
        ·linarith only[q4,erz,t8,w7,w3,ut,m1,q0,w0,w4,q7,q1,w1,q3,bzero,q2]
        ·linarith only[m1,f4,erz,w3,ezr,w1,t8,q0,ut,w4,q7,q1,w7,q3,bzero,q2]
        ·linarith only[q4,t8,j4,w3,ezr,w7,erz,q0,w0,w4,q7,q1,w1,q3,bzero,q2]
        ·linarith only[q4,erz,t8,w1,w3,ezr,m1,q0,ut,w4,q7,q1,w7,q3,bzero,q2]
        ·linarith only[q4,erz,m1,t8,w3,ezr,w1,q0,ut,w4,q7,q1,w7,q3,bzero,q2]
       ·linarith only[j4,j0,erz,re,w3,q6,h.q.he.2,q0,ut,w4,q7,q1,w6,q3,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       linarith only[j4,vr,ez,erz,w3,w6,w1,q0,ut,w4,q7,q1,f2,q3,bzero,q2]
     ·linarith only[j4,w1,ezr,j8,w3,erz,q0,ut,w4,q7,q1,w0,q3,bzero,q2]
     ·rcases h.vCases with q6|⟨q6,f2,g1,f8,g9,y1⟩
      ·rcases h.noGPay with j0|⟨j0,j7⟩|j0
       ·exfalso;linarith only[h.so,hz.hw,t8,j0,w1,h.b0,az,w0,q2]
       ·exfalso;linarith only[j0,q0]
       ·rcases h.alignedZero73 q0 j5 with ⟨q4,alignedPay⟩|⟨⟨q4,f4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
        ·rcases alignedPay with q9|q9
         ·linarith only[j4,q0,t8,ezr,w3,hz.hw,q4,erz,w7,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[m1,q9,ez,w0,w3,t8,w7,q0,ut,w4,q7,q1,erz,q3,bzero,q2]
        ·rcases alignedPay with q9|⟨q9,f7⟩
         ·linarith only[f4,erz,q4,t8,w3,w7,ezr,q0,un,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[f7,erz,w7,t8,w3,m1,ezr,q0,w0,w4,q7,q1,w1,q3,bzero,q2]
        ·linarith only[j4,q4,t8,w1,w3,erz,w7,q6,q0,ut,w4,q7,q1,q3,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[q4,w7,t8,erz,w3,ezr,j4,q0,un,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[q9,w7,t8,w1,w3,erz,m1,q6,q0,ut,w4,q7,q1,q3,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[q4,w7,t8,ezr,w3,j4,erz,q0,un,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[q9,w7,m1,t8,w3,erz,w1,ezr,q0,ut,w4,q7,q1,q3,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       rcases h.noGPay with j0|⟨j0,j7⟩|j0
       ·exfalso;linarith only[vw,t8,vr,w1,j8,q6,j0,q2]
       ·exfalso;linarith only[j0,q0]
       ·rcases h.zero67 with q4|q4|q4|⟨q4,f4⟩|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[q4,j5]
        ·linarith only[j4,w6,q6,ezr,w3,vr,q4,un,q0,w4,q7,q1,f2,q3,bzero,q2]
        ·linarith only[j4,f4,vr,ez,w3,w6,t8,uv,q0,w4,q7,q1,f2,q3,bzero,q2]
        ·linarith only[j4,q4,ez,vr,w3,w6,w1,uv,q0,w4,q7,q1,f2,q3,bzero,q2]
        ·linarith only[q4,vr,ez,w1,w3,w6,j4,uv,q0,w4,q7,q1,f2,q3,bzero,q2]
        ·linarith only[q4,vr,ez,w6,w3,j4,w1,uv,q0,w4,q7,q1,f2,q3,bzero,q2]
     ·rcases h.vCases with q6|⟨q6,f2,g1,f8,g9,y1⟩
      ·rcases h.noGPay with j0|⟨j0,j7⟩|j0
       ·exfalso;linarith only[h.so,hz.hw,t8,j0,w1,h.b0,az,w0,q2]
       ·exfalso;linarith only[j0,q0]
       ·rcases h.alignedZero73 q0 j5 with ⟨q4,alignedPay⟩|⟨⟨q4,f4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
        ·rcases alignedPay with q9|q9
         ·linarith only[j4,q0,t8,ezr,w3,erz,q4,w7,hz.hw,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[m1,q9,ez,w0,w3,t8,w7,q0,ut,w4,q7,q1,erz,q3,bzero,q2]
        ·rcases alignedPay with q9|⟨q9,f7⟩
         ·linarith only[j4,f4,t8,w7,w3,ezr,erz,q0,un,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[f7,t8,w7,m1,w3,ezr,erz,q0,w0,w4,q7,q1,w1,q3,bzero,q2]
        ·linarith only[j4,q4,q6,w7,w3,erz,w1,q0,ut,w4,q7,q1,t8,q3,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[q4,erz,t8,w7,w3,ezr,j4,q0,un,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[q9,w1,q6,w7,w3,erz,m1,q0,ut,w4,q7,q1,t8,q3,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[q4,ezr,t8,w7,w3,j4,erz,q0,un,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[q9,erz,t8,w7,w3,m1,w1,q0,ut,w4,q7,q1,q6,q3,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       linarith only[j4,rb,ez,vr,w1,w3,w6,ut,q0,w4,q7,q1,f2,q3,bzero,q2]
    ·rcases h.zeros60 with ⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩
     ·linarith only[hz.hw,w0,az,w7,w3,erz,w1,bone,ezr,j5,w4,q7,q1,j3,t6,q2]
     ·linarith only[m1,ez,ezr,w1,w3,j5,q0,ut,rb,w4,q7,q1,w6,j3,bzero,q2]
     ·linarith only[erz,t8,w1,w3,hz.hw,w7,q0,ut,j4,w4,q7,q1,m1,j3,bzero,q2]
     ·linarith only[ezr,ez,erz,w3,w6,q0,un,t8,j4,w4,q7,q1,m1,j3,bzero,q2]
     ·linarith only[w1,ezr,j8,w3,erz,q0,ut,j4,w4,q7,q1,w0,j3,bzero,q2]
     ·linarith only[rb,ez,ezr,q0,w3,m1,uv,t8,j4,w4,q7,q1,w6,j3,bzero,q2]
     ·linarith only[rb,ez,ezr,q0,w3,m1,un,t8,j4,w4,q7,q1,w6,j3,bzero,q2]
   ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3⟩|⟨q5,q3,j3⟩
    ·linarith only[hz.hw,ez,ezr,w3,uv,w1,erz,bone,rb,w4,q7,j2,q3,bzero,q2]
    ·linarith only[hz.hw,ez,ezr,w3,uv,w1,erz,bone,rb,w4,q7,j2,j3,bzero,q2]
  ·have mixZ:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3⟩
    ·rcases h.zeros60 with ⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩
     ·linarith only[j5,hz.hw,w0,az,w7,w3,erz,w1,bone,ezr,w4,q7,q1,q3,t6,q2]
     ·linarith only[rb,m1,ez,ezr,w1,w3,j5,q0,ut,w4,q7,q1,w6,q3,bzero,q2]
     ·linarith only[j4,erz,t8,w1,w3,hz.hw,w7,q0,ut,w4,q7,q1,m1,q3,bzero,q2]
     ·linarith only[j4,ezr,ez,erz,w3,w6,q0,un,t8,w4,q7,q1,m1,q3,bzero,q2]
     ·linarith only[j4,w1,ezr,j8,w3,erz,q0,ut,w4,q7,q1,w0,q3,bzero,q2]
     ·linarith only[j4,rb,ez,ezr,q0,w3,m1,uv,t8,w4,q7,q1,w6,q3,bzero,q2]
     ·linarith only[j4,rb,ez,ezr,q0,w3,m1,un,t8,w4,q7,q1,w6,q3,bzero,q2]
  ·have mixZ:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3⟩
    ·linarith only[rb,hz.hw,ezr,w3,uv,w1,erz,bone,w4,q7,q1,ez,q3,bzero,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3⟩|⟨q5,q3,j3⟩|⟨q5,q3⟩
    ·linarith only[uk,ez,kwz,w3,w6,t7,uv,bone,w4,q7,j2,kz,j3,bzero,q2]
    ·linarith only[ez,kwz,w3,w6,t7,uv,bone,uk,w4,q7,j2,kz,j3,bzero,q2]
    ·exfalso;linarith only[q8,q5]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3⟩|⟨q5,q3,j3⟩|⟨q5,q3⟩
    ·linarith only[ez,kwz,w3,w6,t7,uv,bone,uk,w4,q7,j2,kz,j3,bzero,q2]
    ·linarith only[ez,kwz,w3,w6,t7,uv,bone,uk,w4,q7,j2,kz,j3,bzero,q2]
    ·exfalso;linarith only[q8,q5]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3⟩|⟨q5,q3,j3⟩|⟨q5,q3⟩
    ·exfalso;linarith only[q5,q8]
    ·exfalso;linarith only[q5,q8]
    ·linarith only[uk,ez,kwz,w3,w6,t7,uv,bone,w4,q7,q1,kz,q3,bzero,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,g4⟩|⟨q2,q7,g4⟩|⟨q2,q7⟩
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·rcases hf with q5|q5
    ·linarith only[w6,q5,ie,h.q.hK,w3,t9,t7,bone,w4,q7,q1,uv,jetCost,bzero,hg]
    ·linarith only[q2,q5,ie,h.so,w6,w3,h.b0,t8,av,t7,bone,un,w4,q7,q1,jetCost,bzero,hg]
   ·rcases hf with q5|q5
    ·linarith only[h.so,q8,ie,w6,h.q.hv.2,w3,h.b0,q5,t7,uv,bone,w4,q7,j2,jetCost,bzero,hg]
    ·linarith only[h.so,q2,ie,t8,w6,w3,h.b0,av,q5,t7,bone,un,w4,q7,j2,jetCost,bzero,hg]
   ·exfalso;linarith only[q2,q8]
   ·exfalso;linarith only[q2,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q2,q8]
   ·rcases hf with q5|q5
    ·linarith only[h.so,q2,h.q.hv.2,w6,w3,h.b0,ie,q5,t7,uv,bone,w4,q7,j2,jetCost,bzero,hg]
    ·linarith only[h.so,q2,ie,t8,w6,w3,h.b0,av,q5,t7,bone,un,w4,q7,j2,jetCost,bzero,hg]
   ·exfalso;linarith only[q2,q8]
   ·exfalso;linarith only[q2,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·linarith only[t7,ie,her,gr,h.b0,w3,t8,w6,uv,bone,q1,g4,j2,h.so,jetCost,bzero,q2]
   ·linarith only[hw,t6,ie,t9,her,gr,av,cm,w6,uv,bone,w4,g4,q1,jetCost,bzero,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q8,q2]
   ·linarith only[hw,t6,ie,av,t9,her,gr,bone,cm,uv,w6,w4,g4,q1,jetCost,bzero,q2]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q8,q2]
   ·linarith only[hw,t6,ie,av,t9,her,gr,uv,cm,w6,bone,w4,q7,q1,jetCost,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pos;have t8:=h.q.he.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w6:=h.q.hi;have w7:=h.q.hr;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=w7;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j1|j1
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j1 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q8,q1⟩:=mixCell
    obtain ⟨q5,q3⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t8,m5,w6,q0,w3,m4,ie,av,t7,bone,un,q5,wax1,q1,q3,lmu,bzero,hg]
    ·linarith only[m5,hk,w1,w6,q0,w3,m4,ie,t7,uv,bone,q5,wax1,q1,q3,lmu,bzero,hg]
   ·obtain ⟨q8,q1,j2,f1⟩:=mixCell
    obtain ⟨q5,q3,j3,j6⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t8,m5,w6,q0,w3,m4,ie,av,t7,bone,un,wax3,q5,hg,f1,j6,bzero,wax1]
    ·linarith only[m5,hk,w1,w6,q0,w3,m4,ie,t7,uv,bone,wax3,q5,hg,f1,j6,bzero,wax1]
   ·obtain ⟨q8,q1,j2,f1⟩:=mixCell
    obtain ⟨q5,q3,j3,j6⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t8,m5,w6,q5,w3,m4,ie,av,t7,bone,un,hg,q0,f1,j6,lmu,bzero,wax3]
    ·linarith only[m5,hk,w1,w6,q5,w3,m4,ie,t7,uv,bone,hg,q0,f1,j6,lmu,bzero,wax3]
   ·obtain ⟨q8,q1,j2⟩:=mixCell
    obtain ⟨q5,q3,j3⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,re,m5,w6,q0,j1,m4,ie,av,t7,bone,uk,j3,cm,j2,ur,lmu,bzero,wax2]
    ·have q6:=q0
     have j0:=q0
     rcases splitGap53 h.modT (by decide) (0) with q4|q4
     ·rcases h.vCases with q9|⟨q9,f7,y0,y8,y9,o4⟩
      ·linarith only[h.q.hK,hk,t8,q9,j1,w7,w6,t7,q4,j3,cm,j2,wax0,ur,bzero,wax2]
      ·have vr:=hv q9
       linarith only[m5,hk,uv,j1,m4,w6,ie,t7,q9,q4,j3,cm,j2,wax0,rv,bzero,wax2]
     ·linarith only[h.q.hK,hk,h.q.hs,q4,w6,j1,ie,t7,bone,ur,j3,cm,j2,wax0,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q8|q8
   ·rcases nu2 with q5|q5
    ·rcases nu with q0|q0
     ·linarith only[hk,t8,m5,w6,q8,av,m4,ie,cm,t7,bone,un,y2,hL,y,lmu3,q0,y3,q5,bzero,j1]
     ·linarith only[cm,hk,q0,t8,q8,m5,m4,un,ie,w6,bone,y,t7,w7,lmu3,y2,av,y3,q5,bzero,j1]
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,q5,re,q8,m5,m4,un,ie,w6,bone,y2,t7,lmu3,w7,y,av,y3,q0,bzero,j1]
     ·linarith only[cm,hk,q5,re,q8,m5,m4,ue,ie,w6,bone,y2,t7,rv,y,q0,av,y3,lmu3,bzero,j1]
   ·rcases nu2 with q5|q5
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,q8,t8,q5,m5,m4,un,ie,w6,bone,t7,lmu2,y,y2,q0,av,y3,lmu3,bzero,j1]
     ·linarith only[cm,hk,t8,q5,m5,m4,un,ie,w6,bone,y,t7,w7,lmu2,y2,av,y3,q0,bzero,j1]
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,re,q0,m5,m4,un,ie,w6,bone,y2,t7,lmu,w7,y,av,y3,q5,bzero,j1]
     ·rcases nearDiv53 nuq3 with q6|⟨q6,f2⟩
      ·linarith only[m5,hk,w1,w6,q8,ie,m4,cm,t7,uv,bone,y2,q6,y,lmu3,q0,y3,q5,bzero,j1]
      ·rcases h.bucket hg with j0|⟨j0,j7⟩|⟨j0,j7⟩|⟨j0,j7⟩
       ·exfalso;linarith only[j0,j1]
       ·rcases h.vCases with q4|⟨q4,f4,g0,g3,g6,y5⟩
        ·rcases splitGap53 h.modT (by decide) (0) with q9|q9
         ·linarith only[uk,q6,t8,q4,hk,w7,w6,t7,q9,j7,y2,ur,y,q0,y3,q5,bzero,j1]
         ·linarith only[h.q.hK,q6,t8,q9,q4,hk,w6,t7,bone,ur,j7,y2,w7,y,q0,y3,q5,j1]
        ·have vr:=hv q4
         linarith only[m5,q6,ut,hk,m4,w6,ie,t7,q4,g6,j7,y2,rv,y,q0,y3,q5,bzero,j1]
       ·linarith only[m5,q6,w6,j7,m4,ie,t7,uv,bone,hk,y2,rv,y,q0,ur,y3,q5,bzero,j0]
       ·linarith only[m5,q6,w6,j7,m4,ie,t7,uv,bone,hk,y2,rv,y,q0,ur,y3,q5,bzero,j0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w8:=h.q.ha;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j1|⟨j1,f6⟩|⟨j1,f6⟩|⟨j1,f6⟩
  ·have oneAll:=mainBands73 (by decide) (one j1) (mainY j1) (mainJ j1)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,m4,w1,w0,m5,w8,wax0,hg]
   ·exfalso;linarith only[w0,w8,w1,wax0,m4,hw,m5,high.eq,hg]
   ·obtain ⟨q8,q1,j2⟩:=mixCell
    obtain ⟨q5,q3,j3⟩:=jetCell
    linarith only[hw,w0,bone,av,ie,m5,w3,m4,w8,hg,high.eq,t7,wax1,wax2,j2,j3,bzero,wax0]
   ·obtain ⟨q8,q1⟩:=mixCell
    obtain ⟨q5,q3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (230) with q6|q6
     ·rcases splitGap53 h.q.hp (by decide) (114) with j0|j0
      ·exfalso;linarith only[j0,high.eq,t9,w0,w8,m5,m4,hg,w1,wax0]
      ·exfalso;linarith only[j0,high.eq,m5,w8,q6,m4,wax0,hg,w0,ie]
     ·rcases h.uCases with j0|⟨j0,j7,f3,f0,g5⟩
      ·rcases h.vCases with q4|⟨q4,f4,g0,g3,g6,y5⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with q9|q9
        ·linarith only[q9,t7,m5,q6,wax0,j1,m4,q4,j0,cm,q0,w4,wax1,q1,q3,bzero,w6]
        ·rcases step53 k (141) with j9|j9
         ·linarith only[q9,cm,t7,j0,j9,ie,j1,m4,m5,q0,w4,wax1,q1,w0,q3,bzero,wax0]
         ·linarith only[t8,q9,wax0,t7,w6,j1,q4,j0,cm,q0,w4,wax1,q1,j9,q3,bzero]
       ·rcases splitGap53 h.q.hp (by decide) (115) with q9|q9
        ·exfalso;linarith only[q9,wax0,t9,g3,f4,hg,high.eq]
        ·linarith only[q9,t6,wax0,uv,q4,w6,j1,cm,high.eq,q0,w4,wax1,q1,f4,q3,bzero,ie]
      ·rcases step53 k (141) with q4|q4
       ·rcases step53 e (0) with q9|q9
        ·exfalso;linarith only[m5,w0,ie,q4,m4,hg,f3,high.eq,q9,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (115) with j9|j9
         ·exfalso;linarith only[hg,t9,w1,w0,m5,m4,f3,high.eq,j9,wax0]
         ·linarith only[cm,m5,um,q4,j1,m4,q9,j9,uv,q0,w4,wax1,q1,t7,q3,bzero,wax0]
       ·rcases h.fix with q9|⟨q9,f7,y0⟩
        ·exfalso;linarith only[j7,q9]
        ·rcases step53 r (232) with j9|j9
         ·exfalso;linarith only[f3,j9,high.eq,q4,hg,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (116) with f5|f5
          ·linarith only[y0,j9,q4,high.eq,w6,cm,j1,f5,f7,uv,wax0,w4,wax1,q1,bone,q3,q0]
          ·linarith only[y0,w6,high.eq,j0,ie,j1,f5,cm,uv,bone,w4,wax1,q1,q4,q3,q0,wax0]
    ·rcases step53 r (230) with q6|q6
     ·rcases splitGap53 h.q.hp (by decide) (114) with j0|j0
      ·exfalso;linarith only[high.eq,t9,w8,m5,m4,hg,w1,j0,w0,wax0]
      ·exfalso;linarith only[j0,high.eq,m5,w8,m4,wax0,hg,w0,q6,ie]
     ·rcases h.vCases with j0|⟨j0,j7,f3,f0,g5,o1⟩
      ·rcases h.uCases with q4|⟨q4,f4,g0,g3,g6⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with q9|q9
        ·linarith only[q0,t7,q4,q6,wax0,j1,m4,j0,m5,cm,q9,w4,wax1,q1,q3,w6,bone]
        ·rcases step53 k (141) with j9|j9
         ·linarith only[q0,bone,t7,q4,j9,ie,j1,m4,m5,q9,w4,wax1,q1,w0,q3,cm,wax0]
         ·linarith only[q0,q9,wax0,q4,bone,w6,j1,j0,cm,t8,w4,wax1,q1,j9,q3,t7]
       ·linarith only[w6,m5,um,j0,wax0,w3,m4,q0,g0,hg,high.eq,t7,w4,wax1,q1,bone,q3,t8]
      ·exfalso;linarith only[q0,un,g5]
   ·obtain ⟨q8,q1,j2,f1⟩:=mixCell
    obtain ⟨q5,q3,j3,j6⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (102) with q6|q6
     ·rcases step53 r (204) with j0|j0
      ·exfalso;linarith only[m4,high.eq,w0,w8,j0,m5,hg,w1,wax0]
      ·rcases h.vCases with q4|⟨q4,f4,g0,g3,g6,y5⟩
       ·rcases h.uCases with q9|⟨q9,f7,y0,y8,y9⟩
        ·linarith only[j0,t7,av,q9,la,w3,m4,q4,q6,hg,high.eq,q0,wax1,wax3,f1,j6,bzero,wax0]
        ·exfalso;linarith only[m5,y0,q6,m4,w0,w1,hg,high.eq,t9,wax0]
       ·exfalso;linarith only[t9,f4,q6,g3,hg,high.eq,wax0]
     ·rcases h.uCases with j0|⟨j0,j7,f3,f0,g5⟩
      ·linarith only[q6,t7,j1,m4,m5,cm,t8,w6,ie,q0,wax1,wax3,f1,j0,j6,bzero,wax0]
      ·rcases step53 r (206) with q4|q4
       ·exfalso;linarith only[q6,m5,high.eq,q4,f3,ie,hg,w0,m4,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (103) with q9|q9
        ·linarith only[w6,j7,m5,q4,j1,m4,t7,cm,uv,q0,wax1,wax3,f1,q9,j6,bzero,wax0]
        ·linarith only[q9,j7,uv,t8,j1,m4,cm,m5,w6,q0,wax1,wax3,f1,t7,j6,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (102) with q6|q6
     ·rcases step53 r (204) with j0|j0
      ·exfalso;linarith only[m4,high.eq,w8,j0,hg,w1,m5,w0,wax0]
      ·rcases h.vCases with q4|⟨q4,f4,g0,g3,g6,y5⟩
       ·linarith only[j0,t7,av,w8,la,w3,m4,q4,q6,q0,high.eq,bone,wax1,wax3,f1,j6,hg,wax0]
       ·exfalso;linarith only[g6,un,q0]
     ·rcases h.uCases with j0|⟨j0,j7,f3,f0,g5⟩
      ·linarith only[q6,t7,j1,m4,t8,bone,j0,q0,ie,w6,wax1,wax3,f1,m5,j6,cm,wax0]
      ·linarith only[m5,high.eq,t8,f3,w3,w6,hg,j0,uv,q0,m4,wax1,wax3,f1,bone,j6,t7,wax0]
   ·obtain ⟨q8,q1,j2⟩:=mixCell
    obtain ⟨q5,q3,j3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (89) with q6|q6
     ·rcases step53 k (165) with j0|j0
      ·exfalso;linarith only[high.eq,w0,w1,w8,m5,m4,hg,j0,wax0]
      ·linarith only[la,m4,av,j0,high.eq,w3,t9,t7,hg,q6,q0,un,w4,wax2,j2,j3,bzero,wax0]
     ·rcases h.uCases with j0|⟨j0,j7,f3,f0,g5⟩
      ·rcases h.highCash64 high with ⟨q4,f4⟩|q4|⟨q4,f4,g0,g3⟩|⟨q4,f4,g0,g3⟩
       ·exfalso;linarith only[q4,j0,q0]
       ·linarith only[ie,high.eq,q6,t7,q4,cm,j1,q0,w6,t8,w4,wax2,j2,j0,j3,bzero,wax0]
       ·linarith only[q0,high.eq,j0,m5,ie,w3,m4,hg,t7,w6,f4,w4,wax2,j2,uv,j3,bzero,wax0]
       ·linarith only[t6,t9,high.eq,m5,w1,w3,m4,g0,hg,j0,q0,w4,wax2,j2,w0,j3,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (90) with q4|q4
       ·rcases step53 r (180) with q9|q9
        ·exfalso;linarith only[m4,high.eq,w0,f3,ie,m5,q6,hg,q9,wax0]
        ·linarith only[q4,high.eq,q9,f3,uv,w3,t7,m5,hg,w0,q0,w4,wax2,j2,m4,j3,bzero,wax0]
       ·linarith only[w6,q4,m5,m4,j1,t8,uv,j7,cm,q0,w4,wax2,j2,t7,j3,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (89) with q6|q6
     ·rcases step53 k (165) with j0|j0
      ·exfalso;linarith only[high.eq,w0,w1,w8,m4,hg,j0,m5,wax0]
      ·linarith only[la,m4,av,q0,j0,high.eq,w3,t9,t7,hg,bone,un,w4,wax2,j2,j3,q6,wax0]
     ·rcases h.uCases with j0|⟨j0,j7,f3,f0,g5⟩
      ·rcases step53 k (166) with q4|q4
       ·linarith only[m5,bone,ie,w0,q6,j1,m4,t7,q0,j0,q4,w4,wax2,j2,j3,cm,wax0]
       ·rcases h.vCases with q9|⟨q9,f7,y0,y8,y9,o4⟩
        ·linarith only[bone,q6,t7,t8,w6,j1,j0,q0,q9,cm,w4,wax2,j2,q4,j3,wax0]
        ·exfalso;linarith only[q0,un,y9]
      ·linarith only[m4,high.eq,m5,q0,f3,w6,w3,t8,hg,j0,t7,w4,wax2,j2,bone,j3,uv,wax0]
   ·obtain ⟨q8,q1,j2,_⟩:=mixCell
    obtain ⟨q5,q3,j3,_⟩:=jetCell
    rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4,g7⟩|⟨q0,j5,j8,j4,g7⟩
    ·linarith only[j5,av,high.w2,lm,j1,ie,cm,high.eq,bone,w6,wax1,wax2,j2,uv,j3,t6,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q6|q6
     ·rcases step53 r (170) with j0|j0
      ·exfalso;linarith only[w0,w1,j5,j0,lm,hg,high.eq,w8]
      ·rcases h.vCases with q4|⟨q4,f4,g0,g3,g6,y5⟩
       ·rcases step53 p (798) with q9|q9
        ·exfalso;linarith only[j4,high.eq,w1,w0,j1,j5,t9,q9,q6,wax0]
        ·rcases step53 k (213) with j9|j9
         ·linarith only[high.eq,q6,j9,w1,j0,j1,cm,q9,j8,q0,ut,wax1,wax2,j2,j3,bzero,wax0]
         ·linarith only[j4,q6,w6,av,t9,hg,w3,j9,high.eq,q0,un,wax1,wax2,j2,j3,bzero,wax0]
       ·exfalso;linarith only[high.eq,q4,f4,high.w2,hg,w1,q6,t9]
     ·rcases h.vCases with j0|⟨j0,j7,f3,f0,g5,o1⟩
      ·rcases h.highCash64 high with ⟨q4,f4⟩|q4|⟨q4,f4,g0,g3⟩|⟨q4,f4,g0,g3⟩
       ·exfalso;linarith only[q0,q4]
       ·linarith only[j4,high.eq,t8,w6,ie,j1,cm,q6,q0,ut,wax1,wax2,j2,q4,j3,bzero,wax0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
        ·exfalso;linarith only[f4,ay,q9]
        ·rcases step53 p (829) with j9|j9
         ·linarith only[g3,high.eq,j0,j9,ie,q6,j1,j5,cm,q0,ut,wax1,wax2,j2,j3,bzero,wax0]
         ·linarith only[j5,high.eq,j0,t8,j1,f4,j9,w6,q0,ut,wax1,wax2,j2,cm,j3,bzero,wax0]
       ·linarith only[g3,j0,j5,w6,high.eq,j1,cm,g0,q0,ut,wax1,wax2,j2,q6,j3,bzero,wax0]
      ·linarith only[j4,ie,j0,high.eq,j1,w6,cm,q6,uv,q0,wax1,wax2,j2,j7,j3,bzero,wax0]
    ·rcases h.vCases with q6|⟨q6,f2,g1,f8,g9,y1⟩
     ·rcases step53 k (213) with j0|j0
      ·exfalso;linarith only[lm,q6,j1,t9,j5,j0,high.eq,wax0]
      ·linarith only[j4,high.eq,j8,hg,w3,j0,j5,q6,q0,ut,wax1,wax2,j2,w6,j3,bzero,wax0]
     ·exfalso;linarith only[w6,j8,high.w2,t9,q6,f2]
    ·linarith only[j4,w6,t8,high.eq,lm,j1,j5,cm,q0,ut,wax1,wax2,j2,ie,j3,bzero,wax0]
    ·linarith only[j4,t8,cm,j5,high.eq,j1,w6,lm,q0,ut,wax1,wax2,j2,ie,j3,bzero,wax0]
   ·rcases se j1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q8,q1⟩:=mixCell
     obtain ⟨q5,q3⟩:=jetCell
     rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4,g7⟩|⟨q0,j5,j8,j4,g7⟩
     ·linarith only[j5,av,high.w2,ie,j1,lm,cm,high.eq,bone,w6,w4,y7,q1,uv,q3,t6,wax0]
     ·linarith only[j4,high.eq,w6,j5,t8,j1,cm,ie,q0,ut,w4,y7,q1,high.w2,q3,bzero,wax0]
     ·rcases h.vCases with q6|⟨q6,f2,g1,f8,g9,y1⟩
      ·linarith only[j4,cm,w8,lm,j1,w6,j5,q6,q0,ut,w4,y7,q1,high.eq,q3,bzero,wax0]
      ·exfalso;linarith only[w6,j8,high.w2,t9,q6,f2]
     ·linarith only[j4,w6,t8,high.eq,lm,j1,j5,cm,q0,ut,w4,y7,q1,ie,q3,bzero,wax0]
     ·linarith only[j4,w6,cm,j5,t8,j1,high.eq,lm,q0,ut,w4,y7,q1,ie,q3,bzero,wax0]
    ·obtain ⟨q8,q1⟩:=mixCell
     obtain ⟨q5,q3⟩:=jetCell
     rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4,g7⟩|⟨q0,j5,j8,j4,g7⟩
     ·linarith only[j5,av,high.w2,ie,j1,cm,high.eq,lm,bone,w6,w4,wax1,q1,uv,q3,t6,ge8]
     ·linarith only[j4,high.eq,ie,j5,t8,j1,cm,w6,high.w2,q0,ut,w4,wax1,q1,q3,bzero,ge8]
     ·linarith only[j4,ie,cm,high.w5,w6,j1,high.w2,t9,q0,ut,w4,wax1,q1,high.eq,q3,bzero,ge8]
     ·linarith only[j4,lm,t8,high.eq,j5,j1,w6,cm,q0,ut,w4,wax1,q1,ie,q3,bzero,ge8]
     ·linarith only[j4,w6,cm,j5,t8,j1,high.eq,lm,q0,ut,w4,wax1,q1,ie,q3,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j1 with q8|⟨q8,q1⟩|q8
   ·linarith only[av,high.eq,t8,f6,w6,q8,m4,ie,m5,t7,bone,un,w4,y,y2,y3,bzero,j1]
   ·linarith only[m5,w6,av,f6,high.eq,t8,m4,t7,j1,ie,bone,un,q1,y,y2,y3,bzero,q8]
   ·rcases h.mains60 high with ⟨q5,q3⟩|⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6,f9⟩|⟨q5,q3,j3,j6,f9⟩
    ·linarith only[q3,f6,high.w2,lm,av,ie,j1,high.eq,bone,w6,w4,y,y2,uv,y3,t6,q8]
    ·linarith only[j6,w6,f6,t8,high.eq,q3,j1,ie,q5,ut,w4,y,y2,high.w2,y3,bzero,q8]
    ·linarith only[j6,f6,j1,high.w5,high.w2,w6,ie,t9,q5,ut,w4,y,y2,high.eq,y3,bzero,q8]
    ·linarith only[j6,w6,j1,high.eq,lm,q3,t8,f6,q5,ut,w4,y,y2,ie,y3,bzero,q8]
    ·linarith only[j6,f6,w6,q3,high.eq,t8,j1,lm,q5,ut,w4,y,y2,ie,y3,bzero,q8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j1 with q8|⟨q8,q1,j2⟩|q8
   ·linarith only[av,f6,t8,q8,w6,high.eq,m4,ie,m5,t7,bone,un,w4,y,y2,y3,bzero,j1]
   ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
    ·linarith only[t7,f6,w6,av,t8,high.eq,high.w2,m4,ie,j1,q5,m5,q1,y,y2,y3,bzero,q8]
    ·linarith only[q5,f6,w6,av,t8,high.eq,high.w2,m4,bone,m5,un,t7,q1,y,y2,y3,ie,j1]
   ·linarith only[q8,j1,w6,lm,ie,high.eq,t6,cm,high.w2,av,bone,w4,y,y2,uv,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,t8,high.w2,f6,w8,m4,w6,m5,t7,bone,ie,w4,y,y2,y3,bzero,j1]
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
theorem G64Psi73psizx324a0n0sb:JRulesB72 .z .psi 64 ⟨168829006333145316836176497073967275712,168829006333145316836176497073967275712,-273113903730158905172742393987681939648,21811238743078897614597474904763500584,134226102908342443949883954176658373656,-156037341651421341564481429081421874240,-17149540829604880341622989270398308248,0,7121024556852532112688211192909635252,273113903730158905172742393987681939648,5001330080806532925320100072749953856,-58538281039368781804130482453130032704,-81427180912771637135288314982573012529,0,6852683638888615564890196570753461219,0,604719903213081115031895909824476253⟩ 5811433325087035618443345394938659823 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w7:=h.q.hr;have m1:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q7,g4,g2⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1,j2,f1⟩|⟨q8,q1,j2,f1,g8⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
    ·linarith only[q2,w6,erz,w0,w3,ezr,t7,q5,q7,g2,f1,bzero]
    ·linarith only[q2,re,erz,ezr,w3,w6,t7,bone,un,q7,g2,f1,q5]
   ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
    ·linarith only[q2,w6,erz,w0,w3,ezr,t7,q5,q7,g2,g8,bzero]
    ·linarith only[q2,re,erz,ezr,w3,w6,t7,bone,un,q5,q7,g2,g8]
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩|⟨q8,q1,j2⟩
   ·rcases h.noGPay with q5|⟨q5,q3⟩|q5
    ·linarith only[w0,ez,az,hz.hw,w3,q5,w1,t7,um,bone,w4,q7,q1,bzero,q2]
    ·linarith only[q3,hz.hw,ez,az,w7,w3,erz,w1,bone,ezr,w4,q7,q1,t6,q2]
    ·rcases h.fix with q0|⟨q0,j5,j8⟩
     ·rcases h.zeros60 with ⟨q6,f2⟩|⟨q6,f2⟩|⟨q6,f2,g1,f8⟩|⟨q6,f2,g1,f8⟩|⟨q6,f2,g1,f8⟩|⟨q6,f2,g1,f8⟩|⟨q6,f2,g1,f8⟩
      ·exfalso;linarith only[q6,q0]
      ·linarith only[q5,m1,ez,ezr,q0,w3,f2,un,t8,w4,q7,q1,w6,bzero,q2]
      ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,j7⟩|j0|j0|j0
       ·exfalso;linarith only[j0,q0]
       ·exfalso;linarith only[j0,f2]
       ·linarith only[f8,ezr,t8,erz,w3,hz.hw,g1,q0,un,w4,q7,q1,j0,bzero,q2]
       ·linarith only[j0,erz,w1,w3,hz.hw,w7,t8,q0,ut,w4,q7,q1,m1,bzero,q2]
       ·linarith only[j0,un,w1,w3,ezr,m1,j7,q0,erz,w4,q7,q1,t8,bzero,q2]
       ·linarith only[j0,w0,ezr,g1,w3,erz,t8,q0,ut,w4,q7,q1,w1,bzero,q2]
       ·linarith only[j0,w1,q0,w3,t8,erz,w0,ezr,un,w4,q7,q1,m1,bzero,q2]
       ·linarith only[j0,q0,m1,erz,w0,w3,t8,un,w1,w4,q7,q1,ezr,bzero,q2]
      ·rcases h.vCases with j0|⟨j0,j7,f3,f0,g5,o1⟩
       ·rcases h.alignedZero73 q6 f2 with ⟨q4,alignedPay⟩|⟨⟨q4,f4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
        ·rcases alignedPay with q9|q9
         ·linarith only[f8,w7,t8,erz,w3,ezr,q4,q0,w0,w4,q7,q1,q9,bzero,q2]
         ·linarith only[q9,w0,w7,w1,w3,erz,m1,q0,ut,w4,q7,q1,t8,bzero,q2]
        ·rcases alignedPay with q9|⟨q9,f7⟩
         ·linarith only[f8,f4,t8,w7,w3,ezr,erz,q0,un,w4,q7,q1,q9,bzero,q2]
         ·linarith only[m1,f7,w7,t8,w3,ezr,erz,q0,ut,w4,q7,q1,w1,bzero,q2]
        ·linarith only[f8,q4,t8,w3,ezr,w7,erz,q0,ut,w4,q7,q1,w1,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[q4,w7,t8,erz,w3,ezr,f8,q0,un,w4,q7,q1,q9,bzero,q2]
         ·linarith only[q9,erz,w1,w3,ezr,m1,t8,q0,ut,w4,q7,q1,w7,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[q4,w7,f8,t8,w3,ezr,erz,q0,un,w4,q7,q1,q9,bzero,q2]
         ·linarith only[q9,t8,m1,erz,w3,ezr,w1,q0,ut,w4,q7,q1,w7,bzero,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j0
        linarith only[f8,vr,ez,q5,w3,w6,t8,uv,q0,w4,q7,q1,j7,bzero,q2]
      ·linarith only[f8,w1,w0,g1,w3,erz,ez,q0,ut,w4,q7,q1,w7,bzero,q2]
      ·rcases h.vCases with j0|⟨j0,j7,f3,f0,g5,o1⟩
       ·rcases h.neg hz with q4|⟨q4,f4⟩
        ·rcases h.alignedZero73 q6 f2 with ⟨q9,alignedPay⟩|⟨⟨q9,f7⟩,alignedPay⟩|⟨q9,alignedPay⟩|⟨q9,alignedPay⟩|⟨q9,alignedPay⟩
         ·rcases alignedPay with j9|j9
          ·linarith only[f8,ezr,ut,t8,w3,q9,w7,q0,erz,w4,q7,q1,j9,bzero,q2]
          ·linarith only[m1,j9,w0,ez,w3,t8,w7,q0,ut,w4,q7,q1,erz,bzero,q2]
         ·rcases alignedPay with j9|⟨j9,y4⟩
          ·linarith only[f7,w7,q9,t8,w3,ezr,erz,q0,un,w4,q7,q1,j9,bzero,q2]
          ·linarith only[y4,m1,w7,t8,w3,ezr,erz,q0,w0,w4,q7,q1,w1,bzero,q2]
         ·linarith only[f8,q9,t8,ezr,w3,erz,w7,q0,ut,w4,q7,q1,w1,bzero,q2]
         ·rcases alignedPay with j9|j9
          ·linarith only[q9,w7,t8,erz,w3,ezr,f8,q0,un,w4,q7,q1,j9,bzero,q2]
          ·linarith only[j9,ezr,t8,w1,w3,erz,m1,q0,ut,w4,q7,q1,w7,bzero,q2]
         ·rcases alignedPay with j9|j9
          ·linarith only[q9,w7,t8,erz,w3,ezr,f8,q0,un,w4,q7,q1,j9,bzero,q2]
          ·linarith only[j9,ezr,t8,w1,w3,erz,m1,q0,ut,w4,q7,q1,w7,bzero,q2]
        ·rcases h.zero67 with q9|q9|q9|⟨q9,f7⟩|q9|q9|q9
         ·exfalso;linarith only[q0,q9]
         ·exfalso;linarith only[q9,f2]
         ·linarith only[m1,q0,w6,re,ut,w3,j0,q9,w7,q4,w4,q7,q1,bzero,q2]
         ·linarith only[w7,f7,re,m1,w3,q4,w6,j0,q0,ut,w4,q7,q1,bzero,q2]
         ·linarith only[w7,q9,re,q4,w3,av,w6,j0,q0,un,w4,q7,q1,bzero,q2]
         ·linarith only[q9,re,w6,q4,w3,m1,w7,j0,q0,ut,w4,q7,q1,bzero,q2]
         ·linarith only[q9,re,w6,q4,w3,m1,w7,j0,q0,ut,w4,q7,q1,bzero,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j0
        linarith only[f8,q5,ez,t8,w3,w6,vr,uv,q0,w4,q7,q1,j7,bzero,q2]
      ·rcases h.vCases with j0|⟨j0,j7,f3,f0,g5,o1⟩
       ·rcases h.alignedZero73 q6 f2 with ⟨q4,alignedPay⟩|⟨⟨q4,f4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
        ·rcases alignedPay with q9|q9
         ·linarith only[f8,erz,ut,w7,w3,q4,ezr,q0,t8,w4,q7,q1,q9,bzero,q2]
         ·linarith only[m1,q9,w0,ez,w3,t8,w7,q0,ut,w4,q7,q1,erz,bzero,q2]
        ·rcases alignedPay with q9|⟨q9,f7⟩
         ·linarith only[f8,f4,w7,t8,w3,ezr,erz,q0,un,w4,q7,q1,q9,bzero,q2]
         ·linarith only[f7,m1,w7,t8,w3,ezr,erz,q0,w0,w4,q7,q1,w1,bzero,q2]
        ·linarith only[f8,q4,t8,hz.hw,w3,erz,w1,q0,ut,w4,q7,q1,w7,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[q4,erz,t8,w7,w3,ezr,f8,q0,un,w4,q7,q1,q9,bzero,q2]
         ·linarith only[q9,w1,t8,j0,w3,erz,m1,q0,ut,w4,q7,q1,w7,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[q4,erz,t8,w7,w3,ezr,f8,q0,un,w4,q7,q1,q9,bzero,q2]
         ·linarith only[q9,w1,w7,ezr,w3,erz,m1,q0,ut,w4,q7,q1,t8,bzero,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j0
        linarith only[f8,q5,ez,t8,w3,w6,vr,uv,q0,w4,q7,q1,j7,bzero,q2]
     ·linarith only[j8,hz.hw,ez,az,w7,w3,w1,bone,erz,w4,q7,q1,ezr,q5,q2]
   ·linarith only[hz.hw,ez,az,t6,w3,w0,w1,ezr,bone,rb,w4,q7,j2,bzero,q2]
  ·have mixZ:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩
   ·rcases h.noGPay with q5|⟨q5,q3⟩|q5
    ·exfalso;linarith only[hz.hw,t8,az,q5,h.b0,w0,w1,h.so,q2]
    ·linarith only[q3,hz.hw,ez,az,w7,w3,erz,w1,bone,ezr,w4,q7,q1,t6,q2]
    ·rcases h.zeros60 with ⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩
     ·linarith only[j5,hz.hw,ez,az,w7,w3,w1,bone,erz,w4,q7,q1,ezr,q5,q2]
     ·linarith only[q5,m1,ez,ezr,q0,w3,j5,un,t8,w4,q7,q1,w6,bzero,q2]
     ·linarith only[j4,erz,w0,w1,w3,hz.hw,m1,q0,ut,w4,q7,q1,w7,bzero,q2]
     ·linarith only[j4,ezr,ez,q5,w3,w6,q0,un,t8,w4,q7,q1,m1,bzero,q2]
     ·linarith only[j4,w1,w0,j8,w3,erz,ez,q0,ut,w4,q7,q1,w7,bzero,q2]
     ·linarith only[j4,q5,ez,w6,w3,ezr,q0,un,t8,w4,q7,q1,m1,bzero,q2]
     ·linarith only[j4,q5,ez,w6,w3,ezr,q0,un,t8,w4,q7,q1,m1,bzero,q2]
  ·have mixZ:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩
   ·linarith only[rb,hz.hw,ez,ezr,w3,uv,w1,um,bone,w4,q7,q1,bzero,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·linarith only[ez,kwz,w3,w6,uk,t7,uv,bone,w4,q7,j2,kz,bzero,q2]
   ·linarith only[ez,kwz,w3,w6,uk,t7,uv,bone,w4,q7,j2,kz,bzero,q2]
   ·linarith only[ez,kwz,w3,w6,uk,t7,uv,bone,w4,q7,q1,kz,bzero,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,g4⟩|⟨q2,q7,g4⟩|⟨q2,q7⟩
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·rcases hf with q5|q5
    ·linarith only[w6,q5,ie,t9,t6,w3,av,uk,t7,bone,w4,q7,q1,uv,bzero,hg]
    ·linarith only[q2,q5,ie,h.so,w6,w3,h.b0,t8,av,t7,bone,un,w4,q7,q1,bzero,hg]
   ·rcases hf with q5|q5
    ·linarith only[q8,ie,w6,w3,h.b0,t8,q5,t7,uv,bone,w4,q7,j2,h.so,bzero,hg]
    ·linarith only[h.so,q2,ie,t8,w6,w3,h.b0,av,q5,t7,bone,un,w4,q7,j2,bzero,hg]
   ·exfalso;linarith only[q2,q8]
   ·exfalso;linarith only[q2,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q2,q8]
   ·rcases hf with q5|q5
    ·linarith only[q2,w6,t8,w3,h.b0,ie,q5,t7,uv,bone,w4,q7,j2,h.so,bzero,hg]
    ·linarith only[h.so,q2,ie,t8,w6,w3,h.b0,av,q5,t7,bone,un,w4,q7,j2,bzero,hg]
   ·exfalso;linarith only[q2,q8]
   ·exfalso;linarith only[q2,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·linarith only[t7,h.so,ie,her,gr,h.b0,uv,cm,w6,bone,q1,g4,j2,um,bzero,q2]
   ·linarith only[hw,t6,ie,her,gr,av,cm,w6,uv,bone,w4,g4,q1,t9,bzero,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q8,q2]
   ·linarith only[hw,t6,ie,av,her,gr,bone,cm,uv,w6,w4,g4,q1,t9,bzero,q2]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q8,q2]
   ·linarith only[hw,t6,ie,av,her,gr,uv,cm,w6,bone,w4,q7,q1,t9,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pos;have t8:=h.q.he.1;have w3:=h.q.hc;have w6:=h.q.hi;have w7:=h.q.hr;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=w7;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j1|j1
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j1 cost mix jetCost (by decide) (by decide) (by decide)
   have jlz : L<0 ∨ (2*64≤L ∧ L<4*64) ∨ 6*64≤L:=by
     have hh:=jlog rfl j1
     clear * - hh
     omega
   simp only[TSpec62,psiSpec,JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q8,q1⟩:=mixCell
    rcases nu with q5|q5
    ·have q0:=q5
     linarith only[hk,t8,m5,w6,q5,w3,m4,ie,av,t7,bone,un,q8,wax1,q1,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with q0|⟨q0,j5⟩
     ·have q6:=q5
      linarith only[hk,w6,q5,w3,m4,t8,ie,t7,uv,bone,q8,wax1,q1,lmu,m5,bzero,hg]
     ·have q6:=q5
      linarith only[q0,w6,hk,w3,m4,t8,t7,uv,bone,ie,wax1,q1,q8,m5,q6,bzero,hg]
   ·obtain ⟨q8,q1,j2,f1⟩:=mixCell
    rcases nu with q5|q5
    ·have q0:=q5
     linarith only[hk,t8,m5,w6,w3,m4,ie,av,t7,bone,un,wax3,q8,hg,f1,q0,bzero,wax1]
    ·rcases nearDiv53 nuq with q0|⟨q0,j5⟩
     ·have q6:=q5
      linarith only[hk,w6,w3,m4,t8,ie,t7,uv,bone,wax3,q8,hg,f1,m5,q6,bzero,wax1]
     ·have q6:=q5
      linarith only[w6,hk,w3,m4,t8,ie,t7,uv,bone,wax3,q8,hg,f1,q0,m5,q6,bzero]
   ·obtain ⟨q8,q1,j2,f1⟩:=mixCell
    rcases nu with q5|q5
    ·have q0:=q5
     linarith only[hk,t8,m5,w6,q8,w3,m4,ie,av,t7,bone,un,hg,q5,f1,lmu,bzero,wax3]
    ·rcases nearDiv53 nuq with q0|⟨q0,j5⟩
     ·have q6:=q5
      have j0:=q5
      rcases h.fix with q4|⟨q4,f4,g0⟩
      ·linarith only[hk,w6,wax0,w3,m4,ut,ie,t7,uv,q4,hg,q5,f1,lmu,m5,bzero,wax3]
      ·rcases step53 k (10) with q9|q9
       ·linarith only[hk,m5,q9,j1,lmu,m4,uv,ie,t7,h.q.hv.1,q0,cm,q5,f1,bone,bzero,wax3]
       ·rcases h.cash67 with j9|⟨j9,y4⟩
        ·exfalso;linarith only[q4,j9]
        ·rcases h.uCases with f5|⟨f5,o2,o8,t2,t3⟩
         ·linarith only[bone,hk,f4,ie,wax0,w3,w6,t7,f5,hg,q5,f1,lmu,q9,bzero,wax3]
         ·linarith only[bone,hk,t8,o8,y4,wax0,j1,uv,w6,lmu,cm,q5,f1,q9,f5,bzero,wax3]
     ·have q6:=q5
      linarith only[w6,q8,w3,m4,t8,ie,t7,uv,bone,hg,hk,f1,q0,m5,q6,bzero,wax3]
   ·obtain ⟨q8,q1,j2⟩:=mixCell
    rcases nu with q5|q5
    ·linarith only[hk,re,m5,w6,q5,j1,m4,ie,av,t7,bone,uk,ur,cm,j2,lmu,bzero,wax2]
    ·have q0:=q5
     have q6:=q5
     rcases jlz with j0|⟨j0,j7⟩|j0
     ·exfalso;linarith only[j0,wax0]
     ·exfalso;linarith only[j7,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·rcases h.vCases with q9|⟨q9,f7,y0,y8,y9,o4⟩
       ·linarith only[h.q.hK,hk,t8,q9,j1,w6,t7,q4,cm,j2,j0,ur,bzero,wax2]
       ·have vr:=hv q9
        linarith only[m5,hk,uv,j1,m4,w6,ie,t7,q9,q4,cm,j2,j0,rv,bzero,wax2]
      ·linarith only[h.q.hK,hk,t8,q4,w6,j1,ie,t7,bone,un,cm,j2,j0,rv,wax2]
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
   ·rcases nu2 with q5|q5
    ·rcases nu with q0|q0
     ·linarith only[hk,t8,m5,w6,q8,av,m4,ie,cm,t7,bone,un,y2,y,hL,lmu3,q0,q5,bzero,j1]
     ·linarith only[cm,hk,q0,h.q.ha,q8,m5,m4,t8,ie,w7,bone,y,w6,t7,lmu3,y2,av,q5,bzero,j1]
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,q5,uk,q8,m5,m4,re,ie,w7,bone,y2,w6,lmu3,t7,y,av,q0,bzero,j1]
     ·linarith only[cm,hk,ur,q5,t8,q8,m5,m4,ie,rv,bone,y2,w6,t7,y,q0,av,lmu3,bzero,j1]
   ·rcases nu2 with q5|q5
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,w6,q8,h.q.ha,q5,m5,m4,t8,ie,bone,t7,lmu2,y,y2,q0,av,lmu3,bzero,j1]
     ·linarith only[cm,hk,h.q.ha,q5,m5,m4,t8,ie,w7,bone,y,w6,t7,lmu2,y2,av,q0,bzero,j1]
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,uk,q0,m5,m4,re,ie,w7,bone,y2,w6,lmu,t7,y,av,q5,bzero,j1]
     ·rcases nearDiv53 nuq3 with q6|⟨q6,f2⟩
      ·linarith only[hk,w6,q8,ie,m4,t8,cm,t7,uv,bone,y2,q6,y,lmu3,q0,m5,q5,bzero,j1]
      ·rcases h.bucket hg with j0|⟨j0,j7⟩|⟨j0,j7⟩|⟨j0,j7⟩
       ·exfalso;linarith only[j0,j1]
       ·rcases h.vCases with q4|⟨q4,f4,g0,g3,g6,y5⟩
        ·rcases splitGap53 h.modT (by decide) (0) with q9|q9
         ·linarith only[uk,q6,t8,q4,hk,w6,t7,q9,j7,y2,ur,y,q0,um,q5,bzero,j1]
         ·linarith only[h.q.hK,q6,t8,q9,q4,hk,w6,t7,bone,un,j7,y2,w7,y,q0,q5,j1]
        ·have vr:=hv q4
         linarith only[m5,q6,ut,hk,m4,w6,ie,t7,q4,g6,j7,y2,rv,y,q0,q5,bzero,j1]
       ·rcases h.vCases with q4|⟨q4,f4,g0,g3,g6,y5⟩
        ·rcases splitGap53 h.modT (by decide) (0) with q9|q9
         ·rcases nearDiv53 nuq2 with j9|⟨j9,y4⟩
          ·linarith only[m5,q6,t8,q4,j7,m4,ie,t7,q9,hk,y2,j9,y,q0,um,q5,bzero,j0]
          ·linarith only[h.q.hK,q6,t8,q4,y4,h.q.hs,w6,t7,q9,hk,ur,j7,y,q0,y2,bzero,j0]
         ·linarith only[h.q.hK,q6,t8,q9,q4,j7,w6,t7,bone,un,hk,y2,w7,y,q0,q5,j0]
        ·have vr:=hv q4
         linarith only[m5,q6,ut,j7,m4,w6,ie,t7,q4,g6,hk,y2,rv,y,q0,q5,bzero,j0]
       ·linarith only[m5,q6,w6,j7,m4,ie,t7,ur,bone,hk,y2,rv,y,q0,uv,q5,bzero,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pos;have t8:=h.q.he.1;have w0:=h.q.hv.1;have w4:=h.q.hL;have w6:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j1|⟨j1,f6⟩|⟨j1,f6⟩|⟨j1,f6⟩
  ·have jlz : L<0 ∨ (2*64≤L ∧ L<4*64) ∨ 6*64≤L:=by
     have hh:=jlog rfl j1
     clear * - hh
     omega
   have oneAll:=mainBands73 (by decide) (one j1) (mainY j1) (mainJ j1)
   simp only[JSpec72,zSpec72,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨q8,q1,j2⟩:=mixCell
    linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,wax2,j2,bzero,wax0]
   ·obtain ⟨q8,q1⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q5|q5
    ·rcases step53 r (59) with q0|q0
     ·rcases h.uCases with q6|⟨q6,f2,g1,f8,g9⟩
      ·rcases step53 r (57) with j0|j0
       ·linarith only[ie,high.eq,h.q.hv.1,h.q.ha,h.so,h.q.hc,h.b0,j0,hg,h.pay.pos,av,q5,h.q.hL,wax1,q1,bzero,wax0]
       ·rcases h.vCases with q4|⟨q4,f4,g0,g3,g6,y5⟩
        ·rcases step53 k (35) with q9|q9
         ·linarith only[h.pay.pos,h.q.hv.1,h.so,q6,q9,j0,j1,h.b0,ie,cm,q5,h.q.hL,wax1,q1,bzero,wax0]
         ·linarith only[cm,h.q.hi,q9,h.pay.pos,j0,j1,q4,q6,wax0,q5,h.q.hL,wax1,q1,bzero,ie]
        ·linarith only[av,hg,q6,h.q.hi,h.pay.pos,h.q.hc,h.b0,h.so,f4,wax0,high.eq,q5,h.q.hL,wax1,q1,bzero,ie]
      ·linarith only[ie,high.eq,h.so,g1,h.q.hc,q0,h.pay.pos,hg,h.q.hv.1,um,q5,h.q.hL,wax1,q1,h.b0,bzero,wax0]
     ·linarith only[h.pay.pos,h.q.he.1,cm,q0,h.so,j1,h.b0,wax0,q5,uv,h.q.hL,wax1,q1,h.q.hi,bzero,h.q.hv.1]
    ·rcases step53 r (57) with q0|q0
     ·linarith only[q5,high.eq,bone,h.q.ha,h.so,h.q.hc,h.b0,un,hg,h.pay.pos,h.q.hv.1,ie,h.q.hL,wax1,q1,q0,wax0]
     ·rcases h.vCases with q6|⟨q6,f2,g1,f8,g9,y1⟩
      ·rcases step53 k (35) with j0|j0
       ·linarith only[q5,bone,h.so,un,j0,q0,j1,h.b0,ie,cm,h.pay.pos,h.q.hL,wax1,q1,h.q.hv.1,wax0]
       ·linarith only[cm,q0,h.q.hi,j0,h.pay.pos,q5,j1,un,q6,wax0,bone,h.q.hL,wax1,q1,ie]
      ·exfalso;linarith only[q5,un,g9]
   ·obtain ⟨q8,q1,j2,f1⟩:=mixCell
    linarith only[ie,high.eq,h.b0,h.so,h.q.he.1,h.q.hi,h.q.hc,av,h.pay.pos,hg,bone,un,wax1,wax3,f1,bzero,wax0]
   ·obtain ⟨q8,q1,j2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q5|q5
    ·rcases step53 r (46) with q0|q0
     ·rcases h.uCases with q6|⟨q6,f2,g1,f8,g9⟩
      ·rcases splitGap53 h.q.hp (by decide) (22) with j0|j0
       ·rcases step53 r (44) with q4|q4
        ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,q4,h.q.ha,high.eq,h.b0,hg,wax0]
        ·rcases h.vCases with q9|⟨q9,f7,y0,y8,y9,o4⟩
         ·linarith only[q4,high.eq,h.pay.pos,q6,la,h.q.hc,h.b0,q9,j0,hg,av,q5,h.q.hL,wax2,j2,bzero,wax0]
         ·exfalso;linarith only[h.q.he.2,high.eq,f7,y8,hg,j0,wax0]
       ·linarith only[j0,ie,cm,h.q.he.1,j1,h.b0,q6,h.q.hi,h.pay.pos,q5,h.q.hL,wax2,j2,h.so,bzero,wax0]
      ·linarith only[h.b0,h.so,h.pay.pos,q0,g1,high.eq,h.q.hc,ie,hg,h.q.hv.1,um,q5,h.q.hL,wax2,j2,bzero,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (23) with q6|q6
      ·linarith only[h.q.hv.1,q6,cm,uv,h.q.hi,q0,j1,h.b0,h.so,h.pay.pos,q5,h.q.hL,wax2,j2,bzero,wax0]
      ·linarith only[h.q.hv.1,h.q.he.1,cm,uv,h.q.hi,j1,h.b0,q6,h.pay.pos,q5,h.q.hL,wax2,j2,h.so,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
     ·rcases step53 r (44) with q6|q6
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.ha,high.eq,hg,h.b0,q6,wax0]
      ·rcases h.vCases with j0|⟨j0,j7,f3,f0,g5,o1⟩
       ·linarith only[q6,high.eq,h.pay.pos,h.q.ha,la,h.q.hc,h.b0,j0,q0,q5,un,bone,h.q.hL,wax2,j2,hg,wax0]
       ·exfalso;linarith only[q5,g5,un]
     ·linarith only[q0,q5,j1,bone,h.b0,h.pay.pos,un,h.q.hi,h.q.he.1,ie,h.q.hL,wax2,j2,h.so,cm,wax0]
   ·obtain ⟨q8,q1,j2,_⟩:=mixCell
    rcases h.mains60 high with ⟨q5,q3⟩|⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6,f9⟩|⟨q5,q3,j3,j6,f9⟩
    ·linarith only[q3,high.w2,h.q.hv.1,h.pay.floor,h.q.he.1,lm,j1,ie,cm,bone,av,wax1,wax2,j2,high.eq,wax0]
    ·rcases jlz with q0|⟨q0,j5⟩|q0
     ·exfalso;linarith only[q0,wax1]
     ·linarith only[j6,h.q.hv.1,q3,h.q.he.1,high.eq,j1,cm,q0,q5,ut,ie,wax2,j2,high.w2,bzero,wax0]
     ·linarith only[q0,h.q.hv.1,q3,h.q.he.1,high.eq,j1,cm,ie,q5,ut,j6,wax2,j2,high.w2,bzero,wax0]
    ·rcases h.vCases with q0|⟨q0,j5,j8,j4,g7,o6⟩
     ·rcases jlz with q6|⟨q6,f2⟩|q6
      ·exfalso;linarith only[wax1,q6]
      ·linarith only[j6,cm,h.q.ha,lm,j1,h.q.hi,q6,q0,q5,ut,q3,wax2,j2,high.eq,bzero,wax0]
      ·linarith only[q6,cm,h.q.ha,lm,j1,h.q.hi,q3,q0,q5,ut,j6,wax2,j2,high.eq,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,q0,j3,h.q.he.2,high.w2,j5]
    ·linarith only[j6,lm,h.q.hv.1,high.eq,q3,j1,cm,ie,h.q.he.1,q5,ut,wax1,wax2,j2,bzero,wax0]
    ·linarith only[j6,cm,h.q.he.1,q3,ie,high.eq,j1,h.q.hv.1,lm,q5,ut,wax1,wax2,j2,bzero,wax0]
   ·rcases se j1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q8,q1⟩:=mixCell
     rcases h.mains60 high with ⟨q5,q3⟩|⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6,f9⟩|⟨q5,q3,j3,j6,f9⟩
     ·linarith only[q3,av,h.q.he.1,h.q.hi,ie,j1,lm,cm,high.eq,bone,un,h.q.hL,y7,q1,h.pay.floor,wax0]
     ·linarith only[j6,high.eq,h.q.hv.1,q3,h.q.he.1,j1,cm,ie,q5,ut,h.q.hL,y7,q1,high.w2,bzero,wax0]
     ·linarith only[j6,h.q.hi,cm,high.w5,high.w2,j1,ie,h.q.he.2,q5,ut,h.q.hL,y7,q1,high.eq,bzero,wax0]
     ·linarith only[j6,h.q.hv.1,cm,high.eq,q3,j1,h.q.he.1,lm,q5,ut,h.q.hL,y7,q1,ie,bzero,wax0]
     ·linarith only[j6,h.q.he.1,cm,q3,high.eq,j1,h.q.hv.1,lm,q5,ut,h.q.hL,y7,q1,ie,bzero,wax0]
    ·obtain ⟨q8,q1⟩:=mixCell
     rcases h.mains60 high with ⟨q5,q3⟩|⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6,f9⟩|⟨q5,q3,j3,j6,f9⟩
     ·linarith only[q3,av,h.q.he.1,h.q.hi,ie,j1,cm,high.eq,lm,bone,un,h.q.hL,wax1,q1,h.pay.floor,ge8]
     ·linarith only[j6,high.eq,ie,q3,h.q.he.1,j1,cm,h.q.hv.1,high.w2,q5,ut,h.q.hL,wax1,q1,bzero,ge8]
     ·linarith only[j6,ie,cm,high.w5,h.q.hi,j1,high.w2,h.q.he.2,q5,ut,h.q.hL,wax1,q1,high.eq,bzero,ge8]
     ·linarith only[j6,lm,h.q.he.1,high.eq,q3,j1,h.q.hv.1,cm,q5,ut,h.q.hL,wax1,q1,ie,bzero,ge8]
     ·linarith only[j6,h.q.hv.1,cm,q3,h.q.he.1,j1,high.eq,lm,q5,ut,h.q.hL,wax1,q1,ie,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j1 with q8|⟨q8,q1⟩|q8
   ·linarith only[av,high.eq,t8,f6,w6,q8,h.b0,ie,h.so,t7,bone,un,w4,y,y2,bzero,j1]
   ·linarith only[h.so,w6,av,f6,high.eq,t8,h.b0,t7,j1,ie,bone,un,q1,y,y2,bzero,q8]
   ·rcases h.mains60 high with ⟨q5,q3⟩|⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6,f9⟩|⟨q5,q3,j3,j6,f9⟩
    ·linarith only[q3,f6,h.pay.floor,w0,lm,high.w2,ie,bone,t8,j1,av,w4,y,y2,high.eq,q8]
    ·linarith only[j6,w0,f6,t8,high.eq,q3,j1,ie,q5,ut,w4,y,y2,high.w2,bzero,q8]
    ·linarith only[j6,f6,j1,high.w5,h.q.hv.2,ie,high.w2,w6,q5,ut,w4,y,y2,high.eq,bzero,q8]
    ·linarith only[j6,lm,w0,high.eq,ie,q3,f6,j1,t8,q5,ut,w4,y,y2,bzero,q8]
    ·linarith only[j6,f6,j1,t8,high.eq,w0,ie,q3,lm,q5,ut,w4,y,y2,bzero,q8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j1 with q8|⟨q8,q1,j2⟩|q8
   ·linarith only[av,f6,t8,q8,w6,high.eq,h.b0,ie,h.so,t7,bone,un,w4,y,y2,bzero,j1]
   ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
    ·rcases step53 k (128) with q0|q0
     ·linarith only[t7,f6,q0,h.so,lm,ie,w6,h.b0,j1,t8,av,q5,q1,y,y2,bzero,q8]
     ·linarith only[t7,f6,w6,av,high.eq,q0,h.b0,ie,j1,q5,h.so,q1,y,y2,uv,bzero,q8]
    ·linarith only[q5,f6,w6,av,t8,high.eq,high.w2,h.b0,bone,h.so,un,t7,q1,y,y2,ie,j1]
   ·linarith only[q8,j1,w0,lm,ie,high.eq,h.pay.floor,t8,cm,high.w2,av,bone,w4,y,y2,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,t8,high.w2,f6,ie,h.b0,w6,h.so,t7,bone,un,w4,y,y2,bzero,cm]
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
theorem G512Psi73psiex379a0n0R:JRulesB72 .e .psi 512 ⟨1487894991232592028821105664,1487894991232592028821105664,-2963148579387878135695114240,319708657147821947627412224,1161865632546117120220144896,-1481574289693939067847557120,-239194569791066174650266880,0,1299343676864756304873443850,2963148579387878135695114240,36152388405394925108854784,-451904855067436563860684800,-649671838432378152436721925,0,64685067276849623871344683,0,5744916944980869446121683⟩ 42563891612823935324201671 20960991785802054997759505:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w7:=h.q.hr;have m1:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q7,g4,g2⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1,j2,f1⟩|⟨q8,q1,j2,f1,g8⟩
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6,f9⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,erz,ezr,w3,w6,t7,q0,un,q7,g2,f1,j6,bzero]
     ·linarith only[q2,erz,ezr,w3,w6,t7,bone,un,q7,g2,f1,j6,q0]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,erz,ezr,w3,w6,t7,q0,un,q7,g2,f1,f9,bzero]
     ·linarith only[q2,erz,ezr,w3,w6,t7,bone,un,q0,q7,g2,f1,f9]
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3,j6⟩|⟨q5,q3,j3,j6,f9⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,erz,ezr,w3,w6,t7,q0,un,q7,g2,g8,j6,bzero]
     ·linarith only[q2,erz,ezr,w3,w6,t7,bone,un,q0,q7,g2,g8,j6]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q2,erz,ezr,w3,w6,t7,q0,un,q7,g2,g8,f9,bzero]
     ·linarith only[q2,erz,ezr,w3,w6,t7,bone,un,q0,q7,g2,g8,f9]
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩|⟨q8,q1,j2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3⟩|⟨q5,q3,j3⟩
    ·rcases h.zeros60 with ⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩
     ·linarith only[j5,hz.hw,w0,az,w7,w3,erz,w1,bone,ezr,w4,q7,q1,q3,t6,q2]
     ·linarith only[rb,m1,ez,ezr,w1,w3,j5,q0,ut,w4,q7,q1,w6,q3,bzero,q2]
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
      ·exfalso;linarith only[q6,q0]
      ·exfalso;linarith only[j5,q6]
      ·linarith only[j4,ezr,t8,erz,w3,hz.hw,j8,q0,un,w4,q7,q1,q6,q3,bzero,q2]
      ·linarith only[q6,erz,w1,w3,hz.hw,w7,t8,q0,ut,w4,q7,q1,m1,q3,bzero,q2]
      ·linarith only[q6,erz,w1,w3,q0,m1,f2,ezr,un,w4,q7,q1,t8,q3,bzero,q2]
      ·linarith only[q6,ut,w0,ezr,j8,w3,erz,t8,q0,w4,q7,q1,w1,q3,bzero,q2]
      ·linarith only[q6,w1,erz,un,w3,t8,w0,ezr,q0,w4,q7,q1,m1,q3,bzero,q2]
      ·linarith only[q6,w1,m1,erz,w0,w3,t8,un,q0,w4,q7,q1,ezr,q3,bzero,q2]
     ·rcases h.vCases with q6|⟨q6,f2,g1,f8,g9,y1⟩
      ·rcases h.zero66 with j0|j0|j0|j0
       ·exfalso;linarith only[j0,q0]
       ·exfalso;linarith only[j5,j0]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f4⟩|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[j5,q4]
        ·rcases h.zero67 with q9|q9|q9|⟨q9,f7⟩|q9|q9|q9
         ·exfalso;linarith only[q9,q0]
         ·exfalso;linarith only[j5,q9]
         ·linarith only[j4,w7,t8,erz,w3,ezr,q9,q0,w0,w4,q7,q1,q4,q3,bzero,q2]
         ·linarith only[j4,f7,t8,w7,w3,ezr,erz,q0,un,w4,q7,q1,q4,q3,bzero,q2]
         ·linarith only[j4,q9,t8,w7,w3,ezr,erz,q0,un,w4,q7,q1,q4,q3,bzero,q2]
         ·linarith only[q9,w7,t8,erz,w3,ezr,j4,q0,un,w4,q7,q1,q4,q3,bzero,q2]
         ·linarith only[q9,w7,j4,t8,w3,ezr,erz,q0,un,w4,q7,q1,q4,q3,bzero,q2]
        ·linarith only[q4,erz,t8,w7,w3,ut,m1,q0,w0,w4,q7,q1,w1,q3,bzero,q2]
        ·linarith only[m1,f4,erz,w3,ezr,w1,t8,q0,ut,w4,q7,q1,w7,q3,bzero,q2]
        ·linarith only[q4,erz,j4,w3,ezr,w7,t8,q0,un,w4,q7,q1,w1,q3,bzero,q2]
        ·linarith only[q4,erz,t8,w1,w3,ezr,m1,q0,ut,w4,q7,q1,w7,q3,bzero,q2]
        ·linarith only[q4,erz,m1,t8,w3,ezr,w1,q0,ut,w4,q7,q1,w7,q3,bzero,q2]
       ·linarith only[j4,j0,erz,re,w3,q6,h.q.he.2,q0,ut,w4,q7,q1,w6,q3,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       linarith only[j4,vr,ez,erz,w3,w6,w1,q0,ut,w4,q7,q1,f2,q3,bzero,q2]
     ·linarith only[j4,w1,ezr,j8,w3,erz,q0,ut,w4,q7,q1,w0,q3,bzero,q2]
     ·rcases h.vCases with q6|⟨q6,f2,g1,f8,g9,y1⟩
      ·rcases h.noGPay with j0|⟨j0,j7⟩|j0
       ·exfalso;linarith only[h.so,hz.hw,t8,j0,w1,h.b0,az,w0,q2]
       ·exfalso;linarith only[j0,q0]
       ·rcases h.alignedZero73 q0 j5 with ⟨q4,alignedPay⟩|⟨⟨q4,f4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
        ·rcases alignedPay with q9|q9
         ·linarith only[j4,q0,t8,ezr,w3,hz.hw,q4,erz,w7,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[m1,q9,ez,w0,w3,t8,w7,q0,ut,w4,q7,q1,erz,q3,bzero,q2]
        ·rcases alignedPay with q9|⟨q9,f7⟩
         ·linarith only[f4,erz,q4,t8,w3,w7,ezr,q0,un,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[f7,erz,w7,t8,w3,m1,ezr,q0,w0,w4,q7,q1,w1,q3,bzero,q2]
        ·linarith only[j4,q4,t8,w1,w3,erz,w7,q6,q0,ut,w4,q7,q1,q3,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[q4,w7,t8,erz,w3,ezr,j4,q0,un,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[q9,w7,t8,w1,w3,erz,m1,q6,q0,ut,w4,q7,q1,q3,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[q4,w7,j4,t8,w3,ezr,erz,q0,un,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[q9,w7,m1,t8,w3,erz,w1,q6,q0,ut,w4,q7,q1,q3,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       rcases h.noGPay with j0|⟨j0,j7⟩|j0
       ·exfalso;linarith only[vw,vr,w1,j8,q6,t8,j0,q2]
       ·exfalso;linarith only[j0,q0]
       ·rcases h.zero67 with q4|q4|q4|⟨q4,f4⟩|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[q4,j5]
        ·linarith only[j4,w6,q6,ezr,w3,vr,q4,un,q0,w4,q7,q1,f2,q3,bzero,q2]
        ·linarith only[j4,f4,t8,ez,w3,vr,w6,uv,q0,w4,q7,q1,f2,q3,bzero,q2]
        ·linarith only[j4,q4,ez,vr,w3,w6,w1,uv,q0,w4,q7,q1,f2,q3,bzero,q2]
        ·linarith only[q4,vr,ez,w1,w3,w6,j4,uv,q0,w4,q7,q1,f2,q3,bzero,q2]
        ·linarith only[q4,j4,ez,w3,w6,w1,f2,uv,q0,w4,q7,q1,vr,q3,bzero,q2]
     ·rcases h.vCases with q6|⟨q6,f2,g1,f8,g9,y1⟩
      ·rcases h.noGPay with j0|⟨j0,j7⟩|j0
       ·exfalso;linarith only[h.so,hz.hw,t8,j0,w1,h.b0,az,w0,q2]
       ·exfalso;linarith only[j0,q0]
       ·rcases h.alignedZero73 q0 j5 with ⟨q4,alignedPay⟩|⟨⟨q4,f4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
        ·rcases alignedPay with q9|q9
         ·linarith only[j4,q0,t8,ezr,w3,q4,erz,w7,hz.hw,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[m1,q9,ez,w0,w3,t8,w7,q0,ut,w4,q7,q1,erz,q3,bzero,q2]
        ·rcases alignedPay with q9|⟨q9,f7⟩
         ·linarith only[j4,f4,t8,w7,w3,ezr,erz,q0,un,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[f7,t8,w7,m1,w3,ezr,erz,q0,w0,w4,q7,q1,w1,q3,bzero,q2]
        ·linarith only[j4,q4,q6,w7,w3,erz,w1,q0,ut,w4,q7,q1,t8,q3,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[q4,erz,t8,w7,w3,ezr,j4,q0,un,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[q9,w1,q6,w7,w3,erz,m1,q0,ut,w4,q7,q1,t8,q3,bzero,q2]
        ·rcases alignedPay with q9|q9
         ·linarith only[q4,t8,j4,w7,w3,ezr,erz,q0,un,w4,q7,q1,q9,q3,bzero,q2]
         ·linarith only[q9,q6,m1,w7,w3,erz,w1,q0,ut,w4,q7,q1,t8,q3,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       rcases h.noGPay with j0|⟨j0,j7⟩|j0
       ·exfalso;linarith only[vw,vr,w1,j8,q6,t8,j0,q2]
       ·exfalso;linarith only[j0,q0]
       ·rcases h.zero67 with q4|q4|q4|⟨q4,f4⟩|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[q4,j5]
        ·linarith only[j4,w6,t8,ezr,w3,q0,q4,vr,un,w4,q7,q1,f2,q3,bzero,q2]
        ·linarith only[j4,f4,ez,vr,w3,w6,t8,uv,q0,w4,q7,q1,f2,q3,bzero,q2]
        ·linarith only[j4,q4,ez,vr,w3,w6,w1,uv,q0,w4,q7,q1,f2,q3,bzero,q2]
        ·linarith only[q4,w1,ez,vr,w3,w6,j4,uv,q0,w4,q7,q1,f2,q3,bzero,q2]
        ·linarith only[q4,ez,j4,vr,w3,w6,w1,uv,q0,w4,q7,q1,f2,q3,bzero,q2]
    ·rcases h.zeros60 with ⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩
     ·linarith only[hz.hw,w0,az,w7,w3,erz,w1,bone,ezr,j5,w4,q7,q1,j3,t6,q2]
     ·linarith only[m1,ez,ezr,w1,w3,j5,q0,ut,rb,w4,q7,q1,w6,j3,bzero,q2]
     ·linarith only[erz,t8,w1,w3,hz.hw,w7,q0,ut,j4,w4,q7,q1,m1,j3,bzero,q2]
     ·linarith only[ezr,ez,erz,w3,w6,q0,un,t8,j4,w4,q7,q1,m1,j3,bzero,q2]
     ·linarith only[w1,ezr,j8,w3,erz,q0,ut,j4,w4,q7,q1,w0,j3,bzero,q2]
     ·linarith only[rb,ez,ezr,q0,w3,m1,uv,t8,j4,w4,q7,q1,w6,j3,bzero,q2]
     ·linarith only[rb,ez,ezr,q0,w3,m1,un,t8,j4,w4,q7,q1,w6,j3,bzero,q2]
   ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3⟩|⟨q5,q3,j3⟩
    ·linarith only[hz.hw,ezr,w3,uv,w1,erz,bone,rb,w4,q7,j2,ez,q3,bzero,q2]
    ·linarith only[hz.hw,ezr,w3,uv,w1,erz,bone,rb,w4,q7,j2,ez,j3,bzero,q2]
  ·have mixZ:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3⟩
    ·rcases h.zeros60 with ⟨q0,j5⟩|⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩
     ·linarith only[j5,hz.hw,w0,az,w7,w3,erz,w1,bone,ezr,w4,q7,q1,q3,t6,q2]
     ·linarith only[rb,m1,ez,ezr,w1,w3,j5,q0,ut,w4,q7,q1,w6,q3,bzero,q2]
     ·linarith only[j4,erz,t8,w1,w3,hz.hw,w7,q0,ut,w4,q7,q1,m1,q3,bzero,q2]
     ·linarith only[j4,ezr,ez,erz,w3,w6,q0,un,t8,w4,q7,q1,m1,q3,bzero,q2]
     ·linarith only[j4,w1,ezr,j8,w3,erz,q0,ut,w4,q7,q1,w0,q3,bzero,q2]
     ·linarith only[j4,rb,ez,ezr,q0,w3,m1,uv,t8,w4,q7,q1,w6,q3,bzero,q2]
     ·linarith only[j4,rb,ez,ezr,q0,w3,m1,un,t8,w4,q7,q1,w6,q3,bzero,q2]
  ·have mixZ:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3⟩
    ·linarith only[rb,hz.hw,ezr,w3,uv,w1,erz,bone,w4,q7,q1,ez,q3,bzero,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3⟩|⟨q5,q3,j3⟩|⟨q5,q3⟩
    ·linarith only[uk,ez,kwz,w3,w6,t7,uv,bone,w4,q7,j2,kz,j3,bzero,q2]
    ·linarith only[ez,kwz,w3,w6,t7,uv,bone,uk,w4,q7,j2,kz,j3,bzero,q2]
    ·exfalso;linarith only[q8,q5]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3⟩|⟨q5,q3,j3⟩|⟨q5,q3⟩
    ·linarith only[ez,kwz,w3,w6,t7,uv,bone,uk,w4,q7,j2,kz,j3,bzero,q2]
    ·linarith only[ez,kwz,w3,w6,t7,uv,bone,uk,w4,q7,j2,kz,j3,bzero,q2]
    ·exfalso;linarith only[q8,q5]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q3,j3⟩|⟨q5,q3,j3⟩|⟨q5,q3⟩
    ·exfalso;linarith only[q5,q8]
    ·exfalso;linarith only[q5,q8]
    ·linarith only[uk,ez,kwz,w3,w6,t7,uv,bone,w4,q7,q1,kz,q3,bzero,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,g4⟩|⟨q2,q7,g4⟩|⟨q2,q7⟩
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·rcases hf with q5|q5
    ·linarith only[w6,q5,ie,h.q.he.2,w3,uk,t7,bone,w4,q7,q1,uv,jetCost,bzero,hg]
    ·linarith only[q2,q5,ie,h.so,w6,w3,h.b0,t8,av,t7,bone,un,w4,q7,q1,jetCost,bzero,hg]
   ·rcases hf with q5|q5
    ·linarith only[h.so,q8,ie,w6,w3,h.b0,q5,t7,uv,bone,w4,q7,j2,t8,jetCost,bzero,hg]
    ·linarith only[h.so,q2,ie,t8,w6,w3,h.b0,av,q5,t7,bone,un,w4,q7,j2,jetCost,bzero,hg]
   ·exfalso;linarith only[q2,q8]
   ·exfalso;linarith only[q2,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q2,q8]
   ·rcases hf with q5|q5
    ·linarith only[h.so,q2,w6,w3,h.b0,ie,q5,t7,uv,bone,w4,q7,j2,t8,jetCost,bzero,hg]
    ·linarith only[h.so,q2,ie,t8,w6,w3,h.b0,av,q5,t7,bone,un,w4,q7,j2,jetCost,bzero,hg]
   ·exfalso;linarith only[q2,q8]
   ·exfalso;linarith only[q2,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·linarith only[t7,h.so,ie,her,w3,h.b0,t8,cm,w6,bone,q1,g4,j2,um,jetCost,bzero,q2]
   ·linarith only[hw,t6,ie,her,w3,uv,cm,w6,av,bone,w4,g4,q1,um,jetCost,bzero,q8]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q8,q2]
   ·linarith only[hw,t6,ie,uv,her,w3,bone,cm,av,w6,w4,g4,q1,um,jetCost,bzero,q2]
  ·rcases costs53 mix hp with ⟨q8,q1⟩|⟨q8,q1,j2⟩|⟨q8,q1,j2⟩|⟨q8,q1⟩
   ·exfalso;linarith only[q8,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q8,q2]
   ·linarith only[hw,t6,ie,uv,her,w3,av,cm,w6,bone,w4,q7,q1,um,jetCost,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pos;have t8:=h.q.he.1;have w3:=h.q.hc;have w6:=h.q.hi;have w7:=h.q.hr;have w8:=h.q.ha;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=w7;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j1|j1
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j1 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q8,q1⟩:=mixCell
    obtain ⟨q5,q3⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t8,m5,w8,q0,w3,m4,ie,w6,t7,av,bone,q5,wax1,q1,q3,lmu,bzero,hg]
    ·linarith only[m5,hk,w6,q0,w3,m4,ie,t7,uv,bone,q5,wax1,q1,t8,q3,lmu,bzero,hg]
   ·obtain ⟨q8,q1,j2,f1⟩:=mixCell
    obtain ⟨q5,q3,j3,j6⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t8,m5,w8,q0,w3,m4,ie,w6,t7,av,bone,wax3,q5,hg,f1,j6,bzero,wax1]
    ·linarith only[m5,hk,w6,q0,w3,m4,ie,t7,uv,bone,wax3,q5,hg,f1,t8,j6,bzero,wax1]
   ·obtain ⟨q8,q1,j2,f1⟩:=mixCell
    obtain ⟨q5,q3,j3,j6⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t8,m5,w8,q5,w3,m4,ie,w6,t7,av,bone,hg,q0,f1,j6,lmu,bzero,wax3]
    ·linarith only[m5,hk,w6,q5,w3,m4,ie,t7,uv,bone,hg,q0,f1,t8,j6,lmu,bzero,wax3]
   ·obtain ⟨q8,q1,j2⟩:=mixCell
    obtain ⟨q5,q3,j3⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,re,m5,uk,q0,w3,m4,ie,w6,t7,av,bone,j3,cm,j2,w7,lmu,bzero,wax2]
    ·have q6:=q0
     have j0:=q0
     rcases splitGap53 h.modT (by decide) (0) with q4|q4
     ·rcases h.vCases with q9|⟨q9,f7,y0,y8,y9,o4⟩
      ·linarith only[h.q.hK,hk,t8,q9,w3,w7,w6,t7,q4,j3,cm,j2,wax0,ur,bzero,wax2]
      ·have vr:=hv q9
       linarith only[m5,hk,uv,w3,m4,w6,ie,t7,q9,q4,j3,cm,j2,wax0,rv,bzero,wax2]
     ·linarith only[h.q.hK,hk,t8,q4,w6,w3,ie,t7,bone,ur,j3,cm,j2,wax0,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q8|q8
   ·rcases nu with q5|q5
    ·linarith only[hk,t8,m5,w8,q8,w6,m4,ie,cm,t7,av,bone,y2,hL,y,lmu2,q5,y3,bzero,j1]
    ·linarith only[cm,hk,q5,w8,q8,m5,m4,t8,ie,w6,bone,y,t7,w7,lmu2,y2,av,y3,bzero,j1]
   ·rcases nu with q5|q5
    ·linarith only[cm,hk,q8,w8,q5,m5,m4,t8,ie,w6,bone,y2,t7,lmu,w7,y,av,y3,bzero,j1]
    ·linarith only[m5,hk,w6,q8,ie,m4,cm,t7,uv,bone,y2,rv,y,lmu2,q5,ur,y3,bzero,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.floor;have t7:=h.pay.pos;have t8:=h.q.he.1;have t9:=h.q.he.2;have w0:=h.q.hv.1;have w1:=h.q.hv.2;have w3:=h.q.hc;have w4:=h.q.hL;have w6:=h.q.hi;have w8:=h.q.ha;have m4:=h.b0;have m5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j1|⟨j1,f6⟩|⟨j1,f6⟩|⟨j1,f6⟩
  ·have oneAll:=mainBands73 (by decide) (one j1) (mainY j1) (mainJ j1)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,m4,w1,w0,m5,w8,wax0,hg]
   ·exfalso;linarith only[w0,w8,w1,wax0,m4,hw,m5,high.eq,hg]
   ·obtain ⟨q8,q1,j2⟩:=mixCell
    obtain ⟨q5,q3,j3⟩:=jetCell
    linarith only[hw,w0,bone,av,ie,m5,w3,m4,w8,hg,high.eq,t7,wax1,wax2,j2,j3,bzero,wax0]
   ·obtain ⟨q8,q1⟩:=mixCell
    obtain ⟨q5,q3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (230) with q6|q6
     ·rcases step53 r (460) with j0|j0
      ·exfalso;linarith only[m5,high.eq,w1,w0,w8,j0,m4,hg,wax0]
      ·linarith only[q6,t7,q0,av,w1,w3,m4,wax0,la,hg,high.eq,m5,w4,wax1,q1,q3,bzero,j0]
     ·rcases h.uCases with j0|⟨j0,j7,f3,f0,g5⟩
      ·linarith only[q6,j0,m5,w6,cm,w3,m4,wax0,t7,t8,q0,w4,wax1,q1,q3,bzero,ie]
      ·rcases step53 r (462) with q4|q4
       ·exfalso;linarith only[q4,m5,high.eq,q6,f3,w0,m4,wax0,hg,ie]
       ·rcases splitGap53 h.q.hp (by decide) (231) with q9|q9
        ·linarith only[cm,uv,j7,q4,t7,w3,m4,wax0,m5,w6,q0,w4,wax1,q1,q9,q3,bzero]
        ·linarith only[t8,q9,cm,j7,w6,w3,m4,wax0,uv,m5,q0,w4,wax1,q1,t7,q3,bzero]
    ·rcases splitGap53 h.q.hp (by decide) (230) with q6|q6
     ·rcases step53 r (460) with j0|j0
      ·exfalso;linarith only[high.eq,w1,w8,j0,m4,hg,m5,w0,wax0]
      ·linarith only[q0,t7,un,bone,w1,w3,m4,wax0,la,hg,high.eq,q6,w4,wax1,q1,q3,av,j0]
     ·rcases h.uCases with j0|⟨j0,j7,f3,f0,g5⟩
      ·linarith only[q0,m5,w6,bone,w3,m4,wax0,t7,t8,q6,w4,wax1,q1,j0,q3,cm,ie]
      ·linarith only[t8,m5,high.eq,f3,q0,w3,m4,wax0,hg,j0,uv,w4,wax1,q1,bone,q3,t7,w6]
   ·obtain ⟨q8,q1,j2,f1⟩:=mixCell
    obtain ⟨q5,q3,j3,j6⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (409) with q6|q6
     ·linarith only[m4,high.eq,w0,w8,m5,w3,ie,t7,hg,q6,av,q0,wax1,wax3,f1,j6,bzero,wax0]
     ·rcases h.uCases with j0|⟨j0,j7,f3,f0,g5⟩
      ·rcases h.vCases with q4|⟨q4,f4,g0,g3,g6,y5⟩
       ·rcases step53 k (307) with q9|q9
        ·linarith only[m4,w0,j0,q9,q6,w3,ie,cm,m5,t7,q0,wax1,wax3,f1,j6,bzero,wax0]
        ·linarith only[t8,q6,w6,q9,j0,w3,q4,cm,t7,q0,wax1,wax3,f1,j6,bzero,wax0]
       ·linarith only[ie,m5,w6,j0,f4,t7,w3,m4,q4,hg,high.eq,q0,wax1,wax3,f1,j6,bzero,wax0]
      ·rcases step53 r (411) with q4|q4
       ·linarith only[ie,m5,um,f3,w0,w3,m4,t7,hg,q4,high.eq,q0,wax1,wax3,f1,j6,bzero,wax0]
       ·linarith only[q4,t8,j7,m5,w3,m4,w6,cm,uv,q0,wax1,wax3,f1,t7,j6,bzero,wax0]
    ·rcases step53 r (409) with q6|q6
     ·linarith only[m4,high.eq,w0,w8,m5,w3,q0,t7,hg,bone,av,ie,wax1,wax3,f1,j6,q6,wax0]
     ·rcases h.vCases with j0|⟨j0,j7,f3,f0,g5,o1⟩
      ·rcases h.uCases with q4|⟨q4,f4,g0,g3,g6⟩
       ·rcases step53 k (307) with q9|q9
        ·linarith only[m4,bone,q4,q9,q6,w3,ie,cm,m5,q0,t7,wax1,wax3,f1,j6,w0,wax0]
        ·linarith only[bone,q6,w6,av,q9,w3,j0,cm,q0,high.eq,t7,wax1,wax3,f1,j6,t8,wax0]
       ·linarith only[m5,q0,um,g0,w3,m4,j0,w6,hg,high.eq,t7,wax1,wax3,f1,bone,j6,t8,wax0]
      ·exfalso;linarith only[un,q0,g5]
   ·obtain ⟨q8,q1,j2⟩:=mixCell
    obtain ⟨q5,q3,j3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (358) with q6|q6
     ·rcases splitGap53 h.q.hp (by decide) (178) with j0|j0
      ·exfalso;linarith only[w1,w0,m5,t9,w8,high.eq,m4,hg,j0,wax0]
      ·exfalso;linarith only[w0,high.eq,j0,hg,w8,m5,q6,ie,m4,wax0]
     ·rcases h.uCases with j0|⟨j0,j7,f3,f0,g5⟩
      ·rcases h.vCases with q4|⟨q4,f4,g0,g3,g6,y5⟩
       ·rcases splitGap53 h.q.hp (by decide) (179) with q9|q9
        ·linarith only[w6,t7,j0,cm,w3,m4,q4,q9,q6,m5,q0,w4,wax2,j2,j3,bzero,wax0]
        ·rcases step53 k (333) with j9|j9
         ·linarith only[j9,cm,j0,t7,w3,m4,q9,m5,ie,q0,w4,wax2,j2,w0,j3,bzero,wax0]
         ·linarith only[cm,q9,t7,w6,w3,q4,t8,j0,q0,w4,wax2,j2,j9,j3,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (179) with q9|q9
        ·exfalso;linarith only[t9,high.eq,f4,q9,g3,hg,wax0]
        ·linarith only[high.eq,t6,uv,q9,w6,j1,q4,ie,cm,q0,w4,wax2,j2,f4,j3,bzero,wax0]
      ·rcases step53 k (333) with q4|q4
       ·rcases step53 e (0) with q9|q9
        ·exfalso;linarith only[high.eq,q9,w0,q4,m5,m4,f3,ie,hg,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (179) with j9|j9
         ·exfalso;linarith only[high.eq,t9,m4,j9,w0,m5,f3,w1,hg,wax0]
         ·linarith only[q4,cm,w0,q9,w3,m5,m4,j9,uv,t7,q0,w4,wax2,j2,j3,bzero,wax0]
       ·rcases h.fix with q9|⟨q9,f7,y0⟩
        ·exfalso;linarith only[j7,q9]
        ·rcases step53 r (360) with j9|j9
         ·exfalso;linarith only[f3,j9,high.eq,q4,hg,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (180) with f5|f5
          ·linarith only[y0,j9,q4,high.eq,w6,cm,w3,f5,f7,uv,wax0,w4,wax2,j2,bone,j3,q0]
          ·linarith only[y0,w6,high.eq,f5,ie,w3,t8,cm,uv,bone,w4,wax2,j2,q4,j3,q0,wax0]
    ·rcases step53 r (358) with q6|q6
     ·rcases splitGap53 h.q.hp (by decide) (178) with j0|j0
      ·exfalso;linarith only[w1,m5,t9,w8,high.eq,m4,hg,j0,w0,wax0]
      ·exfalso;linarith only[w0,high.eq,j0,hg,w8,q6,ie,m4,m5,wax0]
     ·rcases h.vCases with j0|⟨j0,j7,f3,f0,g5,o1⟩
      ·rcases h.uCases with q4|⟨q4,f4,g0,g3,g6⟩
       ·rcases splitGap53 h.q.hp (by decide) (179) with q9|q9
        ·linarith only[w6,t7,m5,bone,w3,m4,j0,q9,q0,q4,q6,w4,wax2,j2,j3,cm,wax0]
        ·rcases step53 k (333) with j9|j9
         ·linarith only[j9,bone,q4,t7,w3,m4,q9,m5,q0,ie,w4,wax2,j2,w0,j3,cm,wax0]
         ·linarith only[cm,q9,q4,t7,w6,w3,j0,bone,q0,t8,w4,wax2,j2,j9,j3,wax0]
       ·rcases step53 k (333) with q9|q9
        ·linarith only[high.eq,ie,q0,m4,w0,q9,w3,m5,g0,um,t7,w4,wax2,j2,bone,j3,hg,wax0]
        ·linarith only[high.eq,q0,q9,g0,w3,j0,w6,hg,um,t7,w4,wax2,j2,bone,j3,t8,wax0]
      ·exfalso;linarith only[q0,un,g5]
   ·obtain ⟨q8,q1,j2,_⟩:=mixCell
    obtain ⟨q5,q3,j3,_⟩:=jetCell
    rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4,g7⟩|⟨q0,j5,j8,j4,g7⟩
    ·linarith only[j5,av,t8,high.w2,lm,j1,ie,cm,high.eq,bone,w6,wax1,wax2,j2,j3,t6,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (170) with q6|q6
     ·linarith only[j4,av,w1,j5,lm,w3,hg,t9,q0,un,wax1,wax2,j2,q6,j3,bzero,wax0]
     ·rcases h.vCases with j0|⟨j0,j7,f3,f0,g5,o1⟩
      ·rcases step53 p (1679) with q4|q4
       ·linarith only[j4,ie,j0,q4,high.eq,j1,j5,cm,q0,ut,wax1,wax2,j2,q6,j3,bzero,wax0]
       ·linarith only[high.eq,t8,j0,q6,w3,cm,q4,w6,q0,ut,wax1,wax2,j2,j5,j3,bzero,wax0]
      ·linarith only[j4,w6,high.w2,j0,high.eq,j1,ie,cm,uv,q0,wax1,wax2,j2,j7,j3,bzero,wax0]
    ·rcases h.vCases with q6|⟨q6,f2,g1,f8,g9,y1⟩
     ·linarith only[j4,cm,w8,lm,j1,w6,j5,q6,q0,ut,wax1,wax2,j2,high.eq,j3,bzero,wax0]
     ·exfalso;linarith only[w6,j8,high.w2,t9,q6,f2]
    ·linarith only[j4,w6,t8,high.eq,lm,j1,j5,cm,q0,ut,wax1,wax2,j2,ie,j3,bzero,wax0]
    ·linarith only[j4,t8,cm,j5,high.eq,j1,w6,lm,q0,ut,wax1,wax2,j2,ie,j3,bzero,wax0]
   ·rcases se j1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q8,q1⟩:=mixCell
     obtain ⟨q5,q3⟩:=jetCell
     rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4,g7⟩|⟨q0,j5,j8,j4,g7⟩
     ·linarith only[j5,av,t8,high.w2,ie,j1,lm,cm,high.eq,bone,w6,w4,y7,q1,q3,t6,wax0]
     ·linarith only[j4,high.eq,w0,j5,t8,j1,cm,ie,q0,ut,w4,y7,q1,high.w2,q3,bzero,wax0]
     ·linarith only[j4,w6,cm,high.w5,high.w2,j1,ie,t9,q0,ut,w4,y7,q1,high.eq,q3,bzero,wax0]
     ·linarith only[j4,w6,t8,high.eq,lm,j1,j5,cm,q0,ut,w4,y7,q1,ie,q3,bzero,wax0]
     ·linarith only[j4,w6,cm,j5,t8,j1,high.eq,lm,q0,ut,w4,y7,q1,ie,q3,bzero,wax0]
    ·obtain ⟨q8,q1⟩:=mixCell
     obtain ⟨q5,q3⟩:=jetCell
     rcases h.mains60 high with ⟨q0,j5⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4⟩|⟨q0,j5,j8,j4,g7⟩|⟨q0,j5,j8,j4,g7⟩
     ·linarith only[j5,av,t8,high.w2,ie,j1,cm,high.eq,lm,bone,w6,w4,wax1,q1,q3,t6,ge8]
     ·linarith only[j4,high.eq,ie,j5,t8,j1,cm,w0,high.w2,q0,ut,w4,wax1,q1,q3,bzero,ge8]
     ·linarith only[j4,ie,cm,high.w5,w6,j1,high.w2,t9,q0,ut,w4,wax1,q1,high.eq,q3,bzero,ge8]
     ·linarith only[j4,lm,t8,high.eq,j5,j1,w6,cm,q0,ut,w4,wax1,q1,ie,q3,bzero,ge8]
     ·linarith only[j4,w6,cm,j5,t8,j1,high.eq,lm,q0,ut,w4,wax1,q1,ie,q3,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,t8,f6,high.w2,w8,m4,w6,m5,t7,bone,ie,w4,y,y2,y3,bzero,j1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,f6,t8,high.w2,w8,high.eq,m4,w6,m5,t7,bone,ie,w4,y,y2,y3,bzero,j1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,t8,high.w2,f6,w8,m4,w6,m5,t7,bone,ie,w4,y,y2,y3,bzero,j1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

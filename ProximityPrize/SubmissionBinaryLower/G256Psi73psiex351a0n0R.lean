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
theorem G256Psi73psiex351a0n0R:JRulesB72 .e .psi 256 ⟨1195358660316930769582414209062045474304,1195358660316930769582414209062045474304,-1585142628244696079816287304954584764672,224054401861211096024231637482397108868,966225803308463356784186644451935197692,-1190280205169674452808418281934332306560,-175886476361066847757633312665568516988,0,44105149129759989861027270168115102710,-3538749514668684844931775238400000,33148075595042393441663123208889689600,2539227573628158386997963563856583872,-538586448211019773877571615042278174880,0,53532019716083601705198381272926821486,0,963995501832788219872679200949209458⟩ 41079632973253986813233095775771336073 17326156453476660968268894500536753094:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.pole.1;have t8:=h.pay.pos;have t9:=h.q.he.1;have w1:=h.q.hv.1;have w3:=h.q.hv.2;have w4:=h.q.hc;have w6:=h.q.hL;have w7:=h.q.hi;have w8:=h.q.hr;have m2:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q4,g5,g8⟩|⟨q2,q4⟩|⟨q2,q4⟩|⟨q2,q4⟩|⟨q2,q4⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q6,q1,j5,f3⟩|⟨q6,q1,j5,f3,y5⟩
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q8,q3,j4,j8⟩|⟨q8,q3,j4,j8,g6⟩
    ·linarith only[q2,re,erz,ezr,w4,w7,t8,t5,w1,q4,g8,f3,j8,bzero]
    ·linarith only[q2,re,erz,ezr,w4,w7,t8,t5,w1,q4,g8,f3,g6,bzero]
   ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q8,q3,j4,j8⟩|⟨q8,q3,j4,j8,g6⟩
    ·linarith only[q2,re,erz,ezr,w4,w7,t8,t5,w1,q4,g8,y5,j8,bzero]
    ·linarith only[q2,re,erz,ezr,w4,w7,t8,t5,w1,q4,g8,y5,g6,bzero]
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q6,q1⟩|⟨q6,q1,j5⟩
   ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q8,q3⟩|⟨q8,q3,j4⟩
    ·rcases h.zeros60 with ⟨q0,j3⟩|⟨q0,j3⟩|⟨q0,j3,j6,q9⟩|⟨q0,j3,j6,q9⟩|⟨q0,j3,j6,q9⟩|⟨q0,j3,j6,q9⟩|⟨q0,j3,j6,q9⟩
     ·linarith only[j3,hz.hw,ez,az,w8,w4,w1,w3,bone,ezr,w6,q4,q1,q3,q0,q2]
     ·linarith only[rb,m2,ez,w8,w3,w4,j3,q0,ut,w6,q4,q1,ezr,q3,bzero,q2]
     ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f2⟩|j0|j0|j0
      ·exfalso;linarith only[j0,q0]
      ·exfalso;linarith only[j3,j0]
      ·linarith only[q9,ezr,w1,erz,w4,hz.hw,j6,t5,un,w6,q4,q1,j0,q3,bzero,q2]
      ·linarith only[j0,erz,w3,w4,hz.hw,w8,t9,q0,ut,w6,q4,q1,m2,q3,bzero,q2]
      ·linarith only[j0,w8,w3,w4,ezr,m2,erz,t5,un,w6,q4,q1,t9,q3,bzero,q2]
      ·linarith only[j0,w1,ezr,j6,w4,erz,t9,q0,ut,w6,q4,q1,w3,q3,bzero,q2]
      ·linarith only[j0,w3,w1,w8,w4,t9,erz,ezr,ut,w6,q4,q1,m2,q3,bzero,q2]
      ·linarith only[j0,w3,m2,erz,w1,w4,t9,t5,w8,w6,q4,q1,ezr,q3,bzero,q2]
     ·rcases h.zero66 with j0|j0|j0|j0
      ·exfalso;linarith only[j0,q0]
      ·exfalso;linarith only[j3,j0]
      ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,j9⟩|j1|j1|j1
       ·exfalso;linarith only[j1,q0]
       ·exfalso;linarith only[j3,j1]
       ·rcases h.zero67 with q5|q5|q5|⟨q5,f6⟩|q5|q5|q5
        ·exfalso;linarith only[q5,q0]
        ·exfalso;linarith only[j3,q5]
        ·linarith only[q9,w8,t9,erz,w4,ezr,q5,t5,w1,w6,q4,q1,j1,q3,bzero,q2]
        ·linarith only[q9,f6,t9,w8,w4,ezr,erz,t5,w1,w6,q4,q1,j1,q3,bzero,q2]
        ·linarith only[q9,q5,t9,w8,w4,ezr,erz,t5,w1,w6,q4,q1,j1,q3,bzero,q2]
        ·linarith only[q5,w8,t9,erz,w4,ezr,q9,t5,w1,w6,q4,q1,j1,q3,bzero,q2]
        ·linarith only[q5,w8,q9,t9,w4,ezr,erz,t5,w1,w6,q4,q1,j1,q3,bzero,q2]
       ·linarith only[j1,t9,w1,w8,w4,w3,m2,q0,ut,w6,q4,q1,erz,q3,bzero,q2]
       ·linarith only[m2,j9,erz,w4,q0,w3,t9,w1,ut,w6,q4,q1,w8,q3,bzero,q2]
       ·linarith only[j1,re,q9,w4,q0,w3,erz,w1,ut,w6,q4,q1,w8,q3,bzero,q2]
       ·linarith only[j1,erz,t9,w3,w4,q0,m2,w1,ut,w6,q4,q1,w8,q3,bzero,q2]
       ·linarith only[j1,erz,m2,t9,w4,q0,w3,w1,ut,w6,q4,q1,w8,q3,bzero,q2]
      ·linarith only[q9,j0,erz,ezr,w4,w7,t5,un,re,w6,q4,q1,ez,q3,bzero,q2]
     ·linarith only[q9,w3,q0,j6,w4,erz,ez,w1,ut,w6,q4,q1,w8,q3,bzero,q2]
     ·rcases h.vCases with j0|⟨j0,f2,g2,f9,g3,g4⟩
      ·rcases h.noGPay with j1|⟨j1,j9⟩|j1
       ·exfalso;linarith only[h.so,hz.hw,t9,j1,w3,h.b0,az,w1,q2]
       ·exfalso;linarith only[j1,q0]
       ·rcases h.alignedZero73 q0 j3 with ⟨q5,alignedPay⟩|⟨⟨q5,f6⟩,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩
        ·rcases alignedPay with j2|j2
         ·linarith only[q9,w8,t9,ezr,w4,hz.hw,q5,erz,ut,w6,q4,q1,j2,q3,bzero,q2]
         ·linarith only[m2,j2,ez,w1,w4,t9,w8,q0,ut,w6,q4,q1,erz,q3,bzero,q2]
        ·rcases alignedPay with j2|⟨j2,f4⟩
         ·linarith only[f6,erz,q5,t9,w4,w8,ezr,t5,w1,w6,q4,q1,j2,q3,bzero,q2]
         ·linarith only[f4,erz,w8,t9,w4,m2,ezr,t5,w1,w6,q4,q1,w3,q3,bzero,q2]
        ·linarith only[q9,q5,t9,w3,w4,erz,w8,hz.hw,q0,ut,w6,q4,q1,q3,bzero,q2]
        ·rcases alignedPay with j2|j2
         ·linarith only[q5,w8,t9,erz,w4,ezr,q9,t5,w1,w6,q4,q1,j2,q3,bzero,q2]
         ·linarith only[j2,w8,w1,w3,w4,erz,m2,hz.hw,q0,ut,w6,q4,q1,q3,bzero,q2]
        ·rcases alignedPay with j2|j2
         ·linarith only[q5,w8,t9,ezr,w4,q9,erz,t5,w1,w6,q4,q1,j2,q3,bzero,q2]
         ·linarith only[j2,w8,m2,w1,w4,erz,w3,hz.hw,q0,ut,w6,q4,q1,q3,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j0
       rcases h.noGPay with j1|⟨j1,j9⟩|j1
       ·exfalso;linarith only[vw,t9,vr,w3,j6,j0,j1,q2]
       ·exfalso;linarith only[j1,q0]
       ·rcases h.zero67 with q5|q5|q5|⟨q5,f6⟩|q5|q5|q5
        ·exfalso;linarith only[q5,q0]
        ·exfalso;linarith only[q5,j3]
        ·linarith only[q9,w7,ez,ezr,w4,vr,q5,un,t5,w6,q4,q1,f2,q3,bzero,q2]
        ·linarith only[q9,f6,vr,ez,w4,w7,av,uv,ut,w6,q4,q1,f2,q3,bzero,q2]
        ·linarith only[q9,q5,ez,vr,w4,w7,av,uv,ut,w6,q4,q1,f2,q3,bzero,q2]
        ·linarith only[q5,vr,ez,av,w4,w7,q9,uv,ut,w6,q4,q1,f2,q3,bzero,q2]
        ·linarith only[q5,vr,ez,w7,w4,q9,av,uv,ut,w6,q4,q1,f2,q3,bzero,q2]
     ·rcases h.vCases with j0|⟨j0,f2,g2,f9,g3,g4⟩
      ·rcases h.noGPay with j1|⟨j1,j9⟩|j1
       ·exfalso;linarith only[h.so,hz.hw,t9,j1,w3,h.b0,az,w1,q2]
       ·exfalso;linarith only[j1,q0]
       ·rcases h.alignedZero73 q0 j3 with ⟨q5,alignedPay⟩|⟨⟨q5,f6⟩,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩
        ·rcases alignedPay with j2|j2
         ·linarith only[q9,w8,t9,ezr,w4,erz,q5,ut,hz.hw,w6,q4,q1,j2,q3,bzero,q2]
         ·linarith only[m2,j2,ez,w1,w4,t9,w8,q0,ut,w6,q4,q1,erz,q3,bzero,q2]
        ·rcases alignedPay with j2|⟨j2,f4⟩
         ·linarith only[q9,f6,t9,w8,w4,ezr,erz,t5,w1,w6,q4,q1,j2,q3,bzero,q2]
         ·linarith only[f4,t9,w8,m2,w4,ezr,erz,t5,w1,w6,q4,q1,w3,q3,bzero,q2]
        ·linarith only[q9,q5,hz.hw,w8,w4,erz,w3,q0,ut,w6,q4,q1,t9,q3,bzero,q2]
        ·rcases alignedPay with j2|j2
         ·linarith only[q5,erz,t9,w8,w4,ezr,q9,t5,w1,w6,q4,q1,j2,q3,bzero,q2]
         ·linarith only[j2,w3,hz.hw,w8,w4,erz,m2,q0,ut,w6,q4,q1,w1,q3,bzero,q2]
        ·rcases alignedPay with j2|j2
         ·linarith only[q5,ezr,t9,w8,w4,q9,erz,t5,w1,w6,q4,q1,j2,q3,bzero,q2]
         ·linarith only[j2,erz,w1,w8,w4,m2,w3,q0,ut,w6,q4,q1,hz.hw,q3,bzero,q2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j0
       rcases h.noGPay with j1|⟨j1,j9⟩|j1
       ·exfalso;linarith only[vw,t9,vr,w3,j6,j0,j1,q2]
       ·exfalso;linarith only[j1,q0]
       ·linarith only[q9,j1,ez,w7,w4,vr,av,uv,ut,w6,q4,q1,f2,q3,bzero,q2]
    ·rcases h.zeros60 with ⟨q0,j3⟩|⟨q0,j3⟩|⟨q0,j3,j6,q9⟩|⟨q0,j3,j6,q9⟩|⟨q0,j3,j6,q9⟩|⟨q0,j3,j6,q9⟩|⟨q0,j3,j6,q9⟩
     ·linarith only[hz.hw,ez,az,w8,w4,w1,w3,bone,ezr,j3,w6,q4,q1,j4,q0,q2]
     ·linarith only[m2,ez,w8,w3,w4,j3,q0,ut,rb,w6,q4,q1,ezr,j4,bzero,q2]
     ·linarith only[erz,w1,w3,w4,hz.hw,w8,q0,ut,q9,w6,q4,q1,m2,j4,bzero,q2]
     ·linarith only[ezr,w1,erz,w4,ez,h.q.he.2,t5,un,q9,w6,q4,q1,m2,j4,bzero,q2]
     ·linarith only[w3,q0,j6,w4,erz,ez,w1,ut,q9,w6,q4,q1,w8,j4,bzero,q2]
     ·linarith only[rb,ez,ezr,w3,w4,m2,q0,ut,q9,w6,q4,q1,w7,j4,bzero,q2]
     ·linarith only[rb,ez,ezr,w3,w4,m2,q0,ut,q9,w6,q4,q1,w7,j4,bzero,q2]
   ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q8,q3⟩|⟨q8,q3,j4⟩
    ·linarith only[hz.hw,ez,ezr,w4,w1,w3,um,bone,rb,w6,q4,j5,q3,bzero,q2]
    ·linarith only[hz.hw,ez,ezr,w4,w1,w3,um,bone,rb,w6,q4,j5,j4,bzero,q2]
  ·have mixZ:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q6,q1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q8,q3⟩
    ·rcases h.zeros60 with ⟨q0,j3⟩|⟨q0,j3⟩|⟨q0,j3,j6,q9⟩|⟨q0,j3,j6,q9⟩|⟨q0,j3,j6,q9⟩|⟨q0,j3,j6,q9⟩|⟨q0,j3,j6,q9⟩
     ·linarith only[j3,hz.hw,ez,az,w8,w4,w1,w3,bone,ezr,w6,q4,q1,q3,q0,q2]
     ·linarith only[rb,m2,ez,w8,w3,w4,j3,q0,ut,w6,q4,q1,ezr,q3,bzero,q2]
     ·linarith only[q9,erz,w1,w3,w4,hz.hw,w8,q0,ut,w6,q4,q1,m2,q3,bzero,q2]
     ·linarith only[q9,ezr,w1,erz,w4,ez,h.q.he.2,t5,un,w6,q4,q1,m2,q3,bzero,q2]
     ·linarith only[q9,w3,q0,j6,w4,erz,ez,w1,ut,w6,q4,q1,w8,q3,bzero,q2]
     ·linarith only[q9,rb,ez,ezr,w3,w4,m2,q0,ut,w6,q4,q1,w7,q3,bzero,q2]
     ·linarith only[q9,rb,ez,ezr,w3,w4,m2,q0,ut,w6,q4,q1,w7,q3,bzero,q2]
  ·have mixZ:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q6,q1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q8,q3⟩
    ·linarith only[rb,hz.hw,ezr,w4,w1,w3,um,bone,w6,q4,q1,ez,q3,bzero,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q6,q1,j5⟩|⟨q6,q1,j5⟩|⟨q6,q1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q8,q3,j4⟩|⟨q8,q3,j4⟩|⟨q8,q3⟩
    ·linarith only[ez,kwz,w4,w7,uk,t8,uv,ut,w6,q4,j5,kz,j4,bzero,q2]
    ·linarith only[ez,kwz,w4,w7,uk,t8,uv,ut,w6,q4,j5,kz,j4,bzero,q2]
    ·exfalso;linarith only[q6,q8]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q8,q3,j4⟩|⟨q8,q3,j4⟩|⟨q8,q3⟩
    ·linarith only[ez,kwz,w4,w7,uk,t8,uv,ut,w6,q4,j5,kz,j4,bzero,q2]
    ·linarith only[ez,kwz,w4,w7,uk,t8,uv,ut,w6,q4,j5,kz,j4,bzero,q2]
    ·exfalso;linarith only[q6,q8]
   ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q8,q3,j4⟩|⟨q8,q3,j4⟩|⟨q8,q3⟩
    ·exfalso;linarith only[q8,q6]
    ·exfalso;linarith only[q8,q6]
    ·linarith only[ez,kwz,w4,w7,uk,t8,uv,ut,w6,q4,q1,kz,q3,bzero,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.pole.1;have t7:=h.pay.floor;have t8:=h.pay.pos;have w0:=h.q.he.2;have w4:=h.q.hc;have w6:=h.q.hL;have w7:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q4⟩|⟨q2,q4⟩|⟨q2,q4,g5⟩|⟨q2,q4,g5⟩|⟨q2,q4⟩
  ·rcases costs53 mix hp with ⟨q6,q1⟩|⟨q6,q1,j5⟩|⟨q6,q1,j5⟩|⟨q6,q1⟩
   ·rcases hf with q8|q8
    ·linarith only[w7,q8,w0,h.q.hK,t7,w4,av,h.q.hv.2,t8,ut,w6,q4,q1,uv,jetCost,bzero,hg]
    ·linarith only[q2,q8,w0,h.so,h.q.ha,w4,h.b0,w7,av,t8,t5,un,w6,q4,q1,jetCost,bzero,hg]
   ·rcases hf with q8|q8
    ·linarith only[h.so,q2,w0,w7,h.q.hv.2,w4,h.b0,q8,t8,uv,ut,w6,q4,j5,jetCost,bzero,hg]
    ·linarith only[h.so,q2,w0,h.q.hv.1,w7,w4,h.b0,av,q8,t8,t5,un,w6,q4,j5,jetCost,bzero,hg]
   ·exfalso;linarith only[q2,q6]
   ·exfalso;linarith only[q2,q6]
  ·rcases costs53 mix hp with ⟨q6,q1⟩|⟨q6,q1,j5⟩|⟨q6,q1,j5⟩|⟨q6,q1⟩
   ·exfalso;linarith only[q2,q6]
   ·rcases hf with q8|q8
    ·linarith only[h.so,q2,h.q.hv.2,w7,w4,h.b0,w0,q8,t8,uv,ut,w6,q4,j5,jetCost,bzero,hg]
    ·linarith only[h.so,q2,w0,h.q.hv.1,w7,w4,h.b0,av,q8,t8,t5,un,w6,q4,j5,jetCost,bzero,hg]
   ·exfalso;linarith only[q2,q6]
   ·exfalso;linarith only[q2,q6]
  ·rcases costs53 mix hp with ⟨q6,q1⟩|⟨q6,q1,j5⟩|⟨q6,q1,j5⟩|⟨q6,q1⟩
   ·exfalso;linarith only[q6,q2]
   ·exfalso;linarith only[q1,q2]
   ·linarith only[t8,h.so,ie,w0,her,gr,h.b0,cm,w7,uv,ut,q1,g5,j5,jetCost,bzero,q6]
   ·linarith only[hw,t7,ie,w0,her,gr,av,cm,w7,uv,ut,w6,g5,q1,jetCost,bzero,q6]
  ·rcases costs53 mix hp with ⟨q6,q1⟩|⟨q6,q1,j5⟩|⟨q6,q1,j5⟩|⟨q6,q1⟩
   ·exfalso;linarith only[q6,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q6,q2]
   ·linarith only[hw,t7,ie,av,w0,her,gr,ut,cm,uv,w7,w6,g5,q1,jetCost,bzero,q2]
  ·rcases costs53 mix hp with ⟨q6,q1⟩|⟨q6,q1,j5⟩|⟨q6,q1,j5⟩|⟨q6,q1⟩
   ·exfalso;linarith only[q6,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q6,q2]
   ·linarith only[hw,t7,ie,av,w0,her,gr,uv,cm,w7,ut,w6,q4,q1,jetCost,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.pole.1;have t8:=h.pay.pos;have w0:=h.q.he.2;have w1:=h.q.hv.1;have w3:=h.q.hv.2;have w4:=h.q.hc;have w7:=h.q.hi;have m5:=h.b0;have m6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with q7|q7
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) q7 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q6,q1⟩:=mixCell
    obtain ⟨q8,q3⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,w7,m6,h.q.ha,q0,w4,m5,w0,av,t8,t5,un,q8,wax1,q1,q3,lmu,bzero,hg]
    ·linarith only[m6,hk,w3,w7,q0,w4,m5,w0,t8,uv,ut,q8,wax1,q1,q3,lmu,bzero,hg]
   ·obtain ⟨q6,q1,j5,f3⟩:=mixCell
    obtain ⟨q8,q3,j4,j8⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,w7,m6,h.q.ha,q0,w4,m5,w0,av,t8,t5,un,wax3,q8,hg,f3,j8,bzero,wax1]
    ·linarith only[m6,hk,w3,w7,q0,w4,m5,w0,t8,uv,ut,wax3,q8,hg,f3,j8,bzero,wax1]
   ·obtain ⟨q6,q1,j5,f3⟩:=mixCell
    obtain ⟨q8,q3,j4,j8⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,w7,m6,h.q.ha,q8,w4,m5,w0,av,t8,t5,un,hg,q0,f3,j8,lmu,bzero,wax3]
    ·have j0:=q0
     have j1:=q0
     rcases splitGap53 h.q.hp (by decide) (63) with q5|q5
     ·rcases step53 k (41) with j2|j2
      ·exfalso;linarith only[hk,j2,wax0,m5,w3,hg,m6,j1,w1]
      ·rcases h.cash67 with j7|⟨j7,f5⟩
       ·linarith only[j2,hk,w0,lmu,wax0,w4,q5,t8,j7,ut,hg,q0,f3,w3,j8,bzero,wax3]
       ·rcases h.uCases with f0|⟨f0,f7,g9,y6,o4⟩
        ·linarith only[hk,w0,q5,lmu,wax0,w4,w3,t8,j2,f0,hg,q0,f3,j7,j8,bzero,wax3]
        ·linarith only[f5,hk,w0,q5,bone,wax0,w4,lmu,j2,uv,ut,hg,q0,f3,g9,f0,j8,wax3]
     ·rcases step53 k (44) with j2|j2
      ·rcases h.vCases with j7|⟨j7,f5,o5,y8,o6,o7⟩
       ·linarith only[hk,q5,ut,wax1,q7,m5,m6,t8,w0,cm,j7,f3,w7,uv,j8,bzero,wax3]
       ·have vr:=hv j7
        exfalso;linarith only[y8,hk,j7,w7,ie,j2,q5]
      ·linarith only[j2,hk,w3,w7,q7,w0,t8,uv,ut,cm,wax1,f3,q5,j8,bzero,wax3]
   ·obtain ⟨q6,q1,j5⟩:=mixCell
    obtain ⟨q8,q3,j4⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,w7,m6,rv,q0,q7,m5,w0,av,t8,ue,ut,j4,cm,j5,re,lmu,bzero,wax2]
    ·have j0:=q0
     have j1:=q0
     rcases h.vCases with q5|⟨q5,f6,g0,y0,y1,y9⟩
     ·rcases nearDiv53 nuq with j2|⟨j2,f4⟩
      ·linarith only[m6,hk,w3,q5,q0,q7,m5,w0,t8,ut,j4,cm,j5,wax0,j2,um,bzero,wax2]
      ·have j7:=j2
       have f5:=f4
       have f0:=j2
       have f7:=f4
       rcases step53 k (0) with f1|f1
       ·rcases h.uCases with g1|⟨g1,o0,o8,o1,o2⟩
        ·rcases step53 i (0) with y4|y4
         ·linarith only[re,w1,y4,q7,hk,m6,g1,t8,ut,j4,cm,j5,wax0,f1,m5,bzero,wax2]
         ·linarith only[m6,re,g1,ie,q7,m5,hk,t8,ut,j4,cm,j5,wax0,y4,w0,bzero,wax2]
        ·linarith only[um,o2,o0,q7,w0,ie,t8,o1,f1,j4,cm,j5,wax0,hk,bzero,wax2]
       ·linarith only[hk,re,q5,q7,w7,t8,ut,j4,cm,j5,wax0,f1,w0,ue,bzero,wax2]
     ·have vr:=hv q5
      rcases nearDiv53 nuq with j2|⟨j2,f4⟩
      ·linarith only[m6,hk,w3,q0,q7,m5,w7,w0,t8,uv,ut,j4,cm,j5,wax0,j2,bzero,wax2]
      ·have j7:=j2
       have f5:=f4
       have f0:=j2
       have f7:=f4
       rcases splitGap53 h.q.hp (by decide) (0) with f1|f1
       ·exfalso;linarith only[vr,w0,f1]
       ·linarith only[f1,ie,w7,q7,m5,m6,t8,uv,ut,j4,cm,j5,wax0,hk,w0,bzero,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q6|q6
   ·rcases nu2 with q8|q8
    ·rcases nu with q0|q0
     ·linarith only[hk,w7,m6,h.q.ha,q6,av,m5,w0,cm,t8,t5,un,y2,hL,y,lmu3,q0,y3,q8,bzero,q7]
     ·linarith only[cm,hk,q0,w1,q6,m6,m5,t5,w0,w7,un,y,t8,re,lmu3,y2,av,y3,q8,bzero,q7]
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,q8,rv,q6,m6,m5,ue,w0,w7,ut,y2,t8,lmu3,re,y,av,y3,q0,bzero,q7]
     ·linarith only[cm,hk,ue,q8,q6,m6,m5,uv,w0,w7,ut,y2,t8,rv,y,q0,av,y3,lmu3,bzero,q7]
   ·rcases nu2 with q8|q8
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,q6,w1,q8,m6,m5,w7,w0,t5,un,t8,lmu2,y,y2,q0,av,y3,lmu3,bzero,q7]
     ·linarith only[cm,hk,w1,q8,m6,m5,t5,w0,w7,un,y,t8,re,lmu2,y2,av,y3,q0,bzero,q7]
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,rv,q0,m6,m5,ue,w0,w7,ut,y2,t8,lmu,re,y,av,y3,q8,bzero,q7]
     ·rcases nearDiv53 nuq3 with j0|⟨j0,f2⟩
      ·linarith only[m6,hk,w3,w7,q6,w0,m5,cm,t8,uv,ut,y2,j0,y,lmu3,q0,y3,q8,bzero,q7]
      ·rcases h.bucket hg with j1|⟨j1,j9⟩|⟨j1,j9⟩|⟨j1,j9⟩
       ·exfalso;linarith only[j1,q7]
       ·rcases h.vCases with q5|⟨q5,f6,g0,y0,y1,y9⟩
        ·rcases h.uCases with j2|⟨j2,f4,o9,o3,t0⟩
         ·rcases nearDiv53 nuq2 with j7|⟨j7,f5⟩
          ·linarith only[m6,j0,w3,q5,hk,m5,w0,t8,j2,ut,j9,y2,j7,y,q0,y3,q8,bzero,q7]
          ·rcases nearDiv53 nuq with f0|⟨f0,f7⟩
           ·linarith only[m6,j0,w3,q5,f5,hk,m5,w0,t8,j2,ut,j9,f0,y,q0,y3,y2,bzero,q7]
           ·rcases step53 k (0) with f1|f1
            ·rcases step53 i (0) with g1|g1
             ·linarith only[j0,re,f1,w1,f5,j2,m6,m5,t8,g1,ut,j9,y2,y,hk,y3,f7,bzero,q7]
             ·linarith only[m6,j0,re,j2,f5,g1,m5,w0,hk,t8,ut,j9,y2,y,ie,y3,f7,bzero,q7]
            ·linarith only[hk,j0,re,q5,f5,f1,w7,t8,ue,ut,j9,y2,y,w0,y3,f7,bzero,q7]
         ·rcases nearDiv53 nuq2 with j7|⟨j7,f5⟩
          ·linarith only[m6,j0,w3,f4,hk,m5,uv,w0,t8,j9,y2,j7,y,q0,j2,y3,q8,bzero,q7]
          ·rcases nearDiv53 nuq with f0|⟨f0,f7⟩
           ·linarith only[m6,j0,w3,f4,f5,hk,m5,uv,w0,t8,j9,f0,y,q0,j2,y3,y2,bzero,q7]
           ·linarith only[j2,j0,w0,uk,f4,f5,uv,w7,t8,o3,j9,y2,y,hk,y3,f7,bzero,q7]
        ·have vr:=hv q5
         rcases nearDiv53 nuq2 with j2|⟨j2,f4⟩
         ·linarith only[m6,j0,w3,hk,m5,w7,w0,t8,uv,ut,j9,y2,j2,y,q0,y3,q8,bzero,q7]
         ·rcases nearDiv53 nuq with j7|⟨j7,f5⟩
          ·linarith only[m6,j0,w3,f4,hk,m5,w7,w0,t8,uv,ut,j9,j7,y,q0,y3,y2,bzero,q7]
          ·rcases splitGap53 h.q.hp (by decide) (0) with f0|f0
           ·exfalso;linarith only[vr,w0,f0]
           ·linarith only[j0,f0,ie,w7,f4,hk,m5,m6,t8,uv,ut,j9,y2,y,w0,y3,f5,bzero,q7]
       ·linarith only[m6,j0,w7,j9,m5,w0,t8,uv,ut,hk,y2,rv,y,q0,ue,y3,q8,bzero,j1]
       ·linarith only[m6,j0,w7,j9,m5,w0,t8,uv,ut,hk,y2,rv,y,q0,ue,y3,q8,bzero,j1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.pole.1;have t8:=h.pay.pos;have w0:=h.q.he.2;have w1:=h.q.hv.1;have w3:=h.q.hv.2;have w6:=h.q.hL;have w7:=h.q.hi;have w9:=h.q.ha;have m5:=h.b0;have m6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,f8⟩|⟨q7,f8⟩|⟨q7,f8⟩
  ·have oneAll:=mainBands73 (by decide) (one q7) (mainY q7) (mainJ q7)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,m5,w3,w1,m6,w9,wax0,hg]
   ·exfalso;linarith only[w1,w9,w3,wax0,m5,hw,m6,high.eq,hg]
   ·obtain ⟨q6,q1,j5⟩:=mixCell
    obtain ⟨q8,q3,j4⟩:=jetCell
    linarith only[t5,m6,av,la,w0,h.q.hc,m5,w3,hg,high.eq,t8,wax1,wax2,j5,j4,bzero,wax0]
   ·obtain ⟨q6,q1⟩:=mixCell
    obtain ⟨q8,q3⟩:=jetCell
    rcases splitGap53 h.q.hp (by decide) (115) with q0|q0
    ·rcases h.vCases with j0|⟨j0,f2,g2,f9,g3,g4⟩
     ·rcases splitGap53 h.q.hp (by decide) (114) with j1|j1
      ·exfalso;linarith only[j1,high.eq,w0,w1,w9,m6,m5,hg,w3,wax0]
      ·rcases h.uCases with q5|⟨q5,f6,g0,y0,y1⟩
       ·linarith only[t8,w7,m6,wax0,q7,m5,j0,w0,cm,q5,ut,w6,wax1,q1,q3,bzero,j1]
       ·exfalso;linarith only[q0,m6,high.eq,g0,wax0,m5,w1,hg,w3,w0]
     ·exfalso;linarith only[q0,high.eq,f2,w0,f9,hg,wax0]
    ·linarith only[q0,m6,w7,cm,q7,m5,wax0,t8,uv,ut,w6,wax1,q1,w3,q3,bzero,w0]
   ·obtain ⟨q6,q1,j5,f3⟩:=mixCell
    obtain ⟨q8,q3,j4,j8⟩:=jetCell
    rcases splitGap53 h.q.hp (by decide) (102) with q0|q0
    ·rcases h.vCases with j0|⟨j0,f2,g2,f9,g3,g4⟩
     ·rcases splitGap53 h.q.hp (by decide) (101) with j1|j1
      ·exfalso;linarith only[m5,high.eq,w3,w1,w9,m6,j1,hg,w0,wax0]
      ·rcases h.uCases with q5|⟨q5,f6,g0,y0,y1⟩
       ·linarith only[m5,high.eq,w0,q5,la,h.q.hc,j0,hg,av,t8,j1,ut,wax1,wax3,f3,j8,bzero,wax0]
       ·exfalso;linarith only[q0,m6,high.eq,g0,w0,w1,hg,w3,m5,wax0]
     ·exfalso;linarith only[w0,high.eq,f2,f9,hg,q0,wax0]
    ·linarith only[q0,t8,q7,m5,w3,cm,uv,w7,w0,ut,wax1,wax3,f3,m6,j8,bzero,wax0]
   ·obtain ⟨q6,q1,j5⟩:=mixCell
    obtain ⟨q8,q3,j4⟩:=jetCell
    rcases step53 r (180) with q0|q0
    ·rcases h.vCases with j0|⟨j0,f2,g2,f9,g3,g4⟩
     ·rcases step53 r (178) with j1|j1
      ·exfalso;linarith only[m5,w1,w3,w9,high.eq,m6,hg,j1,wax0]
      ·rcases h.uCases with q5|⟨q5,f6,g0,y0,y1⟩
       ·rcases step53 i (0) with j2|j2
        ·rcases step53 r (179) with j7|j7
         ·exfalso;linarith only[m6,high.eq,w9,j2,m5,w1,j7,hg,wax0]
         ·rcases h.highCash64 high with ⟨f0,f7⟩|f0|⟨f0,f7,g9,y6⟩|⟨f0,f7,g9,y6⟩
          ·rcases splitGap53 h.q.hp (by decide) (89) with f1|f1
           ·exfalso;linarith only[f1,j7,w0]
           ·linarith only[f1,m5,f0,q7,q5,j0,w7,t8,cm,q0,w6,wax2,j5,bone,j4,m6,wax0]
          ·rcases splitGap53 h.q.hp (by decide) (89) with f1|f1
           ·exfalso;linarith only[w0,j7,f1]
           ·linarith only[f1,high.eq,w7,cm,q7,j0,h.q.he.1,t8,q5,ut,w6,wax2,j5,f0,j4,bzero,wax0]
          ·exfalso;linarith only[q0,high.eq,m6,f7,m5,j2,hg,w1,wax0]
          ·exfalso;linarith only[m5,w0,m6,q0,w1,g9,hg,high.eq,wax0]
        ·rcases step53 k (165) with j7|j7
         ·exfalso;linarith only[w3,m6,m5,j7,j1,w1,wax0]
         ·linarith only[cm,high.eq,j2,j7,w0,h.q.hc,j1,j0,t8,av,ut,w6,wax2,j5,j4,bzero,wax0]
       ·exfalso;linarith only[w3,high.eq,m6,g0,m5,w1,q0,hg,wax0]
     ·exfalso;linarith only[f2,high.eq,q0,hg,f9,wax0]
    ·rcases h.vCases with j0|⟨j0,f2,g2,f9,g3,g4⟩
     ·linarith only[w0,t8,w7,q0,h.q.hc,m5,j0,high.eq,cm,av,ut,w6,wax2,j5,m6,j4,bzero,wax0]
     ·linarith only[w0,high.eq,w7,q0,q7,j0,cm,t8,uv,ut,w6,wax2,j5,f2,j4,bzero,wax0]
   ·obtain ⟨q6,q1,j5,_⟩:=mixCell
    obtain ⟨q8,q3,j4,_⟩:=jetCell
    rcases h.mains60 high with ⟨q0,j3⟩|⟨q0,j3,j6,q9⟩|⟨q0,j3,j6,q9⟩|⟨q0,j3,j6,q9,g7⟩|⟨q0,j3,j6,q9,g7⟩
    ·linarith only[j3,un,w3,high.w2,lm,q7,w0,cm,high.eq,bone,av,wax1,wax2,j5,j4,q0,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (84) with j0|j0
     ·exfalso;linarith only[w1,w3,w9,lm,hg,w0,j0]
     ·rcases h.vCases with j1|⟨j1,j9,t1,t2,t3,t4⟩
      ·rcases step53 a (0) with q5|q5
       ·linarith only[q9,lm,av,q5,high.eq,q7,j3,cm,j0,t5,un,wax1,wax2,j5,j4,bzero,wax0]
       ·rcases step53 p (798) with j2|j2
        ·linarith only[q9,w0,w1,w3,high.eq,q7,j3,cm,q0,ut,wax1,wax2,j5,j2,j4,bzero,wax0]
        ·rcases step53 k (213) with j7|j7
         ·linarith only[high.eq,w3,j7,cm,j3,q7,q5,j2,j6,q0,ut,wax1,wax2,j5,j4,bzero,wax0]
         ·linarith only[q9,high.eq,j6,j1,j7,cm,q7,q5,w0,q0,ut,wax1,wax2,j5,j4,bzero,wax0]
      ·linarith only[q9,w0,high.w2,j1,high.eq,q7,w3,cm,uv,ut,wax1,wax2,j5,j9,j4,bzero,wax0]
    ·rcases h.vCases with j0|⟨j0,f2,g2,f9,g3,g4⟩
     ·rcases step53 i (0) with j1|j1
      ·rcases step53 k (213) with q5|q5
       ·exfalso;linarith only[j0,lm,q7,j1,j3,q5,high.eq,wax0]
       ·linarith only[q9,w7,high.eq,w9,q5,q7,j0,w0,q0,ut,wax1,wax2,j5,cm,j4,bzero,wax0]
      ·exfalso;linarith only[j1,w0,j3,j0]
     ·exfalso;linarith only[w7,j6,high.w2,w0,j0,f2]
    ·linarith only[q9,w1,w0,high.eq,lm,q7,j3,cm,q0,ut,wax1,wax2,j5,ie,j4,bzero,wax0]
    ·linarith only[q9,w0,cm,j3,high.eq,q7,w1,lm,q0,ut,wax1,wax2,j5,ie,j4,bzero,wax0]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q6,q1⟩:=mixCell
     obtain ⟨q8,q3⟩:=jetCell
     rcases h.mains60 high with ⟨q0,j3⟩|⟨q0,j3,j6,q9⟩|⟨q0,j3,j6,q9⟩|⟨q0,j3,j6,q9,g7⟩|⟨q0,j3,j6,q9,g7⟩
     ·linarith only[j3,un,w3,high.w2,w0,q7,lm,cm,high.eq,bone,av,w6,y7,q1,q3,q0,wax0]
     ·linarith only[q9,high.eq,w0,w1,j6,q7,cm,ie,q0,ut,w6,y7,q1,high.w2,q3,bzero,wax0]
     ·linarith only[q9,w3,cm,high.w5,high.w2,q7,w0,q0,uv,ut,w6,y7,q1,high.eq,q3,bzero,wax0]
     ·linarith only[q9,w1,w0,high.eq,lm,q7,j3,cm,q0,ut,w6,y7,q1,ie,q3,bzero,wax0]
     ·linarith only[q9,w1,cm,j3,w0,q7,high.eq,lm,q0,ut,w6,y7,q1,ie,q3,bzero,wax0]
    ·obtain ⟨q6,q1⟩:=mixCell
     obtain ⟨q8,q3⟩:=jetCell
     rcases h.mains60 high with ⟨q0,j3⟩|⟨q0,j3,j6,q9⟩|⟨q0,j3,j6,q9⟩|⟨q0,j3,j6,q9,g7⟩|⟨q0,j3,j6,q9,g7⟩
     ·linarith only[j3,un,w3,high.w2,w0,q7,cm,high.eq,lm,bone,av,w6,wax1,q1,q3,q0,ge8]
     ·linarith only[q9,high.eq,high.w2,j3,w0,j6,q7,cm,w1,av,ut,w6,wax1,q1,q3,bzero,ge8]
     ·linarith only[q9,w0,cm,high.w5,w3,q7,high.w2,q0,uv,ut,w6,wax1,q1,high.eq,q3,bzero,ge8]
     ·linarith only[q9,lm,w0,high.eq,j3,q7,w1,cm,q0,ut,w6,wax1,q1,ie,q3,bzero,ge8]
     ·linarith only[q9,w1,cm,j3,w0,q7,high.eq,lm,q0,ut,w6,wax1,q1,ie,q3,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q7 with q6|⟨q6,q1⟩|q6
   ·linarith only[av,high.eq,la,f8,q6,m5,w0,m6,t8,t5,un,w6,y,y2,y3,bzero,q7]
   ·linarith only[m6,av,f8,high.eq,la,m5,t8,q7,w0,t5,un,q1,y,y2,y3,bzero,q6]
   ·rcases h.mains60 high with ⟨q8,q3⟩|⟨q8,q3,j4,j8⟩|⟨q8,q3,j4,j8⟩|⟨q8,q3,j4,j8,g6⟩|⟨q8,q3,j4,j8,g6⟩
    ·linarith only[q3,f8,w3,high.w2,lm,un,w0,q7,high.eq,bone,av,w6,y,y2,y3,q8,q6]
    ·linarith only[j8,j4,f8,w1,high.eq,w0,q7,ie,q8,ut,w6,y,y2,high.w2,y3,bzero,q6]
    ·linarith only[j8,f8,q7,high.w5,high.w2,w3,w0,q8,uv,ut,w6,y,y2,high.eq,y3,bzero,q6]
    ·linarith only[j8,w1,q7,high.eq,lm,q3,w0,f8,q8,ut,w6,y,y2,ie,y3,bzero,q6]
    ·linarith only[j8,f8,w1,q3,high.eq,w0,q7,lm,q8,ut,w6,y,y2,ie,y3,bzero,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q7 with q6|⟨q6,q1,j5⟩|q6
   ·linarith only[av,f8,la,q6,high.eq,m5,w0,m6,t8,t5,un,w6,y,y2,y3,bzero,q7]
   ·linarith only[t8,f8,av,la,high.eq,high.w2,m5,w0,q7,m6,ut,q1,y,y2,y3,bzero,q6]
   ·linarith only[q6,q7,w1,lm,w0,ut,h.pay.floor,av,cm,high.w2,high.eq,w3,w6,y,y2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,high.w2,f8,lm,m5,w0,m6,t8,w7,ut,w6,y,y2,y3,bzero,q7]

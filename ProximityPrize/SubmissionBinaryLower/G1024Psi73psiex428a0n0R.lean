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
theorem G1024Psi73psiex428a0n0R:JRulesB72 .e .psi 1024 ⟨1945148785525930519743920128,1945148785525930519743920128,-4274683545412152406372714496,488866521438179927699030496,1774750265561499110545915424,-2263616786999679038244945920,-368434622060549853027155488,0,1973227699079318184479861410,4274683545412152406372714496,54599959901249188697636864,-682499498765614858720460800,-986613849539659092239930705,0,96492476013399295443028743,0,8962735809921695888550647⟩ 65220448085372375591136931 32164158671133098481009581:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o9:=h.pay.floor;have t0:=h.pay.pos;have t1:=h.q.he.1;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have t8:=h.q.hr;have w3:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q9,f7,g5⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩
  ·have mixZ:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1,j1,j9⟩|⟨q7,q1,j1,j9,y0⟩
   ·have jetCostZ:=pickZero73_0 (by decide) q3 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6,g1⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q3,re,erz,ezr,t5,t7,t0,q0,t3,q9,g5,j9,j6,bzero]
     ·linarith only[q3,re,erz,ezr,t5,t7,t0,bone,un,q9,g5,j9,j6,q0]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q3,re,erz,ezr,t5,t7,t0,q0,t3,q9,g5,j9,g1,bzero]
     ·linarith only[q3,re,erz,ezr,t5,t7,t0,bone,un,q0,q9,g5,j9,g1]
   ·have jetCostZ:=pickZero73_0 (by decide) q3 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6,g1⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q3,re,erz,ezr,t5,t7,t0,q0,t3,q9,g5,y0,j6,bzero]
     ·linarith only[q3,re,erz,ezr,t5,t7,t0,bone,un,q0,q9,g5,y0,j6]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q3,re,erz,ezr,t5,t7,t0,q0,t3,q9,g5,y0,g1,bzero]
     ·linarith only[q3,re,erz,ezr,t5,t7,t0,bone,un,q0,q9,g5,y0,g1]
  ·have mixZ:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩|⟨q7,q1,j1⟩
   ·have jetCostZ:=pickZero73_1 (by decide) q3 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5⟩|⟨q2,q5,j4⟩
    ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩
     ·linarith only[j2,hz.hw,t3,az,t8,t5,erz,t4,bone,ezr,t6,q9,q1,q5,o9,q3]
     ·linarith only[rb,w3,ez,ezr,t4,t5,j2,q0,ut,t6,q9,q1,t7,q5,bzero,q3]
     ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f0⟩|q8|q8|q8
      ·exfalso;linarith only[q8,q0]
      ·exfalso;linarith only[j2,q8]
      ·linarith only[j3,ezr,t1,erz,t5,hz.hw,j7,q0,un,t6,q9,q1,q8,q5,bzero,q3]
      ·linarith only[q8,erz,t4,t5,hz.hw,t8,t1,q0,ut,t6,q9,q1,w3,q5,bzero,q3]
      ·linarith only[q8,un,t4,t5,ezr,w3,f0,q0,erz,t6,q9,q1,t1,q5,bzero,q3]
      ·linarith only[q8,ut,t3,ezr,q0,t5,erz,t1,j7,t6,q9,q1,t4,q5,bzero,q3]
      ·linarith only[q8,t4,t3,un,t5,t1,erz,ezr,q0,t6,q9,q1,w3,q5,bzero,q3]
      ·linarith only[q8,t4,w3,erz,t3,t5,t1,un,q0,t6,q9,q1,ezr,q5,bzero,q3]
     ·rcases h.vCases with q8|⟨q8,f0,f8,f3,g6,y4⟩
      ·rcases h.zero66 with q6|q6|q6|q6
       ·exfalso;linarith only[q6,q0]
       ·exfalso;linarith only[j2,q6]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,f1⟩|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[j2,q4]
        ·linarith only[j3,t8,t1,erz,t5,ezr,t7,q0,un,t6,q9,q1,q4,q5,bzero,q3]
        ·linarith only[q4,erz,t1,t8,t5,ut,w3,q0,t3,t6,q9,q1,t4,q5,bzero,q3]
        ·linarith only[w3,f1,erz,t5,ezr,t4,t1,q0,ut,t6,q9,q1,t8,q5,bzero,q3]
        ·linarith only[q4,erz,j3,t5,ezr,t8,t1,q0,t3,t6,q9,q1,t4,q5,bzero,q3]
        ·linarith only[q4,erz,t1,t4,t5,ezr,w3,q0,ut,t6,q9,q1,t8,q5,bzero,q3]
        ·linarith only[q4,erz,w3,t1,t5,ezr,t4,q0,ut,t6,q9,q1,t8,q5,bzero,q3]
       ·linarith only[j3,q6,erz,re,t5,q8,h.q.he.2,q0,ut,t6,q9,q1,t7,q5,bzero,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
       linarith only[j3,vr,ez,erz,t5,t7,t4,q0,ut,t6,q9,q1,f0,q5,bzero,q3]
     ·linarith only[j3,t4,ezr,j7,t5,erz,q0,ut,t6,q9,q1,t3,q5,bzero,q3]
     ·rcases h.vCases with q8|⟨q8,f0,f8,f3,g6,y4⟩
      ·rcases h.noGPay with q6|⟨q6,f2⟩|q6
       ·exfalso;linarith only[h.so,hz.hw,t1,q6,t4,h.b0,az,t3,q3]
       ·exfalso;linarith only[q6,q0]
       ·rcases h.alignedZero73 q0 j2 with ⟨q4,alignedPay⟩|⟨⟨q4,f1⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
        ·rcases alignedPay with j0|j0
         ·linarith only[j3,q0,t1,ezr,t5,un,q4,erz,t8,t6,q9,q1,j0,q5,bzero,q3]
         ·linarith only[w3,j0,ez,t3,t5,t1,t8,q0,ut,t6,q9,q1,erz,q5,bzero,q3]
        ·rcases alignedPay with j0|⟨j0,f4⟩
         ·linarith only[f1,erz,q4,t1,t5,t8,ezr,q0,un,t6,q9,q1,j0,q5,bzero,q3]
         ·linarith only[f4,erz,t8,t1,t5,w3,ezr,q0,t3,t6,q9,q1,t4,q5,bzero,q3]
        ·linarith only[j3,q4,t1,t8,t5,erz,t4,q8,q0,ut,t6,q9,q1,q5,bzero,q3]
        ·rcases alignedPay with j0|j0
         ·linarith only[q4,t8,t1,erz,t5,ezr,j3,q0,un,t6,q9,q1,j0,q5,bzero,q3]
         ·linarith only[j0,t8,t1,t4,t5,erz,w3,ezr,q0,ut,t6,q9,q1,q5,bzero,q3]
        ·rcases alignedPay with j0|j0
         ·linarith only[q4,t8,j3,t1,t5,ezr,erz,q0,un,t6,q9,q1,j0,q5,bzero,q3]
         ·linarith only[j0,t8,w3,t1,t5,erz,t4,ezr,q0,ut,t6,q9,q1,q5,bzero,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
       rcases h.noGPay with q6|⟨q6,f2⟩|q6
       ·exfalso;linarith only[vw,t1,vr,t4,j7,q8,q6,q3]
       ·exfalso;linarith only[q6,q0]
       ·rcases h.zero67 with q4|q4|q4|⟨q4,f1⟩|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[q4,j2]
        ·linarith only[j3,t7,ezr,q8,t5,vr,q4,un,q0,t6,q9,q1,f0,q5,bzero,q3]
        ·linarith only[j3,f1,t1,ez,t5,vr,t7,uv,q0,t6,q9,q1,f0,q5,bzero,q3]
        ·linarith only[j3,q4,ez,vr,t5,t7,t4,uv,q0,t6,q9,q1,f0,q5,bzero,q3]
        ·linarith only[q4,vr,ez,t4,t5,t7,j3,uv,q0,t6,q9,q1,f0,q5,bzero,q3]
        ·linarith only[q4,j3,ez,t5,t7,t4,f0,uv,q0,t6,q9,q1,vr,q5,bzero,q3]
     ·rcases h.vCases with q8|⟨q8,f0,f8,f3,g6,y4⟩
      ·rcases h.noGPay with q6|⟨q6,f2⟩|q6
       ·exfalso;linarith only[h.so,hz.hw,t1,q6,t4,h.b0,az,t3,q3]
       ·exfalso;linarith only[q6,q0]
       ·rcases h.alignedZero73 q0 j2 with ⟨q4,alignedPay⟩|⟨⟨q4,f1⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
        ·rcases alignedPay with j0|j0
         ·linarith only[j3,q0,t1,ezr,t5,q4,erz,t8,un,t6,q9,q1,j0,q5,bzero,q3]
         ·linarith only[w3,j0,ez,t3,t5,t1,t8,q0,ut,t6,q9,q1,erz,q5,bzero,q3]
        ·rcases alignedPay with j0|⟨j0,f4⟩
         ·linarith only[j3,f1,t1,t8,t5,ezr,erz,q0,un,t6,q9,q1,j0,q5,bzero,q3]
         ·linarith only[f4,t1,t8,w3,t5,ezr,erz,q0,t3,t6,q9,q1,t4,q5,bzero,q3]
        ·linarith only[j3,q4,ezr,t8,t5,erz,t4,q0,ut,t6,q9,q1,t1,q5,bzero,q3]
        ·rcases alignedPay with j0|j0
         ·linarith only[q4,erz,t1,t8,t5,ezr,j3,q0,un,t6,q9,q1,j0,q5,bzero,q3]
         ·linarith only[j0,t4,q8,t8,t5,erz,w3,q0,ut,t6,q9,q1,t1,q5,bzero,q3]
        ·rcases alignedPay with j0|j0
         ·linarith only[q4,t1,j3,t8,t5,ezr,erz,q0,un,t6,q9,q1,j0,q5,bzero,q3]
         ·linarith only[j0,ezr,w3,t8,t5,erz,t4,q0,ut,t6,q9,q1,t1,q5,bzero,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
       rcases h.noGPay with q6|⟨q6,f2⟩|q6
       ·exfalso;linarith only[vw,t1,vr,t4,j7,q8,q6,q3]
       ·exfalso;linarith only[q6,q0]
       ·rcases h.zero67 with q4|q4|q4|⟨q4,f1⟩|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[q4,j2]
        ·linarith only[j3,t7,un,t1,t5,f0,q4,vr,q0,ezr,t6,q9,q1,q5,bzero,q3]
        ·linarith only[j3,f1,ez,vr,t5,t7,t1,uv,q0,t6,q9,q1,f0,q5,bzero,q3]
        ·linarith only[j3,q4,ez,vr,t5,t7,t4,uv,q0,t6,q9,q1,f0,q5,bzero,q3]
        ·linarith only[q4,t4,ez,vr,t5,t7,j3,uv,q0,t6,q9,q1,f0,q5,bzero,q3]
        ·linarith only[q4,ez,j3,vr,t5,t7,t4,uv,q0,t6,q9,q1,f0,q5,bzero,q3]
    ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩
     ·linarith only[hz.hw,t3,az,t8,t5,erz,t4,bone,ezr,j2,t6,q9,q1,j4,o9,q3]
     ·linarith only[w3,ez,ezr,t4,t5,j2,q0,ut,rb,t6,q9,q1,t7,j4,bzero,q3]
     ·linarith only[erz,t3,t4,t5,hz.hw,t8,q0,ut,j3,t6,q9,q1,w3,j4,bzero,q3]
     ·linarith only[ezr,ez,erz,t5,t7,q0,un,t1,j3,t6,q9,q1,w3,j4,bzero,q3]
     ·linarith only[t4,ezr,j7,t5,erz,q0,ut,j3,t6,q9,q1,t3,j4,bzero,q3]
     ·linarith only[rb,ez,ezr,t4,t5,w3,uv,t7,j3,t6,q9,q1,q0,j4,bzero,q3]
     ·linarith only[rb,ez,ezr,t4,t5,w3,un,t7,j3,t6,q9,q1,q0,j4,bzero,q3]
   ·have jetCostZ:=pickZero73_1 (by decide) q3 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5⟩|⟨q2,q5,j4⟩
    ·linarith only[hz.hw,ezr,t5,uv,t4,um,bone,rb,t6,q9,j1,ez,q5,bzero,q3]
    ·linarith only[hz.hw,ezr,t5,uv,t4,um,bone,rb,t6,q9,j1,ez,j4,bzero,q3]
  ·have mixZ:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) q3 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5⟩
    ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩
     ·linarith only[j2,hz.hw,t3,az,t8,t5,erz,t4,bone,ezr,t6,q9,q1,q5,o9,q3]
     ·linarith only[rb,w3,ez,ezr,t4,t5,j2,q0,ut,t6,q9,q1,t7,q5,bzero,q3]
     ·linarith only[j3,erz,t3,t4,t5,hz.hw,t8,q0,ut,t6,q9,q1,w3,q5,bzero,q3]
     ·linarith only[j3,ezr,ez,erz,t5,t7,q0,un,t1,t6,q9,q1,w3,q5,bzero,q3]
     ·linarith only[j3,t4,ezr,j7,t5,erz,q0,ut,t6,q9,q1,t3,q5,bzero,q3]
     ·linarith only[j3,rb,ez,ezr,t4,t5,w3,uv,t7,t6,q9,q1,q0,q5,bzero,q3]
     ·linarith only[j3,rb,ez,ezr,t4,t5,w3,un,t7,t6,q9,q1,q0,q5,bzero,q3]
  ·have mixZ:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) q3 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5⟩
    ·linarith only[rb,hz.hw,ezr,t5,uv,t4,um,bone,t6,q9,q1,ez,q5,bzero,q3]
  ·have mixZ:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) q3 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5,j4⟩|⟨q2,q5,j4⟩|⟨q2,q5⟩
    ·linarith only[uk,ez,kwz,t5,t7,t0,uv,bone,t6,q9,j1,kz,j4,bzero,q3]
    ·linarith only[ez,kwz,t5,t7,t0,uv,bone,uk,t6,q9,j1,kz,j4,bzero,q3]
    ·exfalso;linarith only[q7,q2]
   ·have jetCostZ:=pickZero73_4 (by decide) q3 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5,j4⟩|⟨q2,q5,j4⟩|⟨q2,q5⟩
    ·linarith only[ez,kwz,t5,t7,t0,uv,bone,uk,t6,q9,j1,kz,j4,bzero,q3]
    ·linarith only[ez,kwz,t5,t7,t0,uv,bone,uk,t6,q9,j1,kz,j4,bzero,q3]
    ·exfalso;linarith only[q7,q2]
   ·have jetCostZ:=pickZero73_4 (by decide) q3 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5,j4⟩|⟨q2,q5,j4⟩|⟨q2,q5⟩
    ·exfalso;linarith only[q2,q7]
    ·exfalso;linarith only[q2,q7]
    ·linarith only[uk,ez,kwz,t5,t7,t0,uv,bone,t6,q9,q1,kz,q5,bzero,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o9:=h.pay.floor;have t0:=h.pay.pos;have t1:=h.q.he.1;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,f7⟩|⟨q3,q9,f7⟩|⟨q3,q9⟩
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·rcases hf with q2|q2
    ·linarith only[t7,q2,ie,h.q.he.2,t5,uk,t0,bone,t6,q9,q1,uv,jetCost,bzero,hg]
    ·linarith only[q3,q2,ie,h.so,h.q.ha,t5,h.b0,t1,t7,t0,av,bone,t6,q9,q1,jetCost,bzero,hg]
   ·rcases hf with q2|q2
    ·linarith only[h.so,q7,ie,t7,t5,h.b0,q2,t0,uv,bone,t6,q9,j1,t1,jetCost,bzero,hg]
    ·linarith only[h.so,q3,ie,t1,t7,t5,h.b0,av,q2,t0,bone,un,t6,q9,j1,jetCost,bzero,hg]
   ·exfalso;linarith only[q3,q7]
   ·exfalso;linarith only[q3,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q3,q7]
   ·rcases hf with q2|q2
    ·linarith only[h.so,q3,t7,t5,h.b0,ie,q2,t0,uv,bone,t6,q9,j1,t1,jetCost,bzero,hg]
    ·linarith only[h.so,q3,ie,t1,t7,t5,h.b0,av,q2,t0,bone,un,t6,q9,j1,jetCost,bzero,hg]
   ·exfalso;linarith only[q3,q7]
   ·exfalso;linarith only[q3,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q3]
   ·exfalso;linarith only[q1,q3]
   ·linarith only[t0,h.so,ie,her,t5,h.b0,t1,cm,t7,bone,q1,f7,j1,um,jetCost,bzero,q3]
   ·linarith only[hw,o9,ie,her,t5,uv,cm,t7,av,bone,t6,f7,q1,um,jetCost,bzero,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q3]
   ·exfalso;linarith only[q1,q3]
   ·exfalso;linarith only[q7,q3]
   ·linarith only[hw,o9,ie,uv,her,t5,bone,cm,av,t7,t6,f7,q1,um,jetCost,bzero,q3]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q3]
   ·exfalso;linarith only[q1,q3]
   ·exfalso;linarith only[q7,q3]
   ·linarith only[hw,o9,ie,uv,her,t5,av,cm,t7,bone,t6,q9,q1,um,jetCost,bzero,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t0:=h.pay.pos;have t1:=h.q.he.1;have t5:=h.q.hc;have t7:=h.q.hi;have t8:=h.q.hr;have t9:=h.q.ha;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=t8;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j5|j5
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j5 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q7,q1⟩:=mixCell
    obtain ⟨q2,q5⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t1,w8,t9,q0,t5,w7,ie,t7,t0,av,bone,q2,wax1,q1,q5,lmu,bzero,hg]
    ·linarith only[w8,hk,t7,q0,t5,w7,ie,t0,uv,bone,q2,wax1,q1,t1,q5,lmu,bzero,hg]
   ·obtain ⟨q7,q1,j1,j9⟩:=mixCell
    obtain ⟨q2,q5,j4,j6⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t1,w8,t9,q0,t5,w7,ie,t7,t0,av,bone,wax3,q2,hg,j9,j6,bzero,wax1]
    ·linarith only[w8,hk,t7,q0,t5,w7,ie,t0,uv,bone,wax3,q2,hg,j9,t1,j6,bzero,wax1]
   ·obtain ⟨q7,q1,j1,j9⟩:=mixCell
    obtain ⟨q2,q5,j4,j6⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t1,w8,t9,q2,t5,w7,ie,t7,t0,av,bone,hg,q0,j9,j6,lmu,bzero,wax3]
    ·linarith only[w8,hk,t7,q2,t5,w7,ie,t0,uv,bone,hg,q0,j9,t1,j6,lmu,bzero,wax3]
   ·obtain ⟨q7,q1,j1⟩:=mixCell
    obtain ⟨q2,q5,j4⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,re,w8,uk,q0,t5,w7,ie,t7,t0,av,bone,j4,cm,j1,t8,lmu,bzero,wax2]
    ·have q8:=q0
     have q6:=q0
     rcases splitGap53 h.modT (by decide) (0) with q4|q4
     ·rcases h.vCases with j0|⟨j0,f4,g7,y5,o3,o4⟩
      ·linarith only[h.q.hK,hk,t1,j0,t5,t8,uk,t0,q4,j4,cm,j1,wax0,ur,bzero,wax2]
      ·have vr:=hv j0
       linarith only[w8,hk,uv,t5,w7,t7,ie,t0,j0,q4,j4,cm,j1,wax0,rv,bzero,wax2]
     ·linarith only[h.q.hK,hk,t1,q4,t7,t5,ie,t0,bone,ur,j4,cm,j1,wax0,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q7|q7
   ·rcases nu with q2|q2
    ·linarith only[hk,t1,w8,t9,q7,t7,w7,ie,cm,t0,av,bone,y2,hL,y,lmu2,q2,y3,bzero,j5]
    ·linarith only[cm,hk,q2,t9,q7,w8,w7,t1,ie,t7,bone,y,t0,t8,lmu2,y2,av,y3,bzero,j5]
   ·rcases nu with q2|q2
    ·linarith only[cm,hk,q7,t9,q2,w8,w7,t1,ie,t7,bone,y2,t0,lmu,t8,y,av,y3,bzero,j5]
    ·linarith only[w8,hk,t7,q7,ie,w7,cm,t0,uv,bone,y2,rv,y,lmu2,q2,ur,y3,bzero,j5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o9:=h.pay.floor;have t0:=h.pay.pos;have t1:=h.q.he.1;have t2:=h.q.he.2;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have t9:=h.q.ha;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j5|⟨j5,f5⟩|⟨j5,f5⟩|⟨j5,f5⟩
  ·have oneAll:=mainBands73 (by decide) (one j5) (mainY j5) (mainJ j5)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,w7,t4,t3,w8,t9,wax0,hg]
   ·exfalso;linarith only[t3,t9,t4,wax0,w7,hw,w8,high.eq,hg]
   ·obtain ⟨q7,q1,j1⟩:=mixCell
    obtain ⟨q2,q5,j4⟩:=jetCell
    linarith only[hw,t3,bone,av,ie,w8,t5,w7,t9,hg,high.eq,t0,wax1,wax2,j1,j4,bzero,wax0]
   ·obtain ⟨q7,q1⟩:=mixCell
    obtain ⟨q2,q5⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (921) with q8|q8
     ·linarith only[ie,high.eq,q8,t9,w8,t5,w7,t0,hg,t3,av,q0,t6,wax1,q1,q5,bzero,wax0]
     ·rcases h.uCases with q6|⟨q6,f2,f6,g2,g3⟩
      ·rcases h.vCases with q4|⟨q4,f1,f9,g4,g8,o0⟩
       ·rcases step53 k (563) with j0|j0
        ·linarith only[t0,t3,w8,q6,j0,q8,t5,w7,ie,cm,q0,t6,wax1,q1,q5,bzero,wax0]
        ·linarith only[t0,q8,t7,q0,wax0,t5,j0,q4,cm,q6,t6,wax1,q1,q5,bzero,ie]
       ·linarith only[q4,w8,t0,q6,t7,wax0,t5,w7,f1,hg,high.eq,q0,t6,wax1,q1,q5,bzero,ie]
      ·rcases step53 r (923) with q4|q4
       ·linarith only[t0,w8,q4,um,ie,t5,w7,wax0,f6,hg,high.eq,q0,t6,wax1,q1,t3,q5,bzero]
       ·linarith only[cm,q4,uv,f2,t7,t5,w7,wax0,w8,t1,q0,t6,wax1,q1,t0,q5,bzero]
    ·rcases step53 r (921) with q8|q8
     ·linarith only[q0,high.eq,bone,t9,w8,t5,w7,t0,hg,t3,av,ie,t6,wax1,q1,q5,q8,wax0]
     ·rcases h.vCases with q6|⟨q6,f2,f6,g2,g3,y6⟩
      ·rcases h.uCases with q4|⟨q4,f1,f9,g4,g8⟩
       ·rcases step53 k (563) with j0|j0
        ·linarith only[q0,bone,w8,q4,j0,q8,t5,w7,ie,cm,t0,t6,wax1,q1,q5,t3,wax0]
        ·linarith only[q0,q8,t7,q4,wax0,t5,j0,q6,cm,bone,t6,wax1,q1,q5,t0,ie]
       ·linarith only[t7,w8,um,q6,wax0,t5,w7,q0,f9,hg,high.eq,t0,t6,wax1,q1,bone,q5,t1]
      ·exfalso;linarith only[q0,un,g3]
   ·obtain ⟨q7,q1,j1,j9⟩:=mixCell
    obtain ⟨q2,q5,j4,j6⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (409) with q8|q8
     ·rcases step53 k (613) with q6|q6
      ·exfalso;linarith only[w7,high.eq,t4,t3,t9,w8,q6,hg,wax0]
      ·linarith only[t2,high.eq,la,w7,q6,t5,av,t0,hg,q8,q0,un,wax1,wax3,j9,j6,bzero,wax0]
     ·rcases h.uCases with q6|⟨q6,f2,f6,g2,g3⟩
      ·rcases h.highCash64 high with ⟨q4,f1⟩|q4|⟨q4,f1,f9,g4⟩|⟨q4,f1,f9,g4⟩
       ·exfalso;linarith only[q4,q6,q0]
       ·linarith only[q8,high.eq,q4,ie,j5,t0,q0,t7,cm,t1,wax1,wax3,j9,q6,j6,bzero,wax0]
       ·linarith only[q0,ie,t7,w8,wax0,t5,w7,high.eq,hg,t0,q6,f1,wax1,wax3,j9,t1,j6,bzero]
       ·linarith only[o9,t2,f9,w8,t4,t5,w7,high.eq,hg,q6,q0,wax1,wax3,j9,t3,j6,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (410) with q4|q4
       ·rcases step53 r (820) with j0|j0
        ·exfalso;linarith only[q8,t3,high.eq,ie,f6,hg,j0,w8,w7,wax0]
        ·linarith only[q4,j0,t3,f6,uv,t5,t0,w8,hg,high.eq,q0,wax1,wax3,j9,w7,j6,bzero,wax0]
       ·linarith only[t1,q4,cm,w8,t7,t5,f2,uv,w7,q0,wax1,wax3,j9,t0,j6,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (409) with q8|q8
     ·rcases step53 k (613) with q6|q6
      ·exfalso;linarith only[w7,high.eq,t4,t3,t9,hg,q6,w8,wax0]
      ·linarith only[t2,high.eq,la,w7,q6,q0,t5,av,t0,hg,bone,un,wax1,wax3,j9,j6,q8,wax0]
     ·rcases h.uCases with q6|⟨q6,f2,f6,g2,g3⟩
      ·rcases step53 k (614) with q4|q4
       ·linarith only[q8,bone,w7,w8,t5,q4,q0,q6,t3,cm,t0,wax1,wax3,j9,ie,j6,wax0]
       ·rcases h.vCases with j0|⟨j0,f4,g7,y5,o3,o4⟩
        ·linarith only[q8,t1,bone,t5,j0,t0,q6,q0,t7,cm,wax1,wax3,j9,q4,j6,wax0]
        ·exfalso;linarith only[un,q0,o3]
      ·linarith only[w8,high.eq,q0,f6,t0,t5,uv,t1,q6,hg,t7,wax1,wax3,j9,bone,j6,w7,wax0]
   ·obtain ⟨q7,q1,j1⟩:=mixCell
    obtain ⟨q2,q5,j4⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (358) with q8|q8
     ·rcases step53 r (716) with q6|q6
      ·exfalso;linarith only[t3,q6,t4,t9,high.eq,w7,hg,w8,wax0]
      ·rcases h.vCases with q4|⟨q4,f1,f9,g4,g8,o0⟩
       ·linarith only[q6,high.eq,t0,w8,la,t5,w7,q4,q8,hg,av,q0,t6,wax2,j1,j4,bzero,wax0]
       ·exfalso;linarith only[t2,high.eq,f1,q8,g4,hg,wax0]
     ·rcases h.uCases with q6|⟨q6,f2,f6,g2,g3⟩
      ·linarith only[q6,t5,ie,w7,q8,t0,t1,t7,w8,q0,t6,wax2,j1,cm,j4,bzero,wax0]
      ·rcases step53 r (718) with q4|q4
       ·exfalso;linarith only[high.eq,w8,hg,f6,w7,q8,q4,t3,ie,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (359) with j0|j0
        ·linarith only[t7,w8,q4,t5,w7,t0,cm,uv,f2,q0,t6,wax2,j1,j0,j4,bzero,wax0]
        ·linarith only[j0,f2,t1,t5,w7,cm,w8,t7,uv,q0,t6,wax2,j1,t0,j4,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (358) with q8|q8
     ·rcases step53 r (716) with q6|q6
      ·exfalso;linarith only[q6,t4,t9,high.eq,w7,hg,w8,t3,wax0]
      ·rcases h.vCases with q4|⟨q4,f1,f9,g4,g8,o0⟩
       ·linarith only[q6,high.eq,t0,t9,la,t5,w7,q4,q8,q0,av,bone,t6,wax2,j1,j4,hg,wax0]
       ·exfalso;linarith only[g8,q0,un]
     ·rcases h.uCases with q6|⟨q6,f2,f6,g2,g3⟩
      ·linarith only[bone,t5,ie,w7,q8,t0,q6,q0,t1,t7,t6,wax2,j1,w8,j4,cm,wax0]
      ·linarith only[high.eq,w8,hg,f6,q0,t5,t1,q6,uv,t7,w7,t6,wax2,j1,bone,j4,t0,wax0]
   ·obtain ⟨q7,q1,j1,_⟩:=mixCell
    obtain ⟨q2,q5,j4,_⟩:=jetCell
    rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3,g0⟩|⟨q0,j2,j7,j3,g0⟩
    ·linarith only[j2,av,t1,high.w2,lm,j5,ie,cm,high.eq,bone,t7,wax1,wax2,j1,j4,o9,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (341) with q8|q8
     ·rcases step53 r (682) with q6|q6
      ·exfalso;linarith only[t3,t4,j2,q6,lm,hg,high.eq,t9]
      ·rcases h.vCases with q4|⟨q4,f1,f9,g4,g8,o0⟩
       ·rcases step53 p (3358) with j0|j0
        ·exfalso;linarith only[j3,high.eq,t4,t3,j5,j2,t2,j0,q8,wax0]
        ·rcases step53 k (853) with j8|j8
         ·linarith only[high.eq,q8,j8,t4,q6,j5,cm,j0,j7,q0,ut,wax1,wax2,j1,j4,bzero,wax0]
         ·linarith only[j3,q8,t7,av,t2,hg,t5,j8,high.eq,q0,un,wax1,wax2,j1,j4,bzero,wax0]
       ·exfalso;linarith only[high.eq,q4,f1,high.w2,hg,t4,q8,t2]
     ·rcases h.vCases with q6|⟨q6,f2,f6,g2,g3,y6⟩
      ·rcases h.highCash64 high with ⟨q4,f1⟩|q4|⟨q4,f1,f9,g4⟩|⟨q4,f1,f9,g4⟩
       ·exfalso;linarith only[q0,q4]
       ·linarith only[j3,ie,t1,t7,high.eq,j5,cm,q8,q0,ut,wax1,wax2,j1,q4,j4,bzero,wax0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
        ·exfalso;linarith only[f1,ay,j0]
        ·rcases step53 p (3389) with j8|j8
         ·linarith only[g4,ie,q6,j8,q8,high.eq,j5,j2,cm,q0,ut,wax1,wax2,j1,j4,bzero,wax0]
         ·linarith only[j2,high.eq,q6,t1,t5,f1,j8,t7,q0,ut,wax1,wax2,j1,cm,j4,bzero,wax0]
       ·linarith only[g4,q6,j2,high.eq,cm,j5,t7,f9,q0,ut,wax1,wax2,j1,q8,j4,bzero,wax0]
      ·linarith only[j3,ie,q6,high.eq,j5,t7,cm,q8,uv,q0,wax1,wax2,j1,f2,j4,bzero,wax0]
    ·rcases h.vCases with q8|⟨q8,f0,f8,f3,g6,y4⟩
     ·rcases step53 k (853) with q6|q6
      ·exfalso;linarith only[lm,q8,j5,t2,j2,q6,high.eq,wax0]
      ·linarith only[j3,high.eq,j7,hg,t5,q6,j2,q8,q0,ut,wax1,wax2,j1,t7,j4,bzero,wax0]
     ·exfalso;linarith only[t7,j7,high.w2,t2,q8,f0]
    ·linarith only[j3,t3,t1,high.eq,lm,j5,j2,cm,q0,ut,wax1,wax2,j1,ie,j4,bzero,wax0]
    ·linarith only[j3,t1,cm,j2,high.eq,j5,t3,lm,q0,ut,wax1,wax2,j1,ie,j4,bzero,wax0]
   ·rcases se j5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q7,q1⟩:=mixCell
     obtain ⟨q2,q5⟩:=jetCell
     rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3,g0⟩|⟨q0,j2,j7,j3,g0⟩
     ·linarith only[j2,av,t1,high.w2,ie,j5,lm,cm,high.eq,bone,t7,t6,y7,q1,q5,o9,wax0]
     ·linarith only[j3,high.eq,t3,j2,t1,j5,cm,ie,q0,ut,t6,y7,q1,high.w2,q5,bzero,wax0]
     ·rcases h.vCases with q8|⟨q8,f0,f8,f3,g6,y4⟩
      ·linarith only[j3,cm,t9,lm,j5,t7,j2,q8,q0,ut,t6,y7,q1,high.eq,q5,bzero,wax0]
      ·exfalso;linarith only[t7,j7,high.w2,t2,q8,f0]
     ·linarith only[j3,t3,t1,high.eq,lm,j5,j2,cm,q0,ut,t6,y7,q1,ie,q5,bzero,wax0]
     ·linarith only[j3,t3,cm,j2,t1,j5,high.eq,lm,q0,ut,t6,y7,q1,ie,q5,bzero,wax0]
    ·obtain ⟨q7,q1⟩:=mixCell
     obtain ⟨q2,q5⟩:=jetCell
     rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3,g0⟩|⟨q0,j2,j7,j3,g0⟩
     ·linarith only[j2,av,t1,high.w2,ie,j5,cm,high.eq,lm,bone,t7,t6,wax1,q1,q5,o9,ge8]
     ·linarith only[j3,high.eq,ie,j2,t1,j5,cm,t3,high.w2,q0,ut,t6,wax1,q1,q5,bzero,ge8]
     ·linarith only[j3,ie,cm,high.w5,t7,j5,high.w2,t2,q0,ut,t6,wax1,q1,high.eq,q5,bzero,ge8]
     ·linarith only[j3,lm,t1,high.eq,j2,j5,t3,cm,q0,ut,t6,wax1,q1,ie,q5,bzero,ge8]
     ·linarith only[j3,t3,cm,j2,t1,j5,high.eq,lm,q0,ut,t6,wax1,q1,ie,q5,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,t1,f5,high.w2,ie,w7,t7,w8,t0,bone,un,t6,y,y2,y3,bzero,j5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,f5,t1,high.w2,ie,high.eq,w7,t7,w8,t0,bone,un,t6,y,y2,y3,bzero,j5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,t1,high.w2,f5,ie,w7,t7,w8,t0,bone,un,t6,y,y2,y3,bzero,j5]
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
theorem G512Psi73psiex1153a0n0R:JRulesB72 .e .psi 512 ⟨207937536,207937536,-406123520,55389724,147672036,-203061760,-38094820,0,164545550,406123520,3692032,-46150400,-82272775,0,8139238,0,1999263⟩ 3525916 2641740:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o9:=h.pay.floor;have t0:=h.pay.pos;have t1:=h.q.he.1;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have t8:=h.q.hr;have w3:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q9,f7,g5⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩
  ·have mixZ:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1,j1,j9⟩|⟨q7,q1,j1,j9,y0⟩
   ·have jetCostZ:=pickZero73_0 (by decide) q3 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6,g1⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q3,erz,ezr,t5,t7,t0,q0,un,q9,g5,j9,j6,bzero]
     ·linarith only[q3,erz,ezr,t5,t7,t0,bone,un,q9,g5,j9,j6,q0]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q3,erz,ezr,t5,t7,t0,q0,un,q9,g5,j9,g1,bzero]
     ·linarith only[q3,erz,ezr,t5,t7,t0,bone,un,q0,q9,g5,j9,g1]
   ·have jetCostZ:=pickZero73_0 (by decide) q3 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6,g1⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q3,erz,ezr,t5,t7,t0,q0,un,q9,g5,y0,j6,bzero]
     ·linarith only[q3,erz,ezr,t5,t7,t0,bone,un,q0,q9,g5,y0,j6]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q3,erz,ezr,t5,t7,t0,q0,un,q9,g5,y0,g1,bzero]
     ·linarith only[q3,erz,ezr,t5,t7,t0,bone,un,q0,q9,g5,y0,g1]
  ·have mixZ:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩|⟨q7,q1,j1⟩
   ·have jetCostZ:=pickZero73_1 (by decide) q3 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5⟩|⟨q2,q5,j4⟩
    ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩
     ·linarith only[j2,hz.hw,t3,az,t8,t5,erz,t4,bone,ezr,t6,q9,q1,q5,o9,q3]
     ·linarith only[rb,w3,ez,ezr,t4,t5,j2,uv,t7,t6,q9,q1,q0,q5,bzero,q3]
     ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f0⟩|q8|q8|q8
      ·exfalso;linarith only[q8,q0]
      ·exfalso;linarith only[j2,q8]
      ·linarith only[j3,ezr,t1,erz,t5,hz.hw,q0,un,t6,q9,q1,q8,q5,bzero,q3]
      ·linarith only[q8,erz,t4,t5,ezr,t8,t1,q0,ut,t6,q9,q1,w3,q5,bzero,q3]
      ·linarith only[t8,erz,t4,t5,w3,un,f0,ezr,q0,t6,q9,q1,t1,q5,bzero,q3]
      ·linarith only[q8,ut,ezr,j7,t5,erz,t1,q0,t6,q9,q1,t4,q5,bzero,q3]
      ·linarith only[q8,t4,erz,un,t5,t1,t3,ezr,q0,t6,q9,q1,w3,q5,bzero,q3]
      ·linarith only[q8,t4,erz,w3,t5,t1,t3,un,q0,t6,q9,q1,ezr,q5,bzero,q3]
     ·rcases h.vCases with q8|⟨q8,f0,f8,f3,g6,y4⟩
      ·rcases h.zero66 with q6|q6|q6|q6
       ·exfalso;linarith only[q6,q0]
       ·exfalso;linarith only[j2,q6]
       ·rcases h.alignedZero73 q0 j2 with ⟨q4,alignedPay⟩|⟨⟨q4,f1⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
        ·rcases alignedPay with j0|j0
         ·linarith only[t8,t1,erz,t5,ezr,q4,q0,t3,t6,q9,q1,j0,q5,bzero,q3]
         ·linarith only[j0,erz,t1,t8,t5,w3,ezr,q0,ut,t6,q9,q1,t4,q5,bzero,q3]
        ·rcases alignedPay with j0|⟨j0,f4⟩
         ·linarith only[f1,t1,t8,t5,ezr,erz,q0,un,t6,q9,q1,j0,q5,bzero,q3]
         ·linarith only[w3,f4,erz,t5,ezr,t4,t1,q0,un,t6,q9,q1,t8,q5,bzero,q3]
        ·linarith only[j3,q4,erz,t5,ezr,t8,t1,q0,un,t6,q9,q1,q5,bzero,q3]
        ·rcases alignedPay with j0|j0
         ·linarith only[q4,t8,t1,erz,t5,ezr,j3,q0,un,t6,q9,q1,j0,q5,bzero,q3]
         ·linarith only[j0,erz,t1,t4,t5,ezr,w3,q0,un,t6,q9,q1,t8,q5,bzero,q3]
        ·rcases alignedPay with j0|j0
         ·linarith only[q4,t8,j3,t1,t5,ezr,erz,q0,un,t6,q9,q1,j0,q5,bzero,q3]
         ·linarith only[j0,erz,w3,t1,t5,ezr,t4,q0,ut,t6,q9,q1,t8,q5,bzero,q3]
       ·rcases h.zero67 with q4|q4|q4|⟨q4,f1⟩|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[j2,q4]
        ·linarith only[av,erz,t1,ezr,t5,q6,q4,q0,ut,t6,q9,q1,q5,bzero,q3]
        ·linarith only[re,t1,q4,q6,erz,t5,q8,t7,q0,ut,t6,q9,q1,q5,bzero,q3]
        ·linarith only[j3,q4,erz,t1,t5,un,ezr,q0,t8,t6,q9,q1,q5,bzero,q3]
        ·linarith only[q4,q6,erz,t8,re,t5,q8,j3,q0,ut,t6,q9,q1,q5,bzero,q3]
        ·linarith only[q4,q6,re,erz,t8,t5,q8,j7,q0,ut,t6,q9,q1,q5,bzero,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
       linarith only[j3,vr,ez,erz,t5,t7,t4,q0,ut,t6,q9,q1,f0,q5,bzero,q3]
     ·linarith only[j3,ut,ez,ezr,erz,t5,j7,t1,q0,t6,q9,q1,q5,bzero,q3]
     ·rcases h.vCases with q8|⟨q8,f0,f8,f3,g6,y4⟩
      ·rcases h.noGPay with q6|⟨q6,f2⟩|q6
       ·exfalso;linarith only[h.so,hz.hw,t1,q6,t4,h.b0,az,t3,q3]
       ·exfalso;linarith only[q6,q0]
       ·rcases h.alignedZero73 q0 j2 with ⟨q4,alignedPay⟩|⟨⟨q4,f1⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
        ·rcases alignedPay with j0|j0
         ·linarith only[q0,t1,ezr,t5,hz.hw,q4,erz,t8,t6,q9,q1,j0,q5,bzero,q3]
         ·linarith only[w3,j0,t8,ezr,t5,t1,t4,q0,ut,t6,q9,q1,erz,q5,bzero,q3]
        ·rcases alignedPay with j0|⟨j0,f4⟩
         ·linarith only[f1,erz,t1,t5,t8,ezr,q0,un,t6,q9,q1,j0,q5,bzero,q3]
         ·linarith only[f4,erz,w3,t1,t5,t8,ezr,q0,un,t6,q9,q1,t4,q5,bzero,q3]
        ·linarith only[j3,q4,t1,t4,t5,erz,t8,q8,q0,ut,t6,q9,q1,q5,bzero,q3]
        ·rcases alignedPay with j0|j0
         ·linarith only[q4,t8,t1,erz,t5,ezr,j3,q0,un,t6,q9,q1,j0,q5,bzero,q3]
         ·linarith only[j0,t4,re,t8,t5,erz,w3,q8,q0,ut,t6,q9,q1,q5,bzero,q3]
        ·rcases alignedPay with j0|j0
         ·linarith only[q4,t8,j3,t1,t5,ezr,erz,q0,un,t6,q9,q1,j0,q5,bzero,q3]
         ·linarith only[j0,t4,w3,t1,t5,erz,t8,q8,q0,ut,t6,q9,q1,q5,bzero,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
       rcases h.noGPay with q6|⟨q6,f2⟩|q6
       ·exfalso;linarith only[vw,vr,t4,j7,q8,t1,q6,q3]
       ·exfalso;linarith only[q6,q0]
       ·rcases h.zero67 with q4|q4|q4|⟨q4,f1⟩|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[q4,j2]
        ·linarith only[j3,t7,q8,ezr,t5,vr,q4,un,q0,t6,q9,q1,f0,q5,bzero,q3]
        ·linarith only[j3,f1,t1,ez,t5,vr,t7,uv,q0,t6,q9,q1,f0,q5,bzero,q3]
        ·linarith only[j3,q4,ez,vr,t5,t7,t4,uv,q0,t6,q9,q1,f0,q5,bzero,q3]
        ·linarith only[q4,vr,ez,t4,t5,t7,j3,uv,q0,t6,q9,q1,f0,q5,bzero,q3]
        ·linarith only[q4,j3,ez,t5,t7,t4,f0,uv,q0,t6,q9,q1,vr,q5,bzero,q3]
     ·rcases h.vCases with q8|⟨q8,f0,f8,f3,g6,y4⟩
      ·rcases h.alignedZero73 q0 j2 with ⟨q6,alignedPay⟩|⟨⟨q6,f2⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
       ·rcases alignedPay with q4|q4
        ·linarith only[q6,t1,erz,ezr,t5,q0,hz.hw,t8,t6,q9,q1,q4,q5,bzero,q3]
        ·linarith only[w3,q4,t1,t5,t8,t4,ezr,q0,ut,t6,q9,q1,erz,q5,bzero,q3]
       ·rcases alignedPay with q4|⟨q4,f1⟩
        ·linarith only[f2,t1,t8,t5,ezr,erz,q0,un,t6,q9,q1,q4,q5,bzero,q3]
        ·linarith only[f1,t1,w3,t8,t5,ezr,erz,q0,un,t6,q9,q1,t4,q5,bzero,q3]
       ·linarith only[j3,q6,q8,t4,t5,erz,t8,q0,ut,t6,q9,q1,t1,q5,bzero,q3]
       ·rcases alignedPay with q4|q4
        ·linarith only[q6,erz,t1,t8,t5,ezr,j3,q0,un,t6,q9,q1,q4,q5,bzero,q3]
        ·linarith only[q4,t8,q8,t4,t5,erz,w3,q0,ut,t6,q9,q1,re,q5,bzero,q3]
       ·rcases alignedPay with q4|q4
        ·linarith only[q6,t1,j3,t8,t5,ezr,erz,q0,un,t6,q9,q1,q4,q5,bzero,q3]
        ·linarith only[q4,q8,w3,t4,t5,erz,t8,q0,ut,t6,q9,q1,t1,q5,bzero,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
       linarith only[j3,erz,ut,vr,t4,t5,t7,q0,ez,t6,q9,q1,f0,q5,bzero,q3]
    ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩
     ·linarith only[hz.hw,t3,az,t8,t5,erz,t4,bone,ezr,j2,t6,q9,q1,j4,o9,q3]
     ·linarith only[w3,ez,ezr,t4,t5,j2,uv,t7,rb,t6,q9,q1,q0,j4,bzero,q3]
     ·linarith only[erz,t1,t4,t5,ezr,t8,q0,ut,j3,t6,q9,q1,w3,j4,bzero,q3]
     ·linarith only[ezr,ez,erz,t5,t7,q0,un,t1,j3,t6,q9,q1,w3,j4,bzero,q3]
     ·linarith only[ut,ez,ezr,erz,t5,j7,t1,q0,j3,t6,q9,q1,j4,bzero,q3]
     ·linarith only[rb,ez,ezr,t4,t5,w3,un,q0,j3,t6,q9,q1,t7,j4,bzero,q3]
     ·linarith only[erz,ez,ezr,t4,t5,w3,un,q0,j3,t6,q9,q1,t7,j4,bzero,q3]
   ·have jetCostZ:=pickZero73_1 (by decide) q3 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5⟩|⟨q2,q5,j4⟩
    ·linarith only[hz.hw,ezr,t5,erz,t4,um,bone,rb,t6,q9,j1,ez,q5,bzero,q3]
    ·linarith only[hz.hw,ezr,t5,erz,t4,um,bone,rb,t6,q9,j1,ez,j4,bzero,q3]
  ·have mixZ:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) q3 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5⟩
    ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩
     ·linarith only[j2,hz.hw,t3,az,t8,t5,erz,t4,bone,ezr,t6,q9,q1,q5,o9,q3]
     ·linarith only[rb,w3,ez,ezr,t4,t5,j2,uv,t7,t6,q9,q1,q0,q5,bzero,q3]
     ·linarith only[j3,erz,t1,t4,t5,ezr,t8,q0,ut,t6,q9,q1,w3,q5,bzero,q3]
     ·linarith only[j3,ezr,ez,erz,t5,t7,q0,un,t1,t6,q9,q1,w3,q5,bzero,q3]
     ·linarith only[j3,ut,ez,ezr,erz,t5,j7,t1,q0,t6,q9,q1,q5,bzero,q3]
     ·linarith only[j3,rb,ez,ezr,t4,t5,w3,un,q0,t6,q9,q1,t7,q5,bzero,q3]
     ·linarith only[j3,erz,ez,ezr,t4,t5,w3,un,q0,t6,q9,q1,t7,q5,bzero,q3]
  ·have mixZ:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) q3 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5⟩
    ·linarith only[rb,hz.hw,ezr,t5,erz,t4,um,bone,t6,q9,q1,ez,q5,bzero,q3]
  ·have mixZ:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) q3 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5,j4⟩|⟨q2,q5,j4⟩|⟨q2,q5⟩
    ·linarith only[ez,kwz,t5,t7,kz,t0,uv,bone,t6,q9,j1,uk,j4,bzero,q3]
    ·linarith only[ez,kwz,t5,t7,kz,t0,uv,bone,t6,q9,j1,uk,j4,bzero,q3]
    ·exfalso;linarith only[q7,q2]
   ·have jetCostZ:=pickZero73_4 (by decide) q3 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5,j4⟩|⟨q2,q5,j4⟩|⟨q2,q5⟩
    ·linarith only[ez,kwz,t5,t7,kz,t0,uv,bone,t6,q9,j1,uk,j4,bzero,q3]
    ·linarith only[ez,kwz,t5,t7,kz,t0,uv,bone,t6,q9,j1,uk,j4,bzero,q3]
    ·exfalso;linarith only[q7,q2]
   ·have jetCostZ:=pickZero73_4 (by decide) q3 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5,j4⟩|⟨q2,q5,j4⟩|⟨q2,q5⟩
    ·exfalso;linarith only[q2,q7]
    ·exfalso;linarith only[q2,q7]
    ·linarith only[ez,kwz,t5,t7,kz,t0,uv,bone,t6,q9,q1,uk,q5,bzero,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o9:=h.pay.floor;have t0:=h.pay.pos;have t1:=h.q.he.1;have t2:=h.q.he.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,f7⟩|⟨q3,q9,f7⟩|⟨q3,q9⟩
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·rcases hf with q2|q2
    ·linarith only[t7,q2,ie,t2,t5,uk,t0,bone,t6,q9,q1,uv,jetCost,bzero,hg]
    ·linarith only[q3,q2,ie,h.so,h.q.ha,t5,h.b0,t1,t7,t0,av,bone,t6,q9,q1,jetCost,bzero,hg]
   ·rcases hf with q2|q2
    ·linarith only[h.so,q7,ie,t7,t5,h.b0,q2,t0,uv,bone,t6,q9,j1,t1,jetCost,bzero,hg]
    ·linarith only[h.so,q3,ie,t1,t7,t5,h.b0,av,q2,t0,bone,un,t6,q9,j1,jetCost,bzero,hg]
   ·exfalso;linarith only[q3,q7]
   ·exfalso;linarith only[q3,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q3,q7]
   ·rcases hf with q2|q2
    ·linarith only[h.so,q3,t7,t5,h.b0,ie,q2,t0,uv,bone,t6,q9,j1,t1,jetCost,bzero,hg]
    ·linarith only[h.so,q3,ie,t1,t7,t5,h.b0,av,q2,t0,bone,un,t6,q9,j1,jetCost,bzero,hg]
   ·exfalso;linarith only[q3,q7]
   ·exfalso;linarith only[q3,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q3]
   ·exfalso;linarith only[q1,q3]
   ·linarith only[t0,h.so,ie,her,t5,h.b0,t1,cm,t7,bone,q1,f7,j1,um,jetCost,bzero,q3]
   ·linarith only[hw,o9,ie,her,t5,av,cm,t7,uv,bone,t6,f7,q1,t2,jetCost,bzero,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q3]
   ·exfalso;linarith only[q1,q3]
   ·exfalso;linarith only[q7,q3]
   ·linarith only[hw,o9,ie,av,her,t5,bone,cm,uv,t7,t6,f7,q1,t2,jetCost,bzero,q3]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q3]
   ·exfalso;linarith only[q1,q3]
   ·exfalso;linarith only[q7,q3]
   ·linarith only[hw,o9,ie,av,her,t5,uv,cm,t7,bone,t6,q9,q1,t2,jetCost,bzero,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t0:=h.pay.pos;have t1:=h.q.he.1;have t5:=h.q.hc;have t7:=h.q.hi;have t9:=h.q.ha;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j5|j5
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j5 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q7,q1⟩:=mixCell
    obtain ⟨q2,q5⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t1,w8,t9,q0,t5,w7,ie,t7,t0,av,bone,q2,wax1,q1,q5,lmu,bzero,hg]
    ·linarith only[w8,hk,t7,q0,t5,w7,ie,t0,uv,bone,q2,wax1,q1,t1,q5,lmu,bzero,hg]
   ·obtain ⟨q7,q1,j1,j9⟩:=mixCell
    obtain ⟨q2,q5,j4,j6⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t1,w8,t9,q0,t5,w7,ie,t7,t0,av,bone,wax3,q2,hg,j9,j6,bzero,wax1]
    ·linarith only[w8,hk,t7,q0,t5,w7,ie,t0,uv,bone,wax3,q2,hg,j9,t1,j6,bzero,wax1]
   ·obtain ⟨q7,q1,j1,j9⟩:=mixCell
    obtain ⟨q2,q5,j4,j6⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t1,w8,t9,q2,t5,w7,ie,t7,t0,av,bone,hg,q0,j9,j6,lmu,bzero,wax3]
    ·linarith only[w8,hk,t7,q2,t5,w7,ie,t0,uv,bone,hg,q0,j9,t1,j6,lmu,bzero,wax3]
   ·obtain ⟨q7,q1,j1⟩:=mixCell
    obtain ⟨q2,q5,j4⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,re,w8,uk,q0,t5,w7,ie,t7,t0,av,bone,j4,cm,j1,h.q.hr,lmu,bzero,wax2]
    ·have q8:=q0
     have q6:=q0
     rcases splitGap53 h.modT (by decide) (0) with q4|q4
     ·linarith only[w8,hk,t7,t5,w7,t1,ie,t0,ur,q4,j4,cm,j1,wax0,rv,bzero,wax2]
     ·linarith only[hk,h.q.hs,t1,q4,t7,t5,ie,t0,bone,ur,j4,cm,j1,wax0,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q7|q7
   ·rcases nu with q2|q2
    ·linarith only[hk,t1,w8,t9,q7,t7,w7,ie,cm,t0,av,bone,y2,hL,y,lmu2,q2,y3,bzero,j5]
    ·linarith only[cm,hk,q2,t9,q7,w8,w7,t1,ie,t7,bone,y,t0,h.q.hr,lmu2,y2,av,y3,bzero,j5]
   ·rcases nu with q2|q2
    ·linarith only[cm,hk,q7,t9,q2,w8,w7,t1,ie,t7,bone,y2,t0,lmu,h.q.hr,y,av,y3,bzero,j5]
    ·linarith only[w8,hk,t7,q7,ie,w7,t1,cm,t0,bone,y2,rv,y,lmu2,q2,ur,y3,bzero,j5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o9:=h.pay.floor;have t0:=h.pay.pos;have t1:=h.q.he.1;have t2:=h.q.he.2;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have t9:=h.q.ha;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j5|⟨j5,f5⟩|⟨j5,f5⟩|⟨j5,f5⟩
  ·have oneAll:=mainBands73 (by decide) (one j5) (mainY j5) (mainJ j5)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,w7,t4,t3,w8,t9,wax0,hg]
   ·exfalso;linarith only[t3,t9,t4,wax0,w7,hw,w8,high.eq,hg]
   ·obtain ⟨q7,q1,j1⟩:=mixCell
    obtain ⟨q2,q5,j4⟩:=jetCell
    linarith only[hw,t3,bone,av,ie,w8,t5,w7,t9,hg,high.eq,t0,wax1,wax2,j1,j4,bzero,wax0]
   ·obtain ⟨q7,q1⟩:=mixCell
    obtain ⟨q2,q5⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (230) with q8|q8
     ·rcases step53 r (460) with q6|q6
      ·exfalso;linarith only[w8,high.eq,t4,t3,t9,q6,w7,hg,wax0]
      ·linarith only[q8,t0,q0,av,t4,t5,w7,wax0,la,hg,high.eq,w8,t6,wax1,q1,q5,bzero,q6]
     ·rcases h.uCases with q6|⟨q6,f2,f6,g2,g3⟩
      ·linarith only[q8,q6,w8,t7,cm,t5,w7,wax0,t0,t1,q0,t6,wax1,q1,q5,bzero,ie]
      ·rcases step53 r (462) with q4|q4
       ·exfalso;linarith only[q4,w8,high.eq,q8,f6,t3,w7,wax0,hg,ie]
       ·rcases splitGap53 h.q.hp (by decide) (231) with j0|j0
        ·linarith only[cm,uv,f2,q4,t0,t5,w7,wax0,w8,t7,q0,t6,wax1,q1,j0,q5,bzero]
        ·linarith only[t1,j0,cm,f2,t7,t5,w7,wax0,uv,w8,q0,t6,wax1,q1,t0,q5,bzero]
    ·rcases splitGap53 h.q.hp (by decide) (230) with q8|q8
     ·rcases step53 r (460) with q6|q6
      ·exfalso;linarith only[high.eq,t4,t9,q6,w7,hg,w8,t3,wax0]
      ·linarith only[q0,t0,un,bone,t4,t5,w7,wax0,la,hg,high.eq,q8,t6,wax1,q1,q5,av,q6]
     ·rcases h.uCases with q6|⟨q6,f2,f6,g2,g3⟩
      ·linarith only[q0,w8,t7,bone,t5,w7,wax0,t0,t1,q8,t6,wax1,q1,q6,q5,cm,ie]
      ·linarith only[t1,w8,high.eq,f6,q0,t5,w7,wax0,hg,q6,uv,t6,wax1,q1,bone,q5,t0,t7]
   ·obtain ⟨q7,q1,j1,j9⟩:=mixCell
    obtain ⟨q2,q5,j4,j6⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (409) with q8|q8
     ·linarith only[w7,high.eq,t3,t9,w8,t5,ie,t0,hg,q8,av,q0,wax1,wax3,j9,j6,bzero,wax0]
     ·rcases h.uCases with q6|⟨q6,f2,f6,g2,g3⟩
      ·rcases h.vCases with q4|⟨q4,f1,f9,g4,g8,o0⟩
       ·rcases step53 k (307) with j0|j0
        ·linarith only[w7,t3,q6,j0,q8,t5,ie,cm,w8,t0,q0,wax1,wax3,j9,j6,bzero,wax0]
        ·linarith only[t1,q8,t7,j0,q6,t5,q4,cm,t0,q0,wax1,wax3,j9,j6,bzero,wax0]
       ·linarith only[ie,w8,t7,q6,f1,t0,t5,w7,q4,hg,high.eq,q0,wax1,wax3,j9,j6,bzero,wax0]
      ·rcases step53 r (411) with q4|q4
       ·linarith only[ie,w8,um,f6,t3,t5,w7,t0,hg,q4,high.eq,q0,wax1,wax3,j9,j6,bzero,wax0]
       ·linarith only[q4,t1,f2,w8,t5,w7,t7,cm,uv,q0,wax1,wax3,j9,t0,j6,bzero,wax0]
    ·rcases step53 r (409) with q8|q8
     ·linarith only[w7,high.eq,t3,t9,w8,t5,q0,t0,hg,bone,av,ie,wax1,wax3,j9,j6,q8,wax0]
     ·rcases h.vCases with q6|⟨q6,f2,f6,g2,g3,y6⟩
      ·rcases h.uCases with q4|⟨q4,f1,f9,g4,g8⟩
       ·rcases step53 k (307) with j0|j0
        ·linarith only[w7,bone,q4,j0,q8,t5,ie,cm,w8,q0,t0,wax1,wax3,j9,j6,t3,wax0]
        ·linarith only[bone,q8,t7,j0,q4,t5,q6,cm,q0,t0,wax1,wax3,j9,j6,t1,wax0]
       ·linarith only[w8,q0,um,f9,t5,w7,q6,t7,hg,high.eq,t0,wax1,wax3,j9,bone,j6,t1,wax0]
      ·exfalso;linarith only[un,q0,g3]
   ·obtain ⟨q7,q1,j1⟩:=mixCell
    obtain ⟨q2,q5,j4⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (358) with q8|q8
     ·rcases splitGap53 h.q.hp (by decide) (178) with q6|q6
      ·exfalso;linarith only[t4,t3,w8,t2,t9,high.eq,w7,hg,q6,wax0]
      ·exfalso;linarith only[t3,high.eq,q6,hg,t9,w8,q8,ie,w7,wax0]
     ·rcases h.uCases with q6|⟨q6,f2,f6,g2,g3⟩
      ·rcases h.vCases with q4|⟨q4,f1,f9,g4,g8,o0⟩
       ·rcases splitGap53 h.q.hp (by decide) (179) with j0|j0
        ·linarith only[t7,t0,q6,cm,t5,w7,q4,j0,q8,w8,q0,t6,wax2,j1,j4,bzero,wax0]
        ·rcases step53 k (333) with j8|j8
         ·linarith only[j8,cm,q6,t0,t5,w7,j0,w8,ie,q0,t6,wax2,j1,t3,j4,bzero,wax0]
         ·linarith only[cm,j0,t0,t7,t5,q4,t1,q6,q0,t6,wax2,j1,j8,j4,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (179) with j0|j0
        ·exfalso;linarith only[t2,high.eq,f1,j0,g4,hg,wax0]
        ·linarith only[high.eq,o9,uv,j0,t7,j5,q4,ie,cm,q0,t6,wax2,j1,f1,j4,bzero,wax0]
      ·rcases step53 k (333) with q4|q4
       ·rcases step53 e (0) with j0|j0
        ·exfalso;linarith only[high.eq,j0,t3,q4,w8,w7,f6,ie,hg,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (179) with j8|j8
         ·exfalso;linarith only[high.eq,t2,w7,j8,t3,w8,f6,t4,hg,wax0]
         ·linarith only[q4,cm,t3,j0,t5,w8,w7,j8,uv,t0,q0,t6,wax2,j1,j4,bzero,wax0]
       ·rcases h.fix with j0|⟨j0,f4,g7⟩
        ·exfalso;linarith only[f2,j0]
        ·rcases step53 r (360) with j8|j8
         ·exfalso;linarith only[f6,j8,high.eq,q4,hg,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (180) with y1|y1
          ·linarith only[g7,j8,q4,high.eq,t7,cm,t5,y1,f4,uv,wax0,t6,wax2,j1,bone,j4,q0]
          ·linarith only[g7,t7,high.eq,y1,ie,t5,t1,cm,uv,bone,t6,wax2,j1,q4,j4,q0,wax0]
    ·rcases step53 r (358) with q8|q8
     ·rcases splitGap53 h.q.hp (by decide) (178) with q6|q6
      ·exfalso;linarith only[t4,w8,t2,t9,high.eq,w7,hg,q6,t3,wax0]
      ·exfalso;linarith only[t3,high.eq,q6,hg,t9,q8,ie,w7,w8,wax0]
     ·rcases h.vCases with q6|⟨q6,f2,f6,g2,g3,y6⟩
      ·rcases h.uCases with q4|⟨q4,f1,f9,g4,g8⟩
       ·rcases splitGap53 h.q.hp (by decide) (179) with j0|j0
        ·linarith only[t7,t0,w8,bone,t5,w7,q6,j0,q0,q4,q8,t6,wax2,j1,j4,cm,wax0]
        ·rcases step53 k (333) with j8|j8
         ·linarith only[j8,bone,q4,t0,t5,w7,j0,w8,q0,ie,t6,wax2,j1,t3,j4,cm,wax0]
         ·linarith only[cm,j0,t0,t7,t5,q6,bone,q0,q4,t1,t6,wax2,j1,j8,j4,wax0]
       ·rcases step53 k (333) with j0|j0
        ·linarith only[high.eq,ie,q0,w7,t3,j0,t5,w8,f9,um,t0,t6,wax2,j1,bone,j4,hg,wax0]
        ·linarith only[high.eq,q0,j0,f9,t5,q6,t7,hg,um,t0,t6,wax2,j1,bone,j4,t1,wax0]
      ·exfalso;linarith only[q0,un,g3]
   ·obtain ⟨q7,q1,j1,_⟩:=mixCell
    obtain ⟨q2,q5,j4,_⟩:=jetCell
    rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3,g0⟩|⟨q0,j2,j7,j3,g0⟩
    ·linarith only[j2,av,t1,high.w2,lm,j5,ie,cm,high.eq,bone,t7,wax1,wax2,j1,j4,o9,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (170) with q8|q8
     ·linarith only[j3,av,t4,j2,lm,t5,hg,t2,q0,un,wax1,wax2,j1,q8,j4,bzero,wax0]
     ·rcases h.vCases with q6|⟨q6,f2,f6,g2,g3,y6⟩
      ·rcases step53 p (1679) with q4|q4
       ·linarith only[j3,ie,q6,q4,high.eq,j5,j2,cm,q0,ut,wax1,wax2,j1,q8,j4,bzero,wax0]
       ·linarith only[high.eq,t1,q6,q8,j5,cm,q4,t7,q0,ut,wax1,wax2,j1,j2,j4,bzero,wax0]
      ·linarith only[j3,t7,high.w2,q6,high.eq,j5,ie,cm,uv,q0,wax1,wax2,j1,f2,j4,bzero,wax0]
    ·rcases h.vCases with q8|⟨q8,f0,f8,f3,g6,y4⟩
     ·linarith only[j3,cm,t9,lm,j5,t7,j2,q8,q0,ut,wax1,wax2,j1,high.eq,j4,bzero,wax0]
     ·exfalso;linarith only[t7,j7,high.w2,t2,q8,f0]
    ·linarith only[j3,t7,t1,high.eq,lm,j5,j2,cm,q0,ut,wax1,wax2,j1,ie,j4,bzero,wax0]
    ·linarith only[j3,t1,cm,j2,high.eq,j5,t7,lm,q0,ut,wax1,wax2,j1,ie,j4,bzero,wax0]
   ·rcases se j5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q7,q1⟩:=mixCell
     obtain ⟨q2,q5⟩:=jetCell
     rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3,g0⟩|⟨q0,j2,j7,j3,g0⟩
     ·linarith only[j2,av,t1,high.w2,ie,j5,lm,cm,high.eq,bone,t7,t6,y7,q1,q5,o9,wax0]
     ·linarith only[j3,high.eq,t7,j2,t1,j5,cm,ie,q0,ut,t6,y7,q1,high.w2,q5,bzero,wax0]
     ·linarith only[j3,t7,cm,high.w5,high.w2,j5,ie,lm,q0,ut,t6,y7,q1,high.eq,q5,bzero,wax0]
     ·linarith only[j3,t7,t1,high.eq,lm,j5,j2,cm,q0,ut,t6,y7,q1,ie,q5,bzero,wax0]
     ·linarith only[j3,t7,cm,j2,t1,j5,high.eq,lm,q0,ut,t6,y7,q1,ie,q5,bzero,wax0]
    ·obtain ⟨q7,q1⟩:=mixCell
     obtain ⟨q2,q5⟩:=jetCell
     rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3,g0⟩|⟨q0,j2,j7,j3,g0⟩
     ·linarith only[j2,av,t1,high.w2,ie,j5,cm,high.eq,lm,bone,t7,t6,wax1,q1,q5,o9,ge8]
     ·linarith only[j3,high.eq,ie,j2,t1,j5,cm,t7,high.w2,q0,ut,t6,wax1,q1,q5,bzero,ge8]
     ·linarith only[j3,ie,cm,high.w5,t7,j5,high.w2,lm,q0,ut,t6,wax1,q1,high.eq,q5,bzero,ge8]
     ·linarith only[j3,lm,t1,high.eq,j2,j5,t7,cm,q0,ut,t6,wax1,q1,ie,q5,bzero,ge8]
     ·linarith only[j3,t7,cm,j2,t1,j5,high.eq,lm,q0,ut,t6,wax1,q1,ie,q5,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,t1,f5,t7,lm,w7,ie,w8,t0,bone,un,t6,y,y2,y3,bzero,j5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,f5,t1,t7,lm,high.eq,w7,ie,w8,t0,bone,un,t6,y,y2,y3,bzero,j5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,t1,t7,f5,lm,w7,ie,w8,t0,bone,un,t6,y,y2,y3,bzero,j5]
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
theorem G1024Psi73psidx428a0n0R:JRulesB72 .d .psi 1024 ⟨26443577954621139968,26443577954621139968,-41688030879039714304,7205135687916216824,17833965222114262536,-25039100910030479360,-3814939807791378952,0,22302713175530368532,41688030879039714304,582367968180641792,-6296826438808934912,-11151356587765184266,544445247684809674,1077068777129468216,372844808731503672,0⟩ 953734951947844738 1068670682865979:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o9:=h.pay.floor;have t0:=h.pay.pos;have t1:=h.q.he.1;have t2:=h.q.he.2;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have t8:=h.q.hr;have w0:=h.q.hX;have w3:=h.limit;have w4:=h.cz;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 1024≤z ∨ 4*(k-r+w)≤ -3*1024 ∨ (4*(k-r+w)= -2*1024 ∧ 4*1024≤yJ ∧ -4*1024≤yW) ∨ (4*(k-r+w)= -1024 ∧ 2*1024≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q9,f7,g5⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩
  ·have mixZ:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1,j1,j9⟩|⟨q7,q1,j1,j9,y0⟩
   ·have jetCostZ:=pickZero73_0 (by decide) q3 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6,g1⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q3,re,erz,ezr,t5,t7,t0,q0,t3,w4,q9,f7,j9,j6,bzero]
     ·linarith only[q3,re,erz,ezr,t5,t7,t0,bone,un,w4,q9,f7,j9,j6,q0]
    ·linarith only[q3,re,erz,ezr,t5,t7,t0,bone,un,q9,f7,j9,g1,bzero,j6]
   ·have jetCostZ:=pickZero73_0 (by decide) q3 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6,g1⟩
    ·linarith only[q3,re,erz,ezr,t5,t7,t0,bone,un,q9,f7,y0,j6,bzero,j9]
    ·linarith only[q3,re,erz,ezr,t5,t7,t0,bone,un,q9,f7,y0,g1,bzero,j9]
  ·have mixZ:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩|⟨q7,q1,j1⟩
   ·have jetCostZ:=pickZero73_1 (by decide) q3 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5⟩|⟨q2,q5,j4⟩
    ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩
     ·linarith only[j2,hz.hw,t3,az,t8,t5,erz,t4,bone,ezr,w4,t6,w0,q1,q5,o9,q3]
     ·linarith only[rb,w3,ez,ezr,t4,t5,j2,q0,ut,w4,t6,w0,q1,t7,q5,bzero,q3]
     ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f0⟩|q8|q8|q8
      ·exfalso;linarith only[q8,q0]
      ·exfalso;linarith only[j2,q8]
      ·linarith only[j3,ezr,t1,erz,t5,hz.hw,j7,q0,un,w4,t6,w0,q1,q8,q5,bzero,q3]
      ·linarith only[q8,erz,t4,t5,hz.hw,t8,t1,q0,ut,w4,t6,w0,q1,w3,q5,bzero,q3]
      ·linarith only[q8,un,t4,t5,ezr,w3,f0,q0,erz,w4,t6,w0,q1,t1,q5,bzero,q3]
      ·linarith only[q8,ut,t3,ezr,q0,t5,erz,t1,j7,w4,t6,w0,q1,t4,q5,bzero,q3]
      ·linarith only[q8,t4,t3,un,t5,t1,erz,ezr,q0,w4,t6,w0,q1,w3,q5,bzero,q3]
      ·linarith only[q8,t4,w3,erz,t3,t5,t1,un,q0,w4,t6,w0,q1,ezr,q5,bzero,q3]
     ·rcases h.zero66 with q8|q8|q8|q8
      ·exfalso;linarith only[q8,q0]
      ·exfalso;linarith only[j2,q8]
      ·rcases h.vCases with q6|⟨q6,f2,f6,g2,g3,y6⟩
       ·rcases h.alignedZero73 q0 j2 with ⟨q4,alignedPay⟩|⟨⟨q4,f1⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
        ·rcases alignedPay with j0|j0
         ·linarith only[j3,t8,t1,erz,t5,ezr,q4,q0,t3,w4,t6,w0,q1,j0,q5,bzero,q3]
         ·linarith only[j0,erz,t1,t8,t5,w3,t3,q0,ut,w4,t6,w0,q1,t4,q5,bzero,q3]
        ·rcases alignedPay with j0|⟨j0,f4⟩
         ·linarith only[j3,f1,t1,t8,t5,ezr,erz,q0,t3,w4,t6,w0,q1,j0,q5,bzero,q3]
         ·linarith only[w3,f4,erz,t5,ezr,t4,t1,q0,ut,w4,t6,w0,q1,t8,q5,bzero,q3]
        ·linarith only[j3,q4,erz,t5,ezr,t8,t1,q0,ut,w4,t6,w0,q1,t4,q5,bzero,q3]
        ·rcases alignedPay with j0|j0
         ·linarith only[q4,t8,t1,erz,t5,ezr,j3,q0,un,w4,t6,w0,q1,j0,q5,bzero,q3]
         ·linarith only[j0,erz,t1,t4,t5,ezr,w3,q0,ut,w4,t6,w0,q1,t8,q5,bzero,q3]
        ·rcases alignedPay with j0|j0
         ·linarith only[q4,t8,j3,t1,t5,ezr,erz,q0,t3,w4,t6,w0,q1,j0,q5,bzero,q3]
         ·linarith only[j0,erz,w3,t1,t5,t3,t4,q0,ut,w4,t6,w0,q1,t8,q5,bzero,q3]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        linarith only[j3,vr,ez,erz,t5,t7,t4,q0,ut,w4,t6,w0,q1,f2,q5,bzero,q3]
      ·linarith only[j3,q8,erz,ezr,t5,t7,q0,un,t2,w4,t6,w0,q1,ez,q5,bzero,q3]
     ·linarith only[j3,t4,t3,erz,t5,j7,ez,q0,ut,w4,t6,w0,q1,t8,q5,bzero,q3]
     ·rcases h.vCases with q8|⟨q8,f0,f8,f3,g6,y4⟩
      ·rcases h.noGPay with q6|⟨q6,f2⟩|q6
       ·exfalso;linarith only[w8,hz.hw,t1,q6,t4,w7,az,t3,q3]
       ·exfalso;linarith only[q6,q0]
       ·rcases h.alignedZero73 q0 j2 with ⟨q4,alignedPay⟩|⟨⟨q4,f1⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
        ·rcases alignedPay with j0|j0
         ·linarith only[j3,q0,t1,ezr,t5,hz.hw,q4,erz,t8,w4,t6,w0,q1,j0,q5,bzero,q3]
         ·linarith only[w3,j0,ez,t3,t5,t1,t8,q0,ut,w4,t6,w0,q1,erz,q5,bzero,q3]
        ·rcases alignedPay with j0|⟨j0,f4⟩
         ·linarith only[f1,erz,q4,t1,t5,t8,ezr,q0,t3,w4,t6,w0,q1,j0,q5,bzero,q3]
         ·linarith only[f4,erz,t8,t1,t5,w3,ezr,q0,t3,w4,t6,w0,q1,t4,q5,bzero,q3]
        ·linarith only[j3,q4,t1,t4,t5,erz,t8,t3,q0,ut,w4,t6,w0,q1,q5,bzero,q3]
        ·rcases alignedPay with j0|j0
         ·linarith only[q4,t8,t1,erz,t5,ezr,j3,q0,un,w4,t6,w0,q1,j0,q5,bzero,q3]
         ·linarith only[j0,t8,t1,t4,t5,erz,w3,ezr,q0,ut,w4,t6,w0,q1,q5,bzero,q3]
        ·rcases alignedPay with j0|j0
         ·linarith only[q4,t8,j3,t1,t5,ezr,erz,q0,t3,w4,t6,w0,q1,j0,q5,bzero,q3]
         ·linarith only[j0,t8,w3,t1,t5,erz,t4,hz.hw,q0,ut,w4,t6,w0,q1,q5,bzero,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
       rcases h.noGPay with q6|⟨q6,f2⟩|q6
       ·exfalso;linarith only[vw,t1,vr,t4,j7,q8,q6,q3]
       ·exfalso;linarith only[q6,q0]
       ·rcases h.zero67 with q4|q4|q4|⟨q4,f1⟩|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[q4,j2]
        ·linarith only[j3,t7,ezr,q8,t5,vr,q4,un,q0,w4,t6,w0,q1,f0,q5,bzero,q3]
        ·linarith only[j3,f1,t1,ez,t5,vr,t7,uv,q0,w4,t6,w0,q1,f0,q5,bzero,q3]
        ·linarith only[j3,q4,ez,vr,t5,t7,t4,uv,q0,w4,t6,w0,q1,f0,q5,bzero,q3]
        ·linarith only[q4,vr,ez,t4,t5,t7,j3,uv,q0,w4,t6,w0,q1,f0,q5,bzero,q3]
        ·linarith only[q4,j3,ez,t5,t7,t1,f0,uv,q0,w4,t6,w0,q1,vr,q5,bzero,q3]
     ·rcases h.vCases with q8|⟨q8,f0,f8,f3,g6,y4⟩
      ·rcases h.noGPay with q6|⟨q6,f2⟩|q6
       ·exfalso;linarith only[w8,hz.hw,t1,q6,t4,w7,az,t3,q3]
       ·exfalso;linarith only[q6,q0]
       ·rcases h.alignedZero73 q0 j2 with ⟨q4,alignedPay⟩|⟨⟨q4,f1⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
        ·rcases alignedPay with j0|j0
         ·linarith only[j3,q0,t1,ezr,t5,q4,erz,t8,hz.hw,w4,t6,w0,q1,j0,q5,bzero,q3]
         ·linarith only[w3,j0,ez,t3,t5,t1,t8,q0,ut,w4,t6,w0,q1,erz,q5,bzero,q3]
        ·rcases alignedPay with j0|⟨j0,f4⟩
         ·linarith only[j3,f1,t1,t8,t5,ezr,erz,q0,t3,w4,t6,w0,q1,j0,q5,bzero,q3]
         ·linarith only[f4,t1,t8,w3,t5,ezr,erz,q0,t3,w4,t6,w0,q1,t4,q5,bzero,q3]
        ·linarith only[j3,q4,hz.hw,t8,t5,erz,t4,q0,ut,w4,t6,w0,q1,t1,q5,bzero,q3]
        ·rcases alignedPay with j0|j0
         ·linarith only[q4,erz,t1,t8,t5,ezr,j3,q0,un,w4,t6,w0,q1,j0,q5,bzero,q3]
         ·linarith only[j0,t4,ezr,t8,t5,erz,w3,q0,ut,w4,t6,w0,q1,t1,q5,bzero,q3]
        ·rcases alignedPay with j0|j0
         ·linarith only[q4,t1,j3,t8,t5,ezr,erz,q0,t3,w4,t6,w0,q1,j0,q5,bzero,q3]
         ·linarith only[j0,hz.hw,w3,t8,t5,erz,t4,q0,ut,w4,t6,w0,q1,t1,q5,bzero,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
       linarith only[j3,rb,ez,vr,t4,t5,t7,q0,ut,w4,t6,w0,q1,f0,q5,bzero,q3]
    ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩
     ·linarith only[q5,hz.hw,t3,az,t8,t5,erz,t4,bone,ezr,j2,t6,w0,q1,j4,o9,q3]
     ·linarith only[q5,w3,ez,ezr,t4,t5,j2,q0,ut,rb,t6,w0,q1,t7,j4,bzero,q3]
     ·linarith only[q5,erz,t3,t4,t5,hz.hw,t8,q0,ut,j3,t6,w0,q1,w3,j4,bzero,q3]
     ·linarith only[q5,ezr,ez,erz,t5,t7,q0,un,t2,j3,t6,w0,q1,w3,j4,bzero,q3]
     ·linarith only[q5,t4,t3,erz,t5,j7,ez,q0,ut,j3,t6,w0,q1,t8,j4,bzero,q3]
     ·linarith only[q5,rb,ez,ezr,q0,t5,w3,uv,t1,j3,t6,w0,q1,t7,j4,bzero,q3]
     ·linarith only[q5,rb,ez,ezr,q0,t5,w3,un,t1,j3,t6,w0,q1,t7,j4,bzero,q3]
   ·have jetCostZ:=pickZero73_1 (by decide) q3 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5⟩|⟨q2,q5,j4⟩
    ·linarith only[q1,hz.hw,ezr,t5,uv,t4,um,bone,rb,t6,w0,j1,ez,q5,bzero,q3]
    ·linarith only[q1,hz.hw,ezr,t5,uv,t4,um,bone,rb,t6,w0,j1,ez,j4,bzero,q3]
  ·have mixZ:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) q3 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5⟩
    ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩
     ·linarith only[j2,hz.hw,t3,az,t8,t5,erz,t4,bone,ezr,w4,t6,w0,q1,q5,o9,q3]
     ·linarith only[rb,w3,ez,ezr,t4,t5,j2,q0,ut,w4,t6,w0,q1,t7,q5,bzero,q3]
     ·linarith only[j3,erz,t3,t4,t5,hz.hw,t8,q0,ut,w4,t6,w0,q1,w3,q5,bzero,q3]
     ·linarith only[j3,ezr,ez,erz,t5,t7,q0,un,t2,w4,t6,w0,q1,w3,q5,bzero,q3]
     ·linarith only[j3,t4,t3,erz,t5,j7,ez,q0,ut,w4,t6,w0,q1,t8,q5,bzero,q3]
     ·linarith only[j3,rb,ez,ezr,q0,t5,w3,uv,t1,w4,t6,w0,q1,t7,q5,bzero,q3]
     ·linarith only[j3,rb,ez,ezr,q0,t5,w3,un,t1,w4,t6,w0,q1,t7,q5,bzero,q3]
  ·have mixZ:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) q3 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5⟩
    ·linarith only[rb,hz.hw,ezr,t5,uv,t4,um,bone,w4,t6,w0,q1,ez,q5,bzero,q3]
  ·have mixZ:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) q3 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5,j4⟩|⟨q2,q5,j4⟩|⟨q2,q5⟩
    ·linarith only[ez,kwz,t5,t7,uk,t0,uv,bone,w4,t6,q1,j1,kz,j4,bzero,q3]
    ·linarith only[q5,ez,kwz,t5,t7,uk,t0,uv,bone,t6,q1,j1,kz,j4,bzero,q3]
    ·exfalso;linarith only[q7,q2]
   ·have jetCostZ:=pickZero73_4 (by decide) q3 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5,j4⟩|⟨q2,q5,j4⟩|⟨q2,q5⟩
    ·linarith only[q1,ez,kwz,t5,t7,uk,t0,uv,bone,t6,q5,j1,kz,j4,bzero,q3]
    ·linarith only[q1,ez,kwz,t5,t7,uk,t0,uv,bone,t6,w0,j1,kz,j4,bzero,q3]
    ·exfalso;linarith only[q7,q2]
   ·have jetCostZ:=pickZero73_4 (by decide) q3 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨q2,q5,j4⟩|⟨q2,q5,j4⟩|⟨q2,q5⟩
    ·exfalso;linarith only[q2,q7]
    ·exfalso;linarith only[q2,q7]
    ·rcases cashZ with q0|q0|⟨q0,j2,j7⟩|⟨q0,j2⟩|q0
     ·rcases h.vCases with q8|⟨q8,f0,f8,f3,g6,y4⟩
      ·rcases h.fix with q6|⟨q6,f2,f6⟩
       ·rcases splitGap53 h.q.hp (by decide) (255) with q4|q4
        ·exfalso;linarith only[kwz,q4,t3,ez,q7]
        ·rcases splitMultiple53 hb0 (by decide) (-3) with j0|j0
         ·linarith only[t2,q0,ut,t5,t7,h.q.hK,t0,q6,q8,kwz,t6,w0,q1,q5,bzero,j0]
         ·rcases h.zeros60 with ⟨j8,g9⟩|⟨j8,g9⟩|⟨j8,g9,o1,o2⟩|⟨j8,g9,o1,o2⟩|⟨j8,g9,o1,o2⟩|⟨j8,g9,o1,o2⟩|⟨j8,g9,o1,o2⟩
          ·exfalso;linarith only[j8,q6]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y1|y1
           ·linarith only[q6,ay,q0,q8,t5,w7,w8,t7,t0,g9,ut,q4,t6,w0,q1,y1,q5,bzero,j0]
           ·rcases step53 k (0) with y8|y8
            ·linarith only[w8,y8,q0,q8,t5,w7,q4,ez,t0,q6,ut,t6,w0,q1,q5,bzero,j0]
            ·linarith only[q8,ez,q0,t7,t5,y8,t0,q6,ut,q4,t6,w0,q1,q5,bzero]
          ·linarith only[ez,t7,w8,q0,t5,w7,o1,o9,q6,ut,g9,t6,w0,q1,t2,q5,bzero,q7]
          ·linarith only[o2,ez,w8,q0,t5,w7,o1,t7,q6,ut,g9,t6,w0,q1,t2,q5,bzero,q7]
          ·linarith only[ez,t7,w8,q0,t5,w7,o1,o9,q6,ut,g9,t6,w0,q1,t2,q5,bzero,q7]
          ·linarith only[t2,q8,w8,q0,t5,w7,o2,o1,q6,ut,g9,t6,w0,q1,ez,q5,bzero,q7]
          ·linarith only[t2,t7,w8,q0,t5,w7,o2,o1,q6,ut,g9,t6,w0,q1,ez,q5,bzero,q7]
       ·rcases h.uCases with q4|⟨q4,f1,f9,g4,g8⟩
        ·rcases splitGap53 h.q.hp (by decide) (255) with j0|j0
         ·exfalso;linarith only[kwz,t3,j0,ez,q7]
         ·rcases splitGap53 h.modT (by decide) (0) with j8|j8
          ·exfalso;linarith only[q6,q4,j8]
          ·rcases splitMultiple53 hb0 (by decide) (-3) with y1|y1
           ·linarith only[q8,t2,q0,t5,t7,j8,t0,bone,kwz,t6,w0,q1,h.q.hK,q5,un,y1]
           ·linarith only[j8,un,q0,q8,t5,w7,w8,t7,t0,bone,j0,t6,w0,q1,t2,q5,y1]
        ·rcases h.cash67 with j0|⟨j0,f4⟩
         ·exfalso;linarith only[q6,j0]
         ·rcases splitGap53 h.q.hp (by decide) (255) with j8|j8
          ·exfalso;linarith only[kwz,t3,ez,j8,q7]
          ·linarith only[t2,f4,j8,q0,t7,t5,g8,bone,av,q8,t6,w0,q1,q4,q5,bzero,q7]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
       rcases h.neg hz with q6|⟨q6,f2⟩
       ·linarith only[q6,ez,q0,t7,t5,w7,w8,t0,uv,g6,t6,w0,q1,q8,q5,bzero,q7]
       ·linarith only[uv,ez,q0,t7,t5,kz,f2,t0,q8,g6,t6,w0,q1,q5,bzero,q7]
     ·linarith only[ez,kwz,t5,t7,uk,t0,uv,bone,w4,t6,w0,q1,kz,q5,bzero,q0]
     ·linarith only[ez,kwz,t5,t7,uk,t0,uv,bone,w4,t6,w0,j7,kz,q7,bzero,j2]
     ·exfalso;linarith only[q0,q7]
     ·exfalso;linarith only[q0,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o9:=h.pay.floor;have t0:=h.pay.pos;have t1:=h.q.he.1;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have w0:=h.q.hX;have w4:=h.cz;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,f7⟩|⟨q3,q9,f7⟩|⟨q3,q9⟩
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·rcases hf with q2|q2
    ·linarith only[t7,q2,ie,h.q.he.2,t5,uk,t0,bone,w4,t6,w0,q1,uv,jetCost,bzero,hg]
    ·linarith only[q3,q2,ie,w8,t7,t5,w7,t1,av,t0,bone,un,w4,t6,w0,q1,jetCost,bzero,hg]
   ·rcases hf with q2|q2
    ·linarith only[w8,q3,ie,t7,t5,w7,q2,t0,uv,bone,w4,t6,w0,j1,t1,jetCost,bzero,hg]
    ·linarith only[w8,q3,ie,t1,t7,t5,w7,av,q2,t0,bone,un,w4,t6,w0,j1,jetCost,bzero,hg]
   ·exfalso;linarith only[q3,q7]
   ·exfalso;linarith only[q3,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q3,q7]
   ·rcases hf with q2|q2
    ·linarith only[w8,q3,t7,t5,w7,ie,q2,t0,uv,bone,w4,t6,w0,j1,t1,jetCost,bzero,hg]
    ·linarith only[w8,q3,ie,t1,t7,t5,w7,av,q2,t0,bone,un,w4,t6,w0,j1,jetCost,bzero,hg]
   ·exfalso;linarith only[q3,q7]
   ·exfalso;linarith only[q3,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q3]
   ·exfalso;linarith only[q1,q3]
   ·rcases hf with q2|q2
    ·linarith only[t0,w8,q2,ie,t7,t5,w7,hg,uv,bone,w4,q1,w0,j1,t1,jetCost,bzero,q7]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[t0,w8,q2,av,ie,t7,t5,w7,t1,hg,q0,un,w4,q1,w0,j1,jetCost,bzero,q7]
     ·linarith only[q0,w8,q2,bone,ie,t7,t5,w7,t1,hg,un,t0,w4,q1,w0,j1,jetCost,av,q7]
   ·linarith only[hw,o9,ie,her,t5,uv,cm,t7,av,bone,w4,t6,w0,q1,um,jetCost,bzero,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q3]
   ·exfalso;linarith only[q1,q3]
   ·exfalso;linarith only[q7,q3]
   ·linarith only[hw,o9,ie,uv,her,t5,bone,cm,av,t7,w4,t6,w0,q1,um,jetCost,bzero,q3]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q3]
   ·exfalso;linarith only[q1,q3]
   ·exfalso;linarith only[q7,q3]
   ·linarith only[hw,o9,ie,uv,her,t5,av,cm,t7,bone,w4,t6,w0,q1,um,jetCost,bzero,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t0:=h.pay.pos;have t1:=h.q.he.1;have t5:=h.q.hc;have t7:=h.q.hi;have t9:=h.q.ha;have w4:=h.cz;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j5|j5
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j5 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q7,q1⟩:=mixCell
    obtain ⟨q2,q5⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t1,w8,t9,q0,t5,w7,ie,t7,t0,av,bone,w4,q2,hX,q1,hg,lmu,bzero,q5]
    ·linarith only[w8,hk,t7,q0,t5,w7,ie,t0,uv,bone,w4,q2,hX,q1,t1,hg,lmu,bzero,q5]
   ·obtain ⟨q7,q1,j1,j9⟩:=mixCell
    obtain ⟨q2,q5,j4,j6⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t1,w8,t9,q0,t5,w7,ie,t7,t0,av,bone,w4,q2,j6,j9,hg,xmu,bzero,wax1]
    ·linarith only[w8,hk,t7,q0,t5,w7,ie,t0,uv,bone,w4,q2,j6,j9,t1,hg,xmu,bzero,wax1]
   ·obtain ⟨q7,q1,j1,j9⟩:=mixCell
    obtain ⟨q2,q5,j4,j6⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t1,w8,t9,q2,t5,w7,ie,t7,t0,av,bone,w4,j6,q0,xmu,j9,hg,lmu,bzero]
    ·linarith only[w8,hk,t7,q2,t5,w7,ie,t0,uv,bone,w4,j6,q0,xmu,j9,t1,hg,lmu,bzero]
   ·obtain ⟨q7,q1,j1⟩:=mixCell
    obtain ⟨q2,q5,j4⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,t1,w8,t9,q0,t5,w7,ie,t7,t0,av,bone,w4,h.q.hr,j4,j1,xmu,hg,lmu,bzero]
    ·have q8:=q0
     have q6:=q0
     rcases splitGap53 h.modT (by decide) (0) with q4|q4
     ·rcases h.vCases with j0|⟨j0,f4,g7,y5,o3,o4⟩
      ·linarith only[hk,h.q.hs,t1,j0,t5,h.q.hr,t7,t0,q4,w4,wax1,j4,j1,wax0,ur,cm,bzero]
      ·have vr:=hv j0
       linarith only[w8,hk,uv,t5,w7,t7,ie,t0,j0,q4,w4,wax1,j4,j1,wax0,rv,cm,bzero]
     ·linarith only[hk,h.q.hs,t1,q4,t7,t5,ie,t0,bone,un,w4,wax1,j4,j1,wax0,rv,cm]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q7|q7
   ·linarith only[hk,t1,w8,t9,q7,t7,w7,ie,cm,t0,av,bone,w4,y2,hX,hL,lmu2,y3,bzero,j5]
   ·linarith only[w8,hk,t7,q7,ie,w7,cm,t0,uv,bone,w4,y2,rv,xmu2,lmu2,ur,y3,bzero,j5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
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
  rcases h.bucket hg with j5|⟨j5,f5⟩|⟨j5,f5⟩|⟨j5,f5⟩
  ·have fresh73:4*(k-r+w)≤2*1024 ∨ 4*(k-r+w)=3*1024 ∧ -3*1024≤yW ∨ 4*1024≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl j5
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one j5) (mainY j5) (mainJ j5)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨q7,q1,j1⟩:=mixCell
    obtain ⟨q2,q5,j4⟩:=jetCell
    linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,h.cz,wax1,h.q.hX,j1,j4,bzero,wax0]
   ·obtain ⟨q7,q1⟩:=mixCell
    obtain ⟨q2,q5⟩:=jetCell
    rcases fresh73 with q0|⟨q0,j2⟩|q0
    ·exfalso;linarith only[q0,wax0]
    ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
     ·rcases step53 r (921) with q6|q6
      ·linarith only[ie,high.eq,q6,h.q.ha,h.so,h.q.hc,h.b0,h.pay.pos,hg,h.q.hv.1,av,q8,h.cz,h.q.hL,h.q.hX,j2,wax0,bzero,q5]
      ·rcases h.uCases with q4|⟨q4,f1,f9,g4,g8⟩
       ·rcases h.vCases with j0|⟨j0,f4,g7,y5,o3,o4⟩
        ·rcases step53 k (563) with j8|j8
         ·linarith only[h.pay.pos,h.q.hv.1,h.so,q4,j8,q6,h.q.hc,h.b0,ie,cm,q8,h.cz,h.q.hL,h.q.hX,j2,wax0,bzero,q5]
         ·linarith only[h.pay.pos,q6,h.q.hi,q8,wax0,h.q.hc,j8,j0,cm,q4,h.cz,h.q.hL,h.q.hX,j2,ie,bzero,q5]
        ·linarith only[j0,h.so,h.pay.pos,q4,h.q.hi,wax0,h.q.hc,h.b0,f4,hg,high.eq,q8,h.cz,h.q.hL,h.q.hX,j2,ie,bzero,q5]
       ·rcases step53 r (923) with j0|j0
        ·linarith only[h.pay.pos,h.so,j0,um,ie,h.q.hc,h.b0,wax0,f9,hg,high.eq,q8,h.cz,h.q.hL,h.q.hX,j2,h.q.hv.1,bzero,q5]
        ·linarith only[cm,j0,uv,f1,h.q.hi,h.q.hc,h.b0,wax0,h.so,h.q.he.1,q8,h.cz,h.q.hL,h.q.hX,j2,h.pay.pos,bzero,q5]
     ·rcases step53 r (921) with q6|q6
      ·linarith only[q8,high.eq,bone,h.q.ha,h.so,h.q.hc,h.b0,h.pay.pos,hg,h.q.hv.1,un,ie,h.cz,h.q.hL,h.q.hX,j2,wax0,q6,q5]
      ·rcases h.vCases with q4|⟨q4,f1,f9,g4,g8,o0⟩
       ·rcases step53 k (563) with j0|j0
        ·linarith only[q8,bone,h.so,un,j0,q6,h.q.hc,h.b0,ie,cm,h.pay.pos,h.cz,h.q.hL,h.q.hX,j2,wax0,h.q.hv.1,q5]
        ·linarith only[q8,q6,h.q.hi,j0,wax0,h.q.hc,un,q4,cm,bone,h.cz,h.q.hL,h.q.hX,j2,ie,h.pay.pos,q5]
       ·exfalso;linarith only[q8,un,g8]
    ·exfalso;linarith only[wax0,q0]
   ·obtain ⟨q7,q1,j1,j9⟩:=mixCell
    obtain ⟨q2,q5,j4,j6⟩:=jetCell
    linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,ie,h.pay.pos,j6,av,bone,un,h.cz,wax1,wax2,j9,hg,bzero,wax0]
   ·obtain ⟨q7,q1,j1⟩:=mixCell
    obtain ⟨q2,q5,j4⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (358) with q8|q8
     ·rcases step53 r (716) with q6|q6
      ·exfalso;linarith only[h.q.hv.1,q6,h.q.hv.2,h.q.ha,high.eq,h.b0,hg,h.so,wax0]
      ·rcases h.vCases with q4|⟨q4,f1,f9,g4,g8,o0⟩
       ·rcases h.uCases with j0|⟨j0,f4,g7,y5,o3⟩
        ·linarith only[q6,high.eq,h.pay.pos,j0,la,h.q.hc,h.b0,q4,q8,hg,av,q0,h.cz,h.q.hL,wax1,j1,j4,bzero,wax0]
        ·exfalso;linarith only[high.eq,h.so,g7,q8,h.b0,h.q.hv.1,h.q.hv.2,hg,h.q.he.2,wax0]
       ·exfalso;linarith only[h.q.he.2,high.eq,f1,q8,g4,hg,wax0]
     ·rcases h.uCases with q6|⟨q6,f2,f6,g2,g3⟩
      ·linarith only[cm,h.q.hc,ie,h.b0,q8,h.pay.pos,h.q.he.1,h.q.hi,h.so,q0,h.cz,h.q.hL,wax1,j1,q6,j4,bzero,wax0]
      ·rcases step53 r (718) with q4|q4
       ·exfalso;linarith only[high.eq,h.so,hg,f6,h.b0,q8,q4,h.q.hv.1,ie,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (359) with j0|j0
        ·linarith only[h.q.hi,h.so,q4,h.q.hc,h.b0,h.pay.pos,cm,uv,f2,q0,h.cz,h.q.hL,wax1,j1,j0,j4,bzero,wax0]
        ·linarith only[j0,f2,h.q.he.1,h.q.hc,h.b0,cm,h.so,h.q.hi,uv,q0,h.cz,h.q.hL,wax1,j1,h.pay.pos,j4,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (358) with q8|q8
     ·rcases step53 r (716) with q6|q6
      ·exfalso;linarith only[q6,h.q.hv.2,h.q.ha,high.eq,h.b0,hg,h.so,h.q.hv.1,wax0]
      ·linarith only[la,high.eq,q6,bone,av,h.q.hc,h.b0,h.q.hv.2,hg,q0,un,h.pay.pos,h.cz,h.q.hL,wax1,j1,j4,q8,wax0]
     ·linarith only[bone,h.q.hc,ie,h.b0,q8,h.pay.pos,un,q0,h.q.he.1,h.q.hi,h.cz,h.q.hL,wax1,j1,h.so,j4,cm,wax0]
   ·obtain ⟨q7,q1,j1,_⟩:=mixCell
    obtain ⟨q2,q5,j4,_⟩:=jetCell
    rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3,g0⟩|⟨q0,j2,j7,j3,g0⟩
    ·linarith only[j2,av,h.q.he.1,high.w2,lm,j5,ie,cm,high.eq,bone,h.q.hi,h.cz,wax1,h.q.hX,j1,j4,h.pay.floor,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (341) with q8|q8
     ·rcases step53 r (682) with q6|q6
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,j2,q6,lm,hg,high.eq,h.q.ha]
      ·rcases h.vCases with q4|⟨q4,f1,f9,g4,g8,o0⟩
       ·rcases step53 p (3358) with j0|j0
        ·exfalso;linarith only[j3,high.eq,h.q.hv.2,h.q.hv.1,j5,j2,h.q.he.2,j0,q8,wax0]
        ·rcases step53 k (853) with j8|j8
         ·linarith only[high.eq,q8,j8,h.q.hv.2,q6,j5,cm,j0,j7,q0,ut,h.cz,wax1,h.q.hX,j1,j4,bzero,wax0]
         ·linarith only[j3,q8,h.q.hi,av,h.q.he.2,hg,h.q.hc,j8,high.eq,q0,un,h.cz,wax1,h.q.hX,j1,j4,bzero,wax0]
       ·exfalso;linarith only[high.eq,q4,f1,high.w2,hg,h.q.hv.2,q8,h.q.he.2]
     ·rcases h.vCases with q6|⟨q6,f2,f6,g2,g3,y6⟩
      ·rcases h.highCash64 high with ⟨q4,f1⟩|q4|⟨q4,f1,f9,g4⟩|⟨q4,f1,f9,g4⟩
       ·exfalso;linarith only[q0,q4]
       ·linarith only[j3,ie,h.q.he.1,h.q.hi,high.eq,j5,cm,q8,q0,ut,h.cz,wax1,h.q.hX,j1,q4,j4,bzero,wax0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
        ·exfalso;linarith only[f1,ay,j0]
        ·rcases step53 p (3389) with j8|j8
         ·linarith only[g4,ie,q6,j8,q8,high.eq,j5,j2,cm,q0,ut,h.cz,wax1,h.q.hX,j1,j4,bzero,wax0]
         ·linarith only[j2,high.eq,q6,h.q.he.1,h.q.hc,f1,j8,h.q.hi,q0,ut,h.cz,wax1,h.q.hX,j1,cm,j4,bzero,wax0]
       ·linarith only[g4,q6,j2,high.eq,cm,j5,h.q.hi,f9,q0,ut,h.cz,wax1,h.q.hX,j1,q8,j4,bzero,wax0]
      ·linarith only[j3,ie,q6,high.eq,j5,h.q.hi,cm,q8,uv,q0,h.cz,wax1,h.q.hX,j1,f2,j4,bzero,wax0]
    ·rcases h.vCases with q8|⟨q8,f0,f8,f3,g6,y4⟩
     ·rcases step53 k (853) with q6|q6
      ·exfalso;linarith only[lm,q8,j5,h.q.he.2,j2,q6,high.eq,wax0]
      ·linarith only[j3,high.eq,j7,cm,h.q.hc,q6,j2,q8,q0,ut,h.cz,wax1,h.q.hX,j1,h.q.hi,j4,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,j7,high.w2,h.q.he.2,q8,f0]
    ·linarith only[j3,h.q.hv.1,h.q.he.1,high.eq,lm,j5,j2,cm,q0,ut,h.cz,wax1,h.q.hX,j1,ie,j4,bzero,wax0]
    ·linarith only[j3,h.q.he.1,cm,j2,high.eq,j5,h.q.hv.1,lm,q0,ut,h.cz,wax1,h.q.hX,j1,ie,j4,bzero,wax0]
   ·rcases se j5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q7,q1⟩:=mixCell
     obtain ⟨q2,q5⟩:=jetCell
     rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3,g0⟩|⟨q0,j2,j7,j3,g0⟩
     ·linarith only[j2,av,h.q.he.1,high.w2,ie,j5,lm,cm,high.eq,bone,h.q.hi,h.cz,h.q.hL,h.q.hX,q1,q5,h.pay.floor,wax0]
     ·linarith only[j3,high.eq,h.q.hi,j2,h.q.he.1,j5,cm,h.q.hv.1,q0,ut,h.cz,h.q.hL,h.q.hX,q1,high.w2,q5,bzero,wax0]
     ·linarith only[j3,h.q.hi,cm,high.w5,high.w2,j5,ie,h.q.he.2,q0,ut,h.cz,h.q.hL,h.q.hX,q1,high.eq,q5,bzero,wax0]
     ·linarith only[j3,h.q.hv.1,h.q.he.1,high.eq,lm,j5,j2,cm,q0,ut,h.cz,h.q.hL,h.q.hX,q1,ie,q5,bzero,wax0]
     ·linarith only[j3,h.q.hv.1,cm,j2,h.q.he.1,j5,high.eq,lm,q0,ut,h.cz,h.q.hL,h.q.hX,q1,ie,q5,bzero,wax0]
    ·obtain ⟨q7,q1⟩:=mixCell
     obtain ⟨q2,q5⟩:=jetCell
     linarith only[ge8,h.pay.floor,lm,bone,h.q.hi,av,h.q.hc,ie,cm,high.w2,h.q.he.1,high.eq,h.cz,h.q.hL,h.q.hX,q1,q5,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,f5,h.q.hi,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,j5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,f5,h.q.he.1,h.q.hi,lm,high.eq,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,j5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,h.q.hi,f5,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,j5]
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
theorem G512Psi73psidx379a0n0R:JRulesB72 .d .psi 512 ⟨4279889914084550028414976,4279889914084550028414976,-8131472760951527726947840,1173013299619163034768860,2892723080856600828705060,-4065736380475763863473920,-618781055201823494767140,0,3631879165400346510547960,8131472760951527726947840,94867431400450510445824,-1136971012827388666968960,-1815939582700173255273980,88436309346890356900007,178315433738815620569195,58168754980725176948830,0⟩ 154695263800455873691785 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t0:=h.pay.pos;have t1:=h.q.he.1;have t2:=h.q.he.2;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have t8:=h.q.hr;have w0:=h.q.hX;have w3:=h.limit;have w4:=h.cz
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
  rcases cost with ⟨q3,q9,f7,g5⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩
  ·have mixZ:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1,j1,j9⟩|⟨q7,q1,j1,j9,y0⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
    ·linarith only[q3,erz,ezr,t5,t7,t0,q2,w4,q9,f7,j9,bzero]
    ·linarith only[q3,erz,ezr,t5,t7,t0,bone,un,w4,q9,f7,j9,q2]
   ·linarith only[q3,erz,ezr,t5,t7,t0,bone,un,q9,f7,y0,bzero,j9]
  ·have mixZ:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩|⟨q7,q1,j1⟩
   ·rcases h.zeros60 with ⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩
    ·linarith only[q5,hz.hw,t3,az,t8,t5,erz,t4,bone,ezr,w4,t6,w0,q1,h.pay.floor,q3]
    ·linarith only[rb,w3,ez,ezr,t4,t5,q5,uv,t7,w4,t6,w0,q1,q2,bzero,q3]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j2⟩|q0|q0|q0
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q5,q0]
     ·linarith only[j6,ezr,t1,erz,t5,hz.hw,j4,q2,un,w4,t6,w0,q1,q0,bzero,q3]
     ·linarith only[q0,erz,t4,t5,hz.hw,t8,t1,q2,ut,w4,t6,w0,q1,w3,bzero,q3]
     ·linarith only[q0,erz,t4,t5,q2,w3,j2,ezr,un,w4,t6,w0,q1,t1,bzero,q3]
     ·linarith only[q0,ut,t3,ezr,j4,t5,erz,t1,q2,w4,t6,w0,q1,t4,bzero,q3]
     ·linarith only[q0,t4,erz,un,t5,t1,t3,ezr,q2,w4,t6,w0,q1,w3,bzero,q3]
     ·linarith only[q0,t4,w3,erz,t5,t1,t3,un,q2,w4,t6,w0,q1,ezr,bzero,q3]
    ·rcases h.vCases with q0|⟨q0,j2,j7,j3,g0,y9⟩
     ·rcases h.zero66 with q8|q8|q8|q8
      ·exfalso;linarith only[q8,q2]
      ·exfalso;linarith only[q5,q8]
      ·rcases h.alignedZero73 q2 q5 with ⟨q6,alignedPay⟩|⟨⟨q6,f2⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
       ·rcases alignedPay with q4|q4
        ·linarith only[j6,t8,t1,erz,t5,ezr,q6,q2,t3,w4,t6,w0,q1,q4,bzero,q3]
        ·linarith only[q4,erz,t1,t8,t5,w3,t3,q2,ut,w4,t6,w0,q1,t4,bzero,q3]
       ·rcases alignedPay with q4|⟨q4,f1⟩
        ·linarith only[j6,f2,t1,t8,t5,ezr,erz,q2,un,w4,t6,w0,q1,q4,bzero,q3]
        ·linarith only[w3,f1,erz,t5,ezr,t4,t1,q2,ut,w4,t6,w0,q1,t8,bzero,q3]
       ·linarith only[j6,q6,erz,t5,ezr,t8,t1,q2,t3,w4,t6,w0,q1,t4,bzero,q3]
       ·rcases alignedPay with q4|q4
        ·linarith only[q6,t8,t1,erz,t5,ezr,j6,q2,un,w4,t6,w0,q1,q4,bzero,q3]
        ·linarith only[q4,erz,t1,t4,t5,ezr,w3,q2,ut,w4,t6,w0,q1,t8,bzero,q3]
       ·rcases alignedPay with q4|q4
        ·linarith only[q6,t8,j6,t1,t5,ezr,erz,q2,un,w4,t6,w0,q1,q4,bzero,q3]
        ·linarith only[q4,erz,w3,t1,t5,ezr,t4,q2,ut,w4,t6,w0,q1,t8,bzero,q3]
      ·linarith only[j6,q8,erz,re,t5,q0,t2,q2,ut,w4,t6,w0,q1,t7,bzero,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[j6,vr,ez,erz,t5,t7,t4,q2,ut,w4,t6,w0,q1,j2,bzero,q3]
    ·linarith only[j6,t4,ezr,erz,t5,j4,q2,ut,w4,t6,w0,q1,t3,bzero,q3]
    ·rcases h.vCases with q0|⟨q0,j2,j7,j3,g0,y9⟩
     ·rcases h.noGPay with q8|⟨q8,f0⟩|q8
      ·exfalso;linarith only[h.so,hz.hw,t1,q8,t4,h.b0,az,t3,q3]
      ·exfalso;linarith only[q8,q2]
      ·rcases h.alignedZero73 q2 q5 with ⟨q6,alignedPay⟩|⟨⟨q6,f2⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
       ·rcases alignedPay with q4|q4
        ·linarith only[j6,q2,t1,ezr,t5,hz.hw,q6,erz,t8,w4,t6,w0,q1,q4,bzero,q3]
        ·linarith only[w3,q4,ez,t3,t5,t1,t8,q2,ut,w4,t6,w0,q1,erz,bzero,q3]
       ·rcases alignedPay with q4|⟨q4,f1⟩
        ·linarith only[f2,erz,q6,t1,t5,t8,ezr,q2,un,w4,t6,w0,q1,q4,bzero,q3]
        ·linarith only[f1,erz,t8,t1,t5,w3,ezr,q2,t3,w4,t6,w0,q1,t4,bzero,q3]
       ·linarith only[j6,q6,t1,t4,t5,erz,t8,q0,q2,ut,w4,t6,w0,q1,bzero,q3]
       ·rcases alignedPay with q4|q4
        ·linarith only[q6,t8,t1,erz,t5,ezr,j6,q2,un,w4,t6,w0,q1,q4,bzero,q3]
        ·linarith only[q4,t8,t1,t4,t5,erz,w3,q0,q2,ut,w4,t6,w0,q1,bzero,q3]
       ·rcases alignedPay with q4|q4
        ·linarith only[q6,t8,j6,t1,t5,ezr,erz,q2,un,w4,t6,w0,q1,q4,bzero,q3]
        ·linarith only[q4,t8,w3,t1,t5,erz,t4,ezr,q2,ut,w4,t6,w0,q1,bzero,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      rcases h.noGPay with q8|⟨q8,f0⟩|q8
      ·exfalso;linarith only[vw,vr,t4,j4,q0,t1,q8,q3]
      ·exfalso;linarith only[q8,q2]
      ·rcases h.zero67 with q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
       ·exfalso;linarith only[q6,q2]
       ·exfalso;linarith only[q6,q5]
       ·linarith only[j6,t7,q0,ezr,t5,vr,q6,un,q2,w4,t6,w0,q1,j2,bzero,q3]
       ·linarith only[j6,f2,t1,ez,t5,vr,t7,uv,q2,w4,t6,w0,q1,j2,bzero,q3]
       ·linarith only[j6,q6,ez,vr,t5,t7,t4,uv,q2,w4,t6,w0,q1,j2,bzero,q3]
       ·linarith only[q6,vr,ez,t4,t5,t7,j6,uv,q2,w4,t6,w0,q1,j2,bzero,q3]
       ·linarith only[q6,j6,ez,t5,t7,t4,j2,uv,q2,w4,t6,w0,q1,vr,bzero,q3]
    ·rcases h.vCases with q0|⟨q0,j2,j7,j3,g0,y9⟩
     ·rcases h.noGPay with q8|⟨q8,f0⟩|q8
      ·exfalso;linarith only[h.so,hz.hw,t1,q8,t4,h.b0,az,t3,q3]
      ·exfalso;linarith only[q8,q2]
      ·rcases h.alignedZero73 q2 q5 with ⟨q6,alignedPay⟩|⟨⟨q6,f2⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
       ·rcases alignedPay with q4|q4
        ·linarith only[j6,q2,t1,ezr,t5,q6,erz,t8,hz.hw,w4,t6,w0,q1,q4,bzero,q3]
        ·linarith only[w3,q4,ez,t3,t5,t1,t8,q2,ut,w4,t6,w0,q1,erz,bzero,q3]
       ·rcases alignedPay with q4|⟨q4,f1⟩
        ·linarith only[j6,f2,t1,t8,t5,ezr,erz,q2,un,w4,t6,w0,q1,q4,bzero,q3]
        ·linarith only[f1,t1,t8,w3,t5,ezr,erz,q2,t3,w4,t6,w0,q1,t4,bzero,q3]
       ·linarith only[j6,q6,q0,t8,t5,erz,t4,q2,ut,w4,t6,w0,q1,t1,bzero,q3]
       ·rcases alignedPay with q4|q4
        ·linarith only[q6,erz,t1,t8,t5,ezr,j6,q2,un,w4,t6,w0,q1,q4,bzero,q3]
        ·linarith only[q4,t4,q0,t8,t5,erz,w3,q2,ut,w4,t6,w0,q1,t1,bzero,q3]
       ·rcases alignedPay with q4|q4
        ·linarith only[q6,t1,j6,t8,t5,ezr,erz,q2,un,w4,t6,w0,q1,q4,bzero,q3]
        ·linarith only[q4,q0,w3,t8,t5,erz,t4,q2,ut,w4,t6,w0,q1,t1,bzero,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[j6,rb,ut,vr,t4,t5,t7,q2,ez,w4,t6,w0,q1,j2,bzero,q3]
   ·linarith only[q1,hz.hw,ezr,t5,erz,t4,um,bone,rb,t6,w0,j1,ez,bzero,q3]
  ·have mixZ:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩
   ·rcases h.zeros60 with ⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩
    ·linarith only[q5,hz.hw,t3,az,t8,t5,erz,t4,bone,ezr,w4,t6,w0,q1,h.pay.floor,q3]
    ·linarith only[rb,w3,ez,ezr,t4,t5,q5,uv,t7,w4,t6,w0,q1,q2,bzero,q3]
    ·linarith only[j6,erz,t1,t4,t5,hz.hw,t8,q2,ut,w4,t6,w0,q1,w3,bzero,q3]
    ·linarith only[j6,ezr,ez,erz,t5,t7,q2,un,t1,w4,t6,w0,q1,w3,bzero,q3]
    ·linarith only[j6,t4,ezr,erz,t5,j4,q2,ut,w4,t6,w0,q1,t3,bzero,q3]
    ·linarith only[j6,rb,ez,ezr,q2,t5,w3,uv,t1,w4,t6,w0,q1,t7,bzero,q3]
    ·linarith only[j6,rb,ez,ezr,t4,t5,w3,un,q2,w4,t6,w0,q1,t7,bzero,q3]
  ·have mixZ:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩
   ·linarith only[rb,hz.hw,ezr,t5,erz,t4,um,bone,w4,t6,w0,q1,ez,bzero,q3]
  ·have mixZ:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·linarith only[ez,kwz,t5,t7,kz,t0,uv,bone,w4,t6,q1,j1,uk,bzero,q3]
   ·linarith only[q1,ez,kwz,t5,t7,kz,t0,uv,bone,t6,w0,j1,uk,bzero,q3]
   ·rcases cashZ with q2|q2|⟨q2,q5,j4⟩|⟨q2,q5⟩|q2
    ·rcases h.vCases with q0|⟨q0,j2,j7,j3,g0,y9⟩
     ·rcases h.fix with q8|⟨q8,f0,f8⟩
      ·rcases splitGap53 h.q.hp (by decide) (127) with q6|q6
       ·exfalso;linarith only[kwz,q6,t3,ez,q7]
       ·rcases splitMultiple53 hb0 (by decide) (-3) with q4|q4
        ·linarith only[t2,q2,ut,t5,t7,h.q.hK,t0,q8,q0,kwz,t6,w0,q1,bzero,q4]
        ·linarith only[q8,q2,q0,t5,h.b0,h.so,t7,t0,ut,q6,t6,w0,q1,t2,bzero,q4]
      ·rcases h.uCases with q6|⟨q6,f2,f6,g2,g3⟩
       ·rcases splitGap53 h.q.hp (by decide) (127) with q4|q4
        ·exfalso;linarith only[kwz,t3,q4,ez,q7]
        ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
         ·exfalso;linarith only[q8,q6,j0]
         ·rcases splitMultiple53 hb0 (by decide) (-3) with j8|j8
          ·linarith only[q0,t2,q2,t5,t7,j0,t0,bone,kwz,t6,w0,q1,h.q.hK,un,j8]
          ·linarith only[j0,un,q2,q0,t5,h.b0,h.so,t7,t0,bone,q4,t6,w0,q1,t2,j8]
       ·rcases h.cash67 with q4|⟨q4,f1⟩
        ·exfalso;linarith only[q8,q4]
        ·rcases splitGap53 h.q.hp (by decide) (127) with j0|j0
         ·exfalso;linarith only[kwz,t3,ez,j0,q7]
         ·linarith only[t2,f1,j0,q2,t7,t5,g3,bone,av,q0,t6,w0,q1,q6,bzero,q7]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      rcases h.neg hz with q8|⟨q8,f0⟩
      ·linarith only[q8,ut,ez,q2,t7,t5,h.b0,h.so,t0,q0,g0,t6,w0,q1,bzero,q7]
      ·rcases splitGap53 h.q.hp (by decide) (128) with q6|q6
       ·exfalso;linarith only[q0,f0,ve,q6,q7]
       ·linarith only[ez,ut,q2,t7,t5,q0,t0,g0,q6,t6,w0,q1,bzero,kz]
    ·linarith only[ez,kwz,t5,t7,kz,t0,uv,bone,w4,t6,w0,q1,uk,bzero,q2]
    ·linarith only[ez,kwz,t5,t7,kz,t0,uv,bone,w4,t6,w0,j4,uk,q7,bzero]
    ·exfalso;linarith only[q2,q7]
    ·exfalso;linarith only[q2,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o9:=h.pay.floor;have t0:=h.pay.pos;have t1:=h.q.he.1;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have w0:=h.q.hX;have w4:=h.cz;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,f7⟩|⟨q3,q9,f7⟩|⟨q3,q9⟩
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·rcases hf with q2|q2
    ·linarith only[t7,q2,ie,h.q.he.2,t5,uk,t0,bone,w4,t6,w0,q1,uv,bzero,hg]
    ·linarith only[q3,q2,ie,w8,t7,t5,w7,t1,av,t0,bone,un,w4,t6,w0,q1,bzero,hg]
   ·rcases hf with q2|q2
    ·linarith only[w8,q3,ie,t7,t5,w7,q2,t0,uv,bone,w4,t6,w0,j1,t1,bzero,hg]
    ·linarith only[w8,q3,ie,t1,t7,t5,w7,av,q2,t0,bone,un,w4,t6,w0,j1,bzero,hg]
   ·exfalso;linarith only[q3,q7]
   ·exfalso;linarith only[q3,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q3,q7]
   ·rcases hf with q2|q2
    ·linarith only[w8,q3,t7,t5,w7,ie,q2,t0,uv,bone,w4,t6,w0,j1,t1,bzero,hg]
    ·linarith only[w8,q3,ie,t1,t7,t5,w7,av,q2,t0,bone,un,w4,t6,w0,j1,bzero,hg]
   ·exfalso;linarith only[q3,q7]
   ·exfalso;linarith only[q3,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q3]
   ·exfalso;linarith only[q1,q3]
   ·rcases hf with q2|q2
    ·linarith only[t0,w8,q2,ie,t7,t5,w7,hg,uv,bone,w4,q1,w0,j1,t1,bzero,q7]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[t0,w8,q2,av,ie,t7,t5,w7,t1,hg,q0,un,w4,q1,w0,j1,bzero,q7]
     ·linarith only[q0,w8,q2,bone,ie,t7,t5,w7,t1,hg,un,t0,w4,q1,w0,j1,av,q7]
   ·linarith only[hw,o9,ie,her,t5,uv,cm,t7,av,bone,w4,t6,w0,q1,um,bzero,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q3]
   ·exfalso;linarith only[q1,q3]
   ·exfalso;linarith only[q7,q3]
   ·linarith only[hw,o9,ie,uv,her,t5,bone,cm,av,t7,w4,t6,w0,q1,um,bzero,q3]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q3]
   ·exfalso;linarith only[q1,q3]
   ·exfalso;linarith only[q7,q3]
   ·linarith only[hw,o9,ie,uv,her,t5,av,cm,t7,bone,w4,t6,w0,q1,um,bzero,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t0:=h.pay.pos;have t1:=h.q.he.1;have t5:=h.q.hc;have t7:=h.q.hi;have t9:=h.q.ha;have w4:=h.cz;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j5|j5
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j5 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q7,q1⟩:=mixCell
    rcases nu with q2|q2
    ·have q0:=q2
     linarith only[hk,t1,w8,t9,q2,t5,w7,ie,t7,t0,av,bone,w4,q7,hX,q1,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with q0|⟨q0,j2⟩
     ·have q8:=q2
      linarith only[w8,hk,t7,q2,t5,w7,ie,t0,uv,bone,w4,q7,hX,q1,lmu,t1,bzero,hg]
     ·have q8:=q2
      exfalso;linarith only[j2,q7,hg]
   ·obtain ⟨q7,q1,j1,j9⟩:=mixCell
    rcases nu with q2|q2
    ·have q0:=q2
     linarith only[hk,t1,w8,t9,q2,t5,w7,ie,t7,t0,av,bone,w4,q7,hg,j9,xmu,bzero,wax1]
    ·rcases nearDiv53 nuq with q0|⟨q0,j2⟩
     ·linarith only[w8,hk,t7,q2,t5,w7,ie,t0,uv,bone,w4,lmu,cm,j9,t1,xmu,bzero,q0]
     ·have q8:=q2
      exfalso;linarith only[j2,q7,hg]
   ·obtain ⟨q7,q1,j1,j9⟩:=mixCell
    rcases nu with q2|q2
    ·have q0:=q2
     linarith only[hk,t1,w8,t9,q7,t5,w7,ie,t7,t0,av,bone,w4,hg,q2,xmu,j9,lmu,bzero]
    ·rcases nearDiv53 nuq with q0|⟨q0,j2⟩
     ·linarith only[w8,hk,t7,q0,t5,w7,ie,t0,uv,bone,w4,cm,q2,xmu,j9,t1,lmu,bzero]
     ·have q8:=q2
      exfalso;linarith only[j2,q7,hg]
   ·obtain ⟨q7,q1,j1⟩:=mixCell
    rcases nu with q2|q2
    ·linarith only[hk,t1,w8,t9,q2,t5,w7,ie,t7,t0,av,bone,w4,h.q.hr,hg,j1,xmu,lmu,bzero]
    ·have q0:=q2
     have q8:=q2
     obtain ⟨q6,f2,f6⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with q4|q4
     ·rcases h.vCases with j0|⟨j0,f4,g7,y5,o3,o4⟩
      ·linarith only[hk,h.q.hs,t1,j0,t5,h.q.hr,t7,t0,q4,w4,wax1,j1,wax0,ur,cm,bzero]
      ·have vr:=hv j0
       linarith only[w8,hk,uv,t5,w7,t7,ie,t0,j0,q4,w4,wax1,j1,wax0,rv,cm,bzero]
     ·linarith only[hk,h.q.hs,t1,q4,t7,t5,un,ie,t0,bone,w4,wax1,j1,wax0,rv,cm]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q7|q7
   ·linarith only[hk,t1,w8,t9,q7,t7,w7,ie,cm,t0,av,bone,w4,y2,hX,hL,lmu2,bzero,j5]
   ·linarith only[w8,hk,t7,q7,ie,w7,cm,t0,uv,bone,w4,y2,rv,xmu2,lmu2,ur,bzero,j5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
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
  rcases h.bucket hg with j5|⟨j5,f5⟩|⟨j5,f5⟩|⟨j5,f5⟩
  ·have fresh73:4*(k-r+w)≤2*512 ∨ 4*(k-r+w)=3*512 ∧ -3*512≤yW ∨ 4*512≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl j5
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one j5) (mainY j5) (mainJ j5)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨q7,q1,j1⟩:=mixCell
    linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,h.cz,wax1,h.q.hX,j1,bzero,wax0]
   ·obtain ⟨q7,q1⟩:=mixCell
    rcases fresh73 with q2|⟨q2,q5⟩|q2
    ·exfalso;linarith only[q2,wax0]
    ·obtain ⟨q0,j2⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with q8|q8
     ·rcases splitGap53 h.q.hp (by decide) (230) with q6|q6
      ·rcases step53 r (460) with q4|q4
       ·exfalso;linarith only[h.so,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,q4,h.b0,hg,wax0]
       ·linarith only[q6,h.pay.pos,q8,av,h.q.hv.2,h.q.hc,h.b0,wax0,la,hg,high.eq,h.so,h.cz,h.q.hL,h.q.hX,q5,q4,bzero]
      ·rcases h.uCases with q4|⟨q4,f1,f9,g4,g8⟩
       ·linarith only[q6,q4,h.so,h.q.hi,cm,h.q.hc,h.b0,wax0,h.pay.pos,h.q.he.1,q8,h.cz,h.q.hL,h.q.hX,q5,ie,bzero]
       ·rcases step53 r (462) with j0|j0
        ·exfalso;linarith only[j0,h.so,high.eq,q6,f9,h.q.hv.1,h.b0,wax0,hg,ie]
        ·rcases splitGap53 h.q.hp (by decide) (231) with j8|j8
         ·linarith only[cm,uv,f1,j0,h.pay.pos,h.q.hc,h.b0,wax0,h.so,h.q.hi,q8,h.cz,h.q.hL,h.q.hX,q5,j8,bzero]
         ·linarith only[h.q.he.1,j8,cm,f1,h.q.hi,h.q.hc,h.b0,wax0,uv,h.so,q8,h.cz,h.q.hL,h.q.hX,q5,h.pay.pos,bzero]
     ·rcases splitGap53 h.q.hp (by decide) (230) with q6|q6
      ·rcases step53 r (460) with q4|q4
       ·exfalso;linarith only[high.eq,h.q.hv.2,h.q.ha,q4,h.b0,hg,h.so,wax0,h.q.hv.1]
       ·linarith only[q8,h.pay.pos,un,bone,h.q.hv.2,h.q.hc,h.b0,wax0,la,hg,high.eq,q6,h.cz,h.q.hL,h.q.hX,q5,q4,av]
      ·linarith only[q8,un,h.q.hi,bone,h.q.hc,h.b0,wax0,h.pay.pos,h.q.he.1,q6,h.cz,h.q.hL,h.q.hX,q5,h.so,ie,cm]
    ·exfalso;linarith only[wax0,q2]
   ·obtain ⟨q7,q1,j1,j9⟩:=mixCell
    linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,ie,h.pay.pos,hg,av,bone,un,h.cz,wax1,wax2,j9,bzero,wax0]
   ·obtain ⟨q7,q1,j1⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q2|q2
    ·rcases step53 r (358) with q0|q0
     ·rcases splitGap53 h.q.hp (by decide) (178) with q8|q8
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,q8,wax0]
      ·exfalso;linarith only[h.q.hv.1,high.eq,q8,hg,h.q.ha,h.so,q0,ie,h.b0,wax0]
     ·rcases h.uCases with q8|⟨q8,f0,f8,f3,g6⟩
      ·rcases h.vCases with q6|⟨q6,f2,f6,g2,g3,y6⟩
       ·rcases splitGap53 h.q.hp (by decide) (179) with q4|q4
        ·linarith only[h.q.hi,h.pay.pos,q8,cm,h.q.hc,h.b0,q6,q4,q0,h.so,q2,h.cz,h.q.hL,wax1,j1,bzero,wax0]
        ·rcases step53 k (333) with j0|j0
         ·linarith only[j0,cm,q8,h.pay.pos,h.q.hc,h.b0,q4,h.so,ie,q2,h.cz,h.q.hL,wax1,j1,h.q.hv.1,bzero,wax0]
         ·linarith only[cm,q4,h.pay.pos,h.q.hi,h.q.hc,q6,h.q.he.1,q8,q2,h.cz,h.q.hL,wax1,j1,j0,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (179) with q4|q4
        ·exfalso;linarith only[h.q.he.2,high.eq,f2,q4,g2,hg,wax0]
        ·linarith only[high.eq,h.pay.floor,uv,q4,h.q.hi,j5,q6,ie,cm,q2,h.cz,h.q.hL,wax1,j1,f2,bzero,wax0]
      ·rcases step53 k (333) with q6|q6
       ·rcases step53 e (0) with q4|q4
        ·exfalso;linarith only[high.eq,q4,h.q.hv.1,q6,h.so,h.b0,f8,ie,hg,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (179) with j0|j0
         ·exfalso;linarith only[high.eq,h.q.he.2,h.b0,j0,h.q.hv.1,h.so,f8,h.q.hv.2,hg,wax0]
         ·linarith only[q6,cm,h.q.hv.1,q4,h.q.hc,h.so,h.b0,j0,uv,h.pay.pos,q2,h.cz,h.q.hL,wax1,j1,bzero,wax0]
       ·rcases h.fix with q4|⟨q4,f1,f9⟩
        ·exfalso;linarith only[f0,q4]
        ·rcases step53 r (360) with j0|j0
         ·exfalso;linarith only[f8,j0,high.eq,q6,hg,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (180) with j8|j8
          ·linarith only[f9,j0,q6,high.eq,h.q.hi,cm,h.q.hc,j8,f1,uv,wax0,h.cz,h.q.hL,wax1,j1,bone,q2]
          ·linarith only[f9,h.q.hi,high.eq,j8,ie,h.q.hc,h.q.he.1,cm,uv,bone,h.cz,h.q.hL,wax1,j1,q6,q2,wax0]
    ·rcases step53 r (358) with q0|q0
     ·rcases splitGap53 h.q.hp (by decide) (178) with q8|q8
      ·exfalso;linarith only[h.q.hv.2,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,q8,h.q.hv.1,wax0]
      ·exfalso;linarith only[h.q.hv.1,high.eq,q8,hg,h.q.ha,q0,ie,h.b0,h.so,wax0]
     ·rcases h.vCases with q8|⟨q8,f0,f8,f3,g6,y4⟩
      ·rcases splitGap53 h.q.hp (by decide) (179) with q6|q6
       ·linarith only[h.q.hi,h.pay.pos,h.so,bone,h.q.hc,h.b0,q8,q6,q2,un,q0,h.cz,h.q.hL,wax1,j1,cm,wax0]
       ·rcases step53 k (333) with q4|q4
        ·linarith only[q4,bone,un,h.pay.pos,h.q.hc,h.b0,q6,h.so,q2,ie,h.cz,h.q.hL,wax1,j1,h.q.hv.1,cm,wax0]
        ·linarith only[cm,q6,un,h.pay.pos,h.q.hi,h.q.hc,q8,bone,q2,h.q.he.1,h.cz,h.q.hL,wax1,j1,q4,wax0]
      ·exfalso;linarith only[q2,un,g6]
   ·obtain ⟨q7,q1,j1,_⟩:=mixCell
    rcases h.mains60 high with ⟨q2,q5⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6,g1⟩|⟨q2,q5,j4,j6,g1⟩
    ·linarith only[q5,av,h.q.he.1,high.w2,lm,j5,ie,cm,high.eq,bone,h.q.hi,h.cz,wax1,h.q.hX,j1,h.pay.floor,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (170) with q0|q0
     ·linarith only[j6,av,h.q.hv.2,q5,lm,h.q.hc,hg,h.q.he.2,q2,un,h.cz,wax1,h.q.hX,j1,q0,bzero,wax0]
     ·rcases h.vCases with q8|⟨q8,f0,f8,f3,g6,y4⟩
      ·rcases step53 p (1679) with q6|q6
       ·linarith only[j6,ie,q8,q6,high.eq,j5,q5,cm,q2,ut,h.cz,wax1,h.q.hX,j1,q0,bzero,wax0]
       ·linarith only[high.eq,h.q.he.1,q8,q0,h.q.hc,cm,q6,h.q.hi,q2,ut,h.cz,wax1,h.q.hX,j1,q5,bzero,wax0]
      ·linarith only[j6,h.q.hi,high.w2,q8,high.eq,j5,ie,cm,uv,q2,h.cz,wax1,h.q.hX,j1,f0,bzero,wax0]
    ·rcases h.vCases with q0|⟨q0,j2,j7,j3,g0,y9⟩
     ·linarith only[j6,cm,h.q.ha,lm,j5,h.q.hi,q5,q0,q2,ut,h.cz,wax1,h.q.hX,j1,high.eq,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,j4,high.w2,h.q.he.2,q0,j2]
    ·linarith only[j6,h.q.hi,h.q.he.1,high.eq,lm,j5,q5,cm,q2,ut,h.cz,wax1,h.q.hX,j1,ie,bzero,wax0]
    ·linarith only[j6,h.q.he.1,cm,q5,high.eq,j5,h.q.hi,lm,q2,ut,h.cz,wax1,h.q.hX,j1,ie,bzero,wax0]
   ·rcases se j5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q7,q1⟩:=mixCell
     rcases h.mains60 high with ⟨q2,q5⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6,g1⟩|⟨q2,q5,j4,j6,g1⟩
     ·linarith only[q5,av,h.q.he.1,high.w2,ie,j5,lm,cm,high.eq,bone,h.q.hi,h.cz,h.q.hL,h.q.hX,q1,h.pay.floor,wax0]
     ·linarith only[j6,high.eq,h.q.hi,q5,h.q.he.1,j5,cm,ie,q2,ut,h.cz,h.q.hL,h.q.hX,q1,high.w2,bzero,wax0]
     ·linarith only[j6,h.q.hi,cm,high.w5,high.w2,j5,ie,h.q.he.2,q2,ut,h.cz,h.q.hL,h.q.hX,q1,high.eq,bzero,wax0]
     ·linarith only[j6,h.q.hi,h.q.he.1,high.eq,lm,j5,q5,cm,q2,ut,h.cz,h.q.hL,h.q.hX,q1,ie,bzero,wax0]
     ·linarith only[j6,h.q.hi,cm,q5,h.q.he.1,j5,high.eq,lm,q2,ut,h.cz,h.q.hL,h.q.hX,q1,ie,bzero,wax0]
    ·obtain ⟨q7,q1⟩:=mixCell
     linarith only[ge8,h.pay.floor,lm,bone,h.q.hi,av,h.q.hc,ie,cm,high.w2,h.q.he.1,high.eq,h.cz,h.q.hL,h.q.hX,q1,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,f5,h.q.hi,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,bzero,j5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,f5,h.q.he.1,h.q.hi,lm,high.eq,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,bzero,j5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,h.q.hi,f5,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,bzero,j5]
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
theorem G64Psi73psidx324a0n0sb:JRulesB72 .d .psi 64 ⟨14210304514094272,14210304514094272,-26900121659765760,3679290976020772,9770769853862108,-13450060829882880,-2550133327802076,0,587182646959143,20670697355942912,312696972289536,-3610318263030016,-5570197364169601,124203848546260,520028178567196,0,37235037978033⟩ 525828218016420 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o9:=h.pay.floor;have t0:=h.pay.pos;have t1:=h.q.he.1;have t2:=h.q.he.2;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have t8:=h.q.hr;have w3:=h.limit;have w4:=h.cz;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 64≤z ∨ 4*(k-r+w)≤ -3*64 ∨ (4*(k-r+w)= -2*64 ∧ 4*64≤yJ ∧ -4*64≤yW) ∨ (4*(k-r+w)= -64 ∧ 2*64≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q9,f7,g5⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩
  ·have mixZ:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1,j1,j9⟩|⟨q7,q1,j1,j9,y0⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
    ·linarith only[q3,erz,ezr,t5,t7,t0,q2,w4,q9,g5,j9,bzero]
    ·linarith only[q3,erz,ezr,t5,t7,t0,bone,un,w4,q9,g5,j9,q2]
   ·linarith only[q3,erz,ezr,t5,t7,t0,bone,un,q9,g5,y0,bzero,j9]
  ·have mixZ:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩|⟨q7,q1,j1⟩
   ·rcases h.noGPay with q2|⟨q2,q5⟩|q2
    ·linarith only[t3,ez,az,hz.hw,t5,q2,t4,t0,um,bone,w4,t6,q9,q1,bzero,q3]
    ·linarith only[q5,hz.hw,t3,az,t8,t5,erz,t4,bone,ezr,w4,t6,q9,q1,o9,q3]
    ·rcases h.fix with q0|⟨q0,j2,j7⟩
     ·rcases h.zeros60 with ⟨q8,f0⟩|⟨q8,f0⟩|⟨q8,f0,f8,f3⟩|⟨q8,f0,f8,f3⟩|⟨q8,f0,f8,f3⟩|⟨q8,f0,f8,f3⟩|⟨q8,f0,f8,f3⟩
      ·exfalso;linarith only[q8,q0]
      ·linarith only[q2,w3,ez,ezr,t4,t5,f0,un,q0,w4,t6,q9,q1,t7,bzero,q3]
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
       ·exfalso;linarith only[q6,q0]
       ·exfalso;linarith only[q6,f0]
       ·linarith only[f3,ezr,t1,erz,t5,hz.hw,f8,q0,un,w4,t6,q9,q1,q6,bzero,q3]
       ·linarith only[q6,erz,t4,t5,hz.hw,t8,t1,q0,ut,w4,t6,q9,q1,w3,bzero,q3]
       ·linarith only[q6,erz,t4,t5,un,w3,f2,ezr,q0,w4,t6,q9,q1,t1,bzero,q3]
       ·linarith only[q6,ut,t3,ezr,f8,t5,erz,t1,q0,w4,t6,q9,q1,t4,bzero,q3]
       ·linarith only[q6,t4,un,t5,t1,t3,erz,ezr,q0,w4,t6,q9,q1,w3,bzero,q3]
       ·linarith only[q6,t4,w3,erz,t5,t1,t3,un,q0,w4,t6,q9,q1,ezr,bzero,q3]
      ·rcases h.vCases with q6|⟨q6,f2,f6,g2,g3,y6⟩
       ·rcases h.zero66 with q4|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[f0,q4]
        ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f4⟩|j0|j0|j0
         ·exfalso;linarith only[j0,q0]
         ·exfalso;linarith only[f0,j0]
         ·rcases h.zero67 with j8|j8|j8|⟨j8,g9⟩|j8|j8|j8
          ·exfalso;linarith only[j8,q0]
          ·exfalso;linarith only[j8,f0]
          ·linarith only[f3,t8,t1,erz,t5,ezr,j8,q0,t3,w4,t6,q9,q1,j0,bzero,q3]
          ·linarith only[f3,g9,t1,t8,t5,ezr,erz,q0,un,w4,t6,q9,q1,j0,bzero,q3]
          ·linarith only[f3,j8,t1,t8,t5,ezr,erz,q0,un,w4,t6,q9,q1,j0,bzero,q3]
          ·linarith only[j8,t8,t1,erz,t5,ezr,f3,q0,un,w4,t6,q9,q1,j0,bzero,q3]
          ·linarith only[j8,t8,f3,t1,t5,ezr,erz,q0,un,w4,t6,q9,q1,j0,bzero,q3]
         ·linarith only[j0,t3,t8,t1,t5,erz,w3,q0,ut,w4,t6,q9,q1,t4,bzero,q3]
         ·linarith only[w3,f4,t8,t4,t5,ezr,erz,q0,ut,w4,t6,q9,q1,t1,bzero,q3]
         ·linarith only[j0,t1,f3,t5,ezr,t8,erz,q0,t3,w4,t6,q9,q1,t4,bzero,q3]
         ·linarith only[j0,erz,t4,t5,ezr,w3,t1,q0,ut,w4,t6,q9,q1,t8,bzero,q3]
         ·linarith only[j0,t1,w3,erz,t5,ezr,t4,q0,ut,w4,t6,q9,q1,t8,bzero,q3]
        ·linarith only[f3,q4,t2,erz,t5,q6,t7,q0,ut,w4,t6,q9,q1,re,bzero,q3]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        linarith only[f3,vr,ez,erz,t5,t7,t4,uv,q0,w4,t6,q9,q1,f2,bzero,q3]
      ·linarith only[f3,t4,ezr,erz,t5,f8,q0,ut,w4,t6,q9,q1,t3,bzero,q3]
      ·rcases h.vCases with q6|⟨q6,f2,f6,g2,g3,y6⟩
       ·rcases h.neg hz with q4|⟨q4,f1⟩
        ·rcases h.alignedZero73 q8 f0 with ⟨j0,alignedPay⟩|⟨⟨j0,f4⟩,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩
         ·rcases alignedPay with j8|j8
          ·linarith only[f3,ezr,ut,t1,t5,j0,t8,q0,erz,w4,t6,q9,q1,j8,bzero,q3]
          ·linarith only[w3,j8,t3,ez,t5,t1,t8,q0,ut,w4,t6,q9,q1,erz,bzero,q3]
         ·rcases alignedPay with j8|⟨j8,g9⟩
          ·linarith only[f4,t8,j0,t1,t5,ezr,erz,q0,un,w4,t6,q9,q1,j8,bzero,q3]
          ·linarith only[g9,w3,t8,t1,t5,ezr,erz,q0,t3,w4,t6,q9,q1,t4,bzero,q3]
         ·linarith only[f3,j0,t1,q6,t5,erz,t8,q0,ut,w4,t6,q9,q1,t4,bzero,q3]
         ·rcases alignedPay with j8|j8
          ·linarith only[j0,t8,t1,erz,t5,ezr,f3,q0,un,w4,t6,q9,q1,j8,bzero,q3]
          ·linarith only[j8,q6,t1,t4,t5,erz,w3,q0,ut,w4,t6,q9,q1,t8,bzero,q3]
         ·rcases alignedPay with j8|j8
          ·linarith only[j0,t8,t1,erz,t5,ezr,f3,q0,un,w4,t6,q9,q1,j8,bzero,q3]
          ·linarith only[j8,ezr,t1,t4,t5,erz,w3,q0,ut,w4,t6,q9,q1,t8,bzero,q3]
        ·rcases h.zero67 with j0|j0|j0|⟨j0,f4⟩|j0|j0|j0
         ·exfalso;linarith only[q0,j0]
         ·exfalso;linarith only[j0,f0]
         ·linarith only[w3,q0,t7,re,ut,t5,q6,j0,t8,q4,w4,t6,q9,q1,bzero,q3]
         ·linarith only[re,f4,t1,w3,t5,q4,t7,q6,q0,ut,w4,t6,q9,q1,bzero,q3]
         ·linarith only[re,j0,t1,q4,t5,av,t7,q6,q0,un,w4,t6,q9,q1,bzero,q3]
         ·linarith only[j0,t1,t7,q4,t5,w3,re,q6,q0,ut,w4,t6,q9,q1,bzero,q3]
         ·linarith only[j0,t1,t7,q4,t5,w3,re,q6,q0,ut,w4,t6,q9,q1,bzero,q3]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        linarith only[f3,q2,ez,t4,t5,t7,vr,uv,q0,w4,t6,q9,q1,f2,bzero,q3]
      ·rcases h.vCases with q6|⟨q6,f2,f6,g2,g3,y6⟩
       ·rcases h.alignedZero73 q8 f0 with ⟨q4,alignedPay⟩|⟨⟨q4,f1⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
        ·rcases alignedPay with j0|j0
         ·linarith only[f3,erz,ut,t8,t5,q4,ezr,q0,t1,w4,t6,q9,q1,j0,bzero,q3]
         ·linarith only[w3,j0,t3,ez,t5,t1,t8,q0,ut,w4,t6,q9,q1,erz,bzero,q3]
        ·rcases alignedPay with j0|⟨j0,f4⟩
         ·linarith only[f3,f1,t8,t1,t5,ezr,erz,q0,un,w4,t6,q9,q1,j0,bzero,q3]
         ·linarith only[f4,w3,t8,t1,t5,ezr,erz,q0,t3,w4,t6,q9,q1,t4,bzero,q3]
        ·linarith only[f3,q4,t1,ezr,t5,erz,t4,q0,ut,w4,t6,q9,q1,t8,bzero,q3]
        ·rcases alignedPay with j0|j0
         ·linarith only[q4,erz,t1,t8,t5,ezr,f3,q0,un,w4,t6,q9,q1,j0,bzero,q3]
         ·linarith only[j0,t4,t1,q6,t5,erz,w3,q0,ut,w4,t6,q9,q1,t8,bzero,q3]
        ·rcases alignedPay with j0|j0
         ·linarith only[q4,erz,t1,t8,t5,ezr,f3,q0,un,w4,t6,q9,q1,j0,bzero,q3]
         ·linarith only[j0,t4,t8,ezr,t5,erz,w3,q0,ut,w4,t6,q9,q1,t1,bzero,q3]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        linarith only[f3,q2,ez,t4,t5,t7,vr,uv,q0,w4,t6,q9,q1,f2,bzero,q3]
     ·linarith only[j7,hz.hw,t3,az,t8,t5,erz,t4,bone,w4,t6,q9,q1,ezr,q2,q3]
   ·linarith only[q1,hz.hw,ez,az,o9,t5,erz,t4,ezr,bone,rb,t6,q9,j1,bzero,q3]
  ·have mixZ:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩
   ·rcases h.noGPay with q2|⟨q2,q5⟩|q2
    ·exfalso;linarith only[hz.hw,t1,az,q2,w7,t3,t4,w8,q3]
    ·linarith only[q5,hz.hw,t3,az,t8,t5,erz,t4,bone,ezr,w4,t6,q9,q1,o9,q3]
    ·rcases h.zeros60 with ⟨q0,j2⟩|⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩
     ·linarith only[j2,hz.hw,t3,az,t8,t5,erz,t4,bone,w4,t6,q9,q1,ezr,q2,q3]
     ·linarith only[q2,w3,ez,ezr,t4,t5,j2,un,q0,w4,t6,q9,q1,t7,bzero,q3]
     ·linarith only[j3,erz,t1,t4,t5,hz.hw,w3,q0,ut,w4,t6,q9,q1,t8,bzero,q3]
     ·linarith only[j3,ezr,ez,erz,t5,t7,t4,un,q0,w4,t6,q9,q1,w3,bzero,q3]
     ·linarith only[j3,t4,ezr,erz,t5,j7,q0,ut,w4,t6,q9,q1,t3,bzero,q3]
     ·linarith only[j3,q2,ez,t7,t5,ezr,t4,un,q0,w4,t6,q9,q1,w3,bzero,q3]
     ·linarith only[j3,q2,ez,t7,t5,ezr,t4,un,q0,w4,t6,q9,q1,w3,bzero,q3]
  ·have mixZ:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩
   ·linarith only[rb,hz.hw,ez,ezr,t5,erz,t4,um,bone,w4,t6,q9,q1,bzero,q3]
  ·have mixZ:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·linarith only[ez,kwz,t5,t7,kz,t0,uv,bone,w4,t6,q9,j1,uk,bzero,q3]
   ·linarith only[q1,ez,kwz,t5,t7,kz,t0,uv,bone,t6,q9,j1,uk,bzero,q3]
   ·rcases cashZ with q2|q2|⟨q2,q5,j4⟩|⟨q2,q5⟩|q2
    ·rcases h.vCases with q0|⟨q0,j2,j7,j3,g0,y9⟩
     ·rcases h.fix with q8|⟨q8,f0,f8⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with q6|q6
       ·exfalso;linarith only[kwz,q6,t3,ez,q7]
       ·rcases splitMultiple53 hb0 (by decide) (-3) with q4|q4
        ·linarith only[t2,q2,ut,t5,t7,h.q.hK,t0,q8,q0,kwz,t6,q9,q1,bzero,q4]
        ·rcases h.zeros60 with ⟨j0,f4⟩|⟨j0,f4⟩|⟨j0,f4,g7,y5⟩|⟨j0,f4,g7,y5⟩|⟨j0,f4,g7,y5⟩|⟨j0,f4,g7,y5⟩|⟨j0,f4,g7,y5⟩
         ·exfalso;linarith only[j0,q8]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j8|j8
          ·linarith only[q8,ay,q2,q0,t5,w7,w8,t7,t0,f4,ut,q6,t6,q9,q1,j8,bzero,q4]
          ·rcases step53 k (0) with y1|y1
           ·linarith only[w8,y1,q2,q0,t5,w7,q6,ez,t0,q8,ut,t6,q9,q1,bzero,q4]
           ·linarith only[q0,ez,q2,t7,t5,y1,t0,q8,ut,q6,t6,q9,q1,bzero]
         ·linarith only[ez,t7,w8,q2,t5,w7,g7,o9,q0,q8,ut,f4,t6,q9,q1,bzero,q7]
         ·linarith only[y5,ez,w8,q2,t5,w7,g7,t2,q8,ut,f4,t6,q9,q1,q0,bzero,q7]
         ·linarith only[ez,t7,w8,q2,t5,w7,g7,o9,q0,q8,ut,f4,t6,q9,q1,bzero,q7]
         ·linarith only[t2,q0,w8,q2,t5,w7,y5,g7,q8,ut,f4,t6,q9,q1,ez,bzero,q7]
         ·linarith only[t2,t7,w8,q2,t5,w7,y5,g7,q8,ut,f4,t6,q9,q1,ez,bzero,q7]
      ·rcases h.uCases with q6|⟨q6,f2,f6,g2,g3⟩
       ·rcases splitGap53 h.q.hp (by decide) (15) with q4|q4
        ·exfalso;linarith only[kwz,t3,q4,ez,q7]
        ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
         ·exfalso;linarith only[q8,q6,j0]
         ·rcases splitMultiple53 hb0 (by decide) (-3) with j8|j8
          ·linarith only[q0,t2,q2,t5,t7,j0,t0,bone,kwz,t6,q9,q1,h.q.hK,un,j8]
          ·linarith only[j0,un,q2,q0,t5,w7,w8,t7,t0,bone,q4,t6,q9,q1,t2,j8]
       ·rcases h.cash67 with q4|⟨q4,f1⟩
        ·exfalso;linarith only[q8,q4]
        ·rcases splitGap53 h.q.hp (by decide) (15) with j0|j0
         ·exfalso;linarith only[kwz,t3,ez,j0,q7]
         ·linarith only[t2,f1,j0,q2,t7,t5,g3,bone,av,q0,t6,q9,q1,q6,bzero,q7]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      rcases h.neg hz with q8|⟨q8,f0⟩
      ·linarith only[q8,ut,ez,q2,t7,t5,w7,w8,t0,q0,g0,t6,q9,q1,bzero,q7]
      ·rcases splitGap53 h.q.hp (by decide) (16) with q6|q6
       ·exfalso;linarith only[q0,f0,ve,q6,q7]
       ·linarith only[ez,ut,q2,t7,t5,q0,t0,g0,q6,t6,q9,q1,bzero,kz]
    ·linarith only[ez,kwz,t5,t7,kz,t0,uv,bone,w4,t6,q9,q1,uk,bzero,q2]
    ·linarith only[ez,kwz,t5,t7,kz,t0,uv,bone,w4,t6,q9,j4,uk,q7,bzero]
    ·exfalso;linarith only[q2,q7]
    ·exfalso;linarith only[q2,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o9:=h.pay.floor;have t0:=h.pay.pos;have t1:=h.q.he.1;have t2:=h.q.he.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have w4:=h.cz;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,f7⟩|⟨q3,q9,f7⟩|⟨q3,q9⟩
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·rcases hf with q2|q2
    ·linarith only[t7,q2,ie,h.q.hK,t5,t2,t0,bone,w4,t6,q9,q1,uv,bzero,hg]
    ·linarith only[q3,q2,ie,w8,t7,t5,w7,t1,av,t0,bone,un,w4,t6,q9,q1,bzero,hg]
   ·rcases hf with q2|q2
    ·linarith only[w8,q3,ie,t7,h.q.hv.2,t5,w7,q2,t0,uv,bone,w4,t6,q9,j1,bzero,hg]
    ·linarith only[w8,q3,ie,t1,t7,t5,w7,av,q2,t0,bone,un,w4,t6,q9,j1,bzero,hg]
   ·exfalso;linarith only[q3,q7]
   ·exfalso;linarith only[q3,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q3,q7]
   ·rcases hf with q2|q2
    ·linarith only[w8,q3,h.q.hv.2,t7,t5,w7,ie,q2,t0,uv,bone,w4,t6,q9,j1,bzero,hg]
    ·linarith only[w8,q3,ie,t1,t7,t5,w7,av,q2,t0,bone,un,w4,t6,q9,j1,bzero,hg]
   ·exfalso;linarith only[q3,q7]
   ·exfalso;linarith only[q3,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q3]
   ·exfalso;linarith only[q1,q3]
   ·rcases hf with q2|q2
    ·linarith only[t0,w8,q2,ie,t7,t5,w7,hg,h.q.hv.2,uv,bone,w4,q1,f7,j1,bzero,q7]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[t0,w8,q2,ie,t1,t7,t5,w7,av,hg,q0,un,w4,q1,f7,j1,bzero,q7]
     ·linarith only[q0,w8,q2,ie,t1,t7,t5,w7,bone,hg,un,t0,w4,q1,f7,j1,av,q7]
   ·linarith only[hw,o9,ie,t2,her,gr,av,cm,t7,uv,bone,w4,t6,f7,q1,bzero,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q3]
   ·exfalso;linarith only[q1,q3]
   ·exfalso;linarith only[q7,q3]
   ·linarith only[hw,o9,ie,av,t2,her,gr,bone,cm,uv,t7,w4,t6,f7,q1,bzero,q3]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q3]
   ·exfalso;linarith only[q1,q3]
   ·exfalso;linarith only[q7,q3]
   ·linarith only[hw,o9,ie,av,t2,her,gr,uv,cm,t7,bone,w4,t6,q9,q1,bzero,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t0:=h.pay.pos;have t1:=h.q.he.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t7:=h.q.hi;have w4:=h.cz;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j5|j5
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j5 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q7,q1⟩:=mixCell
    rcases nu with q2|q2
    ·have q0:=q2
     linarith only[hk,t1,w8,t7,q2,t5,w7,ie,av,t0,bone,un,w4,q7,wax1,q1,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with q0|⟨q0,j2⟩
     ·have q8:=q2
      linarith only[w8,hk,t4,t7,q2,t5,w7,ie,t0,uv,bone,w4,q7,wax1,q1,lmu,bzero,hg]
     ·have q8:=q2
      linarith only[w8,q0,t4,t7,hk,t5,w7,t0,uv,bone,w4,ie,wax1,q1,q7,q8,bzero,hg]
   ·obtain ⟨q7,q1,j1,j9⟩:=mixCell
    rcases nu with q2|q2
    ·have q0:=q2
     linarith only[hk,t1,w8,t7,t5,w7,ie,av,t0,bone,un,w4,wax3,q7,hg,j9,q0,bzero,wax1]
    ·rcases nearDiv53 nuq with q0|⟨q0,j2⟩
     ·have q8:=q2
      linarith only[w8,hk,t4,t7,t5,w7,ie,t0,uv,bone,w4,wax3,q7,hg,j9,q8,bzero,wax1]
     ·have q8:=q2
      linarith only[w8,t4,t7,hk,t5,w7,ie,t0,uv,bone,w4,wax3,q7,hg,j9,q0,q8,bzero]
   ·obtain ⟨q7,q1,j1,j9⟩:=mixCell
    rcases nu with q2|q2
    ·have q0:=q2
     linarith only[hk,t1,w8,t7,q7,t5,w7,ie,av,t0,bone,un,w4,hg,q2,j9,lmu,bzero,wax3]
    ·rcases nearDiv53 nuq with q0|⟨q0,j2⟩
     ·linarith only[w8,hk,t4,t7,q0,j5,w7,ie,t0,uv,bone,w4,cm,q2,j9,lmu,bzero,wax3]
     ·have q8:=q2
      linarith only[w8,t4,t7,q7,t5,w7,ie,t0,uv,bone,w4,hg,hk,j9,q0,q8,bzero,wax3]
   ·obtain ⟨q7,q1,j1⟩:=mixCell
    rcases nu with q2|q2
    ·linarith only[hk,re,w8,t7,q2,j5,w7,ie,av,t0,bone,ue,w4,rv,cm,j1,lmu,bzero,wax2]
    ·have q0:=q2
     have q8:=q2
     obtain ⟨q6,f2,f6⟩:=jetCell
     rcases h.vCases with q4|⟨q4,f1,f9,g4,g8,o0⟩
     ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
      ·linarith only[hk,h.q.hs,t1,q4,j5,h.q.hr,t7,t0,j0,w4,j1,wax0,ur,cm,bzero,wax2]
      ·linarith only[hk,h.q.hs,t1,j0,q4,j5,t7,t0,bone,un,w4,j1,wax0,h.q.hr,cm,wax2]
     ·have vr:=hv q4
      linarith only[w8,hk,j5,w7,t7,ie,t0,uv,g8,w4,j1,wax0,rv,q4,cm,bzero,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q7|q7
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·linarith only[hk,t1,w8,t7,q7,av,w7,ie,cm,t0,bone,un,w4,y2,y,hL,lmu3,q0,q2,bzero,j5]
     ·linarith only[cm,hk,q0,t1,q7,w8,w7,un,ie,bone,w4,y,t7,t0,lmu3,lmu,y2,av,q2,bzero,j5]
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,q2,t1,q7,w8,w7,h.q.ha,ie,rv,bone,w4,y2,t7,lmu3,t0,y,av,q0,bzero,j5]
     ·linarith only[cm,hk,ur,q2,q7,w8,w7,uv,ie,rv,bone,w4,y2,t7,t0,y,q0,av,lmu3,bzero,j5]
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,q7,t1,q2,w8,w7,un,ie,bone,w4,t0,t7,lmu2,y,y2,q0,av,lmu3,bzero,j5]
     ·linarith only[cm,hk,q7,t1,q2,w8,w7,un,ie,bone,w4,y,t7,t0,lmu2,lmu3,y2,av,q0,bzero,j5]
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,t1,q0,w8,w7,h.q.ha,ie,rv,bone,w4,y2,t7,lmu,t0,y,av,q2,bzero,j5]
     ·linarith only[w8,hk,t7,q7,ie,w7,cm,t0,ur,bone,w4,y2,rv,y,lmu3,q0,uv,q2,bzero,j5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o9:=h.pay.floor;have t0:=h.pay.pos;have t1:=h.q.he.1;have t6:=h.q.hL;have t7:=h.q.hi;have w4:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j5|⟨j5,f5⟩|⟨j5,f5⟩|⟨j5,f5⟩
  ·have fresh73:4*(k-r+w)≤2*64 ∨ 4*(k-r+w)=3*64 ∧ -3*64≤yW ∨ 4*64≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl j5
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one j5) (mainY j5) (mainJ j5)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨q7,q1,j1⟩:=mixCell
    linarith only[hw,av,un,bone,ie,h.so,h.q.hc,h.b0,h.q.hv.1,hg,high.eq,h.pay.pos,h.cz,wax1,wax2,j1,bzero,wax0]
   ·obtain ⟨q7,q1⟩:=mixCell
    rcases fresh73 with q2|⟨q2,q5⟩|q2
    ·exfalso;linarith only[q2,wax0]
    ·linarith only[ie,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,hg,h.pay.pos,bone,un,h.cz,h.q.hL,wax1,q5,bzero,wax0]
    ·exfalso;linarith only[wax0,q2]
   ·obtain ⟨q7,q1,j1,j9⟩:=mixCell
    linarith only[ie,high.eq,h.b0,h.so,h.q.he.1,h.q.hi,h.q.hc,av,h.pay.pos,hg,bone,un,h.cz,wax1,wax3,j9,bzero,wax0]
   ·obtain ⟨q7,q1,j1⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q2|q2
    ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
     ·rcases step53 r (44) with q8|q8
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,q8,h.q.ha,high.eq,h.b0,hg,wax0]
      ·rcases h.vCases with q6|⟨q6,f2,f6,g2,g3,y6⟩
       ·rcases h.uCases with q4|⟨q4,f1,f9,g4,g8⟩
        ·linarith only[q8,high.eq,h.pay.pos,q4,la,h.q.hc,h.b0,q6,q0,hg,av,q2,h.cz,h.q.hL,wax2,j1,bzero,wax0]
        ·exfalso;linarith only[h.q.he.2,high.eq,h.so,f9,h.q.hv.1,h.b0,hg,q0,h.q.hv.2,wax0]
       ·exfalso;linarith only[h.q.he.2,high.eq,f2,g2,hg,q0,wax0]
     ·rcases h.uCases with q8|⟨q8,f0,f8,f3,g6⟩
      ·rcases h.vCases with q6|⟨q6,f2,f6,g2,g3,y6⟩
       ·linarith only[h.q.he.1,q0,cm,q8,q6,j5,h.b0,h.pay.pos,h.q.hi,q2,h.cz,h.q.hL,wax2,j1,h.so,bzero,wax0]
       ·linarith only[high.eq,q0,f2,h.q.hi,j5,ie,cm,h.pay.pos,q2,h.cz,h.q.hL,wax2,j1,q8,bzero,wax0]
      ·rcases step53 r (46) with q6|q6
       ·exfalso;linarith only[h.b0,high.eq,h.so,f8,ie,q6,q0,h.q.hv.1,hg,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (23) with q4|q4
        ·linarith only[h.pay.pos,f0,h.so,q6,j5,uv,cm,h.q.hi,h.b0,q2,h.cz,h.q.hL,wax2,j1,q4,bzero,wax0]
        ·linarith only[q4,f0,uv,cm,j5,h.q.hi,h.q.he.1,h.so,h.b0,q2,h.cz,h.q.hL,wax2,j1,h.pay.pos,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
     ·rcases step53 r (44) with q8|q8
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.ha,high.eq,hg,h.b0,q8,wax0]
      ·rcases h.vCases with q6|⟨q6,f2,f6,g2,g3,y6⟩
       ·linarith only[q8,high.eq,h.pay.pos,h.q.ha,la,h.q.hc,h.b0,q6,q0,q2,un,bone,h.cz,h.q.hL,wax2,j1,hg,wax0]
       ·exfalso;linarith only[q2,g3,un]
     ·rcases h.vCases with q8|⟨q8,f0,f8,f3,g6,y4⟩
      ·linarith only[h.q.he.1,q0,q2,q8,j5,h.b0,bone,un,h.pay.pos,h.q.hi,cm,h.cz,h.q.hL,wax2,j1,h.so,wax0]
      ·exfalso;linarith only[q2,g6,un]
   ·obtain ⟨q7,q1,j1,_⟩:=mixCell
    rcases h.vCases with q2|⟨q2,q5,j4,j6,g1,o6⟩
    ·rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3,g0⟩|⟨q0,j2,j7,j3,g0⟩
     ·linarith only[j2,q2,h.q.he.1,h.pay.floor,h.q.ha,lm,j5,ie,cm,bone,av,h.cz,wax1,wax2,j1,high.eq,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q8|q8
      ·rcases step53 r (42) with q6|q6
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,j2,q6,lm,hg,high.eq,h.q.ha]
       ·rcases step53 p (158) with q4|q4
        ·exfalso;linarith only[j3,high.eq,h.q.hv.2,h.q.hv.1,j5,j2,h.q.he.2,q4,q8,wax0]
        ·rcases step53 k (53) with j0|j0
         ·linarith only[high.eq,q8,j0,h.q.hv.2,q6,j5,cm,q4,j7,q0,ut,h.cz,wax1,wax2,j1,bzero,wax0]
         ·linarith only[j3,q8,h.q.hi,av,h.q.he.2,hg,h.q.hc,j0,high.eq,q0,un,h.cz,wax1,wax2,j1,bzero,wax0]
      ·rcases h.highCash64 high with ⟨q6,f2⟩|q6|⟨q6,f2,f6,g2⟩|⟨q6,f2,f6,g2⟩
       ·exfalso;linarith only[q6,q0]
       ·linarith only[j3,h.q.he.1,h.q.hi,q8,j5,cm,high.eq,ie,q0,ut,h.cz,wax1,wax2,j1,q6,bzero,wax0]
       ·linarith only[g2,j2,h.q.he.1,q2,high.eq,q8,j5,cm,q0,ut,h.cz,wax1,wax2,j1,h.q.hi,bzero,wax0]
       ·linarith only[g2,cm,j2,high.eq,q8,j5,q2,f6,q0,ut,h.cz,wax1,wax2,j1,h.q.hi,bzero,wax0]
     ·rcases step53 k (53) with q8|q8
      ·exfalso;linarith only[lm,q8,j5,h.q.he.2,j2,q2,high.eq,wax0]
      ·linarith only[j3,cm,j7,h.q.he.2,h.q.hi,h.q.hc,q8,q2,q0,ut,h.cz,wax1,wax2,j1,high.eq,bzero,wax0]
     ·linarith only[j3,lm,h.q.hi,high.eq,j2,j5,cm,ie,h.q.he.1,q0,ut,h.cz,wax1,wax2,j1,bzero,wax0]
     ·linarith only[j3,cm,h.q.he.1,j2,ie,high.eq,j5,h.q.hi,lm,q0,ut,h.cz,wax1,wax2,j1,bzero,wax0]
    ·rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3,g0⟩|⟨q0,j2,j7,j3,g0⟩
     ·exfalso;linarith only[q0,g1]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q8|q8
      ·exfalso;linarith only[q2,h.q.hv.2,q8,high.eq,hg,high.w2,q5,h.q.he.2]
      ·linarith only[j3,high.eq,q2,q8,j5,h.q.hi,cm,ie,uv,g1,h.cz,wax1,wax2,j1,q5,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,q2,j7,h.q.he.2,high.w2,q5]
     ·exfalso;linarith only[q2,high.w2,ie,j2,q5]
     ·exfalso;linarith only[j2,ie,q2,high.w2,q5]
   ·rcases se j5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q7,q1⟩:=mixCell
     rcases h.mains60 high with ⟨q2,q5⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6,g1⟩|⟨q2,q5,j4,j6,g1⟩
     ·linarith only[q5,av,high.w2,ie,j5,lm,cm,high.eq,bone,h.q.hi,h.cz,h.q.hL,y7,q1,uv,h.pay.floor,wax0]
     ·linarith only[j6,high.eq,h.q.hi,q5,h.q.he.1,j5,cm,ie,q2,ut,h.cz,h.q.hL,y7,q1,high.w2,bzero,wax0]
     ·rcases h.vCases with q0|⟨q0,j2,j7,j3,g0,y9⟩
      ·linarith only[j6,cm,h.q.ha,lm,j5,h.q.hi,q5,q0,q2,ut,h.cz,h.q.hL,y7,q1,high.eq,bzero,wax0]
      ·exfalso;linarith only[h.q.hi,j4,high.w2,h.q.he.2,q0,j2]
     ·linarith only[j6,h.q.hi,cm,high.eq,q5,j5,h.q.he.1,lm,q2,ut,h.cz,h.q.hL,y7,q1,ie,bzero,wax0]
     ·linarith only[j6,h.q.he.1,cm,q5,high.eq,j5,h.q.hi,lm,q2,ut,h.cz,h.q.hL,y7,q1,ie,bzero,wax0]
    ·obtain ⟨q7,q1⟩:=mixCell
     rcases h.mains60 high with ⟨q2,q5⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6,g1⟩|⟨q2,q5,j4,j6,g1⟩
     ·linarith only[q5,av,high.w2,ie,j5,cm,high.eq,lm,bone,h.q.hi,h.cz,h.q.hL,wax1,q1,uv,h.pay.floor,ge8]
     ·linarith only[j6,high.eq,ie,q5,h.q.he.1,j5,cm,h.q.hi,high.w2,q2,ut,h.cz,h.q.hL,wax1,q1,bzero,ge8]
     ·linarith only[j6,ie,cm,high.w5,h.q.hi,j5,high.w2,h.q.he.2,uv,q2,h.cz,h.q.hL,wax1,q1,high.eq,bzero,ge8]
     ·linarith only[j6,lm,h.q.he.1,high.eq,q5,j5,h.q.hi,cm,q2,ut,h.cz,h.q.hL,wax1,q1,ie,bzero,ge8]
     ·linarith only[j6,h.q.hi,cm,q5,h.q.he.1,j5,high.eq,lm,q2,ut,h.cz,h.q.hL,wax1,q1,ie,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j5 with q7|⟨q7,q1⟩|q7
   ·linarith only[av,high.eq,t1,f5,t7,q7,h.b0,ie,h.so,t0,bone,un,w4,t6,y,y2,bzero,j5]
   ·linarith only[h.so,t7,av,f5,high.eq,t1,h.b0,t0,j5,ie,bone,un,w4,q1,y,y2,bzero,q7]
   ·rcases h.vCases with q2|⟨q2,q5,j4,j6,g1,o6⟩
    ·rcases h.mains60 high with ⟨q0,j2⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3⟩|⟨q0,j2,j7,j3,g0⟩|⟨q0,j2,j7,j3,g0⟩
     ·linarith only[j2,f5,o9,q2,lm,high.w2,ie,bone,t1,j5,av,w4,t6,y,y2,high.eq,q7]
     ·linarith only[j3,q2,t1,f5,lm,high.eq,j2,j5,h.q.ha,q0,ut,w4,t6,y,y2,bzero,q7]
     ·linarith only[j3,f5,j5,h.q.ha,high.eq,t7,j2,lm,q0,ut,w4,t6,y,y2,q2,bzero,q7]
     ·linarith only[j3,lm,t7,high.eq,ie,j2,f5,j5,t1,q0,ut,w4,t6,y,y2,bzero,q7]
     ·linarith only[j3,f5,j5,t1,high.eq,t7,ie,j2,lm,q0,ut,w4,t6,y,y2,bzero,q7]
    ·linarith only[q7,o9,t7,f5,high.eq,ie,j5,high.w2,uv,g1,w4,t6,y,y2,q5,bzero,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j5 with q7|⟨q7,q1,j1⟩|q7
   ·linarith only[av,f5,t1,q7,t7,high.eq,h.b0,ie,h.so,t0,bone,un,w4,t6,y,y2,bzero,j5]
   ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
    ·linarith only[t0,f5,t7,av,t1,high.eq,high.w2,h.b0,ie,j5,q2,h.so,w4,q1,y,y2,bzero,q7]
    ·linarith only[q2,f5,t7,av,t1,high.eq,high.w2,h.b0,bone,h.so,un,t0,w4,q1,y,y2,ie,j5]
   ·linarith only[q7,j5,t7,lm,ie,high.eq,o9,cm,high.w2,av,bone,w4,t6,y,y2,uv,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,t1,high.w2,f5,ie,h.b0,t7,h.so,t0,bone,un,w4,t6,y,y2,bzero,cm]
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
theorem G512Psi73psizx379a0n0R:JRulesB72 .z .psi 512 ⟨5200994122425154944085507023901258240,5200994122425154944085507023901258240,-10108509226925574585243183551449415680,988950844122776266030191171612382736,4065303769340011026591400604112325104,-5054254613462787292621591775724707840,-783139398436300437897103576447594992,0,4630670890665853800246366489703766496,16898118162586118513346225327629696256,120569146191193486130820006187040768,-1507114327389918576635250077338009600,-2315335445332926900123183244851883248,0,169524124082766753758686065470137468,41624840699967878626108203827382811,154768768669768350323680458053609⟩ 195320543303065804423304852737737921 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t0:=h.pay.pos;have t1:=h.q.he.1;have t3:=h.q.hv.1;have t4:=h.q.hv.2;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have t8:=h.q.hr;have w0:=h.q.hX;have w3:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q9,f7,g5⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩
  ·have mixZ:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1,j1,j9⟩|⟨q7,q1,j1,j9,y0⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
    ·linarith only[q3,erz,ezr,t5,t7,t0,q2,un,q9,f7,g5,j9,bzero]
    ·linarith only[q3,erz,ezr,t5,t7,t0,bone,un,q9,f7,g5,j9,q2]
   ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
    ·linarith only[q3,erz,ezr,t5,t7,t0,q2,un,q9,f7,g5,y0,bzero]
    ·linarith only[q3,erz,ezr,t5,t7,t0,bone,un,q2,q9,f7,g5,y0]
  ·have mixZ:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩|⟨q7,q1,j1⟩
   ·rcases h.zeros60 with ⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩
    ·linarith only[q5,hz.hw,t3,az,t8,t5,erz,t4,bone,ezr,t6,w0,q9,q1,h.pay.floor,q3]
    ·linarith only[rb,w3,ez,ezr,t4,t5,q5,q2,ut,t6,w0,q9,q1,t7,bzero,q3]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j2⟩|q0|q0|q0
     ·exfalso;linarith only[q0,q2]
     ·exfalso;linarith only[q5,q0]
     ·linarith only[j6,ezr,t1,erz,t5,hz.hw,j4,q2,un,t6,w0,q9,q1,q0,bzero,q3]
     ·linarith only[q0,erz,t4,t5,hz.hw,t8,t1,q2,ut,t6,w0,q9,q1,w3,bzero,q3]
     ·linarith only[q0,erz,t4,t5,q2,w3,j2,ezr,un,t6,w0,q9,q1,t1,bzero,q3]
     ·linarith only[q0,ut,t3,ezr,j4,t5,erz,t1,q2,t6,w0,q9,q1,t4,bzero,q3]
     ·linarith only[q0,t4,erz,un,t5,t1,t3,ezr,q2,t6,w0,q9,q1,w3,bzero,q3]
     ·linarith only[q0,t4,w3,erz,t3,t5,t1,un,q2,t6,w0,q9,q1,ezr,bzero,q3]
    ·rcases h.vCases with q0|⟨q0,j2,j7,j3,g0,y9⟩
     ·rcases h.zero66 with q8|q8|q8|q8
      ·exfalso;linarith only[q8,q2]
      ·exfalso;linarith only[q5,q8]
      ·rcases h.alignedZero73 q2 q5 with ⟨q6,alignedPay⟩|⟨⟨q6,f2⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
       ·rcases alignedPay with q4|q4
        ·linarith only[j6,t8,t1,erz,t5,ezr,q6,q2,t3,t6,w0,q9,q1,q4,bzero,q3]
        ·linarith only[q4,erz,t1,t8,t5,w3,t3,q2,ut,t6,w0,q9,q1,t4,bzero,q3]
       ·rcases alignedPay with q4|⟨q4,f1⟩
        ·linarith only[j6,f2,t1,t8,t5,ezr,erz,q2,un,t6,w0,q9,q1,q4,bzero,q3]
        ·linarith only[w3,f1,erz,t5,ezr,t4,t1,q2,ut,t6,w0,q9,q1,t8,bzero,q3]
       ·linarith only[j6,q6,erz,t5,ezr,t8,t1,q2,un,t6,w0,q9,q1,t4,bzero,q3]
       ·rcases alignedPay with q4|q4
        ·linarith only[q6,t8,t1,erz,t5,ezr,j6,q2,un,t6,w0,q9,q1,q4,bzero,q3]
        ·linarith only[q4,erz,t1,t4,t5,ezr,w3,q2,ut,t6,w0,q9,q1,t8,bzero,q3]
       ·rcases alignedPay with q4|q4
        ·linarith only[q6,t8,j6,t1,t5,ezr,erz,q2,un,t6,w0,q9,q1,q4,bzero,q3]
        ·linarith only[q4,erz,w3,t1,t5,ezr,t4,q2,ut,t6,w0,q9,q1,t8,bzero,q3]
      ·linarith only[j6,q8,erz,re,t5,q0,h.q.he.2,q2,ut,t6,w0,q9,q1,t7,bzero,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[j6,vr,ez,erz,t5,t7,t4,q2,ut,t6,w0,q9,q1,j2,bzero,q3]
    ·linarith only[j6,ut,ez,ezr,j4,t5,erz,t1,q2,t6,w0,q9,q1,t3,bzero,q3]
    ·rcases h.vCases with q0|⟨q0,j2,j7,j3,g0,y9⟩
     ·rcases h.noGPay with q8|⟨q8,f0⟩|q8
      ·exfalso;linarith only[h.so,hz.hw,t1,q8,t4,h.b0,az,t3,q3]
      ·exfalso;linarith only[q8,q2]
      ·rcases h.alignedZero73 q2 q5 with ⟨q6,alignedPay⟩|⟨⟨q6,f2⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
       ·rcases alignedPay with q4|q4
        ·linarith only[j6,q2,t1,ezr,t5,hz.hw,q6,erz,t8,t6,w0,q9,q1,q4,bzero,q3]
        ·linarith only[w3,q4,t8,t3,t5,t1,t4,q2,ut,t6,w0,q9,q1,erz,bzero,q3]
       ·rcases alignedPay with q4|⟨q4,f1⟩
        ·linarith only[f2,erz,q6,t1,t5,t8,ezr,q2,un,t6,w0,q9,q1,q4,bzero,q3]
        ·linarith only[f1,erz,t8,t1,t5,w3,ezr,q2,t3,t6,w0,q9,q1,t4,bzero,q3]
       ·linarith only[j6,q6,t1,t4,t5,erz,t8,q0,q2,ut,t6,w0,q9,q1,bzero,q3]
       ·rcases alignedPay with q4|q4
        ·linarith only[q6,t8,t1,erz,t5,ezr,j6,q2,un,t6,w0,q9,q1,q4,bzero,q3]
        ·linarith only[q4,t4,re,t8,t5,erz,w3,q0,q2,ut,t6,w0,q9,q1,bzero,q3]
       ·rcases alignedPay with q4|q4
        ·linarith only[q6,t8,j6,t1,t5,ezr,erz,q2,un,t6,w0,q9,q1,q4,bzero,q3]
        ·linarith only[q4,t4,w3,t1,t5,erz,t8,q0,q2,ut,t6,w0,q9,q1,bzero,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      rcases h.noGPay with q8|⟨q8,f0⟩|q8
      ·exfalso;linarith only[vw,vr,t4,j4,q0,t1,q8,q3]
      ·exfalso;linarith only[q8,q2]
      ·rcases h.zero67 with q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
       ·exfalso;linarith only[q6,q2]
       ·exfalso;linarith only[q6,q5]
       ·linarith only[j6,t7,q0,ezr,t5,vr,q6,un,q2,t6,w0,q9,q1,j2,bzero,q3]
       ·linarith only[j6,f2,t1,ez,t5,vr,t7,uv,q2,t6,w0,q9,q1,j2,bzero,q3]
       ·linarith only[j6,q6,ez,vr,t5,t7,t4,uv,q2,t6,w0,q9,q1,j2,bzero,q3]
       ·linarith only[q6,vr,ez,t4,t5,t7,j6,uv,q2,t6,w0,q9,q1,j2,bzero,q3]
       ·linarith only[q6,j6,ez,t5,t7,t4,j2,uv,q2,t6,w0,q9,q1,vr,bzero,q3]
    ·rcases h.vCases with q0|⟨q0,j2,j7,j3,g0,y9⟩
     ·rcases h.noGPay with q8|⟨q8,f0⟩|q8
      ·exfalso;linarith only[h.so,hz.hw,t1,q8,t4,h.b0,az,t3,q3]
      ·exfalso;linarith only[q8,q2]
      ·rcases h.alignedZero73 q2 q5 with ⟨q6,alignedPay⟩|⟨⟨q6,f2⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
       ·rcases alignedPay with q4|q4
        ·linarith only[j6,q2,t1,ezr,t5,q6,erz,t8,hz.hw,t6,w0,q9,q1,q4,bzero,q3]
        ·linarith only[w3,q4,ez,t3,t5,t1,t8,q2,ut,t6,w0,q9,q1,erz,bzero,q3]
       ·rcases alignedPay with q4|⟨q4,f1⟩
        ·linarith only[j6,f2,t1,t8,t5,ezr,erz,q2,un,t6,w0,q9,q1,q4,bzero,q3]
        ·linarith only[f1,t1,t8,w3,t5,ezr,erz,q2,t3,t6,w0,q9,q1,t4,bzero,q3]
       ·linarith only[j6,q6,q0,t4,t5,erz,t8,q2,ut,t6,w0,q9,q1,t1,bzero,q3]
       ·rcases alignedPay with q4|q4
        ·linarith only[q6,erz,t1,t8,t5,ezr,j6,q2,un,t6,w0,q9,q1,q4,bzero,q3]
        ·linarith only[q4,t8,q0,t4,t5,erz,w3,q2,ut,t6,w0,q9,q1,re,bzero,q3]
       ·rcases alignedPay with q4|q4
        ·linarith only[q6,t1,j6,t8,t5,ezr,erz,q2,un,t6,w0,q9,q1,q4,bzero,q3]
        ·linarith only[q4,q0,w3,t4,t5,erz,t8,q2,ut,t6,w0,q9,q1,t1,bzero,q3]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      rcases h.noGPay with q8|⟨q8,f0⟩|q8
      ·exfalso;linarith only[vw,vr,t4,j4,q0,t1,q8,q3]
      ·exfalso;linarith only[q8,q2]
      ·rcases h.zero67 with q6|q6|q6|⟨q6,f2⟩|q6|q6|q6
       ·exfalso;linarith only[q6,q2]
       ·exfalso;linarith only[q6,q5]
       ·linarith only[j6,t7,t1,ezr,t5,q2,q6,vr,un,t6,w0,q9,q1,j2,bzero,q3]
       ·linarith only[j6,f2,ez,vr,t5,t7,t1,uv,q2,t6,w0,q9,q1,j2,bzero,q3]
       ·linarith only[j6,q6,ez,vr,t5,t7,t4,uv,q2,t6,w0,q9,q1,j2,bzero,q3]
       ·linarith only[q6,t4,ez,vr,t5,t7,j6,uv,q2,t6,w0,q9,q1,j2,bzero,q3]
       ·linarith only[q6,ez,j6,vr,t5,t7,t4,uv,q2,t6,w0,q9,q1,j2,bzero,q3]
   ·linarith only[hz.hw,ezr,t5,uv,t4,erz,bone,rb,t6,w0,q9,j1,ez,bzero,q3]
  ·have mixZ:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩
   ·rcases h.zeros60 with ⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩
    ·linarith only[q5,hz.hw,t3,az,t8,t5,erz,t4,bone,ezr,t6,w0,q9,q1,h.pay.floor,q3]
    ·linarith only[rb,w3,ez,ezr,t4,t5,q5,q2,ut,t6,w0,q9,q1,t7,bzero,q3]
    ·linarith only[j6,erz,t1,t4,t5,hz.hw,t8,q2,ut,t6,w0,q9,q1,w3,bzero,q3]
    ·linarith only[j6,ezr,ez,erz,t5,t7,q2,un,t1,t6,w0,q9,q1,w3,bzero,q3]
    ·linarith only[j6,ut,ez,ezr,j4,t5,erz,t1,q2,t6,w0,q9,q1,t3,bzero,q3]
    ·linarith only[j6,rb,ez,ezr,q2,t5,w3,uv,t1,t6,w0,q9,q1,t7,bzero,q3]
    ·linarith only[j6,rb,ez,ezr,q2,t5,w3,un,t1,t6,w0,q9,q1,t7,bzero,q3]
  ·have mixZ:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩
   ·linarith only[rb,hz.hw,ezr,t5,uv,t4,erz,bone,t6,w0,q9,q1,ez,bzero,q3]
  ·have mixZ:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·linarith only[uk,ez,kwz,t5,t7,t0,uv,bone,t6,q1,q9,j1,kz,bzero,q3]
   ·linarith only[ez,kwz,t5,t7,t0,uv,bone,uk,t6,w0,q9,j1,kz,bzero,q3]
   ·linarith only[uk,ez,kwz,t5,t7,t0,uv,bone,t6,w0,q9,q1,kz,bzero,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o9:=h.pay.floor;have t0:=h.pay.pos;have t1:=h.q.he.1;have t5:=h.q.hc;have t6:=h.q.hL;have t7:=h.q.hi;have w0:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,f7⟩|⟨q3,q9,f7⟩|⟨q3,q9⟩
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·rcases hf with q2|q2
    ·linarith only[q2,ie,uk,t5,t7,t1,t0,bone,t6,w0,q9,q1,um,bzero,hg]
    ·linarith only[q3,q2,ie,h.so,h.q.ha,t5,h.b0,t1,t7,t0,av,bone,t6,w0,q9,q1,bzero,hg]
   ·linarith only[h.so,q3,t1,her,t5,h.b0,t7,ie,t0,bone,t6,w0,q9,j1,um,bzero,cm]
   ·exfalso;linarith only[q3,q7]
   ·exfalso;linarith only[q3,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q3,q7]
   ·linarith only[h.so,q3,t1,her,t5,h.b0,t7,ie,t0,bone,t6,w0,q9,j1,um,bzero,cm]
   ·exfalso;linarith only[q3,q7]
   ·exfalso;linarith only[q3,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q3]
   ·exfalso;linarith only[q1,q3]
   ·linarith only[t0,h.so,ie,her,t5,h.b0,t1,cm,t7,bone,q1,w0,f7,j1,um,bzero,ef]
   ·linarith only[hw,o9,ie,her,t5,t1,cm,t7,av,bone,t6,w0,f7,q1,um,bzero,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q3]
   ·exfalso;linarith only[q1,q3]
   ·exfalso;linarith only[q7,q3]
   ·linarith only[hw,o9,ie,t1,her,t5,bone,cm,av,t7,t6,w0,f7,q1,um,bzero,q3]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j1⟩|⟨q7,q1,j1⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q3]
   ·exfalso;linarith only[q1,q3]
   ·exfalso;linarith only[q7,q3]
   ·linarith only[hw,o9,ie,t1,her,t5,av,cm,t7,bone,t6,w0,q9,q1,um,bzero,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t0:=h.pay.pos;have t1:=h.q.he.1;have t3:=h.q.hv.1;have t5:=h.q.hc;have t7:=h.q.hi;have t8:=h.q.hr;have t9:=h.q.ha;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=t8;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j5|j5
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j5 cost mix jetCost (by decide) (by decide) (by decide)
   have jlz : L<0 ∨ (2*512≤L ∧ L<4*512) ∨ 6*512≤L:=by
     have hh:=jlog rfl j5
     clear * - hh
     omega
   simp only[TSpec62,psiSpec,JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q7,q1⟩:=mixCell
    rcases nu with q2|q2
    ·have q0:=q2
     linarith only[hk,t1,w8,t9,q2,t5,w7,ie,t7,t0,av,bone,q7,hX,wax1,q1,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with q0|⟨q0,j2⟩
     ·have q8:=q2
      linarith only[w8,hk,t1,q2,t5,w7,t7,ie,t0,bone,q7,hX,wax1,q1,lmu,um,bzero,hg]
     ·have q8:=q2
      exfalso;linarith only[j2,q7,hg]
   ·obtain ⟨q7,q1,j1,j9⟩:=mixCell
    rcases nu with q2|q2
    ·have q0:=q2
     linarith only[hk,t1,w8,t9,q2,t5,w7,ie,t7,t0,av,bone,wax3,q7,hg,j9,xmu,bzero,wax1]
    ·rcases nearDiv53 nuq with q0|⟨q0,j2⟩
     ·have q8:=q2
      linarith only[w8,hk,t1,q2,t5,w7,t7,ie,t0,bone,wax3,q7,hg,j9,xmu,um,bzero,wax1]
     ·have q8:=q2
      exfalso;linarith only[j2,q7,hg]
   ·obtain ⟨q7,q1,j1,j9⟩:=mixCell
    rcases nu with q2|q2
    ·have q0:=q2
     linarith only[hk,t1,w8,t9,q7,t5,w7,ie,t7,t0,av,bone,hg,q2,xmu,j9,lmu,bzero,wax3]
    ·rcases nearDiv53 nuq with q0|⟨q0,j2⟩
     ·have q8:=q2
      have q6:=q2
      rcases step53 k (85) with q4|q4
      ·rcases h.fix with j0|⟨j0,f4,g7⟩
       ·linarith only[hk,ie,w8,wax2,t5,w7,q0,q4,t0,j0,ut,cm,q2,wax1,j9,t3,bzero,wax3]
       ·rcases h.cash67 with j8|⟨j8,g9⟩
        ·exfalso;linarith only[j0,j8]
        ·rcases step53 a (5) with y1|y1
         ·rcases splitGap53 h.q.hp (by decide) (127) with y8|y8
          ·linarith only[um,hk,h.q.hv.2,q0,wax2,t5,w7,t3,w8,t0,cm,q2,wax1,j9,bone,y8,bzero,wax3]
          ·linarith only[ie,hk,q4,wax2,t5,w7,t0,bone,y8,cm,uv,wax1,j9,w8,t3,bzero,wax3]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with y8|y8
          ·exfalso;linarith only[ay,y1,y8]
          ·rcases splitGap53 h.q.hp (by decide) (127) with o5|o5
           ·linarith only[hk,h.q.hv.2,o5,wax2,t5,w7,t3,t0,q0,um,cm,q2,wax1,j9,w8,bone,bzero,wax3]
           ·linarith only[y8,hk,q4,t3,wax2,t5,w7,o5,g9,um,bone,cm,ie,wax1,j9,ya,w8,bzero,wax3]
      ·rcases h.fix with j0|⟨j0,f4,g7⟩
       ·linarith only[q4,hk,t1,j0,wax0,t5,t7,ie,t0,ut,hg,q2,xmu,j9,lmu,bzero,wax3]
       ·rcases h.cash67 with j8|⟨j8,g9⟩
        ·exfalso;linarith only[j0,j8]
        ·linarith only[bone,hk,t1,g9,ie,wax0,t5,av,t7,lmu,cm,q2,xmu,j9,q4,um,bzero,wax3]
     ·have q8:=q2
      exfalso;linarith only[j2,q7,hg]
   ·obtain ⟨q7,q1,j1⟩:=mixCell
    rcases nu with q2|q2
    ·linarith only[hk,t1,w8,uk,q2,t5,w7,ie,t7,t0,av,bone,t8,cm,j1,xmu,lmu,bzero,wax2]
    ·have q0:=q2
     have q8:=q2
     rcases jlz with q6|⟨q6,f2⟩|q6
     ·exfalso;linarith only[q6,wax0]
     ·exfalso;linarith only[f2,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·linarith only[h.q.hK,hk,t1,t5,t7,ie,t0,t8,q4,wax1,cm,j1,q6,ur,bzero,wax2]
      ·linarith only[h.q.hK,hk,t1,q4,ur,t5,t7,ie,t0,bone,wax1,cm,j1,q6,t8,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q7|q7
   ·rcases nu with q2|q2
    ·linarith only[hk,t1,w8,t9,q7,t7,w7,ie,cm,t0,av,bone,y2,hX,y,xmu2,lmu2,q2,bzero,j5]
    ·linarith only[cm,hk,t1,q2,t9,q7,w8,w7,t7,ie,bone,y,t0,xmu,lmu2,xmu2,y2,av,bzero,j5]
   ·rcases nu with q2|q2
    ·linarith only[cm,hk,q7,uk,q2,w8,w7,t7,ie,t1,bone,y2,t0,lmu,t8,y,xmu,av,bzero,j5]
    ·linarith only[h.q.hK,hk,t1,q7,ie,t7,cm,t0,t8,bone,y2,ur,xmu2,y,lmu2,q2,bzero,j5]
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
  rcases h.bucket hg with j5|⟨j5,f5⟩|⟨j5,f5⟩|⟨j5,f5⟩
  ·have jlz : L<0 ∨ (2*512≤L ∧ L<4*512) ∨ 6*512≤L:=by
     have hh:=jlog rfl j5
     clear * - hh
     omega
   have oneAll:=mainBands73 (by decide) (one j5) (mainY j5) (mainJ j5)
   simp only[JSpec72,zSpec72,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨q7,q1,j1⟩:=mixCell
    linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,h.q.hX,wax2,j1,bzero,wax0]
   ·obtain ⟨q7,q1⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q2|q2
    ·rcases splitGap53 h.q.hp (by decide) (230) with q0|q0
     ·linarith only[h.so,high.eq,q0,ie,av,h.q.hc,h.b0,h.pay.pos,hg,h.q.ha,q2,h.q.hv.1,h.q.hL,h.q.hX,wax1,q1,bzero,wax0]
     ·rcases h.uCases with q8|⟨q8,f0,f8,f3,g6⟩
      ·linarith only[ie,q0,h.q.hi,h.q.he.1,cm,h.q.hc,h.b0,wax0,h.pay.pos,q2,q8,h.q.hL,h.q.hX,wax1,q1,h.so,bzero]
      ·rcases step53 r (462) with q6|q6
       ·exfalso;linarith only[q6,h.so,high.eq,q0,f8,h.q.hv.1,h.b0,wax0,hg,ie]
       ·rcases splitGap53 h.q.hp (by decide) (231) with q4|q4
        ·linarith only[cm,uv,f0,q6,h.pay.pos,h.q.hc,h.b0,wax0,h.so,h.q.hi,q2,h.q.hL,h.q.hX,wax1,q1,q4,bzero]
        ·linarith only[h.q.he.1,q4,cm,f0,h.q.hi,h.q.hc,h.b0,wax0,uv,h.so,q2,h.q.hL,h.q.hX,wax1,q1,h.pay.pos,bzero]
    ·rcases splitGap53 h.q.hp (by decide) (230) with q0|q0
     ·linarith only[q2,high.eq,q0,ie,bone,h.q.hc,h.b0,h.pay.pos,hg,h.q.ha,h.q.hv.1,h.so,h.q.hL,h.q.hX,wax1,q1,av,wax0]
     ·rcases h.uCases with q8|⟨q8,f0,f8,f3,g6⟩
      ·linarith only[q2,q0,h.q.hi,h.q.he.1,bone,h.q.hc,h.b0,wax0,h.pay.pos,q8,ie,h.q.hL,h.q.hX,wax1,q1,h.so,cm]
      ·linarith only[h.q.he.1,h.so,high.eq,f8,q2,h.q.hc,h.b0,wax0,hg,q8,uv,h.q.hL,h.q.hX,wax1,q1,bone,h.pay.pos,h.q.hi]
   ·obtain ⟨q7,q1,j1,j9⟩:=mixCell
    linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,ie,h.pay.pos,hg,av,bone,un,wax1,wax2,wax3,j9,bzero,wax0]
   ·obtain ⟨q7,q1,j1⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q2|q2
    ·rcases step53 r (358) with q0|q0
     ·linarith only[h.q.hv.1,h.so,q0,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,q2,h.q.hL,wax1,wax2,j1,bzero,wax0]
     ·rcases h.uCases with q8|⟨q8,f0,f8,f3,g6⟩
      ·rcases splitGap53 h.q.hp (by decide) (179) with q6|q6
       ·linarith only[q0,high.eq,h.q.hv.2,q6,av,h.q.hc,h.b0,la,hg,h.pay.pos,q2,h.so,h.q.hL,wax1,wax2,j1,bzero,wax0]
       ·rcases step53 k (333) with q4|q4
        ·linarith only[q4,q8,h.pay.pos,ie,h.q.hc,h.b0,q6,h.so,cm,q2,h.q.hL,wax1,wax2,j1,h.q.hv.1,bzero,wax0]
        ·linarith only[ie,q6,q2,h.pay.pos,h.q.he.1,h.q.hc,cm,h.q.hi,q8,h.q.hL,wax1,wax2,j1,q4,bzero,wax0]
      ·rcases step53 k (333) with q6|q6
       ·rcases step53 e (0) with q4|q4
        ·exfalso;linarith only[high.eq,q4,h.q.hv.1,q6,h.so,h.b0,f8,ie,hg,wax0]
        ·linarith only[high.eq,q4,h.pay.pos,h.b0,uv,q6,h.q.hc,h.so,f8,um,q2,h.q.hL,wax1,wax2,j1,hg,bzero,wax0]
       ·rcases h.fix with q4|⟨q4,f1,f9⟩
        ·exfalso;linarith only[f0,q4]
        ·rcases step53 r (360) with j0|j0
         ·exfalso;linarith only[f8,j0,high.eq,q6,hg,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (180) with j8|j8
          ·linarith only[f9,j0,q6,high.eq,h.q.hi,cm,h.q.hc,j8,f1,uv,wax0,h.q.hL,wax1,wax2,j1,bone,q2]
          ·linarith only[f9,h.q.hi,high.eq,j8,ie,h.q.hc,h.q.he.1,cm,uv,bone,h.q.hL,wax1,wax2,j1,q6,q2,wax0]
    ·rcases step53 r (358) with q0|q0
     ·linarith only[h.q.hv.1,h.so,bone,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,q2,av,ie,h.q.hL,wax1,wax2,j1,q0,wax0]
     ·rcases h.uCases with q8|⟨q8,f0,f8,f3,g6⟩
      ·rcases splitGap53 h.q.hp (by decide) (179) with q6|q6
       ·linarith only[q0,high.eq,h.q.hv.2,bone,av,h.q.hc,h.b0,la,hg,q2,un,h.pay.pos,h.q.hL,wax1,wax2,j1,q6,wax0]
       ·rcases step53 k (333) with q4|q4
        ·linarith only[q4,q8,h.pay.pos,ie,h.q.hc,h.b0,q6,h.so,q2,bone,h.q.hL,wax1,wax2,j1,h.q.hv.1,cm,wax0]
        ·linarith only[ie,bone,q6,q8,h.pay.pos,h.q.he.1,h.q.hc,q2,h.q.hi,cm,h.q.hL,wax1,wax2,j1,q4,wax0]
      ·rcases step53 k (333) with q6|q6
       ·linarith only[high.eq,ie,q2,h.b0,h.q.hv.1,q6,h.q.hc,h.so,f8,um,h.pay.pos,h.q.hL,wax1,wax2,j1,bone,hg,wax0]
       ·linarith only[q2,high.eq,q6,f8,uv,h.q.hc,h.pay.pos,hg,q8,h.q.he.1,h.q.hL,wax1,wax2,j1,bone,h.q.hi,wax0]
   ·obtain ⟨q7,q1,j1,_⟩:=mixCell
    rcases h.mains60 high with ⟨q2,q5⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6,g1⟩|⟨q2,q5,j4,j6,g1⟩
    ·linarith only[q5,h.q.hi,h.q.he.1,h.q.ha,lm,j5,ie,cm,high.eq,bone,av,wax1,h.q.hX,wax2,j1,h.pay.floor,wax0]
    ·rcases jlz with q0|⟨q0,j2⟩|q0
     ·exfalso;linarith only[q0,wax1]
     ·linarith only[j6,h.q.hi,q5,h.q.he.1,high.eq,h.q.hc,cm,q0,q2,ut,h.q.hv.1,h.q.hX,wax2,j1,high.w2,bzero,wax0]
     ·linarith only[q0,h.q.hi,q5,h.q.he.1,high.eq,h.q.hc,cm,h.q.hv.1,q2,ut,j6,h.q.hX,wax2,j1,high.w2,bzero,wax0]
    ·rcases h.vCases with q0|⟨q0,j2,j7,j3,g0,y9⟩
     ·rcases jlz with q8|⟨q8,f0⟩|q8
      ·exfalso;linarith only[q8,wax1]
      ·linarith only[j6,cm,h.q.ha,lm,h.q.hc,h.q.hi,q8,q0,q2,ut,q5,h.q.hX,wax2,j1,high.eq,bzero,wax0]
      ·linarith only[q8,cm,h.q.ha,lm,h.q.hc,h.q.hi,q5,q0,q2,ut,j6,h.q.hX,wax2,j1,high.eq,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,j4,high.w2,h.q.he.2,q0,j2]
    ·linarith only[j6,h.q.hi,h.q.he.1,high.eq,lm,j5,q5,cm,q2,ut,wax1,h.q.hX,wax2,j1,ie,bzero,wax0]
    ·linarith only[j6,h.q.he.1,cm,q5,high.eq,j5,h.q.hi,lm,q2,ut,wax1,h.q.hX,wax2,j1,ie,bzero,wax0]
   ·rcases se j5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q7,q1⟩:=mixCell
     rcases h.mains60 high with ⟨q2,q5⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6,g1⟩|⟨q2,q5,j4,j6,g1⟩
     ·linarith only[q5,h.q.hi,h.q.he.1,h.q.ha,ie,j5,lm,cm,high.eq,bone,av,h.q.hL,h.q.hX,y7,q1,h.pay.floor,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (170) with q0|q0
      ·linarith only[j6,lm,h.q.hv.2,q5,av,h.q.hc,hg,h.q.he.2,q2,un,h.q.hL,h.q.hX,y7,q1,q0,bzero,wax0]
      ·rcases step53 p (4239) with q8|q8
       ·linarith only[j6,q5,h.q.hi,cm,q8,j5,ie,high.eq,q2,ut,h.q.hL,h.q.hX,y7,q1,q0,bzero,wax0]
       ·linarith only[high.eq,h.q.he.1,h.q.hi,q0,h.q.hc,cm,ie,wax0,q2,ut,h.q.hL,h.q.hX,y7,q1,q5,bzero,q8]
     ·linarith only[j6,h.q.hi,cm,q5,high.w2,h.q.hc,ie,lm,q2,ut,h.q.hL,h.q.hX,y7,q1,high.eq,bzero,wax0]
     ·linarith only[j6,h.q.hi,h.q.he.1,high.eq,lm,j5,q5,cm,q2,ut,h.q.hL,h.q.hX,y7,q1,ie,bzero,wax0]
     ·linarith only[j6,h.q.hi,cm,q5,h.q.he.1,j5,high.eq,lm,q2,ut,h.q.hL,h.q.hX,y7,q1,ie,bzero,wax0]
    ·obtain ⟨q7,q1⟩:=mixCell
     rcases h.mains60 high with ⟨q2,q5⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6⟩|⟨q2,q5,j4,j6,g1⟩|⟨q2,q5,j4,j6,g1⟩
     ·linarith only[q5,h.q.hi,h.q.he.1,h.q.ha,ie,j5,cm,high.eq,lm,bone,av,h.q.hL,h.q.hX,wax1,q1,h.pay.floor,ge8]
     ·linarith only[j6,high.eq,h.q.hv.1,q5,h.q.he.1,h.q.hc,cm,h.q.hi,high.w2,q2,ut,h.q.hL,h.q.hX,wax1,q1,bzero,ge8]
     ·linarith only[j6,ie,cm,q5,h.q.hi,h.q.hc,high.w2,lm,q2,ut,h.q.hL,h.q.hX,wax1,q1,high.eq,bzero,ge8]
     ·linarith only[j6,lm,h.q.he.1,high.eq,q5,j5,h.q.hi,cm,q2,ut,h.q.hL,h.q.hX,wax1,q1,ie,bzero,ge8]
     ·linarith only[j6,h.q.hi,cm,q5,h.q.he.1,j5,high.eq,lm,q2,ut,h.q.hL,h.q.hX,wax1,q1,ie,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hi,high.eq,h.q.he.1,f5,h.q.ha,lm,h.b0,ie,h.so,h.pay.pos,av,bone,h.q.hL,h.q.hX,y,y2,bzero,j5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hi,f5,h.q.he.1,h.q.ha,lm,high.eq,h.b0,ie,h.so,h.pay.pos,av,bone,h.q.hL,h.q.hX,y,y2,bzero,j5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hi,high.eq,h.q.he.1,h.q.ha,f5,lm,h.b0,ie,h.so,h.pay.pos,av,bone,h.q.hL,h.q.hX,y,y2,bzero,j5]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

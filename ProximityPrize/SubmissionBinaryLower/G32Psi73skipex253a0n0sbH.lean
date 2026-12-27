import ProximityPrize.SubmissionBinaryLower.Narrow73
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
theorem G32Psi73skipex253a0n0sbH:JRulesB72 .e .skip 32 ⟨82243511110730871489925480376874974592,74352864479665750494591258726472098368,-89851683621163432849059317724548610688,17244397258189797572638291359372800172,50087481088505711557713136359972239188,-67331878346695509130351427719345039360,-20187040780313488505643651303360706388,0,6425257005846968656590867086453965725,61359687876995339423324960062838139776,1495022015409611152603474252830576640,-14950220154096111526034742528305766400,-20187040780313488505643651303360706388,0,447849976397462366504674710030972895,1252060312467378481427610491274409162,1577870025491729496479760331938758246⟩ 0 109657426973984531756069500491190777:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y9:=h.pay.pos;have o0:=h.q.he.1;have o2:=h.q.hv.1;have o3:=h.q.hv.2;have o4:=h.q.hc;have o5:=h.q.hL;have o6:=h.q.hi;have o7:=h.q.hr;have o9:=h.q.hX;have t1:=h.limit;have t3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q3,f2,f9⟩|⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3⟩
  ·have jetCostZ:=pickZero73_0 (by decide) q2 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨q9,q5,q6,j9⟩|⟨q9,q5,q6,j9,g7⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[q2,o6,erz,o2,o4,t3,ezr,y9,q0,q3,f2,f9,j9,bzero]
    ·linarith only[q2,re,erz,ezr,o4,t3,o6,y9,bone,un,q3,f2,f9,j9,q0]
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[q2,o6,erz,o2,o4,t3,ezr,y9,q0,q3,f2,f9,g7,bzero]
    ·linarith only[q2,re,erz,ezr,o4,t3,o6,y9,bone,un,q0,q3,f2,f9,g7]
  ·have jetCostZ:=pickZero73_1 (by decide) q2 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨q9,q5⟩|⟨q9,q5,q6⟩
   ·rcases h.fix with q0|⟨q0,j6,f1⟩
    ·rcases h.noGPay with j0|⟨j0,f5⟩|j0
     ·rcases h.zeros60 with ⟨q8,j1⟩|⟨q8,j1⟩|⟨q8,j1,j3,q7⟩|⟨q8,j1,j3,q7⟩|⟨q8,j1,j3,q7⟩|⟨q8,j1,j3,q7⟩|⟨q8,j1,j3,q7⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[o2,h.so,t1,o3,o4,h.b0,j1,y9,q0,ut,o5,o9,q3,j0,q5,bzero,q2]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j7⟩|q1|q1|q1
       ·exfalso;linarith only[q1,q0]
       ·exfalso;linarith only[q1,j1]
       ·linarith only[q7,ezr,o2,erz,o4,t3,hz.hw,j3,q0,un,o5,o9,q3,q1,q5,bzero,q2]
       ·linarith only[q1,erz,o3,o4,t3,hz.hw,o0,q0,ut,o5,o9,q3,t1,q5,bzero,q2]
       ·linarith only[t1,o3,o2,o4,t3,ezr,erz,j7,q0,o5,o9,q3,o0,q5,bzero,q2]
       ·linarith only[q1,o3,o2,ezr,erz,o4,t3,o0,j3,q0,ut,o5,o9,q3,q5,bzero,q2]
       ·linarith only[q1,o2,ezr,t1,o4,t3,o0,erz,q0,o5,o9,q3,o3,q5,bzero,q2]
       ·linarith only[q1,o2,ezr,t1,o4,t3,o0,erz,q0,o5,o9,q3,o3,q5,bzero,q2]
      ·rcases h.zero66 with q1|q1|q1|q1
       ·exfalso;linarith only[q1,q0]
       ·exfalso;linarith only[j1,q1]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j8⟩|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[j1,q4]
        ·linarith only[q7,o7,q0,o4,t3,ezr,erz,un,j0,o2,o5,o9,q3,q4,q5,bzero,q2]
        ·linarith only[q4,hz.hw,t1,ut,o4,t3,o3,erz,q0,o5,o9,q3,o0,q5,bzero,q2]
        ·linarith only[t1,j8,o3,o0,o4,t3,erz,o2,q0,ut,o5,o9,q3,o7,q5,bzero,q2]
        ·linarith only[q4,o0,q7,o7,o4,t3,erz,o2,q0,ut,o5,o9,q3,o3,q5,bzero,q2]
        ·linarith only[q4,o0,o2,o7,o4,t3,erz,t1,q0,ut,o5,o9,q3,o3,q5,bzero,q2]
        ·linarith only[q4,o0,t1,o7,o4,t3,erz,o2,q0,ut,o5,o9,q3,o3,q5,bzero,q2]
       ·linarith only[q7,q1,ez,j0,o4,t3,o3,j3,q0,ut,o5,o9,q3,erz,q5,bzero,q2]
      ·linarith only[q7,o3,ez,o2,o4,t3,erz,j3,q0,ut,o5,o9,q3,o7,q5,bzero,q2]
      ·rcases h.vCases with q1|⟨q1,j7,g0,f7,g1,g2⟩
       ·rcases h.zero66 with q4|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[j1,q4]
        ·rcases h.alignedZero73 q8 j1 with ⟨j5,alignedPay⟩|⟨⟨j5,f8⟩,alignedPay⟩|⟨j5,alignedPay⟩|⟨j5,alignedPay⟩|⟨j5,alignedPay⟩
         ·rcases alignedPay with j4|j4
          ·linarith only[q7,erz,re,j4,o4,t3,ezr,q1,j0,q0,o5,o9,q3,o7,q5,bzero,q2]
          ·linarith only[j4,o0,o2,t1,o4,t3,q0,erz,ut,o5,o9,q3,o3,q5,bzero,q2]
         ·rcases alignedPay with j4|⟨j4,f6⟩
          ·linarith only[q7,j4,j0,erz,o2,o4,t3,ezr,q0,un,o5,o9,q3,o7,q5,bzero,q2]
          ·linarith only[erz,o3,t1,o0,o4,t3,ezr,f6,q0,o2,o5,o9,q3,q5,bzero,q2]
         ·linarith only[q7,j5,o2,hz.hw,o4,t3,erz,o3,o7,q0,ut,o5,o9,q3,q5,bzero,q2]
         ·rcases alignedPay with j4|j4
          ·linarith only[q7,erz,o2,o7,o4,t3,ezr,j0,q0,un,o5,o9,q3,j4,q5,bzero,q2]
          ·linarith only[j4,hz.hw,o2,o3,o4,t3,erz,t1,o7,q0,ut,o5,o9,q3,q5,bzero,q2]
         ·rcases alignedPay with j4|j4
          ·linarith only[q7,erz,q0,un,o4,t3,o2,j0,ezr,o7,o5,o9,q3,j4,q5,bzero,q2]
          ·linarith only[j4,hz.hw,o3,o4,t3,erz,t1,o7,q0,ut,o5,o9,q3,o2,q5,bzero,q2]
        ·linarith only[q7,ez,j3,j0,o4,t3,q1,q4,erz,q0,ut,o5,o9,q3,q5,bzero,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
        exfalso;linarith only[vw,o0,j0,q1,vr,j3,o3,q2]
      ·rcases h.zero66 with q1|q1|q1|q1
       ·exfalso;linarith only[q1,q0]
       ·exfalso;linarith only[j1,q1]
       ·rcases h.vCases with q4|⟨q4,j8,g8,g3,g9,y0⟩
        ·rcases h.alignedZero73 q8 j1 with ⟨j5,alignedPay⟩|⟨⟨j5,f8⟩,alignedPay⟩|⟨j5,alignedPay⟩|⟨j5,alignedPay⟩|⟨j5,alignedPay⟩
         ·rcases alignedPay with j4|j4
          ·linarith only[q7,erz,j4,q4,o4,t3,q0,re,j0,ezr,o5,o9,q3,o7,q5,bzero,q2]
          ·linarith only[j4,ut,t1,o4,t3,q0,erz,o2,o0,o5,o9,q3,o3,q5,bzero,q2]
         ·rcases alignedPay with j4|⟨j4,f6⟩
          ·linarith only[q7,erz,o7,re,o4,t3,ezr,j0,q0,un,o5,o9,q3,j4,q5,bzero,q2]
          ·linarith only[f6,t1,o0,o4,t3,ezr,o3,q0,o2,o5,o9,q3,erz,q5,bzero,q2]
         ·linarith only[q7,j5,o2,o4,t3,erz,o3,o7,q0,ut,o5,o9,q3,hz.hw,q5,bzero,q2]
         ·rcases alignedPay with j4|j4
          ·linarith only[q7,erz,o2,o7,o4,t3,ezr,j0,q0,un,o5,o9,q3,j4,q5,bzero,q2]
          ·linarith only[t1,j4,o2,o4,t3,erz,o3,o7,q0,ut,o5,o9,q3,hz.hw,q5,bzero,q2]
         ·rcases alignedPay with j4|j4
          ·linarith only[q7,erz,o2,o7,o4,t3,ezr,j0,q0,un,o5,o9,q3,j4,q5,bzero,q2]
          ·linarith only[t1,j4,o2,o4,t3,erz,o3,o7,q0,ut,o5,o9,q3,hz.hw,q5,bzero,q2]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
         exfalso;linarith only[o0,j0,q4,vr,vw,j3,o3,q2]
       ·linarith only[q7,ez,o3,j0,o4,t3,erz,q1,j3,q0,ut,o5,o9,q3,q5,bzero,q2]
     ·exfalso;linarith only[q0,j0]
     ·rcases h.zeros60 with ⟨q8,j1⟩|⟨q8,j1⟩|⟨q8,j1,j3,q7⟩|⟨q8,j1,j3,q7⟩|⟨q8,j1,j3,q7⟩|⟨q8,j1,j3,q7⟩|⟨q8,j1,j3,q7⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[j0,t1,ez,ezr,q0,o4,t3,j1,o0,o5,o9,q3,o6,q5,bzero,q2]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j7⟩|q1|q1|q1
       ·exfalso;linarith only[q1,q0]
       ·exfalso;linarith only[j1,q1]
       ·linarith only[q7,ezr,o2,erz,o4,t3,hz.hw,j3,q0,un,o5,o9,q3,q1,q5,bzero,q2]
       ·linarith only[q1,erz,o3,o4,t3,hz.hw,o0,q0,ut,o5,o9,q3,t1,q5,bzero,q2]
       ·linarith only[q1,un,erz,o4,t3,ezr,t1,o3,q0,o7,o5,o9,q3,o2,q5,bzero,q2]
       ·linarith only[q1,o3,o2,ezr,erz,o4,t3,o0,j3,q0,ut,o5,o9,q3,q5,bzero,q2]
       ·linarith only[q1,o3,o4,t3,o0,erz,o2,ezr,q0,o5,o9,q3,t1,q5,bzero,q2]
       ·linarith only[q1,q0,ezr,t1,o3,o4,t3,o0,erz,o5,o9,q3,o2,q5,bzero,q2]
      ·rcases h.zero66 with q1|q1|q1|q1
       ·exfalso;linarith only[q1,q0]
       ·exfalso;linarith only[j1,q1]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j8⟩|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[j1,q4]
        ·rcases h.zero67 with j5|j5|j5|⟨j5,f8⟩|j5|j5|j5
         ·exfalso;linarith only[j5,q0]
         ·exfalso;linarith only[j5,j1]
         ·linarith only[q7,o7,o0,erz,o4,t3,ezr,j5,q0,o2,o5,o9,q3,q4,q5,bzero,q2]
         ·linarith only[q7,f8,o0,o7,o4,t3,ezr,erz,q0,o2,o5,o9,q3,q4,q5,bzero,q2]
         ·linarith only[q7,j5,o0,o7,o4,t3,ezr,erz,q0,o2,o5,o9,q3,q4,q5,bzero,q2]
         ·linarith only[j5,o7,o0,erz,o4,t3,ezr,q7,q0,o2,o5,o9,q3,q4,q5,bzero,q2]
         ·linarith only[j5,o0,q7,o7,o4,t3,ezr,erz,q0,o2,o5,o9,q3,q4,q5,bzero,q2]
        ·linarith only[q4,erz,ez,o4,t3,o0,o2,q0,ut,o5,o9,q3,t1,q5,bzero,q2]
        ·linarith only[t1,j8,erz,ez,o4,t3,o0,o7,o2,q0,o5,o9,q3,ut,q5,bzero,q2]
        ·linarith only[q4,erz,o0,q7,o4,t3,o2,o3,ezr,q0,o5,o9,q3,o7,q5,bzero,q2]
        ·linarith only[q4,erz,o0,o3,o4,t3,ut,t1,o2,q0,o5,o9,q3,o7,q5,bzero,q2]
        ·linarith only[q4,o0,t1,erz,o4,t3,ut,o3,o2,q0,o5,o9,q3,o7,q5,bzero,q2]
       ·linarith only[q7,q1,o2,erz,o4,t3,o6,q0,un,h.q.he.2,o5,o9,q3,ezr,q5,bzero,q2]
      ·linarith only[q7,o3,ez,o2,o4,t3,erz,j3,q0,ut,o5,o9,q3,o7,q5,bzero,q2]
      ·rcases h.alignedZero73 q8 j1 with ⟨q1,alignedPay⟩|⟨⟨q1,j7⟩,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩
       ·rcases alignedPay with q4|q4
        ·linarith only[q7,hz.hw,ut,o0,o4,t3,q1,o7,q0,erz,o5,o9,q3,q4,q5,bzero,q2]
        ·linarith only[q4,t1,o2,o0,o4,t3,o3,erz,q0,ut,o5,o9,q3,q5,bzero,q2]
       ·rcases alignedPay with q4|⟨q4,j8⟩
        ·linarith only[q4,j7,o7,q1,erz,o4,t3,ezr,q0,o2,o5,o9,q3,o0,q5,bzero,q2]
        ·linarith only[o3,j8,t1,erz,o4,t3,ezr,q0,o2,o5,o9,q3,o0,q5,bzero,q2]
       ·linarith only[q7,q1,o2,hz.hw,o4,t3,erz,o3,o7,q0,ut,o5,o9,q3,q5,bzero,q2]
       ·rcases alignedPay with q4|q4
        ·linarith only[q7,q1,o0,o7,o4,t3,ezr,erz,q0,o2,o5,o9,q3,q4,q5,bzero,q2]
        ·linarith only[q4,hz.hw,o2,o3,o4,t3,erz,t1,o7,q0,ut,o5,o9,q3,q5,bzero,q2]
       ·rcases alignedPay with q4|q4
        ·linarith only[q7,q1,q0,o2,o4,t3,o0,erz,ezr,o7,o5,o9,q3,q4,q5,bzero,q2]
        ·linarith only[q4,hz.hw,o3,o4,t3,erz,t1,o7,q0,ut,o5,o9,q3,o2,q5,bzero,q2]
      ·rcases h.alignedZero73 q8 j1 with ⟨q1,alignedPay⟩|⟨⟨q1,j7⟩,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩
       ·rcases alignedPay with q4|q4
        ·linarith only[q7,hz.hw,ut,o0,o4,t3,q1,o7,q0,erz,o5,o9,q3,q4,q5,bzero,q2]
        ·linarith only[q4,t1,o2,o0,o4,t3,o3,erz,q0,ut,o5,o9,q3,q5,bzero,q2]
       ·rcases alignedPay with q4|⟨q4,j8⟩
        ·linarith only[q7,j7,o7,o0,o4,t3,ezr,erz,q0,o2,o5,o9,q3,q4,q5,bzero,q2]
        ·linarith only[j8,t1,o0,o4,t3,ezr,erz,q0,o2,o5,o9,q3,o3,q5,bzero,q2]
       ·linarith only[q7,q1,o2,o4,t3,erz,o3,o7,q0,ut,o5,o9,q3,hz.hw,q5,bzero,q2]
       ·rcases alignedPay with q4|q4
        ·linarith only[q7,q1,o0,o7,o4,t3,ezr,erz,q0,o2,o5,o9,q3,q4,q5,bzero,q2]
        ·linarith only[t1,q4,o2,o4,t3,erz,o3,o7,q0,ut,o5,o9,q3,hz.hw,q5,bzero,q2]
       ·rcases alignedPay with q4|q4
        ·linarith only[q7,q1,o0,o7,o4,t3,ezr,erz,q0,o2,o5,o9,q3,q4,q5,bzero,q2]
        ·linarith only[t1,q4,o2,o4,t3,erz,o3,o7,q0,ut,o5,o9,q3,hz.hw,q5,bzero,q2]
    ·linarith only[f1,hz.hw,o0,az,ez,o4,t3,bone,ezr,y9,erz,un,o5,o9,q3,q5,q2]
   ·rcases h.fix with q0|⟨q0,j6,f1⟩
    ·rcases h.noGPay with j0|⟨j0,f5⟩|j0
     ·rcases h.zeros60 with ⟨q8,j1⟩|⟨q8,j1⟩|⟨q8,j1,j3,q7⟩|⟨q8,j1,j3,q7⟩|⟨q8,j1,j3,q7⟩|⟨q8,j1,j3,q7⟩|⟨q8,j1,j3,q7⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[o2,h.so,t1,o3,o4,h.b0,j1,y9,q0,ut,o5,o9,q3,j0,q6,bzero,q2]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j7⟩|q1|q1|q1
       ·exfalso;linarith only[q1,q0]
       ·exfalso;linarith only[q1,j1]
       ·linarith only[ezr,o2,erz,o4,t3,hz.hw,j3,q0,un,q7,o5,o9,q3,q1,q6,bzero,q2]
       ·linarith only[erz,o3,o4,t3,hz.hw,o0,q0,ut,q1,o5,o9,q3,t1,q6,bzero,q2]
       ·linarith only[o3,o2,o4,t3,ezr,erz,j7,q0,t1,o5,o9,q3,o0,q6,bzero,q2]
       ·linarith only[o3,o2,ezr,erz,o4,t3,o0,j3,q0,ut,q1,o5,o9,q3,q6,bzero,q2]
       ·linarith only[o2,ezr,t1,o4,t3,o0,erz,q0,q1,o5,o9,q3,o3,q6,bzero,q2]
       ·linarith only[o2,ezr,t1,o4,t3,o0,erz,q0,q1,o5,o9,q3,o3,q6,bzero,q2]
      ·rcases h.zero66 with q1|q1|q1|q1
       ·exfalso;linarith only[q1,q0]
       ·exfalso;linarith only[j1,q1]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j8⟩|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[j1,q4]
        ·linarith only[o7,q0,o4,t3,ezr,erz,un,j0,o2,q7,o5,o9,q3,q4,q6,bzero,q2]
        ·linarith only[hz.hw,t1,ut,o4,t3,o3,erz,q0,q4,o5,o9,q3,o0,q6,bzero,q2]
        ·linarith only[j8,o3,o0,o4,t3,erz,o2,q0,ut,t1,o5,o9,q3,o7,q6,bzero,q2]
        ·linarith only[o0,q7,o7,o4,t3,erz,o2,q0,ut,q4,o5,o9,q3,o3,q6,bzero,q2]
        ·linarith only[o0,o2,o7,o4,t3,erz,t1,q0,ut,q4,o5,o9,q3,o3,q6,bzero,q2]
        ·linarith only[o0,t1,o7,o4,t3,erz,o2,q0,ut,q4,o5,o9,q3,o3,q6,bzero,q2]
       ·linarith only[q1,ez,j0,o4,t3,o3,j3,q0,ut,q7,o5,o9,q3,erz,q6,bzero,q2]
      ·linarith only[o3,ez,o2,o4,t3,erz,j3,q0,ut,q7,o5,o9,q3,o7,q6,bzero,q2]
      ·rcases h.vCases with q1|⟨q1,j7,g0,f7,g1,g2⟩
       ·rcases h.zero66 with q4|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[j1,q4]
        ·rcases h.alignedZero73 q8 j1 with ⟨j5,alignedPay⟩|⟨⟨j5,f8⟩,alignedPay⟩|⟨j5,alignedPay⟩|⟨j5,alignedPay⟩|⟨j5,alignedPay⟩
         ·rcases alignedPay with j4|j4
          ·linarith only[erz,re,j4,o4,t3,ezr,q1,j0,q0,q7,o5,o9,q3,o7,q6,bzero,q2]
          ·linarith only[j4,o0,o2,t1,o4,t3,q0,erz,ut,o5,o9,q3,o3,q6,bzero,q2]
         ·rcases alignedPay with j4|⟨j4,f6⟩
          ·linarith only[j4,j0,erz,o2,o4,t3,ezr,q0,un,q7,o5,o9,q3,o7,q6,bzero,q2]
          ·linarith only[erz,o3,t1,o0,o4,t3,ezr,f6,q0,o2,o5,o9,q3,q6,bzero,q2]
         ·linarith only[j5,o2,hz.hw,o4,t3,erz,o3,o7,q0,ut,q7,o5,o9,q3,q6,bzero,q2]
         ·linarith only[j5,o2,hz.hw,o4,t3,erz,o3,o7,q0,ut,t1,o5,o9,q3,q6,bzero,q2]
         ·linarith only[j5,q0,o2,o4,t3,o3,o7,erz,hz.hw,t1,o5,o9,q3,ut,q6,bzero,q2]
        ·linarith only[ez,j3,j0,o4,t3,q1,q4,erz,q0,ut,q7,o5,o9,q3,q6,bzero,q2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
        exfalso;linarith only[vw,o0,j0,q1,vr,j3,o3,q2]
      ·rcases h.zero66 with q1|q1|q1|q1
       ·exfalso;linarith only[q1,q0]
       ·exfalso;linarith only[j1,q1]
       ·rcases h.vCases with q4|⟨q4,j8,g8,g3,g9,y0⟩
        ·rcases h.alignedZero73 q8 j1 with ⟨j5,alignedPay⟩|⟨⟨j5,f8⟩,alignedPay⟩|⟨j5,alignedPay⟩|⟨j5,alignedPay⟩|⟨j5,alignedPay⟩
         ·rcases alignedPay with j4|j4
          ·linarith only[erz,j4,q4,o4,t3,q0,re,j0,ezr,q7,o5,o9,q3,o7,q6,bzero,q2]
          ·linarith only[j4,ut,t1,o4,t3,q0,erz,o2,o0,o5,o9,q3,o3,q6,bzero,q2]
         ·rcases alignedPay with j4|⟨j4,f6⟩
          ·linarith only[erz,o7,re,o4,t3,ezr,j0,q0,un,q7,o5,o9,q3,j4,q6,bzero,q2]
          ·linarith only[t1,o0,o4,t3,ezr,o3,q0,o2,f6,o5,o9,q3,erz,q6,bzero,q2]
         ·linarith only[j5,o2,o4,t3,erz,o3,o7,q0,ut,q7,o5,o9,q3,hz.hw,q6,bzero,q2]
         ·linarith only[j5,o2,o4,t3,erz,o3,o7,q0,ut,t1,o5,o9,q3,hz.hw,q6,bzero,q2]
         ·linarith only[j5,o2,o4,t3,erz,o3,o7,q0,ut,t1,o5,o9,q3,hz.hw,q6,bzero,q2]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
         exfalso;linarith only[o0,j0,q4,vr,vw,j3,o3,q2]
       ·linarith only[ez,o3,j0,o4,t3,erz,q1,j3,q0,ut,q7,o5,o9,q3,q6,bzero,q2]
     ·exfalso;linarith only[q0,j0]
     ·rcases h.zeros60 with ⟨q8,j1⟩|⟨q8,j1⟩|⟨q8,j1,j3,q7⟩|⟨q8,j1,j3,q7⟩|⟨q8,j1,j3,q7⟩|⟨q8,j1,j3,q7⟩|⟨q8,j1,j3,q7⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[t1,ez,ezr,q0,o4,t3,j1,o0,j0,o5,o9,q3,o6,q6,bzero,q2]
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j7⟩|q1|q1|q1
       ·exfalso;linarith only[q1,q0]
       ·exfalso;linarith only[j1,q1]
       ·linarith only[ezr,o2,erz,o4,t3,hz.hw,j3,q0,un,q7,o5,o9,q3,q1,q6,bzero,q2]
       ·linarith only[erz,o3,o4,t3,hz.hw,o0,q0,ut,q1,o5,o9,q3,t1,q6,bzero,q2]
       ·linarith only[un,erz,o4,t3,ezr,t1,o3,q0,o7,q1,o5,o9,q3,o2,q6,bzero,q2]
       ·linarith only[o3,o2,ezr,erz,o4,t3,o0,j3,q0,ut,q1,o5,o9,q3,q6,bzero,q2]
       ·linarith only[o3,o4,t3,o0,erz,o2,ezr,q0,q1,o5,o9,q3,t1,q6,bzero,q2]
       ·linarith only[q0,ezr,t1,o3,o4,t3,o0,erz,q1,o5,o9,q3,o2,q6,bzero,q2]
      ·rcases h.zero66 with q1|q1|q1|q1
       ·exfalso;linarith only[q1,q0]
       ·exfalso;linarith only[q1,j1]
       ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j8⟩|q4|q4|q4
        ·exfalso;linarith only[q4,q0]
        ·exfalso;linarith only[j1,q4]
        ·linarith only[o7,o2,erz,o4,t3,ezr,o6,q0,un,q7,o5,o9,q3,q4,q6,bzero,q2]
        ·linarith only[erz,ez,o4,t3,o0,o2,q0,ut,q4,o5,o9,q3,t1,q6,bzero,q2]
        ·linarith only[j8,erz,ez,o4,t3,o0,o7,o2,q0,t1,o5,o9,q3,ut,q6,bzero,q2]
        ·linarith only[erz,o0,q7,o4,t3,o2,o3,ezr,q0,q4,o5,o9,q3,o7,q6,bzero,q2]
        ·linarith only[erz,o0,o3,o4,t3,ut,t1,o2,q0,q4,o5,o9,q3,o7,q6,bzero,q2]
        ·linarith only[o0,t1,erz,o4,t3,ut,o3,o2,q0,q4,o5,o9,q3,o7,q6,bzero,q2]
       ·linarith only[q1,o2,erz,o4,t3,o6,q0,un,h.q.he.2,q7,o5,o9,q3,ezr,q6,bzero,q2]
      ·linarith only[o3,ez,o2,o4,t3,erz,j3,q0,ut,q7,o5,o9,q3,o7,q6,bzero,q2]
      ·rcases h.alignedZero73 q8 j1 with ⟨q1,alignedPay⟩|⟨⟨q1,j7⟩,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩
       ·rcases alignedPay with q4|q4
        ·linarith only[hz.hw,ut,o0,o4,t3,q1,o7,q0,erz,q7,o5,o9,q3,q4,q6,bzero,q2]
        ·linarith only[q4,t1,o2,o0,o4,t3,o3,erz,q0,ut,o5,o9,q3,q6,bzero,q2]
       ·rcases alignedPay with q4|⟨q4,j8⟩
        ·linarith only[j7,o7,q1,erz,o4,t3,ezr,q0,o2,q4,o5,o9,q3,o0,q6,bzero,q2]
        ·linarith only[j8,t1,erz,o4,t3,ezr,q0,o2,o3,o5,o9,q3,o0,q6,bzero,q2]
       ·linarith only[q1,o2,hz.hw,o4,t3,erz,o3,o7,q0,ut,q7,o5,o9,q3,q6,bzero,q2]
       ·linarith only[q1,o2,hz.hw,o4,t3,erz,o3,o7,q0,ut,t1,o5,o9,q3,q6,bzero,q2]
       ·linarith only[q1,q0,o2,o4,t3,o3,o7,erz,hz.hw,t1,o5,o9,q3,ut,q6,bzero,q2]
      ·rcases h.alignedZero73 q8 j1 with ⟨q1,alignedPay⟩|⟨⟨q1,j7⟩,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩
       ·rcases alignedPay with q4|q4
        ·linarith only[hz.hw,ut,o0,o4,t3,q1,o7,q0,erz,q7,o5,o9,q3,q4,q6,bzero,q2]
        ·linarith only[q4,t1,o2,o0,o4,t3,o3,erz,q0,ut,o5,o9,q3,q6,bzero,q2]
       ·rcases alignedPay with q4|⟨q4,j8⟩
        ·linarith only[j7,o7,o0,o4,t3,ezr,erz,q0,o2,q7,o5,o9,q3,q4,q6,bzero,q2]
        ·linarith only[j8,t1,o0,o4,t3,ezr,erz,q0,o2,o5,o9,q3,o3,q6,bzero,q2]
       ·linarith only[q1,o2,o4,t3,erz,o3,o7,q0,ut,q7,o5,o9,q3,hz.hw,q6,bzero,q2]
       ·linarith only[q1,o2,o4,t3,erz,o3,o7,q0,ut,t1,o5,o9,q3,hz.hw,q6,bzero,q2]
       ·linarith only[q1,o2,o4,t3,erz,o3,o7,q0,ut,t1,o5,o9,q3,hz.hw,q6,bzero,q2]
    ·linarith only[hz.hw,o0,az,ez,o4,t3,bone,ezr,y9,erz,un,f1,o5,o9,q3,q6,q2]
  ·have jetCostZ:=pickZero73_2 (by decide) q2 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨q9,q5⟩
   ·rcases h.noGPay with q0|⟨q0,j6⟩|q0
    ·linarith only[o2,ez,az,hz.hw,o4,t3,q0,o3,y9,um,bone,o5,o9,q3,q5,bzero,q2]
    ·linarith only[j6,hz.hw,ez,az,o7,o4,t3,erz,o3,bone,ezr,o5,o9,q3,q5,h.pay.floor,q2]
    ·rcases h.fix with j0|⟨j0,f5,f3⟩
     ·rcases h.zeros60 with ⟨q8,j1⟩|⟨q8,j1⟩|⟨q8,j1,j3,q7⟩|⟨q8,j1,j3,q7⟩|⟨q8,j1,j3,q7⟩|⟨q8,j1,j3,q7⟩|⟨q8,j1,j3,q7⟩
      ·exfalso;linarith only[q8,j0]
      ·linarith only[q0,t1,ez,ezr,j0,o4,t3,j1,o0,o5,o9,q3,o6,q5,bzero,q2]
      ·linarith only[q7,erz,o2,o3,o4,t3,hz.hw,t1,j0,ut,o5,o9,q3,q5,bzero,q2]
      ·linarith only[q7,ezr,ez,erz,o4,t3,o2,j0,un,h.q.he.2,o5,o9,q3,t1,q5,bzero,q2]
      ·linarith only[q7,o3,o2,erz,o4,t3,j3,ez,j0,ut,o5,o9,q3,o7,q5,bzero,q2]
      ·linarith only[q7,q0,ez,erz,o4,t3,ezr,o6,j0,o5,o9,q3,t1,q5,bzero,q2]
      ·linarith only[q7,erz,ez,o6,o4,t3,ezr,j0,o0,o5,o9,q3,t1,q5,bzero,q2]
     ·linarith only[f3,hz.hw,ez,az,o7,o4,t3,erz,o3,bone,o5,o9,q3,ezr,q5,q0,q2]
  ·have jetCostZ:=pickZero73_3 (by decide) q2 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨q9,q5⟩
   ·rcases h.noGPay with q0|⟨q0,j6⟩|q0
    ·exfalso;linarith only[az,o0,q0,hz.hw,h.b0,o2,o3,h.so,q2]
    ·linarith only[j6,hz.hw,ez,az,o7,o4,t3,erz,o3,bone,ezr,o5,o9,q3,q5,h.pay.floor,q2]
    ·linarith only[q0,ez,az,hz.hw,o4,t3,erz,o2,bone,o5,o9,q3,ezr,q5,bzero,q2]
  ·have jetCostZ:=pickZero73_4 (by decide) q2 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨q9,q5,q6⟩|⟨q9,q5,q6⟩|⟨q9,q5⟩
   ·linarith only[kz,kwz,o6,o4,t3,ez,uk,y9,bone,o5,q5,q3,uv,q6,bzero,q2]
   ·linarith only[kz,kwz,o6,o4,t3,ez,uk,y9,bone,o5,o9,q3,uv,q6,bzero,q2]
   ·linarith only[ez,kwz,o4,t3,o6,uk,y9,uv,bone,o5,o9,q3,kz,q5,bzero,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.floor;have y9:=h.pay.pos;have o1:=h.q.he.2;have o3:=h.q.hv.2;have o4:=h.q.hc;have o5:=h.q.hL;have o6:=h.q.hi;have o9:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3,f2⟩|⟨q2,q3,f2⟩|⟨q2,q3⟩
  ·rcases hf with q9|q9
   ·linarith only[o6,q9,o1,h.q.hK,h.so,o4,h.bi,o3,y9,bone,o5,o9,q3,uv,jetCost,bzero,hg]
   ·linarith only[q2,q9,o1,h.so,h.q.ha,o4,h.b0,o6,h.q.hv.1,y9,av,bone,o5,o9,q3,jetCost,bzero,hg]
  ·rcases h.far1 hg more q2 with q9|q9
   ·rcases hf with q0|q0
    ·linarith only[h.so,q2,o3,o6,o4,h.b0,o1,q0,y9,uv,bone,o5,q9,q3,jetCost,bzero,hg]
    ·linarith only[h.so,q2,o1,h.q.hv.1,o6,o4,h.b0,av,q0,y9,bone,un,o5,q9,q3,jetCost,bzero,hg]
   ·linarith only[h.so,q2,o3,o6,gr,o1,h.b0,cm,y9,uv,bone,o5,o9,q3,jetCost,bzero,q9]
  ·rcases id hp with q9|⟨q9,q5⟩|q9
   ·exfalso;linarith only[q9,q2]
   ·rcases hf with q0|q0
    ·linarith only[y9,h.so,q0,o1,o6,o4,h.b0,hg,o3,uv,bone,q5,o9,f2,jetCost,bzero,q2]
    ·linarith only[y9,h.so,q0,h.q.he.1,her,o6,o4,h.b0,av,hg,un,bone,q5,o9,f2,jetCost,bzero,q9]
   ·linarith only[hw,y8,ie,o1,her,gr,h.bi,av,cm,o6,uv,bone,o5,o9,f2,jetCost,bzero,q9]
  ·linarith only[hw,y8,ie,av,o1,her,gr,h.bi,bone,cm,uv,o6,o5,o9,f2,jetCost,bzero,q2]
  ·linarith only[hw,y8,ie,av,o1,her,gr,h.bi,uv,cm,o6,bone,o5,o9,q3,jetCost,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y9:=h.pay.pos;have o1:=h.q.he.2;have o2:=h.q.hv.1;have o4:=h.q.hc;have o6:=h.q.hi;have t4:=h.b0;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j2|j2
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j2 cost cost jetCost (by decide) (by decide) (by decide)
   simp only[JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q9,q5⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,o1,t5,h.q.ha,q0,o4,t4,o6,o2,y9,av,bone,q9,hX,wax1,q5,lmu,bzero,hg]
    ·linarith only[t5,hk,h.q.hv.2,o6,q0,o4,t4,o1,y9,uv,bone,q9,hX,wax1,q5,lmu,bzero,hg]
   ·obtain ⟨q9,q5,q6,j9⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,o1,t5,h.q.ha,q0,o4,t4,o6,o2,y9,av,bone,wax3,q9,hg,j9,xmu,bzero,wax1]
    ·linarith only[t5,hk,h.q.hv.2,o6,q0,o4,t4,o1,y9,uv,bone,wax3,q9,hg,j9,xmu,bzero,wax1]
   ·obtain ⟨q9,q5,q6,j9⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,o1,t5,h.q.ha,q9,o4,t4,o6,o2,y9,av,bone,hg,q0,xmu,j9,lmu,bzero,wax3]
    ·linarith only[t5,hk,h.q.hv.2,o6,q9,o4,t4,o1,y9,uv,bone,hg,q0,xmu,j9,lmu,bzero,wax3]
   ·obtain ⟨q9,q5,q6⟩:=jetCell
    rcases nu with q0|q0
    ·linarith only[hk,ur,t5,ie,q0,j2,t4,o6,ue,y9,av,bone,q6,cm,xmu,re,lmu,bzero,wax2]
    ·have j0:=q0
     rcases splitGap53 h.modT (by decide) (0) with q8|q8
     ·rcases h.vCases with q1|⟨q1,j7,g0,f7,g1,g2⟩
      ·linarith only[h.q.hK,hk,ue,q1,j2,h.bi,h.q.hs,o6,y9,q8,q6,cm,wax0,ur,wax1,bzero,wax2]
      ·have vr:=hv q1
       linarith only[t5,hk,j2,t4,o6,o1,y9,uv,q8,q6,cm,wax0,rv,q1,wax1,bzero,wax2]
     ·linarith only[t5,hk,re,q8,o6,j2,h.q.hK,h.q.he.1,y9,bone,un,q6,cm,wax0,rv,wax1,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q9|q9
   ·rcases nu with q0|q0
    ·linarith only[hk,o1,t5,h.q.ha,q9,o2,t4,o6,cm,y9,av,bone,y,hX,xmu3,lmu3,y3,q0,bzero,j2]
    ·linarith only[cm,hk,q0,rv,q9,t5,t4,ue,h.q.he.1,xmu3,bone,y,o6,re,y9,av,y3,lmu3,bzero,j2]
   ·rcases nu with q0|q0
    ·linarith only[cm,hk,q9,o2,q0,t5,t4,un,o1,xmu,bone,xmu3,o6,lmu,y,av,y3,y9,bzero,j2]
    ·linarith only[t5,hk,o6,q9,ur,t4,cm,y9,ue,bone,y,rv,xmu3,lmu3,uv,y3,q0,bzero,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y8:=h.pay.floor;have y9:=h.pay.pos;have o0:=h.q.he.1;have o1:=h.q.he.2;have o2:=h.q.hv.1;have o3:=h.q.hv.2;have o4:=h.q.hc;have o5:=h.q.hL;have o6:=h.q.hi;have o8:=h.q.ha;have o9:=h.q.hX;have t3:=h.bi;have t4:=h.b0;have t5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j2|⟨j2,f4⟩|⟨j2,f4⟩|⟨j2,f4⟩
  ·have extraJ:=mainJ j2
   simp only[Main,JSpec72,eSpec] at extraJ
   have extra:=mainY j2
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one j2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,t4,o3,o2,t5,o8,wax0,hg]
   ·exfalso;linarith only[o2,hw,o3,o8,t5,t4,wax0,high.eq,hg]
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨q9,q5,q6⟩
    ·linarith only[hw,high.eq,bone,o2,t5,o8,o4,t4,av,hg,la,y9,wax1,o9,wax2,q6,bzero,wax0]
   ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨q9,q5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·rcases h.uCases with j0|⟨j0,f5,f3,g4,g5⟩
      ·rcases splitGap53 h.q.hp (by decide) (14) with q8|q8
       ·rcases step53 r (28) with q1|q1
        ·exfalso;linarith only[t5,high.eq,o2,o8,q1,t4,o3,hg,wax0]
        ·rcases h.vCases with q4|⟨q4,j8,g8,g3,g9,y0⟩
         ·linarith only[hg,q1,av,y9,la,o4,t4,q4,j0,wax0,high.eq,q0,o5,o9,wax1,q5,bzero,q8]
         ·exfalso;linarith only[hg,q8,g3,wax0,j8,high.eq,o1]
       ·linarith only[q8,j2,t5,o6,cm,t4,wax0,y9,uv,q0,o5,o9,wax1,j0,q5,bzero,ie]
      ·rcases step53 r (30) with q8|q8
       ·linarith only[o2,high.eq,o1,t5,f3,y9,o4,q8,wax0,hg,t4,um,q0,o5,o9,wax1,q5,bzero]
       ·linarith only[o1,q8,q0,cm,uv,j2,t4,wax0,t5,o6,o2,o5,o9,wax1,y9,q5,bzero]
     ·rcases splitGap53 h.q.hp (by decide) (14) with j0|j0
      ·linarith only[q0,high.eq,j0,o2,bone,o4,t4,un,hg,y9,la,t5,o5,o9,wax1,q5,av,wax0]
      ·linarith only[q0,j2,o1,o6,bone,t4,wax0,y9,un,j0,o5,o9,wax1,t5,q5,cm,ie]
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨q9,q5,q6,j9⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·rcases h.uCases with j0|⟨j0,f5,f3,g4,g5⟩
      ·rcases step53 r (25) with q8|q8
       ·linarith only[q8,high.eq,t4,o2,o8,o4,t5,y9,hg,la,av,q0,wax1,wax2,wax3,j9,bzero,wax0]
       ·rcases h.vCases with q1|⟨q1,j7,g0,f7,g1,g2⟩
        ·rcases splitGap53 h.q.hp (by decide) (12) with q4|q4
         ·exfalso;linarith only[q8,o1,q4]
         ·linarith only[q4,o6,t5,j0,cm,j2,t4,q1,o0,y9,q0,wax1,wax2,wax3,j9,bzero,wax0]
        ·linarith only[o1,t5,o6,j0,j7,y9,o4,av,t4,hg,high.eq,q0,wax1,wax2,wax3,j9,bzero,wax0]
      ·rcases step53 r (27) with q8|q8
       ·linarith only[o2,high.eq,t5,f3,o4,o1,q8,hg,y9,um,q0,wax1,wax2,wax3,t4,j9,bzero,wax0]
       ·linarith only[q8,o1,o2,y9,o6,j2,t4,uv,t5,cm,q0,wax1,wax2,wax3,j9,bzero,wax0]
     ·linarith only[bone,high.eq,t4,t5,la,q0,o4,o0,y9,hg,un,wax1,wax2,wax3,j9,av,wax0]
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨q9,q5,q6⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·rcases h.uCases with j0|⟨j0,f5,f3,g4,g5⟩
      ·rcases step53 r (22) with q8|q8
       ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
        ·exfalso;linarith only[o3,o2,q1,o8,high.eq,o1,t4,hg,t5,wax0]
        ·exfalso;linarith only[ie,high.eq,o2,q8,o8,t5,t4,hg,q1,wax0]
       ·rcases h.vCases with q1|⟨q1,j7,g0,f7,g1,g2⟩
        ·linarith only[o1,o6,q8,j0,j2,t4,q1,cm,y9,t5,q0,o5,wax1,wax2,q6,bzero,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (11) with q4|q4
         ·exfalso;linarith only[high.eq,j7,o1,f7,hg,q4,wax0]
         ·linarith only[high.eq,y8,q1,uv,cm,o6,j2,t3,q4,ie,q0,o5,wax1,wax2,j7,q6,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
       ·exfalso;linarith only[t5,t4,o2,f3,high.eq,q8,o1,hg,o3,wax0]
       ·rcases step53 k (21) with q1|q1
        ·linarith only[o2,y9,t5,j2,t4,q1,ie,q8,um,q0,o5,wax1,wax2,cm,q6,bzero,wax0]
        ·linarith only[q1,q8,high.eq,f3,o4,t3,uv,hg,o6,f5,q0,o5,wax1,wax2,y9,q6,bzero,wax0]
     ·rcases step53 r (22) with j0|j0
      ·linarith only[q0,o2,bone,o8,high.eq,o4,t4,y9,hg,t5,un,la,o5,wax1,wax2,q6,j0,wax0]
      ·linarith only[q0,high.eq,bone,t5,y9,la,o4,t4,hg,o6,un,j0,o5,wax1,wax2,q6,av,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se j2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extraJ with ⟨q9,q5,q6,j9⟩|⟨q9,q5,q6⟩|⟨q9,q5,q6⟩|⟨q9,q5⟩|⟨q9,q5,q6,j9⟩|⟨q9,q5,q6⟩|⟨q9,q5,q6,_⟩|⟨q9,q5⟩
     ·exfalso;linarith only[q9,wax0]
     ·exfalso;linarith only[q9,wax0]
     ·exfalso;linarith only[q9,wax0]
     ·exfalso;linarith only[q9,wax0]
     ·exfalso;linarith only[q9,wax0]
     ·exfalso;linarith only[q9,wax0]
     ·exfalso;linarith only[q9,wax0]
     ·rcases h.mains60 high with ⟨q0,j6⟩|⟨q0,j6,f1,f0⟩|⟨q0,j6,f1,f0⟩|⟨q0,j6,f1,f0,g6⟩|⟨q0,j6,f1,f0,g6⟩
      ·linarith only[j6,high.w2,o3,y8,ie,j2,t3,lm,cm,bone,av,o5,o9,y7,uv,q5,high.eq,wax0]
      ·rcases step53 p (213) with j0|j0
       ·linarith only[f0,o2,high.eq,o1,j6,j2,t3,cm,ie,q0,ut,o5,o9,y7,j0,q5,bzero,wax0]
       ·rcases h.vCases with q8|⟨q8,j1,j3,q7,y1,y2⟩
        ·rcases step53 e (0) with q1|q1
         ·linarith only[o6,j6,q1,o8,high.eq,j2,t3,cm,ie,f0,q0,ut,o5,o9,y7,q5,bzero,wax0]
         ·rcases step53 k (34) with q4|q4
          ·linarith only[j0,q4,lm,high.w2,high.eq,q1,j2,t3,av,cm,q0,o3,o5,o9,y7,q5,bzero,wax0]
          ·linarith only[q8,q1,q4,o8,high.eq,j2,t3,cm,f1,f0,q0,ut,o5,o9,y7,q5,bzero,wax0]
        ·linarith only[o1,q8,cm,high.eq,high.w2,o3,j2,t3,f0,uv,q0,o5,o9,y7,j1,q5,bzero,wax0]
      ·rcases h.vCases with j0|⟨j0,f5,f3,g4,g5,y4⟩
       ·linarith only[f0,cm,lm,j2,t3,o1,j6,j0,q0,ut,o5,o9,y7,high.eq,q5,bzero,wax0]
       ·exfalso;linarith only[o6,f1,high.w2,o1,j0,f5]
      ·linarith only[f0,o2,cm,high.eq,ie,j6,j2,t3,o0,lm,q0,ut,o5,o9,y7,q5,bzero,wax0]
      ·linarith only[f0,cm,o0,j6,high.eq,j2,t3,o2,lm,q0,ut,o5,o9,y7,ie,q5,bzero,wax0]
    ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨q9,q5⟩
     ·rcases h.mains60 high with ⟨q0,j6⟩|⟨q0,j6,f1,f0⟩|⟨q0,j6,f1,f0⟩|⟨q0,j6,f1,f0,g6⟩|⟨q0,j6,f1,f0,g6⟩
      ·linarith only[j6,av,o3,high.w2,ie,j2,t3,cm,high.eq,lm,bone,o5,o9,wax1,uv,q5,y8,ge8]
      ·linarith only[f0,high.eq,j6,lm,o2,j2,t3,cm,o1,high.w2,q0,ut,o5,o9,wax1,q5,bzero,ge8]
      ·linarith only[f0,o1,cm,high.w5,o3,j2,t3,high.w2,ut,uv,q0,o5,o9,wax1,high.eq,q5,bzero,ge8]
      ·linarith only[f0,lm,o0,high.eq,ie,j6,j2,t3,o2,cm,q0,ut,o5,o9,wax1,q5,bzero,ge8]
      ·linarith only[f0,o2,cm,j6,o0,j2,t3,high.eq,lm,q0,ut,o5,o9,wax1,ie,q5,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   rcases hb2 j2 with q9|⟨q9,q5⟩|q9
   ·linarith only[o2,high.eq,la,f4,o6,q9,t4,o0,t5,y9,av,bone,o5,o9,y,y3,bzero,j2]
   ·linarith only[t5,o6,av,f4,high.eq,la,t4,y9,j2,o0,bone,o2,q5,o9,y,y3,bzero,q9]
   ·linarith only[y9,q9,o6,lm,f4,high.eq,ie,t3,j2,high.w2,av,bone,o5,o9,y,uv,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   rcases hb3 j2 with q9|⟨q9,q5,q6⟩|q9
   ·linarith only[o2,f4,la,q9,o6,high.eq,t4,o0,t5,y9,av,bone,o5,o9,y,y3,bzero,j2]
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[y9,f4,o6,av,la,high.eq,lm,t4,o0,j2,q0,t5,q5,q6,y,y3,bzero,q9]
    ·linarith only[q0,f4,av,la,high.eq,high.w2,t4,bone,j2,un,y9,q5,q6,y,y3,o0,q9]
   ·linarith only[q9,j2,uv,lm,high.eq,ie,y8,t3,cm,high.w2,av,bone,o5,o9,y,o1,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   linarith only[av,o2,la,high.w2,f4,lm,t4,o6,t5,y9,bone,un,o5,o9,y,y3,bzero,cm]

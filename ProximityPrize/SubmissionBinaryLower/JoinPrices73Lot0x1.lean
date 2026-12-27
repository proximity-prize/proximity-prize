import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.ZeroJoin73
import ProximityPrize.SubmissionBinaryLower.PriceLive0x120q3N70
import ProximityPrize.SubmissionBinaryLower.Pay69PriceCaseG64y60N0
import ProximityPrize.SubmissionBinaryLower.AffineLocal0x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal2x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal3x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal4x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.LocalG64At64x65
import ProximityPrize.SubmissionBinaryLower.PointG64Psi63
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofF12863x49gen71s0r13
import ProximityPrize.SubmissionBinaryLower.PriceSiteG64y60
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.PriceLive1x89q3N70
import ProximityPrize.SubmissionBinaryLower.AffineLocal1x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.LocalG32At32x65
import ProximityPrize.SubmissionBinaryLower.PointG32Psi63
import ProximityPrize.SubmissionBinaryLower.PointG32Skip63
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG32y60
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
theorem pay71Shared64x74163:MixRules62 .psi 64 ⟨8200989720,7668656405,-8181173787,1695929472,4983229839,-6679143311,-1327955414,0,246197170,8080828429,149831501,209329420,-2663031107,100,253448289,0,11200867⟩ 258072692:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w3:=h.q.hr;have w8:=h.limit;have w9:=h.cz;have m0:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q4,f8,g9⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩
  ·have mixZ:=rootZero73 (by decide) q3 mix (by decide)
   obtain ⟨q0,q9,j4,j6⟩:=mixZ
   linarith only[t9,w1,m0,h.so,w9,t4,t1,un,ue,ezr,erz,q3,q4,g9,j6]
  ·have mixZ:=rootOne73 (by decide) q3 mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨q0,q9⟩:=mixZ
   rcases h.fix with q2|⟨q2,j0,j5⟩
   ·rcases h.noGPay with q1|⟨q1,j1⟩|q1
    ·linarith only[t9,w0,t5,t7,t8,m0,w9,t4,ut,erz,az,q3,q4,q9,q2,q1]
    ·exfalso;linarith only[q2,q1]
    ·rcases h.zeros60 with ⟨q6,j9⟩|⟨q6,j9⟩|⟨q6,j9,f1,f0⟩|⟨q6,j9,f1,f0⟩|⟨q6,j9,f1,f0⟩|⟨q6,j9,f1,f0⟩|⟨q6,j9,f1,f0⟩
     ·exfalso;linarith only[q2,q6]
     ·linarith only[t9,w0,t6,w1,m0,w9,w8,t1,un,ez,ezr,q3,q4,q9,q1,j9]
     ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f7⟩|q8|q8|q8
      ·exfalso;linarith only[q2,q8]
      ·exfalso;linarith only[j9,q8]
      ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q3,q4,q9,q2,f1,f0,q8]
      ·linarith only[t9,w0,t5,t7,w3,m0,w9,w8,ut,ez,erz,q3,q4,q9,q2,q8]
      ·linarith only[t9,w0,t7,w3,m0,w9,w8,ut,ezr,erz,q3,q4,q9,q2,q8,f7]
      ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,ut,erz,q3,q4,q9,q2,f1,q8]
      ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q3,q4,q9,q2,q8]
      ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q3,q4,q9,q2,q8]
     ·rcases h.zero66 with q8|q8|q8|q8
      ·exfalso;linarith only[q2,q8]
      ·exfalso;linarith only[j9,q8]
      ·rcases h.alignedZero73 q6 j9 with ⟨q7,alignedPay⟩|⟨⟨q7,f6⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
       ·rcases alignedPay with j3|j3
        ·linarith only[t9,w0,t5,w3,m0,w9,ut,erz,hz.hw,q3,q4,q9,q2,f0,q7,j3]
        ·linarith only[t9,w0,t5,t8,w3,m0,w9,w8,ut,erz,hz.hw,q3,q4,q9,q2,j3]
       ·rcases alignedPay with j3|⟨j3,y0⟩
        ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q3,q4,q9,q2,f0,f6,j3]
        ·linarith only[t9,w0,t8,w3,m0,w9,w8,ut,erz,q3,q4,q9,q2,q8,j3,y0]
       ·linarith only[t9,w0,t7,t8,w3,m0,w9,ut,erz,q3,q4,q9,q2,f0,q8,q7]
       ·rcases alignedPay with j3|j3
        ·linarith only[t9,w0,t7,w3,m0,w9,ut,erz,q3,q4,q9,q2,f0,q8,q7,j3]
        ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q3,q4,q9,q2,j3]
       ·rcases alignedPay with j3|j3
        ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q3,q4,q9,q2,f0,q7,j3]
        ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q3,q4,q9,q2,j3]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f6⟩|q7|q7|q7
       ·exfalso;linarith only[q2,q7]
       ·exfalso;linarith only[j9,q7]
       ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q3,q4,q9,q2,f0,q8,q7]
       ·linarith only[t9,w0,t5,t7,m0,w9,t1,un,ezr,erz,q3,q4,q9,q8,q7,f6]
       ·linarith only[t9,w0,t7,w3,m0,w9,re,ut,erz,q3,q4,q9,q2,f0,q8,q7]
       ·linarith only[t9,w0,t5,t7,m0,w9,t1,un,ezr,erz,q3,q4,q9,f0,q8,q7]
       ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q3,q4,q9,q2,f1,q8,q7]
     ·linarith only[t9,w0,t7,w3,m0,w9,re,ut,ez,erz,q3,q4,q9,q2,f1,f0]
     ·rcases h.neg hz with q8|⟨q8,f7⟩
      ·rcases h.vCases with q7|⟨q7,f6,g6,y1,y3,o4⟩
       ·rcases h.alignedZero73 q6 j9 with ⟨j3,alignedPay⟩|⟨⟨j3,y0⟩,alignedPay⟩|⟨j3,alignedPay⟩|⟨j3,alignedPay⟩|⟨j3,alignedPay⟩
        ·rcases alignedPay with j8|j8
         ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q3,q4,q9,q2,f0,j3,j8]
         ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q3,q4,q9,q2,j8]
        ·rcases alignedPay with j8|⟨j8,y5⟩
         ·linarith only[t9,w0,t7,w3,m0,w9,ut,erz,hz.hw,q3,q4,q9,q2,f0,y0,j8]
         ·linarith only[t9,w0,t7,w3,m0,w9,w8,ut,ez,erz,q3,q4,q9,q2,j8,y5]
        ·linarith only[t9,w0,w3,m0,w9,ut,ez,erz,hz.hw,q3,q4,q9,q2,f0,q7,j3]
        ·rcases alignedPay with j8|j8
         ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q3,q4,q9,q2,f0,j3,j8]
         ·linarith only[t9,w0,w3,m0,w9,w8,ut,ez,erz,hz.hw,q3,q4,q9,q2,q7,j8]
        ·rcases alignedPay with j8|j8
         ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q3,q4,q9,q2,f0,j3,j8]
         ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q3,q4,q9,q2,j8]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
        linarith only[t9,w0,w1,m0,w9,t1,q4,q0,q9,f0,q8,q7,f6,o4,ve,vr]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f6⟩|q7|q7|q7
       ·exfalso;linarith only[q2,q7]
       ·exfalso;linarith only[j9,q7]
       ·linarith only[t9,w0,t5,w1,w3,m0,w9,w8,t1,un,ezr,q3,q4,q9,q8,q7]
       ·linarith only[t9,w0,w1,w3,m0,w9,w8,t1,un,ue,ezr,q3,q4,q9,q8,f6]
       ·linarith only[t9,w0,t5,w1,w3,h.q.ha,m0,w9,t1,un,ezr,q3,q4,q9,q8,q7]
       ·linarith only[t9,w0,t5,w1,m0,w9,w8,t1,un,ue,ezr,q3,q4,q9,q8,q7]
       ·linarith only[t9,w0,w1,w3,m0,w9,w8,t1,un,ue,ezr,q3,q4,q9,q8,q7]
     ·rcases h.alignedZero73 q6 j9 with ⟨q8,alignedPay⟩|⟨⟨q8,f7⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
      ·rcases alignedPay with q7|q7
       ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q3,q4,q9,q2,f0,q8,q7]
       ·linarith only[t9,w0,t5,t7,w3,m0,w9,w8,ut,ez,erz,q3,q4,q9,q2,q7]
      ·rcases alignedPay with q7|⟨q7,f6⟩
       ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q3,q4,q9,q2,f0,f7,q7]
       ·linarith only[t9,w0,t7,w3,m0,w9,w8,ut,ez,erz,q3,q4,q9,q2,q7,f6]
      ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,ez,erz,q3,q4,q9,q2,f0,q8]
      ·rcases alignedPay with q7|q7
       ·linarith only[t9,w0,t7,w3,m0,w9,re,ut,erz,q3,q4,q9,q2,f0,q8,q7]
       ·linarith only[t9,w0,t5,t7,w3,m0,w9,w8,ut,ez,erz,q3,q4,q9,q2,q7]
      ·rcases alignedPay with q7|q7
       ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q3,q4,q9,q2,f0,q8,q7]
       ·linarith only[t9,w0,t5,t7,w3,m0,w9,w8,ut,ez,erz,q3,q4,q9,q2,q7]
   ·rcases h.cash67 with q1|⟨q1,j1⟩
    ·exfalso;linarith only[q2,q1]
    ·rcases splitGap53 h.modT (by decide) (34) with q6|q6
     ·rcases step53 k (15) with q8|q8
      ·linarith only[t9,w0,t5,t7,w3,m0,w9,av,ezr,erz,q3,q4,q9,j1,q6,q8]
      ·rcases step53 T (129) with q7|q7
       ·rcases splitGap53 h.modT (by decide) (32) with j3|j3
        ·linarith only[t9,w0,w1,t7,m0,w9,ur,ue,erz,az,q3,q4,q9,j1,q8,j3]
        ·exfalso;linarith only[un,q7,j3]
       ·rcases splitGap53 h.modT (by decide) (32) with j3|j3
        ·linarith only[t9,w0,t7,m0,w9,t3,ezr,erz,az,q3,q4,q9,j1,q8,q7,j3]
        ·linarith only[t9,w0,t7,m0,w9,t3,re,av,ezr,erz,q3,q4,q9,j1,q8,j3]
     ·linarith only[t9,w0,t7,t8,w3,h.q.ha,m0,w9,t3,un,ezr,erz,q3,q4,q9,q6]
  ·rcases h.fix with q0|⟨q0,q9,j4⟩
   ·have mixZ:=pickZero73_2 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q2,j0⟩
    ·rcases h.zeros60 with ⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1,f3,f4⟩|⟨q1,j1,f3,f4⟩|⟨q1,j1,f3,f4⟩|⟨q1,j1,f3,f4⟩|⟨q1,j1,f3,f4⟩
     ·exfalso;linarith only[q0,q1]
     ·linarith only[t9,w0,t8,m0,w9,w8,ut,uv,rb,ez,ezr,q3,q4,q0,j0,j1]
     ·linarith only[t9,w0,t5,t7,t8,m0,w9,w8,ut,ezr,erz,q3,q4,q0,j0,f4]
     ·linarith only[t9,w0,t6,w1,t7,m0,w9,w8,t1,un,ezr,erz,q3,q4,j0,f4]
     ·linarith only[t9,w0,t7,w3,m0,w9,ut,ez,ezr,erz,q3,q4,q0,j0,f3,f4]
     ·linarith only[t9,w0,t6,w1,m0,w9,w8,ut,rb,ez,ezr,q3,q4,q0,j0,f4]
     ·linarith only[t9,w0,t6,w1,m0,w9,w8,t1,un,ez,ezr,erz,q3,q4,j0,f4]
   ·rcases h.cash67 with q2|⟨q2,j0⟩
    ·exfalso;linarith only[q0,q2]
    ·have mixZ:=pickZero73_2 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q1,j1⟩
     ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,t3,av,ezr,erz,q3,q4,j0,j1]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[t5,t7,t8,h.b0,h.so,az,hz.hw,q3,q0]
   ·rcases h.cash67 with q2|⟨q2,j0⟩
    ·exfalso;linarith only[q0,q2]
    ·have mixZ:=pickZero73_3 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q1,j1⟩
     ·linarith only[t9,w0,t7,w3,m0,w9,t3,ez,ezr,erz,az,hz.hw,q3,q4,j0,j1]
   ·have mixZ:=pickZero73_3 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q2,j0⟩
    ·linarith only[t9,w0,t7,m0,w9,t1,ut,av,ez,ezr,erz,hz.hw,q3,q4,q0,j0]
  ·have mixZ:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q0,q9,j4⟩|⟨q0,q9,j4⟩|⟨q0,q9⟩
   ·linarith only[t9,w0,w1,m0,w9,t4,ut,uv,uk,ez,kz,kwz,q3,q4,j4]
   ·linarith only[t9,w0,w1,m0,t4,ut,uv,uk,ez,kz,kwz,q3,q4,q9,j4]
   ·rcases h.vCases with q2|⟨q2,j0,j5,j2,g0,g7⟩
    ·rcases h.fix with q1|⟨q1,j1,f3⟩
     ·linarith only[t9,w0,t6,w1,h.q.hK,m0,w9,t4,ut,kwz,q4,q0,q9,q2,q1]
     ·linarith only[t9,w0,t6,w1,m0,w9,t4,av,uk,kwz,q4,q0,q9,q2,q1,f3]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
     linarith only[t9,w0,w1,m0,w9,t4,t1,kz,kwz,q4,q0,q9,q2,g7,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t7:=h.q.hv.1;have w0:=h.q.hL;have w1:=h.q.hi;have w4:=h.q.ha;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4,f8⟩|⟨q3,q4,f8⟩|⟨q3,q4⟩
  ·rcases hf with q0|q0
   ·obtain ⟨q2,j0⟩:=jointFarLeft73 mix q3
    linarith only[w0,w1,h.q.hv.2,h.bi,m2,w9,t4,t1,uv,uk,cm,hg,ie,q4,q0,j0]
   ·obtain ⟨q2,j0⟩:=jointFarLeft73 mix q3
    linarith only[w0,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,cm,hg,q3,q4,q0,j0]
  ·rcases h.far1 hg more q3 with q0|q0
   ·obtain ⟨q2,j0,j5⟩:=jointFarOne73 mix q3 (by decide)
    rcases hf with q1|q1
    ·linarith only[w0,w1,m1,m2,w9,t4,um,ut,uv,cm,hg,ie,q3,q4,j5,q1]
    ·linarith only[w0,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,cm,hg,q3,q4,j5,q1]
   ·rcases hf with q2|q2
    ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
     ·exfalso;linarith only[q0,q1]
     ·obtain ⟨q6,j9,f1⟩:=jointFarOne73 mix q3 (by decide)
      linarith only[w0,w1,m1,m2,w9,t4,um,ut,uv,ie,q3,q4,q0,q2,j1,f1]
     ·obtain ⟨q6,j9,f1⟩:=jointFarOne73 mix q3 (by decide)
      linarith only[w0,w1,m1,m2,w9,t4,um,ut,uv,ie,q3,q4,q2,q1,j1,f1]
     ·obtain ⟨q6,j9,f1⟩:=jointFarOne73 mix q3 (by decide)
      linarith only[w0,w1,m1,m2,w9,t4,um,ut,uv,ie,q3,q4,q2,q1,j1,f1]
    ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
     ·exfalso;linarith only[q0,q1]
     ·obtain ⟨q6,j9,f1⟩:=jointFarOne73 mix q3 (by decide)
      linarith only[w0,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,q3,q4,q0,q2,j1,f1]
     ·obtain ⟨q6,j9,f1⟩:=jointFarOne73 mix q3 (by decide)
      linarith only[w0,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,q3,q4,q2,q1,j1,f1]
     ·obtain ⟨q6,j9,f1⟩:=jointFarOne73 mix q3 (by decide)
      linarith only[w0,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,q3,q4,q2,q1,j1,f1]
  ·rcases id hp with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[q3,q0]
   ·rcases jointFarTwo73 mix q3 hp (by decide) with ⟨q2,j0,j5⟩|⟨q2,j0⟩
    ·linarith only[w1,m1,w9,t4,um,ut,uv,cm,ie,ef,gr,her,q3,f8,q9,j5]
    ·exfalso;linarith only[q0,q2]
   ·rcases jointFarTwo73 mix q3 hp (by decide) with ⟨q2,j0,j5⟩|⟨q2,j0⟩
    ·exfalso;linarith only[q0,q2]
    ·linarith only[w0,h.q.he.2,w1,h.bi,w9,t1,t3,uv,av,cm,ie,gr,her,hw,f8,q0,j0]
  ·obtain ⟨q0,q9⟩:=jointFarRest73 mix q3 (by decide) (by decide)
   linarith only[w0,h.q.he.2,w1,h.bi,w9,t1,t3,uv,av,cm,ie,gr,her,hw,q3,f8,q9]
  ·obtain ⟨q0,q9⟩:=jointFarRest73 mix q3 (by decide) (by decide)
   linarith only[w0,h.q.he.2,w1,h.bi,w9,t1,t3,uv,av,cm,ie,gr,her,hw,q3,q4,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t5:=h.q.he.1;have t7:=h.q.hv.1;have t9:=h.q.hc;have w1:=h.q.hi;have w4:=h.q.ha;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q5|q5
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) q5 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q0|q0
    ·have q2:=q0
     obtain ⟨q1,j1⟩:=mixCell
     linarith only[t9,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,hg,hs,hL,wax1,q0,q1,j1]
    ·rcases nearDiv53 nuq with q2|⟨q2,j0⟩
     ·have q1:=q0
      obtain ⟨q6,j9⟩:=mixCell
      linarith only[t9,t5,w1,m1,m2,w9,t4,ut,uv,hg,ie,hs,hL,wax1,q0,q6,j9]
     ·have q1:=q0
      obtain ⟨q6,j9⟩:=mixCell
      exfalso;linarith only[hg,j0,q6]
   ·rcases nu with q0|q0
    ·have q2:=q0
     obtain ⟨q1,j1,f3,f4⟩:=mixCell
     linarith only[t9,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,hg,hs,wax1,wax3,q0,q1,f4]
    ·rcases nearDiv53 nuq with q2|⟨q2,j0⟩
     ·have q1:=q0
      obtain ⟨q6,j9,f1,f0⟩:=mixCell
      linarith only[t9,t5,w1,m1,m2,w9,t4,ut,uv,hg,ie,hs,wax1,wax3,q0,q6,f0]
     ·have q1:=q0
      obtain ⟨q6,j9,f1,f0⟩:=mixCell
      exfalso;linarith only[hg,j0,q6]
   ·rcases nu with q0|q0
    ·have q2:=q0
     obtain ⟨q1,j1,f3,f4⟩:=mixCell
     linarith only[t9,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,hg,hs,wax1,wax3,q0,q1,f4]
    ·rcases nearDiv53 nuq with q2|⟨q2,j0⟩
     ·have q1:=q0
      obtain ⟨q6,j9,f1,f0⟩:=mixCell
      linarith only[t9,t5,w1,m1,m2,w9,t4,ut,uv,ie,hs,q5,wax1,wax3,q0,q2,f0]
     ·have q1:=q0
      obtain ⟨q6,j9,f1,f0⟩:=mixCell
      exfalso;linarith only[hg,j0,q6]
   ·rcases nu with q0|q0
    ·have q2:=q0
     obtain ⟨q1,j1,f3⟩:=mixCell
     linarith only[t9,t5,w1,h.q.hs,h.bi,w9,t4,t1,av,uk,ur,hs,rv,lmu,q5,wax2,q0,f3]
    ·have q2:=q0
     obtain ⟨q1,j1,f3⟩:=mixCell
     linarith only[t9,t5,w1,h.bi,w9,t4,t1,ut,uk,ur,hs,rv,q5,wax0,wax2,f3]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·rcases nu with q2|q2
    ·linarith only[t5,w1,t7,w4,m1,m2,w9,t4,t1,av,cm,hs,hL,lmu2,q5,y2,y,q0,q2]
    ·linarith only[t5,w1,t7,w4,m1,m2,w9,t4,t1,av,cm,hs,lmu2,lmu,q5,y2,y,q0,q2]
   ·rcases nearDiv53 nuq2 with q2|⟨q2,j0⟩
    ·rcases nu with q1|q1
     ·linarith only[w1,m1,m2,w9,t4,t1,ut,uv,av,cm,ie,hk,lmu,q5,y2,y,q0,q2,q1]
     ·linarith only[w1,m1,m2,w9,t4,um,ut,uv,cm,ie,hs,lmu2,q5,y2,y,q0,q2,q1]
    ·rcases nu with q1|q1
     ·linarith only[t5,w1,w4,h.q.hs,m2,w9,t4,t1,av,ur,cm,hs,rv,lmu,q5,y2,y,q0,q1]
     ·linarith only[w1,m1,m2,w9,t4,t1,un,uk,ue,cm,ie,hs,q5,y2,y,q0,q2,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w4:=h.q.ha;have w9:=h.cz;have m0:=h.bi;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,j7⟩|⟨q5,j7⟩|⟨q5,j7⟩
  ·have paired:=mainBands73 (by decide) (one q5) (mainY q5) (mainY q5)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·obtain ⟨q0,q9,j4⟩:=mixCell
    linarith only[t9,t7,m1,m2,w9,t4,t1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,j4]
   ·obtain ⟨q0,q9⟩:=mixCell
    rcases step53 w (70) with q2|q2
    ·linarith only[t9,w0,w1,m0,m2,w9,t4,t1,un,av,hg,ie,high.eq,wax0,wax1,q9,q2]
    ·rcases h.uCases with q1|⟨q1,j1,f3,f4,g4⟩
     ·linarith only[t9,w0,t7,w4,m1,m2,w9,t4,t1,ie,high.eq,q5,wax0,wax1,q9,q2,q1]
     ·linarith only[t9,w0,t5,w1,m1,m2,w9,t4,um,uv,hg,high.eq,wax0,wax1,q9,j1,f3]
   ·obtain ⟨q0,q9,j4,j6⟩:=mixCell
    linarith only[t9,t5,w1,t7,m1,m2,w9,t4,t1,av,hg,la,high.eq,wax0,wax1,wax3,j6]
   ·obtain ⟨q0,q9,j4⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (22) with q2|q2
    ·rcases step53 r (44) with q1|q1
     ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,high.eq,wax0,q1]
     ·rcases h.uCases with q6|⟨q6,j9,f1,f0,y6⟩
      ·linarith only[t9,w0,w1,m1,w9,t4,t1,yn,ya,hg,la,high.eq,wax0,wax2,j4,q2,q1,q6]
      ·exfalso;linarith only[t6,t7,t8,m1,m2,hg,high.eq,wax0,q2,f1]
    ·linarith only[t9,w0,t5,w1,m1,m2,w9,t4,ut,av,ie,high.eq,q5,wax0,wax2,j4,q2]
   ·obtain ⟨q0,q9,j4,_⟩:=mixCell
    rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,j5,j2⟩|⟨q2,j0,j5,j2⟩|⟨q2,j0,j5,j2,g0⟩|⟨q2,j0,j5,j2,g0⟩
    ·rcases h.cash67 with q1|⟨q1,j1⟩
     ·exfalso;linarith only[q2,q1]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q6|q6
      ·rcases splitGap53 h.modT (by decide) (23) with q8|q8
       ·rcases step53 r (42) with q7|q7
        ·exfalso;linarith only[t7,t8,w4,hg,ie,lm,q7]
        ·rcases h.vCases with j3|⟨j3,y0,o5,o6,y8,o7⟩
         ·rcases h.uCases with j8|⟨j8,y5,y9,o8,o9⟩
          ·rcases splitGap53 h.modT (by decide) (22) with f5|f5
           ·rcases step53 p (66) with f9|f9
            ·rcases step53 k (53) with f2|f2
             ·linarith only[t9,m0,w9,lm,high.eq,q5,wax0,wax1,wax2,j4,j1,q6,q7,j3,j8,f5,f2]
             ·exfalso;linarith only[t6,w1,un,high.eq,q5,wax0,j1,q6,f5,f9,f2]
            ·rcases step53 k (53) with f2|f2
             ·linarith only[t9,m0,w9,lm,high.eq,q5,wax0,wax1,wax2,j4,j1,q6,q7,j3,j8,f9,f2]
             ·linarith only[t9,w1,w4,m0,w9,q5,wax1,wax2,q0,j4,j1,q6,q7,j3,j8,f5,f2]
           ·rcases step53 a (0) with f9|f9
            ·linarith only[t9,w1,m0,w9,high.eq,q5,wax1,wax2,q0,j4,j1,q6,q8,q7,j3,j8,f9]
            ·rcases step53 b (0) with f2|f2
             ·linarith only[t9,w9,lm,high.eq,q5,wax0,wax1,wax2,j4,j1,q6,q8,q7,j3,j8,f9,f2]
             ·linarith only[t9,m0,w9,lm,high.eq,q5,wax0,wax1,wax2,j4,j1,q6,q8,q7,j3,j8,f2]
          ·exfalso;linarith only[t6,t7,t8,hg,lm,q6,y9]
         ·exfalso;linarith only[q2,y8]
       ·rcases step53 r (42) with q7|q7
        ·exfalso;linarith only[t7,t8,w4,hg,ie,lm,q7]
        ·rcases h.vCases with j3|⟨j3,y0,o5,o6,y8,o7⟩
         ·rcases h.uCases with j8|⟨j8,y5,y9,o8,o9⟩
          ·rcases step53 p (30) with f5|f5
           ·rcases step53 b (0) with f9|f9
            ·rcases step53 i (0) with f2|f2
             ·exfalso;linarith only[t3,high.eq,high.w5,q5,wax0,q6,q7,f5,f2]
             ·rcases step53 T (99) with g1|g1
              ·rcases step53 p (15) with g5|g5
               ·exfalso;linarith only[t7,un,ie,lm,high.eq,q5,wax0,j1,q6,q7,g1,g5]
               ·rcases step53 k (52) with o0|o0
                ·exfalso;linarith only[t7,t8,ie,lm,high.eq,q5,wax0,o0]
                ·exfalso;linarith only[t6,un,high.eq,q5,wax0,j1,q6,f5,f2,g1,o0]
              ·rcases step53 k (52) with g5|g5
               ·exfalso;linarith only[t7,t8,ie,lm,high.eq,q5,wax0,g5]
               ·linarith only[t9,w9,t3,ie,high.eq,q5,wax0,wax1,wax2,j4,j1,q7,j3,j8,f9,f2,g5]
            ·rcases step53 T (99) with f2|f2
             ·rcases step53 p (15) with g1|g1
              ·exfalso;linarith only[t7,un,ie,lm,high.eq,q5,wax0,j1,q6,q7,f2,g1]
              ·rcases step53 k (52) with g5|g5
               ·exfalso;linarith only[t7,t8,ie,lm,high.eq,q5,wax0,g5]
               ·exfalso;linarith only[t6,m0,un,high.eq,q5,wax0,j1,q6,f5,f9,f2,g5]
             ·rcases step53 k (52) with g1|g1
              ·exfalso;linarith only[t7,t8,ie,lm,high.eq,q5,wax0,g1]
              ·linarith only[t9,m0,w9,t3,high.eq,q5,wax0,wax1,wax2,j4,j1,q6,q7,j3,j8,f9,g1]
           ·rcases step53 b (0) with f9|f9
            ·rcases step53 i (0) with f2|f2
             ·rcases step53 k (53) with g1|g1
              ·exfalso;linarith only[lm,high.eq,q5,wax0,q6,q7,f2,g1]
              ·linarith only[t9,w1,w4,w9,t3,q5,wax1,wax2,q0,j4,q6,q8,q7,j3,j8,f9,g1]
             ·linarith only[t9,w9,ie,lm,high.eq,q5,wax0,wax1,wax2,j4,q8,q7,j3,j8,f5,f9,f2]
            ·rcases step53 k (52) with f2|f2
             ·exfalso;linarith only[t7,t8,ie,lm,high.eq,q5,wax0,f2]
             ·linarith only[t9,m0,w9,high.eq,q5,wax0,wax1,wax2,j4,j1,q6,q7,j3,j8,f5,f9,f2]
          ·exfalso;linarith only[t6,t7,t8,hg,lm,q6,y9]
         ·exfalso;linarith only[un,q8,y8]
      ·rcases h.vCases with q8|⟨q8,f7,o1,o2,y4,o3⟩
       ·rcases h.uCases with q7|⟨q7,f6,g6,y1,y3⟩
        ·rcases step53 p (48) with j3|j3
         ·rcases step53 T (84) with j8|j8
          ·rcases step53 k (53) with f5|f5
           ·exfalso;linarith only[t7,un,ie,lm,high.eq,high.w5,q5,wax0,j1,j3,j8,f5]
           ·linarith only[t9,m0,w9,t3,ie,high.eq,q5,wax0,wax1,wax2,j4,j1,q8,q7,j3,j8,f5]
          ·rcases step53 k (53) with f5|f5
           ·linarith only[t9,t7,m0,w9,t3,ie,high.eq,high.w5,q5,wax0,wax1,wax2,j4,j1,q6,q7,f5]
           ·linarith only[t9,m0,w9,t3,ie,high.eq,q5,wax0,wax1,wax2,j4,j1,q6,q8,q7,j3,f5]
         ·rcases step53 k (53) with j8|j8
          ·linarith only[t9,t7,m0,w9,ie,high.eq,high.w5,q5,wax0,wax1,wax2,j4,j1,q6,q7,j3,j8]
          ·linarith only[t9,t5,w1,m0,w9,t3,high.eq,q5,wax0,wax1,wax2,j4,j1,q6,q8,q7,j8]
        ·rcases step53 k (53) with j3|j3
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j8|j8
          ·exfalso;linarith only[t7,ay,ie,lm,high.eq,q5,wax0,q6,j3,j8]
          ·rcases step53 r (44) with f5|f5
           ·exfalso;linarith only[t7,ya,hg,ie,lm,q6,j8,f5]
           ·linarith only[t9,m0,w9,t3,um,ie,high.eq,high.w5,q5,wax0,wax1,wax2,j4,j1,q8,j3,f5]
         ·rcases step53 r (44) with j8|j8
          ·exfalso;linarith only[hg,high.eq,wax0,g6,j3,j8]
          ·linarith only[t9,t5,w1,m0,w9,t3,um,high.eq,q5,wax0,wax1,wax2,j4,j1,q8,j3,j8]
       ·exfalso;linarith only[q2,y4]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q1|q1
     ·rcases step53 r (42) with q6|q6
      ·exfalso;linarith only[t7,t8,w4,hg,lm,high.eq,j0,q6]
      ·rcases h.vCases with q8|⟨q8,f7,o1,o2,y4,o3⟩
       ·rcases step53 p (158) with q7|q7
        ·exfalso;linarith only[t6,t7,t8,high.eq,q5,wax0,j0,j2,q1,q7]
        ·rcases step53 k (53) with j3|j3
         ·linarith only[t9,m0,w9,ut,high.eq,q5,wax0,wax1,wax2,j4,q2,j5,q1,q6,q8,q7,j3]
         ·linarith only[t9,w1,w4,m0,w9,ut,q5,wax1,wax2,q0,j4,q2,j2,q1,q6,q8,j3]
       ·exfalso;linarith only[t6,t8,hg,high.eq,high.w2,q1,q8,f7]
     ·linarith only[t9,w1,m0,w9,ut,ie,high.eq,q5,wax0,wax1,wax2,j4,q2,j0,j5,j2,q1]
    ·rcases h.vCases with q1|⟨q1,j1,f3,f4,g4,g3⟩
     ·rcases step53 b (0) with q6|q6
      ·rcases step53 k (53) with q8|q8
       ·exfalso;linarith only[t6,lm,high.eq,q5,wax0,j0,q1,q8]
       ·linarith only[t9,t6,w1,w4,w9,ut,high.eq,q5,wax0,wax1,wax2,j4,q2,j2,q1,q6,q8]
      ·exfalso;linarith only[t6,m0,j0,q1,q6]
     ·exfalso;linarith only[t6,w1,high.w2,j5,q1,j1]
    ·linarith only[t9,t5,t7,m0,w9,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,j4,q2,j0,j2]
    ·linarith only[t9,t5,t7,m0,w9,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,j4,q2,j0,j2]
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j4,j6⟩|⟨q0,q9,j4,j6⟩|⟨q0,q9,j4,j6,g2⟩|⟨q0,q9,j4,j6,g2⟩
     ·rcases h.cash67 with q2|⟨q2,j0⟩
      ·exfalso;linarith only[q0,q2]
      ·obtain ⟨q1,j1⟩:=mixCell
       rcases splitGap53 h.q.hp (by decide) (21) with q6|q6
       ·rcases splitGap53 h.modT (by decide) (55) with q8|q8
        ·rcases step53 r (42) with q7|q7
         ·exfalso;linarith only[t7,t8,w4,hg,ie,lm,q7]
         ·linarith only[t9,w0,m0,w9,t3,av,lm,high.eq,high.w2,q5,wax0,y7,j0,j1,q6,q8,q7]
        ·rcases step53 r (42) with q7|q7
         ·exfalso;linarith only[t7,t8,w4,hg,ie,lm,q7]
         ·linarith only[t9,w0,t8,m0,w9,t3,av,lm,high.eq,high.w2,q5,wax0,y7,j0,j1,q6,q7]
       ·rcases h.vCases with q8|⟨q8,f7,o1,o2,y4,o3⟩
        ·rcases h.uCases with q7|⟨q7,f6,g6,y1,y3⟩
         ·linarith only[t9,w0,t5,w1,m0,w9,t3,lm,high.eq,q5,wax0,y7,j0,j1,q6,q8,q7]
         ·rcases step53 k (69) with j3|j3
          ·linarith only[t9,w0,t7,m0,w9,t3,um,ie,high.eq,high.w5,q5,wax0,y7,j0,j1,q6,j3]
          ·linarith only[t9,w0,t5,w1,m0,w9,t3,um,high.eq,q5,eq7,y7,j0,j1,q8,g6,j3]
        ·exfalso;linarith only[q0,y4]
     ·obtain ⟨q2,j0⟩:=mixCell
      linarith only[t9,w0,t5,w1,t7,m0,w9,ut,high.eq,high.w2,q5,wax0,y7,q0,q9,j6,j0]
     ·rcases h.vCases with q2|⟨q2,j0,j5,j2,g0,g7⟩
      ·obtain ⟨q1,j1⟩:=mixCell
       linarith only[t9,w0,t6,w4,m0,w9,ut,lm,high.eq,q5,wax0,y7,q0,q9,j6,q2,j1]
      ·exfalso;linarith only[t6,w1,high.w2,j4,q2,j0]
     ·obtain ⟨q2,j0⟩:=mixCell
      linarith only[t9,w0,t5,t7,m0,w9,ut,ie,lm,high.eq,q5,wax0,y7,q0,q9,j6,j0]
     ·obtain ⟨q2,j0⟩:=mixCell
      linarith only[t9,w0,t5,t7,m0,w9,ut,ie,lm,high.eq,q5,wax0,y7,q0,q9,j6,j0]
    ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j4,j6⟩|⟨q0,q9,j4,j6⟩|⟨q0,q9,j4,j6,g2⟩|⟨q0,q9,j4,j6,g2⟩
     ·rcases h.cash67 with q2|⟨q2,j0⟩
      ·exfalso;linarith only[q0,q2]
      ·obtain ⟨q1,j1⟩:=mixCell
       linarith only[t9,w0,t5,w1,m0,w9,t3,av,ie,lm,high.eq,high.w2,q5,wax1,ge8,j0,j1]
     ·obtain ⟨q2,j0⟩:=mixCell
      linarith only[t9,w0,t5,w1,t7,m0,w9,ut,high.eq,high.w2,q5,wax1,ge8,q0,q9,j6,j0]
     ·rcases h.vCases with q2|⟨q2,j0,j5,j2,g0,g7⟩
      ·obtain ⟨q1,j1⟩:=mixCell
       linarith only[t9,w0,t6,w4,m0,w9,ut,lm,high.eq,q5,wax1,ge8,q0,q9,j6,q2,j1]
      ·exfalso;linarith only[t6,w1,high.w2,j4,q2,j0]
     ·obtain ⟨q2,j0⟩:=mixCell
      linarith only[t9,w0,t5,t7,m0,w9,ut,ie,lm,high.eq,q5,wax1,ge8,q0,q9,j6,j0]
     ·obtain ⟨q2,j0⟩:=mixCell
      linarith only[t9,w0,t5,t7,m0,w9,ut,ie,lm,high.eq,q5,wax1,ge8,q0,q9,j6,j0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q5 with q0|⟨q0,q9⟩|q0
   ·linarith only[w0,t5,w1,t7,m1,m2,w9,t4,t1,av,la,high.eq,q5,j7,y,y2,q0]
   ·linarith only[t5,w1,t7,m1,m2,w9,t4,t1,av,la,high.eq,q5,j7,y,y2,q0,q9]
   ·rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,j5,j2⟩|⟨q2,j0,j5,j2⟩|⟨q2,j0,j5,j2,g0⟩|⟨q2,j0,j5,j2,g0⟩
    ·rcases h.cash67 with q1|⟨q1,j1⟩
     ·exfalso;linarith only[q2,q1]
     ·linarith only[w0,t5,w1,m0,w9,t3,av,ie,lm,high.eq,high.w2,q5,j7,y,y2,q0,j1]
    ·linarith only[w0,t5,w1,t7,m0,w9,ut,high.eq,high.w2,q5,j7,y,y2,q0,q2,j0,j2]
    ·linarith only[w0,w1,m0,w9,ut,uv,ie,high.eq,high.w2,high.w5,q5,j7,y,y2,q0,q2,j2]
    ·linarith only[w0,t5,t7,m0,w9,ut,ie,lm,high.eq,q5,j7,y,y2,q0,q2,j0,j2]
    ·linarith only[w0,t5,t7,m0,w9,ut,ie,lm,high.eq,q5,j7,y,y2,q0,q2,j0,j2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q5 with q0|⟨q0,q9,j4⟩|q0
   ·linarith only[w0,t5,w1,t7,m1,m2,w9,t4,t1,av,la,high.eq,q5,j7,y,y2,q0]
   ·linarith only[t5,w1,m2,w9,t4,t1,un,av,lm,high.eq,high.w2,q5,j7,y,y2,q0,q9]
   ·linarith only[w0,t5,m0,w9,t1,t3,ut,av,ie,lm,high.eq,high.w2,q5,j7,y,y2,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[w0,t5,w1,t7,m1,m2,w9,t4,t1,av,la,high.eq,high.w2,q5,j7,y,y2]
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
theorem pay71PriceCaseG32y60x44q0:Rules53 .g 32 ⟨3042049818,2657061153,-2556555489,916938091,1175308079,-2092230170,-573584606,0,40516876,1326370706,0,6000,-613732856,100,55980389,0,43313034⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q4,f8,g9⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,re,ut,ezr,erz,q3,q4,g9]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,hz.hw,q3,q4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,hz.hw,q3,q4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,re,ut,ur,ezr,erz,q3,q4]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,uk,ez,kwz,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.q.he.2;have w0:=h.q.hL;have w1:=h.q.hi;have w9:=h.cz;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4,f8⟩|⟨q3,q4,f8⟩|⟨q3,q4⟩
  ·rcases hf with q0|q0
   ·linarith only[w0,t6,w1,h.q.hv.2,h.q.hK,h.bi,m2,w9,ut,uv,cm,hg,q4,q0]
   ·linarith only[w0,t6,w1,h.q.hv.1,h.q.ha,h.b0,m2,w9,ut,av,uk,cm,hg,q4,q0]
  ·rcases h.far1 hg more q3 with q0|q0
   ·rcases hf with q2|q2
    ·linarith only[w0,t6,w1,h.b0,m2,w9,um,ut,uv,cm,hg,q3,q4,q2]
    ·rcases step53 k (14) with q1|q1
     ·rcases step53 i (0) with q6|q6
      ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,m2,hg,q3,q2,q1,q6]
      ·linarith only[w0,t6,h.q.hv.1,h.q.ha,h.b0,m2,w9,ut,av,cm,hg,q3,q4,q2,q6]
     ·rcases h.vCases with q6|⟨q6,j9,f1,f0,y6,t0⟩
      ·linarith only[w0,t6,w1,h.q.ha,h.bi,w9,ut,av,cm,hg,q3,q4,q2,q1,q6]
      ·linarith only[w0,t6,w1,h.b0,m2,w9,h.pay.pole.1,cm,hg,q3,q4,q2,q6,j9,t0]
   ·linarith only[w0,t6,w1,h.b0,m2,w9,um,ut,uv,cm,gr,q3,q4,q0]
  ·rcases id hp with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[q3,q0]
   ·linarith only[t6,w1,h.b0,m2,w9,ut,uv,cm,ef,gr,her,q3,f8,q9]
   ·linarith only[w0,t6,w1,h.bi,w9,un,ut,uv,cm,gr,her,hw,f8,q0]
  ·linarith only[w0,t6,w1,h.q.hv.2,h.bi,w9,ut,uv,cm,gr,her,hw,q3,f8]
  ·linarith only[w0,t6,w1,h.q.hv.2,h.bi,w9,ut,uv,cm,gr,her,hw,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.q.he.2;have t7:=h.q.hv.1;have t9:=h.q.hc;have w1:=h.q.hi;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t9,t6,w1,t7,h.q.ha,m1,m2,w9,ut,av,hg,hk,hL,wax0,wax1,q0]
    ·linarith only[t9,t6,w1,m1,m2,w9,um,ut,uv,hg,hk,hL,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t9,t6,w1,t7,h.q.ha,m1,m2,w9,ut,av,hg,hk,wax0,wax1,wax3,q0]
    ·linarith only[t9,t6,w1,m1,m2,w9,um,ut,uv,hg,hk,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t9,t6,w1,t7,h.q.ha,m1,m2,w9,ut,av,hg,hk,wax0,wax1,wax3,q0]
    ·linarith only[t9,t6,w1,m1,m2,w9,um,ut,uv,hg,hk,wax0,wax1,wax3,q0]
   ·linarith only[t9,w1,m1,m2,w9,re,ut,ur,ue,hk,rv,q5,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[t6,w1,t7,h.q.ha,m1,m2,w9,ut,av,cm,hk,hL,lmu,q5,y,q0]
   ·linarith only[t6,w1,m1,m2,w9,ut,uv,ue,cm,hs,rv,lmu,q5,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t5:=h.q.he.1;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w4:=h.q.ha;have w9:=h.cz;have m0:=h.bi;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,j7⟩|⟨q5,j7⟩|⟨q5,j7⟩
  ·specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·linarith only[t9,t6,t7,m1,m2,w9,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases h.uCases with q0|⟨q0,q9,j4,j6,g2⟩
    ·rcases step53 r (29) with q2|q2
     ·linarith only[t9,w0,t6,w1,t7,m1,w9,t1,hg,la,high.eq,wax0,wax1,q0,q2]
     ·linarith only[t9,w0,t6,w1,m1,m2,w9,t1,hg,la,high.eq,wax0,wax1,q0,q2]
    ·linarith only[t9,w0,t6,w1,t7,m1,m2,w9,um,hg,high.eq,wax0,wax1,q9,j4]
   ·linarith only[t9,t6,w1,t7,m1,m2,w9,ut,av,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases h.uCases with q0|⟨q0,q9,j4,j6,g2⟩
    ·linarith only[t9,w0,t6,w1,t7,m1,m2,w9,t1,hg,la,high.eq,wax0,wax2,q0]
    ·linarith only[t9,w0,t6,w1,t7,m1,m2,w9,um,hg,high.eq,wax0,wax2,q9,j4]
   ·rcases h.vCases with q0|⟨q0,q9,j4,j6,g2,g8⟩
    ·rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,j5,j2⟩|⟨q2,j0,j5,j2⟩|⟨q2,j0,j5,j2,g0⟩|⟨q2,j0,j5,j2,g0⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
      ·linarith only[t9,t6,w1,m0,w9,av,lm,high.w5,q5,wax0,wax1,wax2,q0,q2,q1]
      ·rcases h.cash67 with q6|⟨q6,j9⟩
       ·exfalso;linarith only[q2,q6]
       ·rcases step53 r (21) with q8|q8
        ·linarith only[t9,t6,t7,w4,m0,w9,av,hg,lm,high.w2,wax0,wax1,wax2,q1,q8]
        ·rcases h.uCases with q7|⟨q7,f6,g6,y1,y3⟩
         ·linarith only[t9,t6,w1,m0,w9,lm,high.eq,q5,wax0,wax1,wax2,q0,q1,q8,q7]
         ·linarith only[t9,t6,w1,m0,w9,um,lm,high.w5,q5,wax0,wax1,wax2,q0,q1,g6]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
      ·linarith only[t9,t7,t8,w4,m0,w9,ut,hg,lm,wax0,wax1,wax2,q2,j5,q1]
      ·linarith only[t9,w1,m0,w9,ut,high.eq,q5,wax0,wax1,wax2,q0,q2,j0,j5,q1]
     ·rcases step53 r (21) with q1|q1
      ·exfalso;linarith only[t6,w4,hg,lm,q0,j0,q1]
      ·linarith only[t9,t6,w1,m0,w9,ut,lm,high.eq,q5,wax0,wax1,wax2,q0,q2,q1]
     ·linarith only[t9,t5,m0,w9,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q0,q2,j0]
     ·linarith only[t9,t5,m0,w9,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q0,q2,j0]
    ·linarith only[t9,t6,w1,m0,w9,t1,high.eq,high.w2,q5,wax0,wax1,wax2,q0,q9,g8]
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q0|⟨q0,q9,j4,j6,g2,g8⟩
     ·rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,j5,j2⟩|⟨q2,j0,j5,j2⟩|⟨q2,j0,j5,j2,g0⟩|⟨q2,j0,j5,j2,g0⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
       ·linarith only[t9,w0,t6,w1,m0,w9,av,lm,high.w5,q5,wax0,y7,q0,q2,q1]
       ·rcases h.cash67 with q6|⟨q6,j9⟩
        ·exfalso;linarith only[q2,q6]
        ·rcases step53 r (21) with q8|q8
         ·linarith only[t9,w0,t6,t7,w4,m0,w9,av,hg,lm,high.w2,wax0,y7,q1,q8]
         ·rcases h.uCases with q7|⟨q7,f6,g6,y1,y3⟩
          ·linarith only[t9,w0,t6,w1,m0,w9,lm,high.eq,q5,wax0,y7,q0,q1,q8,q7]
          ·linarith only[t9,w0,t6,w1,m0,w9,um,lm,high.w5,q5,wax0,y7,q0,q1,g6]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
       ·linarith only[t9,w0,t7,t8,w4,m0,w9,ut,hg,lm,wax0,y7,q2,j5,q1]
       ·linarith only[t9,w0,w1,m0,w9,ut,high.eq,q5,wax0,y7,q0,q2,j0,j5,q1]
      ·rcases step53 r (21) with q1|q1
       ·exfalso;linarith only[t6,w4,hg,lm,q0,j0,q1]
       ·linarith only[t9,w0,t6,w1,m0,w9,ut,lm,high.eq,q5,wax0,y7,q0,q2,q1]
      ·linarith only[t9,w0,t5,m0,w9,ut,ie,lm,high.eq,q5,wax0,y7,q0,q2,j0]
      ·linarith only[t9,w0,t5,m0,w9,ut,ie,lm,high.eq,q5,wax0,y7,q0,q2,j0]
     ·linarith only[t9,w0,t6,w1,m0,w9,t1,high.eq,high.w2,q5,wax0,y7,q0,q9,g8]
    ·linarith only[t9,w0,t6,w1,m0,w9,ut,uv,av,lm,high.eq,high.w2,q5,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q0|⟨q0,q9,j4,j6,g2,g8⟩
   ·rcases h.uCases with q2|⟨q2,j0,j5,j2,g0⟩
    ·rcases hb2 q5 with q1|⟨q1,j1⟩|q1
     ·linarith only[w0,t6,w1,t7,m1,m2,w9,t1,la,high.eq,q5,j7,y,q2,q1]
     ·linarith only[t6,w1,t7,m1,m2,w9,t1,la,high.eq,q5,j7,y,q2,q1,j1]
     ·rcases h.mains60 high with ⟨q6,j9⟩|⟨q6,j9,f1,f0⟩|⟨q6,j9,f1,f0⟩|⟨q6,j9,f1,f0,y6⟩|⟨q6,j9,f1,f0,y6⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
       ·exfalso;linarith only[q2,q6,q8]
       ·rcases h.cash67 with q7|⟨q7,f6⟩
        ·exfalso;linarith only[q6,q7]
        ·rcases step53 k (45) with j3|j3
         ·linarith only[w0,w4,m0,w9,lm,high.eq,high.w2,q5,j7,y,q0,q2,q1,q8,j3]
         ·linarith only[w0,t6,w1,w4,m0,w9,lm,high.eq,q5,j7,y,q0,q2,q8,j3]
      ·linarith only[w0,w1,w4,m0,w9,t1,lm,high.eq,q5,j7,y,q0,q2,q1,f1]
      ·rcases step53 k (45) with q8|q8
       ·exfalso;linarith only[t6,lm,high.eq,q5,q0,q1,j9,q8]
       ·linarith only[w0,t6,w1,w4,m0,w9,t1,lm,high.eq,q5,j7,y,q0,q2,q8]
      ·linarith only[w0,t5,m0,w9,t1,ie,lm,high.eq,q5,j7,y,q0,q2,q1,j9]
      ·linarith only[w0,t5,m0,w9,t1,ie,lm,high.eq,q5,j7,y,q0,q2,q1,j9]
    ·rcases hb2 q5 with q1|⟨q1,j1⟩|q1
     ·linarith only[w0,t6,w1,t7,m1,m2,w9,um,high.eq,q5,j7,y,j0,j5,q1]
     ·linarith only[t6,w1,t7,m1,m2,w9,um,high.eq,q5,j7,y,j0,j5,q1,j1]
     ·linarith only[w0,t6,w1,m0,w9,um,lm,high.w5,q5,j7,y,q0,j0,j5,q1]
   ·rcases hb2 q5 with q2|⟨q2,j0⟩|q2
    ·linarith only[w0,t6,w1,m1,m2,w9,t1,high.eq,q5,j7,y,q0,q9,g8,q2]
    ·linarith only[t6,w1,m1,m2,w9,t1,high.eq,q5,j7,y,q0,q9,g8,q2,j0]
    ·linarith only[w0,t6,w1,m0,w9,t1,high.eq,high.w2,q5,j7,y,q0,q9,g8,q2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q5 with q0|⟨q0,q9,j4⟩|q0
   ·linarith only[w0,t6,w1,t7,m1,m2,w9,ut,av,la,high.eq,q5,j7,y,q0]
   ·rcases h.vCases with q2|⟨q2,j0,j5,j2,g0,g7⟩
    ·rcases h.uCases with q1|⟨q1,j1,f3,f4,g4⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with q6|q6
      ·exfalso;linarith only[t6,t7,t8,w4,lm,q5,q6]
      ·linarith only[w1,w4,m1,m2,w9,t1,lm,q5,j7,y,q0,q9,q2,q1,q6]
     ·linarith only[t6,w1,t7,m1,m2,w9,um,high.eq,q5,j7,y,q0,q9,j1,f3]
    ·linarith only[t6,w1,m0,w9,t1,high.eq,high.w2,q5,j7,y,q0,q9,q2,j0,g7]
   ·linarith only[w0,t6,w1,m0,w9,ut,uv,av,lm,high.eq,high.w2,q5,j7,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,t6,w1,m1,m2,w9,ut,av,lm,la,high.eq,high.w2,q5,j7,y]
theorem pay71Shared32x56072:Rules53 .g 32 ⟨608215414,1844367135,-1220481922,216390695,393867767,-610242461,-142633130,0,31894997,1031540051,8038600,5000000006000,-224666588,100,26374673,6218932,11168567⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t5:=h.q.he.1;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w3:=h.q.hr;have w6:=h.q.hX;have w8:=h.limit;have w9:=h.cz;have m1:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q4,f8,g9⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩
  ·linarith only[t9,w1,m1,w9,t4,t1,un,ue,ezr,erz,kwz,q3,q4,f8,g9]
  ·rcases h.noGPay with q0|⟨q0,q9⟩|q0
   ·rcases h.zeros60 with ⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0,j5,j2⟩|⟨q2,j0,j5,j2⟩|⟨q2,j0,j5,j2⟩|⟨q2,j0,j5,j2⟩|⟨q2,j0,j5,j2⟩
    ·linarith only[t9,w0,w6,t5,t7,t8,m1,w9,re,av,ezr,erz,q3,q4,q2,j0]
    ·linarith only[t9,w0,w6,t5,t7,m1,w9,w8,t4,t1,ut,ez,q3,q4,q0,j0]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
     ·exfalso;linarith only[q2,q1]
     ·exfalso;linarith only[j0,q1]
     ·linarith only[t9,w0,w6,t5,t8,w3,m1,w9,t1,ut,ezr,erz,q3,q4,j2,q1]
     ·linarith only[t9,w0,w6,t5,t8,w3,m1,w9,w8,t1,ut,ezr,erz,q3,q4,q1]
     ·linarith only[t9,w0,w6,t5,t7,t8,m1,w9,w8,t1,un,ezr,erz,q3,q4,j1]
     ·linarith only[t9,w0,w6,t5,t8,w3,m1,w9,t1,ut,ezr,erz,q3,q4,j5,q1]
     ·linarith only[t9,w0,w6,t5,w3,m1,w9,w8,t1,un,ez,ezr,erz,q3,q4,q1]
     ·linarith only[t9,w0,w6,t5,w3,m1,w9,w8,t1,ut,ez,ezr,erz,q3,q4,q1]
    ·rcases h.vCases with q1|⟨q1,j1,f3,f4,g4,g3⟩
     ·rcases h.zero66 with q6|q6|q6|q6
      ·exfalso;linarith only[q2,q6]
      ·exfalso;linarith only[j0,q6]
      ·rcases h.alignedZero73 q2 j0 with ⟨q8,alignedPay⟩|⟨⟨q8,f7⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[t9,w0,w6,w3,m1,w9,t1,ut,erz,q3,q4,q0,j2,q1,q6,q7]
        ·linarith only[t9,w0,w6,t5,t8,w3,m1,w9,w8,t1,ut,erz,q3,q4,q1,q7]
       ·rcases alignedPay with q7|⟨q7,f6⟩
        ·linarith only[t9,w0,w6,w3,m1,w9,t1,ut,erz,q3,q4,q0,j2,q1,q6,q7]
        ·linarith only[t9,w0,w6,t8,w3,m1,w9,w8,t1,ut,erz,q3,q4,q1,q6,f6]
       ·linarith only[t9,w0,w6,t8,w3,m1,w9,t1,ut,erz,q3,q4,j2,q1,q6,q8]
       ·rcases alignedPay with q7|q7
        ·linarith only[t9,w0,w6,w3,m1,w9,t1,ut,erz,q3,q4,q0,j2,q1,q6,q7]
        ·linarith only[t9,w0,w6,t8,w3,m1,w9,w8,t1,ut,erz,q3,q4,q1,q6,q7]
       ·rcases alignedPay with q7|q7
        ·linarith only[t9,w0,w6,w3,m1,w9,t1,ut,erz,q3,q4,q0,j2,q1,q6,q7]
        ·linarith only[t9,w0,w6,t8,w3,m1,w9,w8,t1,ut,erz,q3,q4,q1,q6,q7]
      ·linarith only[t9,w0,w6,m1,w9,t1,ut,ez,erz,q3,q4,q0,j5,j2,q1,q6]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      exfalso;linarith only[t5,t8,q3,q0,j5,q1,vr,vw]
    ·linarith only[t9,w0,w6,t8,w3,m1,w9,t1,ut,ez,ezr,erz,q3,q4,j5,j2]
    ·rcases h.vCases with q1|⟨q1,j1,f3,f4,g4,g3⟩
     ·rcases h.zero66 with q6|q6|q6|q6
      ·exfalso;linarith only[q2,q6]
      ·exfalso;linarith only[j0,q6]
      ·rcases h.alignedZero73 q2 j0 with ⟨q8,alignedPay⟩|⟨⟨q8,f7⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[t9,w0,w6,w3,m1,w9,t1,ut,erz,q3,q4,q0,j2,q1,q6,q7]
        ·linarith only[t9,w0,w6,t5,t8,w3,m1,w9,w8,t1,ut,erz,q3,q4,q1,q7]
       ·rcases alignedPay with q7|⟨q7,f6⟩
        ·linarith only[t9,w0,w6,w3,m1,w9,t1,ut,erz,q3,q4,q0,j2,q1,q6,q7]
        ·linarith only[t9,w0,w6,t8,w3,m1,w9,w8,t1,ut,erz,q3,q4,q1,q6,f6]
       ·linarith only[t9,w0,w6,t5,t8,w3,m1,w9,t1,ut,erz,q3,q4,j2,q1,q8]
       ·rcases alignedPay with q7|q7
        ·linarith only[t9,w0,w6,w3,m1,w9,t1,ut,erz,q3,q4,q0,j2,q1,q6,q7]
        ·linarith only[t9,w0,w6,t8,w3,m1,w9,w8,t1,ut,erz,q3,q4,q1,q6,q7]
       ·rcases alignedPay with q7|q7
        ·linarith only[t9,w0,w6,w3,m1,w9,t1,ut,erz,q3,q4,q0,j2,q1,q6,q7]
        ·linarith only[t9,w0,w6,t8,w3,m1,w9,w8,t1,ut,erz,q3,q4,q1,q6,q7]
      ·linarith only[t9,w0,w6,m1,w9,t1,ut,ez,erz,q3,q4,q0,j5,j2,q1,q6]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      exfalso;linarith only[t5,t8,q3,q0,j5,q1,vr,vw]
    ·rcases h.vCases with q1|⟨q1,j1,f3,f4,g4,g3⟩
     ·rcases h.zero66 with q6|q6|q6|q6
      ·exfalso;linarith only[q2,q6]
      ·exfalso;linarith only[j0,q6]
      ·rcases h.alignedZero73 q2 j0 with ⟨q8,alignedPay⟩|⟨⟨q8,f7⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[t9,w0,w6,w3,m1,w9,t1,ut,erz,q3,q4,q0,j2,q1,q6,q7]
        ·linarith only[t9,w0,w6,t5,t8,w3,m1,w9,w8,t1,ut,erz,q3,q4,q1,q7]
       ·rcases alignedPay with q7|⟨q7,f6⟩
        ·linarith only[t9,w0,w6,w3,m1,w9,t1,ut,erz,q3,q4,q0,j2,q1,q6,q7]
        ·linarith only[t9,w0,w6,t8,w3,m1,w9,w8,t1,ut,erz,q3,q4,q1,q6,f6]
       ·linarith only[t9,w0,w6,t5,t8,w3,m1,w9,t1,ut,erz,q3,q4,j2,q1,q8]
       ·rcases alignedPay with q7|q7
        ·linarith only[t9,w0,w6,w3,m1,w9,t1,ut,erz,q3,q4,q0,j2,q1,q6,q7]
        ·linarith only[t9,w0,w6,t8,w3,m1,w9,w8,t1,ut,erz,q3,q4,q1,q6,q7]
       ·rcases alignedPay with q7|q7
        ·linarith only[t9,w0,w6,w3,m1,w9,t1,ut,erz,q3,q4,q0,j2,q1,q6,q7]
        ·linarith only[t9,w0,w6,t8,w3,m1,w9,w8,t1,ut,erz,q3,q4,q1,q6,q7]
      ·linarith only[t9,w0,w6,m1,w9,t1,ut,ez,erz,q3,q4,q0,j5,j2,q1,q6]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      exfalso;linarith only[t5,t8,q3,q0,j5,q1,vr,vw]
   ·linarith only[t9,w0,w6,t5,t7,t8,m1,w9,re,av,ezr,erz,q3,q4,q0,q9]
   ·rcases h.zeros60 with ⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0,j5,j2⟩|⟨q2,j0,j5,j2⟩|⟨q2,j0,j5,j2⟩|⟨q2,j0,j5,j2⟩|⟨q2,j0,j5,j2⟩
    ·linarith only[t9,w0,w6,t5,t7,t8,m1,w9,re,av,ezr,erz,q3,q4,q2,j0]
    ·linarith only[t9,w0,w6,w1,m1,w9,w8,t1,un,uv,ez,ezr,q3,q4,q0,j0]
    ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
     ·exfalso;linarith only[q2,q1]
     ·exfalso;linarith only[j0,q1]
     ·linarith only[t9,w0,w6,t5,t8,w3,m1,w9,t1,ut,ezr,erz,q3,q4,j2,q1]
     ·linarith only[t9,w0,w6,t5,t8,w3,m1,w9,w8,t1,ut,ezr,erz,q3,q4,q1]
     ·linarith only[t9,w0,w6,t5,t7,t8,m1,w9,w8,t1,un,ezr,erz,q3,q4,j1]
     ·linarith only[t9,w0,w6,t5,t8,w3,m1,w9,t1,ut,ezr,erz,q3,q4,j5,q1]
     ·linarith only[t9,w0,w6,t5,t8,w3,m1,w9,w8,t1,un,ezr,erz,q3,q4,q1]
     ·linarith only[t9,w0,w6,t5,w3,m1,w9,w8,t1,ut,ez,ezr,erz,q3,q4,q1]
    ·rcases h.vCases with q1|⟨q1,j1,f3,f4,g4,g3⟩
     ·rcases h.zero66 with q6|q6|q6|q6
      ·exfalso;linarith only[q2,q6]
      ·exfalso;linarith only[j0,q6]
      ·rcases h.alignedZero73 q2 j0 with ⟨q8,alignedPay⟩|⟨⟨q8,f7⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[t9,w0,w6,t5,w3,m1,w9,t1,ut,erz,q3,q4,j2,q1,q8,q7]
        ·linarith only[t9,w0,w6,t5,t8,w3,m1,w9,w8,t1,ut,erz,q3,q4,q1,q7]
       ·rcases alignedPay with q7|⟨q7,f6⟩
        ·linarith only[t9,w0,w6,w3,m1,w9,t1,ut,erz,q3,q4,j2,q1,q6,f7,q7]
        ·linarith only[t9,w0,w6,t8,w3,m1,w9,w8,t1,ut,erz,q3,q4,q1,q6,f6]
       ·linarith only[t9,w0,w6,t8,w3,m1,w9,t1,ut,erz,q3,q4,j2,q1,q6,q8]
       ·rcases alignedPay with q7|q7
        ·linarith only[t9,w0,w6,w3,m1,w9,t1,ut,erz,q3,q4,j2,q1,q6,q8,q7]
        ·linarith only[t9,w0,w6,t8,w3,m1,w9,w8,t1,ut,erz,q3,q4,q1,q6,q7]
       ·rcases alignedPay with q7|q7
        ·linarith only[t9,w0,w6,w3,m1,w9,t1,ut,erz,q3,q4,j2,q1,q6,q8,q7]
        ·linarith only[t9,w0,w6,t8,w3,m1,w9,w8,t1,ut,erz,q3,q4,q1,q6,q7]
      ·rcases h.zero67 with q8|q8|q8|⟨q8,f7⟩|q8|q8|q8
       ·exfalso;linarith only[q2,q8]
       ·exfalso;linarith only[j0,q8]
       ·linarith only[t9,w0,w6,w1,w3,m1,w9,t1,ut,erz,q3,q4,j2,q1,q6,q8]
       ·linarith only[t9,w0,w6,w3,m1,w9,t1,re,ut,erz,q3,q4,j5,q1,q6,f7]
       ·linarith only[t9,w0,w6,w3,m1,w9,t1,re,ut,erz,q3,q4,j2,q1,q6,q8]
       ·linarith only[t9,w0,w6,w3,m1,w9,t1,re,ut,erz,q3,q4,j5,q1,q6,q8]
       ·linarith only[t9,w0,w6,w3,m1,w9,t1,re,ut,erz,q3,q4,j5,q1,q6,q8]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[t9,w0,w6,w1,m1,w9,t1,q3,q4,j2,q1,j1,g3,ve,vr,vw]
    ·linarith only[t9,w0,w6,t8,w3,m1,w9,t1,ut,ez,ezr,erz,q3,q4,j5,j2]
    ·rcases h.vCases with q1|⟨q1,j1,f3,f4,g4,g3⟩
     ·rcases h.alignedZero73 q2 j0 with ⟨q6,alignedPay⟩|⟨⟨q6,j9⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
      ·rcases alignedPay with q8|q8
       ·linarith only[t9,w0,w6,t5,w3,m1,w9,t1,ut,erz,q3,q4,j2,q1,q6,q8]
       ·linarith only[t9,w0,w6,t5,w3,m1,w9,w8,t1,ut,ez,erz,q3,q4,q1,q8]
      ·rcases alignedPay with q8|⟨q8,f7⟩
       ·linarith only[t9,w0,w6,w3,m1,w9,t1,re,ut,erz,q3,q4,q1,q6,j9,q8]
       ·linarith only[t9,w0,w6,w3,m1,w9,w8,t1,re,ut,ez,erz,q3,q4,q1,f7]
      ·linarith only[t9,w0,w6,t5,t8,w3,m1,w9,t1,ut,erz,q3,q4,j2,q1,q6]
      ·rcases alignedPay with q8|q8
       ·linarith only[t9,w0,w6,w3,m1,w9,t1,re,ut,erz,q3,q4,j2,q1,q6,q8]
       ·linarith only[t9,w0,w6,t8,w3,m1,w9,w8,t1,re,ut,erz,q3,q4,q1,q8]
      ·rcases alignedPay with q8|q8
       ·linarith only[t9,w0,w6,w3,m1,w9,t1,re,ut,erz,q3,q4,j2,q1,q6,q8]
       ·linarith only[t9,w0,w6,t8,w3,m1,w9,w8,t1,ut,ez,erz,q3,q4,q1,q8]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[t9,w0,w6,w1,m1,w9,t1,q3,q4,j2,q1,j1,g3,ve,vr,vw]
    ·rcases h.vCases with q1|⟨q1,j1,f3,f4,g4,g3⟩
     ·rcases h.alignedZero73 q2 j0 with ⟨q6,alignedPay⟩|⟨⟨q6,j9⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
      ·rcases alignedPay with q8|q8
       ·linarith only[t9,w0,w6,t5,w3,m1,w9,t1,ut,erz,q3,q4,j2,q1,q6,q8]
       ·linarith only[t9,w0,w6,t5,w3,m1,w9,w8,t1,ut,ez,erz,q3,q4,q1,q8]
      ·rcases alignedPay with q8|⟨q8,f7⟩
       ·linarith only[t9,w0,w6,w3,m1,w9,t1,re,ut,erz,q3,q4,j2,q1,j9,q8]
       ·linarith only[t9,w0,w6,w3,m1,w9,w8,t1,re,ut,ez,erz,q3,q4,q1,f7]
      ·linarith only[t9,w0,w6,t5,t8,w3,m1,w9,t1,ut,erz,q3,q4,j2,q1,q6]
      ·rcases alignedPay with q8|q8
       ·linarith only[t9,w0,w6,w3,m1,w9,t1,re,ut,erz,q3,q4,j2,q1,q6,q8]
       ·linarith only[t9,w0,w6,t8,w3,m1,w9,w8,t1,re,ut,erz,q3,q4,q1,q8]
      ·rcases alignedPay with q8|q8
       ·linarith only[t9,w0,w6,w3,m1,w9,t1,re,ut,erz,q3,q4,j2,q1,q6,q8]
       ·linarith only[t9,w0,w6,t8,w3,m1,w9,w8,t1,ut,ez,erz,q3,q4,q1,q8]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      linarith only[t9,w0,w6,w1,m1,w9,t1,q3,q4,j2,q1,j1,g3,ve,vr,vw]
  ·linarith only[t9,w0,w6,t7,t8,w3,m1,w9,t1,ut,rb,ez,erz,q3,q4]
  ·linarith only[t9,w0,w6,t7,t8,w3,m1,w9,t1,ut,rb,ez,erz,q3,q4]
  ·linarith only[t9,w0,w6,h.q.he.2,w1,m1,w9,t4,t1,ut,ez,kz,kwz,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t8:=h.q.hv.2;have w0:=h.q.hL;have w1:=h.q.hi;have w6:=h.q.hX;have w9:=h.cz;have m1:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4,f8⟩|⟨q3,q4,f8⟩|⟨q3,q4⟩
  ·rcases hf with q0|q0
   ·linarith only[w0,w6,w1,t8,h.q.hK,m1,h.so,w9,t4,t1,ut,cm,hg,ie,q4,q0]
   ·linarith only[w0,w6,w1,h.q.ha,m1,h.so,w9,t4,t1,ut,av,cm,hg,ie,q3,q4,q0]
  ·rcases h.far1 hg more q3 with q0|q0
   ·rcases hf with q2|q2
    ·linarith only[w0,w1,t8,m1,h.so,w9,t4,t1,ut,cm,hg,ie,q3,q4,q0,q2]
    ·linarith only[w0,w1,h.q.ha,m1,h.so,w9,t4,t1,ut,av,cm,hg,ie,q3,q4,q0,q2]
   ·linarith only[w0,w6,w1,t8,m1,h.so,w9,t4,t1,ut,cm,ie,gr,q3,q4,q0]
  ·rcases id hp with q0|⟨q0,q9⟩|q0
   ·exfalso;linarith only[q3,q0]
   ·linarith only[w6,w1,t8,m1,h.so,w9,t4,t1,ut,cm,ie,gr,her,q3,f8,q9]
   ·linarith only[w0,w6,w1,t8,m1,w9,t1,t3,ut,av,cm,ie,gr,her,hw,f8,q0]
  ·linarith only[w0,w6,w1,t8,m1,w9,t1,t3,ut,av,cm,ie,gr,her,hw,q3,f8]
  ·linarith only[w0,w6,w1,t8,m1,w9,t1,t3,ut,av,cm,ie,gr,her,hw,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t9:=h.q.hc;have w1:=h.q.hi;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t9,w1,h.q.ha,m1,m2,w9,t4,t1,ut,av,hg,ie,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[t9,w1,h.q.hv.2,m1,m2,w9,t4,t1,ut,hg,ie,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t9,w1,h.q.ha,m1,m2,w9,t4,t1,ut,av,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t9,w1,h.q.hv.2,m1,m2,w9,t4,t1,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t9,w1,h.q.ha,m1,m2,w9,t4,t1,ut,av,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t9,w1,h.q.hv.2,m1,m2,w9,t4,t1,ut,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith only[t9,h.q.he.1,w1,h.q.hr,m1,m2,w9,t4,t1,ut,hs,rv,q5,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[w1,h.q.ha,m1,m2,w9,t4,t1,ut,av,cm,ie,hs,hL,hX,lmu,q5,y,q0]
   ·linarith only[h.q.he.1,w1,m1,m2,w9,t4,t1,ut,cm,ie,hs,rv,lmu,xmu,q5,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t5:=h.q.he.1;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w4:=h.q.ha;have w6:=h.q.hX;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,j7⟩|⟨q5,j7⟩|⟨q5,j7⟩
  ·specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·linarith only[t9,w6,t7,m1,m2,w9,t4,t1,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with q0|q0
    ·rcases step53 r (28) with q2|q2
     ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,high.eq,wax0,q2]
     ·rcases h.vCases with q1|⟨q1,j1,f3,f4,g4,g3⟩
      ·linarith only[t9,w0,w6,m1,m2,w9,t4,un,ut,hg,la,high.eq,wax0,wax1,q0,q2,q1]
      ·exfalso;linarith only[t6,hg,high.eq,wax0,q0,j1,f4]
    ·linarith only[t9,w0,w6,t5,w1,m1,m2,w9,t4,t1,ut,ie,q5,wax0,wax1,q0]
   ·linarith only[t9,t5,w1,m1,w9,t4,t1,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (22) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
     ·exfalso;linarith only[t6,t7,t8,w4,m1,m2,hg,high.eq,wax0,q2]
     ·exfalso;linarith only[t7,w4,m1,m2,hg,ie,high.eq,wax0,q0,q2]
    ·rcases h.vCases with q2|⟨q2,j0,j5,j2,g0,g7⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with q1|q1
      ·linarith only[t9,w0,w1,m1,m2,w9,t4,un,ut,q5,wax0,wax1,wax2,q0,q2,q1]
      ·rcases step53 w (42) with q6|q6
       ·linarith only[t9,w0,t5,w1,m1,w9,t4,t1,ut,q5,wax0,wax1,wax2,q2,q1,q6]
       ·linarith only[t9,w0,t5,t7,m1,m2,w9,t4,t1,ut,ie,q5,wax0,wax1,wax2,q6]
     ·rcases splitGap53 h.q.hp (by decide) (11) with q1|q1
      ·exfalso;linarith only[t6,hg,high.eq,wax0,j0,j2,q1]
      ·linarith only[t9,w0,w1,m1,w9,t1,h.pay.floor,ie,high.eq,q5,wax0,wax1,wax2,q2,j0,g7,q1]
   ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j4,j6⟩|⟨q0,q9,j4,j6⟩|⟨q0,q9,j4,j6,g2⟩|⟨q0,q9,j4,j6,g2⟩
    ·linarith only[t9,w6,w1,m1,w9,uv,av,ie,lm,high.eq,high.w2,q5,wax0,wax1,wax2,q0,q9]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
     ·linarith only[t9,w6,t6,t7,m1,w9,t1,ut,yn,ya,ie,high.w2,q5,wax0,wax1,wax2,j6,q2]
     ·rcases h.vCases with q1|⟨q1,j1,f3,f4,g4,g3⟩
      ·rcases step53 p (79) with q6|q6
       ·linarith only[t9,w6,m1,w9,t1,ut,ie,high.eq,q5,wax0,wax1,wax2,q9,j6,q2,q1,q6]
       ·linarith only[t9,w6,t5,w1,m1,w9,t1,ut,high.eq,q5,wax0,wax1,wax2,q9,q2,q1,q6]
      ·linarith only[t9,w6,w1,m1,w9,t1,ie,high.eq,q5,wax0,wax1,wax2,j6,q2,q1,j1,g3]
    ·rcases h.vCases with q2|⟨q2,j0,j5,j2,g0,g7⟩
     ·linarith only[t9,w6,w1,w4,m1,w9,t1,ut,lm,high.eq,q5,wax0,wax1,wax2,q9,j6,q2]
     ·exfalso;linarith only[t6,w1,high.w2,j4,q2,j0]
    ·linarith only[t9,w6,t5,w1,m1,w9,t1,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q9,j6]
    ·linarith only[t9,w6,t5,w1,m1,w9,t1,ut,ie,lm,high.eq,q5,wax0,wax1,wax2,q9,j6]
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j4,j6⟩|⟨q0,q9,j4,j6⟩|⟨q0,q9,j4,j6,g2⟩|⟨q0,q9,j4,j6,g2⟩
     ·linarith only[t9,w0,w6,w1,m1,w9,uv,av,ie,lm,high.eq,high.w2,q5,wax0,y7,q0,q9]
     ·linarith only[t9,w0,w6,t5,w1,m1,w9,t1,ut,ie,high.eq,high.w2,q5,wax0,y7,q9,j6]
     ·linarith only[t9,w0,w6,w1,m1,w9,t1,ut,uv,ie,high.eq,high.w2,high.w5,q5,wax0,y7,j6]
     ·linarith only[t9,w0,w6,t5,w1,m1,w9,t1,ut,ie,lm,high.eq,q5,wax0,y7,q9,j6]
     ·linarith only[t9,w0,w6,t5,w1,m1,w9,t1,ut,ie,lm,high.eq,q5,wax0,y7,q9,j6]
    ·rcases h.mains60 high with ⟨q0,q9⟩|⟨q0,q9,j4,j6⟩|⟨q0,q9,j4,j6⟩|⟨q0,q9,j4,j6,g2⟩|⟨q0,q9,j4,j6,g2⟩
     ·linarith only[t9,w0,w6,w1,m1,w9,uv,av,ie,lm,high.eq,high.w2,q5,wax1,ge8,q0,q9]
     ·linarith only[t9,w0,w6,t5,w1,m1,w9,t1,ut,ie,high.eq,high.w2,q5,wax1,ge8,q9,j6]
     ·linarith only[t9,w0,w6,w1,m1,w9,t1,ut,uv,ie,high.eq,high.w2,high.w5,q5,wax1,ge8,j6]
     ·linarith only[t9,w0,w6,t5,w1,m1,w9,t1,ut,ie,lm,high.eq,q5,wax1,ge8,q9,j6]
     ·linarith only[t9,w0,w6,t5,w1,m1,w9,t1,ut,ie,lm,high.eq,q5,wax1,ge8,q9,j6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q5 with q0|⟨q0,q9⟩|q0
   ·linarith only[w0,w6,t5,w1,m1,w9,t4,t1,ut,av,ie,la,high.eq,q5,j7,y,q0]
   ·linarith only[w6,t5,w1,m1,w9,t4,t1,ut,av,ie,la,high.eq,q5,j7,y,q0,q9]
   ·rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,j5,j2⟩|⟨q2,j0,j5,j2⟩|⟨q2,j0,j5,j2,g0⟩|⟨q2,j0,j5,j2,g0⟩
    ·linarith only[w0,w6,w1,m1,w9,uv,av,ie,lm,high.eq,high.w2,q5,j7,y,q0,q2,j0]
    ·linarith only[w0,w6,t5,w1,m1,w9,t1,ut,ie,high.eq,high.w2,q5,j7,y,q0,j0,j2]
    ·rcases h.vCases with q1|⟨q1,j1,f3,f4,g4,g3⟩
     ·linarith only[w0,w6,w1,w4,m1,w9,t1,ut,lm,high.eq,q5,j7,y,q0,j0,j2,q1]
     ·exfalso;linarith only[t6,w1,high.w2,j5,q1,j1]
    ·linarith only[w0,w6,t5,w1,m1,w9,t1,ut,ie,lm,high.eq,q5,j7,y,q0,j0,j2]
    ·linarith only[w0,w6,t5,w1,m1,w9,t1,ut,ie,lm,high.eq,q5,j7,y,q0,j0,j2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q5 with q0|⟨q0,q9,j4⟩|q0
   ·linarith only[w0,w6,t5,w1,m1,w9,t4,t1,ut,av,ie,la,high.eq,q5,j7,y,q0]
   ·linarith only[t5,w1,m1,w9,t4,t1,ut,av,ie,la,high.eq,high.w2,q5,j7,y,q9,j4]
   ·linarith only[w0,w6,t5,w1,m1,w9,t1,h.pay.floor,ut,ie,lm,high.eq,high.w2,q5,j7,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w0,w6,t5,w1,m1,w9,t4,t1,ut,av,cm,ie,la,high.eq,high.w2,j7,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

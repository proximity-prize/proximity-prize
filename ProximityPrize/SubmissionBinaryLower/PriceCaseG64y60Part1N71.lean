import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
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
theorem pay71PriceCaseG64y60x148q3:MixRules62 .psi 64 ⟨1564585041,1434544679,-1602427622,319345296,987828369,-1307157665,-267812325,0,59839437,2027170709,29211267,41920142,-518598570,100,49452745,0,8991655⟩ 39978116:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w3:=h.q.hr;have w8:=h.limit;have w9:=h.cz;have m0:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q5,f6,g8⟩|⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q1,q6,j2,j8⟩|⟨q1,q6,j2,j8,f9⟩
   ·linarith only[t9,w1,m0,h.so,w9,t4,t1,un,ue,ezr,erz,q2,q5,g8,j8]
   ·linarith only[t9,w1,m0,h.so,t4,t1,un,ue,ezr,erz,q2,q5,g8,j8,f9]
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q1,q6⟩|⟨q1,q6,j2⟩
   ·rcases h.fix with q0|⟨q0,q8,j6⟩
    ·rcases h.noGPay with q4|⟨q4,j0⟩|q4
     ·linarith only[t9,w0,t5,t7,t8,m0,w9,t4,ut,erz,az,q2,q5,q6,q0,q4]
     ·exfalso;linarith only[q0,q4]
     ·rcases h.zeros60 with ⟨q3,j3⟩|⟨q3,j3⟩|⟨q3,j3,j7,f0⟩|⟨q3,j3,j7,f0⟩|⟨q3,j3,j7,f0⟩|⟨q3,j3,j7,f0⟩|⟨q3,j3,j7,f0⟩
      ·exfalso;linarith only[q0,q3]
      ·linarith only[t9,w0,t6,w1,m0,w9,w8,t1,un,ez,ezr,q2,q5,q6,q4,j3]
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
       ·exfalso;linarith only[q0,q7]
       ·exfalso;linarith only[j3,q7]
       ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q2,q5,q6,q0,j7,f0,q7]
       ·linarith only[t9,w0,t5,t7,w3,m0,w9,w8,ut,ez,erz,q2,q5,q6,q0,q7]
       ·linarith only[t9,w0,t7,w3,m0,w9,w8,t1,un,ezr,erz,q2,q5,q6,q7,f4]
       ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,ut,erz,q2,q5,q6,q0,j7,q7]
       ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q6,q0,q7]
       ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q6,q0,q7]
      ·rcases h.zero66 with q7|q7|q7|q7
       ·exfalso;linarith only[q0,q7]
       ·exfalso;linarith only[j3,q7]
       ·rcases h.alignedZero73 q3 j3 with ⟨j1,alignedPay⟩|⟨⟨j1,g5⟩,alignedPay⟩|⟨j1,alignedPay⟩|⟨j1,alignedPay⟩|⟨j1,alignedPay⟩
        ·rcases alignedPay with j5|j5
         ·linarith only[t9,w0,t5,w3,m0,w9,ut,erz,hz.hw,q2,q5,q6,q0,f0,j1,j5]
         ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q6,q0,j5]
        ·rcases alignedPay with j5|⟨j5,g9⟩
         ·linarith only[t9,w0,t7,w3,m0,w9,ut,erz,q2,q5,q6,q0,f0,q7,g5,j5]
         ·linarith only[t9,w0,t8,w3,m0,w9,w8,ut,erz,q2,q5,q6,q0,q7,j5,g9]
        ·linarith only[t9,w0,t7,t8,w3,m0,w9,ut,erz,q2,q5,q6,q0,f0,q7,j1]
        ·rcases alignedPay with j5|j5
         ·linarith only[t9,w0,w3,m0,w9,ut,ezr,erz,q2,q5,q6,q0,f0,q7,j1,j5]
         ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q6,q0,j5]
        ·rcases alignedPay with j5|j5
         ·linarith only[t9,w0,t7,w3,m0,w9,ut,erz,q2,q5,q6,q0,f0,q7,j1,j5]
         ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q6,q0,j5]
       ·rcases h.zero67 with j1|j1|j1|⟨j1,g5⟩|j1|j1|j1
        ·exfalso;linarith only[q0,j1]
        ·exfalso;linarith only[j3,j1]
        ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q2,q5,q6,q0,f0,q7,j1]
        ·linarith only[t9,w0,t5,t7,m0,w9,t1,un,ezr,erz,q2,q5,q6,f0,q7,g5]
        ·linarith only[t9,w0,t7,m0,w9,t1,un,ezr,erz,hz.hw,q2,q5,q6,f0,q7,j1]
        ·linarith only[t9,w0,t5,t7,m0,w9,t1,un,ezr,erz,q2,q5,q6,f0,q7,j1]
        ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q2,q5,q6,q0,j7,q7,j1]
      ·linarith only[t9,w0,t7,w3,m0,w9,re,ut,ez,erz,q2,q5,q6,q0,j7,f0]
      ·rcases h.neg hz with q7|⟨q7,f4⟩
       ·rcases h.vCases with j1|⟨j1,g5,o6,o7,o8,o4⟩
        ·rcases h.alignedZero73 q3 j3 with ⟨j5,alignedPay⟩|⟨⟨j5,g9⟩,alignedPay⟩|⟨j5,alignedPay⟩|⟨j5,alignedPay⟩|⟨j5,alignedPay⟩
         ·rcases alignedPay with j9|j9
          ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q2,q5,q6,q0,f0,j5,j9]
          ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q6,q0,j9]
         ·rcases alignedPay with j9|⟨j9,y3⟩
          ·linarith only[t9,w0,t7,w3,m0,w9,re,ut,erz,q2,q5,q6,q0,j5,g9,j9]
          ·linarith only[t9,w0,t7,w3,m0,w9,w8,ut,ez,erz,q2,q5,q6,q0,j9,y3]
         ·linarith only[t9,w0,w3,m0,w9,ut,ez,erz,hz.hw,q2,q5,q6,q0,f0,j1,j5]
         ·rcases alignedPay with j9|j9
          ·linarith only[t9,w0,w3,m0,w9,re,ut,erz,q2,q5,q6,q0,f0,j1,j5,j9]
          ·linarith only[t9,w0,w3,m0,w9,w8,ut,ez,erz,hz.hw,q2,q5,q6,q0,j1,j9]
         ·rcases alignedPay with j9|j9
          ·linarith only[t9,w0,t7,w3,m0,w9,re,ut,erz,q2,q5,q6,q0,f0,j5,j9]
          ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q6,q0,j9]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j1
         linarith only[t9,w0,w1,m0,w9,t1,q5,q1,q6,f0,q7,j1,g5,o4,ve,vr]
       ·rcases h.zero67 with j1|j1|j1|⟨j1,g5⟩|j1|j1|j1
        ·exfalso;linarith only[q0,j1]
        ·exfalso;linarith only[j3,j1]
        ·linarith only[t9,w0,t5,w1,w3,m0,w9,w8,t1,un,ezr,q2,q5,q6,q7,j1]
        ·linarith only[t9,w0,w1,w3,m0,w9,w8,t1,un,ue,ezr,q2,q5,q6,q7,g5]
        ·linarith only[t9,w0,t5,w1,w3,m0,w9,t1,un,av,ezr,q2,q5,q6,q7,j1]
        ·linarith only[t9,w0,t5,w1,m0,w9,w8,t1,un,ue,ezr,q2,q5,q6,q7,j1]
        ·linarith only[t9,w0,w1,w3,m0,w9,w8,t1,un,ue,ezr,q2,q5,q6,q7,j1]
      ·rcases h.alignedZero73 q3 j3 with ⟨q7,alignedPay⟩|⟨⟨q7,f4⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
       ·rcases alignedPay with j1|j1
        ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q2,q5,q6,q0,f0,q7,j1]
        ·linarith only[t9,w0,t5,t7,w3,m0,w9,w8,ut,ez,erz,q2,q5,q6,q0,j1]
       ·rcases alignedPay with j1|⟨j1,g5⟩
        ·linarith only[t9,w0,t7,w3,m0,w9,re,ut,erz,q2,q5,q6,q0,f0,f4,j1]
        ·linarith only[t9,w0,t7,t8,w3,m0,w9,w8,ut,erz,hz.hw,q2,q5,q6,q0,g5]
       ·linarith only[t9,w0,t7,t8,w3,m0,w9,ut,erz,hz.hw,q2,q5,q6,q0,f0,q7]
       ·rcases alignedPay with j1|j1
        ·linarith only[t9,w0,w3,m0,w9,re,ut,ezr,erz,q2,q5,q6,q0,f0,q7,j1]
        ·linarith only[t9,w0,t7,t8,w3,m0,w9,w8,ut,erz,hz.hw,q2,q5,q6,q0,j1]
       ·rcases alignedPay with j1|j1
        ·linarith only[t9,w0,t7,w3,m0,w9,ut,ezr,erz,q2,q5,q6,q0,f0,q7,j1]
        ·linarith only[t9,w0,t5,t7,w3,m0,w9,w8,ut,ez,erz,q2,q5,q6,q0,j1]
    ·rcases h.cash67 with q4|⟨q4,j0⟩
     ·exfalso;linarith only[q0,q4]
     ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,t3,av,ezr,erz,q2,q5,q6,j0]
   ·linarith only[t9,w0,t7,w3,m0,t3,rb,ez,ezr,erz,az,hz.hw,q2,q5,q6,j2]
  ·rcases h.fix with q1|⟨q1,q6,j2⟩
   ·have mixZ:=pickZero73_2 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q8⟩
    ·rcases h.zeros60 with ⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0,f2,f1⟩|⟨q4,j0,f2,f1⟩|⟨q4,j0,f2,f1⟩|⟨q4,j0,f2,f1⟩|⟨q4,j0,f2,f1⟩
     ·exfalso;linarith only[q1,q4]
     ·linarith only[t9,w0,t8,m0,w9,w8,ut,uv,rb,ez,ezr,q2,q5,q1,q8,j0]
     ·linarith only[t9,w0,t5,t7,t8,m0,w9,w8,ut,ezr,erz,q2,q5,q1,q8,f1]
     ·linarith only[t9,w0,t6,w1,t7,m0,w9,w8,t1,un,ezr,erz,q2,q5,q8,f1]
     ·linarith only[t9,w0,t7,w3,m0,w9,ut,ez,ezr,erz,q2,q5,q1,q8,f2,f1]
     ·linarith only[t9,w0,t6,w1,m0,w9,w8,ut,rb,ez,ezr,q2,q5,q1,q8,f1]
     ·linarith only[t9,w0,t6,w1,m0,w9,w8,t1,un,ez,ezr,erz,q2,q5,q8,f1]
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exfalso;linarith only[q1,q0]
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,j0⟩
     ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,t3,av,ezr,erz,q2,q5,q8,j0]
  ·rcases h.noGPay with q1|⟨q1,q6⟩|q1
   ·exfalso;linarith only[t5,t7,t8,h.b0,h.so,az,hz.hw,q2,q1]
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exfalso;linarith only[q1,q0]
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,j0⟩
     ·linarith only[t9,w0,t7,w3,m0,w9,t3,ez,ezr,erz,az,hz.hw,q2,q5,q8,j0]
   ·have mixZ:=pickZero73_3 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q8⟩
    ·linarith only[t9,w0,t7,m0,w9,t1,ut,av,ez,ezr,erz,hz.hw,q2,q5,q1,q8]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
   ·linarith only[t9,w0,w1,m0,w9,t4,ut,uv,uk,ez,kz,kwz,q2,q5,j2]
   ·linarith only[t9,w0,w1,m0,t4,ut,uv,uk,ez,kz,kwz,q2,q5,q6,j2]
   ·linarith only[t9,w0,w1,m0,w9,t4,ut,uv,uk,ez,kz,kwz,q5,q1,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t7:=h.q.hv.1;have w0:=h.q.hL;have w1:=h.q.hi;have w4:=h.q.ha;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5,f6⟩|⟨q2,q5,f6⟩|⟨q2,q5⟩
  ·rcases hf with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,j6⟩|⟨q0,q8,j6⟩|⟨q0,q8⟩
    ·linarith only[w0,h.q.he.2,w1,h.bi,m2,w9,t4,t1,uv,uk,cm,hg,ie,q5,q1,q8]
    ·linarith only[w0,w1,m1,m2,w9,t4,um,ut,uv,cm,hg,ie,q5,q1,q0,j6]
    ·exfalso;linarith only[q2,q0]
    ·exfalso;linarith only[q2,q0]
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,j6⟩|⟨q0,q8,j6⟩|⟨q0,q8⟩
    ·linarith only[w0,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,cm,hg,q2,q5,q1,q8]
    ·linarith only[w0,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,cm,hg,q2,q5,q1,j6]
    ·exfalso;linarith only[q2,q0]
    ·exfalso;linarith only[q2,q0]
  ·rcases h.far1 hg more q2 with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,j6⟩|⟨q0,q8,j6⟩|⟨q0,q8⟩
    ·exfalso;linarith only[q2,q0]
    ·rcases hf with q4|q4
     ·linarith only[w0,w1,m1,m2,w9,t4,um,ut,uv,cm,hg,ie,q2,q5,j6,q4]
     ·linarith only[w0,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,cm,hg,q2,q5,j6,q4]
    ·exfalso;linarith only[q2,q0]
    ·exfalso;linarith only[q2,q0]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q4|⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0⟩
     ·exfalso;linarith only[q1,q4]
     ·rcases costs53 mix hp with ⟨q3,j3⟩|⟨q3,j3,j7⟩|⟨q3,j3,j7⟩|⟨q3,j3⟩
      ·exfalso;linarith only[q2,q3]
      ·linarith only[w0,w1,m1,m2,w9,t4,um,ut,uv,ie,q2,q5,q1,q0,j0,j7]
      ·exfalso;linarith only[q2,q3]
      ·exfalso;linarith only[q2,q3]
     ·rcases costs53 mix hp with ⟨q3,j3⟩|⟨q3,j3,j7⟩|⟨q3,j3,j7⟩|⟨q3,j3⟩
      ·exfalso;linarith only[q2,q3]
      ·linarith only[w0,w1,m1,m2,w9,t4,um,ut,uv,ie,q2,q5,q0,q4,j0,j7]
      ·exfalso;linarith only[q2,q3]
      ·exfalso;linarith only[q2,q3]
     ·rcases costs53 mix hp with ⟨q3,j3⟩|⟨q3,j3,j7⟩|⟨q3,j3,j7⟩|⟨q3,j3⟩
      ·exfalso;linarith only[q2,q3]
      ·linarith only[w0,w1,m1,m2,w9,t4,um,ut,uv,ie,q2,q5,q0,q4,j0,j7]
      ·exfalso;linarith only[q2,q3]
      ·exfalso;linarith only[q2,q3]
    ·rcases h.bucket hg with q4|⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0⟩
     ·exfalso;linarith only[q1,q4]
     ·rcases costs53 mix hp with ⟨q3,j3⟩|⟨q3,j3,j7⟩|⟨q3,j3,j7⟩|⟨q3,j3⟩
      ·exfalso;linarith only[q2,q3]
      ·linarith only[w0,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,q2,q5,q1,q0,j0,j7]
      ·exfalso;linarith only[q2,q3]
      ·exfalso;linarith only[q2,q3]
     ·rcases costs53 mix hp with ⟨q3,j3⟩|⟨q3,j3,j7⟩|⟨q3,j3,j7⟩|⟨q3,j3⟩
      ·exfalso;linarith only[q2,q3]
      ·linarith only[w0,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,q2,q5,q0,q4,j0,j7]
      ·exfalso;linarith only[q2,q3]
      ·exfalso;linarith only[q2,q3]
     ·rcases costs53 mix hp with ⟨q3,j3⟩|⟨q3,j3,j7⟩|⟨q3,j3,j7⟩|⟨q3,j3⟩
      ·exfalso;linarith only[q2,q3]
      ·linarith only[w0,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,q2,q5,q0,q4,j0,j7]
      ·exfalso;linarith only[q2,q3]
      ·exfalso;linarith only[q2,q3]
  ·rcases id hp with q1|⟨q1,q6⟩|q1
   ·exfalso;linarith only[q2,q1]
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,j6⟩|⟨q0,q8,j6⟩|⟨q0,q8⟩
    ·exfalso;linarith only[q2,q0]
    ·exfalso;linarith only[q2,q8]
    ·linarith only[w1,m1,w9,t4,um,ut,uv,cm,hg,ie,ef,gr,q2,f6,q6,j6]
    ·exfalso;linarith only[q1,q0]
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,j6⟩|⟨q0,q8,j6⟩|⟨q0,q8⟩
    ·exfalso;linarith only[q1,q0]
    ·exfalso;linarith only[q1,q8]
    ·exfalso;linarith only[q1,q0]
    ·linarith only[w0,w1,h.q.hv.2,h.bi,w9,t1,t3,uv,av,cm,ie,gr,her,hw,f6,q1,q8]
  ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
   ·exfalso;linarith only[q2,q1]
   ·exfalso;linarith only[q2,q6]
   ·exfalso;linarith only[q2,q1]
   ·linarith only[w0,h.q.he.2,w1,h.bi,w9,t1,t3,uv,av,cm,ie,gr,her,hw,q2,f6,q6]
  ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
   ·exfalso;linarith only[q2,q1]
   ·exfalso;linarith only[q2,q6]
   ·exfalso;linarith only[q2,q1]
   ·linarith only[w0,h.q.he.2,w1,h.bi,w9,t1,t3,uv,av,cm,ie,gr,her,hw,q2,q5,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t5:=h.q.he.1;have t7:=h.q.hv.1;have t9:=h.q.hc;have w1:=h.q.hi;have w4:=h.q.ha;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q9|q9
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) q9 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q4,j0⟩:=mixCell
     linarith only[t9,w1,t7,w4,m1,m2,w9,t4,t1,av,hg,ie,hs,hL,wax1,q1,q4,j0]
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q4:=q1
      obtain ⟨q3,j3⟩:=mixCell
      linarith only[t9,w1,m1,m2,w9,t4,um,ut,uv,hg,ie,hs,hL,wax1,q1,q3,j3]
     ·have q4:=q1
      obtain ⟨q3,j3⟩:=mixCell
      exfalso;linarith only[hg,q8,q3]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q4,j0,f2,f1⟩:=mixCell
     linarith only[t9,w1,t7,w4,m1,m2,w9,t4,t1,av,hg,ie,hs,wax1,wax3,q1,q4,f1]
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q4:=q1
      obtain ⟨q3,j3,j7,f0⟩:=mixCell
      linarith only[t9,w1,m1,m2,w9,t4,um,ut,uv,hg,ie,hs,wax1,wax3,q1,q3,f0]
     ·have q4:=q1
      obtain ⟨q3,j3,j7,f0⟩:=mixCell
      exfalso;linarith only[hg,q8,q3]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q4,j0,f2,f1⟩:=mixCell
     linarith only[t9,w1,t7,w4,m1,m2,w9,t4,t1,av,hg,ie,hs,wax1,wax3,q1,q4,f1]
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q4:=q1
      obtain ⟨q3,j3,j7,f0⟩:=mixCell
      linarith only[t9,w1,m1,m2,w9,t4,um,ut,uv,ie,hs,q9,wax1,wax3,q1,q0,f0]
     ·have q4:=q1
      obtain ⟨q3,j3,j7,f0⟩:=mixCell
      exfalso;linarith only[hg,q8,q3]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q4,j0,f2⟩:=mixCell
     linarith only[t9,t5,w1,h.q.hs,h.bi,w9,t4,t1,av,uk,ur,hs,rv,lmu,q9,wax2,q1,f2]
    ·have q0:=q1
     obtain ⟨q4,j0,f2⟩:=mixCell
     linarith only[t9,w1,h.q.hr,h.q.hs,h.bi,w9,t4,t1,un,ue,ie,hs,q9,wax0,wax2,f2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith only[t5,w1,t7,w4,m1,m2,w9,t4,t1,av,cm,hs,hL,lmu2,q9,y2,y,q1,q0]
    ·linarith only[t5,w1,t7,w4,m1,m2,w9,t4,t1,av,cm,hs,lmu2,lmu,q9,y2,y,q1,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q8⟩
    ·rcases nu with q4|q4
     ·linarith only[t5,w1,w4,m1,m2,w9,t4,t1,av,cm,ie,hs,lmu,q9,y2,y,q1,q0,q4]
     ·linarith only[w1,m1,m2,w9,t4,um,ut,uv,cm,ie,hs,lmu2,q9,y2,y,q1,q0,q4]
    ·rcases nu with q4|q4
     ·linarith only[t5,w1,w4,m1,m2,w9,t4,t1,av,ur,cm,ie,hs,lmu,q9,y2,y,q1,q4]
     ·linarith only[t5,w1,m1,m2,w9,t4,t1,ut,ue,cm,ie,hs,q9,y2,y,q1,q0,q4]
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
  rcases h.bucket hg with q9|⟨q9,f3⟩|⟨q9,f3⟩|⟨q9,f3⟩
  ·have oneAll:=mainBands73 (by decide) (one q9) (mainY q9) (mainY q9)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·obtain ⟨q1,q6,j2⟩:=mixCell
    linarith only[t9,t7,w4,m1,m2,w9,t4,t1,av,hg,ie,hw,high.eq,wax0,wax1,wax2,j2]
   ·obtain ⟨q1,q6⟩:=mixCell
    rcases step53 r (57) with q0|q0
    ·linarith only[t9,w0,t7,w4,m1,m2,w9,t4,t1,av,hg,ie,high.eq,wax0,wax1,q6,q0]
    ·rcases h.uCases with q4|⟨q4,j0,f2,f1,g7⟩
     ·rcases h.vCases with q3|⟨q3,j3,j7,f0,y0,y1⟩
      ·rcases step53 k (35) with q7|q7
       ·linarith only[t9,w0,t7,m1,m2,w9,t4,t1,ie,q9,wax0,wax1,q6,q0,q4,q7]
       ·linarith only[t9,w0,t5,w1,m0,w9,t4,t1,q9,wax0,wax1,q6,q0,q4,q3,q7]
      ·linarith only[t9,w0,w1,m1,m2,w9,t4,t1,hg,ie,high.eq,wax0,wax1,q6,q4,q3,j3]
     ·linarith only[t9,w0,t5,w1,m1,m2,w9,t4,um,uv,hg,high.eq,wax0,wax1,q6,j0,f2]
   ·obtain ⟨q1,q6,j2,j8⟩:=mixCell
    linarith only[t9,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,hg,high.eq,wax0,wax1,wax3,j8]
   ·obtain ⟨q1,q6,j2⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q4|q4
     ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,high.eq,wax0,q4]
     ·rcases h.uCases with q3|⟨q3,j3,j7,f0,y0⟩
      ·linarith only[t9,w0,m1,w9,t4,t1,av,yn,ya,hg,la,high.eq,wax0,wax2,j2,q0,q4,q3]
      ·exfalso;linarith only[t6,t7,t8,m1,m2,hg,high.eq,wax0,q0,j7]
    ·rcases h.uCases with q4|⟨q4,j0,f2,f1,g7⟩
     ·linarith only[t9,w0,t5,w1,m1,m2,w9,t4,t1,ie,q9,wax0,wax2,j2,q0,q4]
     ·rcases step53 r (46) with q3|q3
      ·exfalso;linarith only[t7,m1,m2,hg,ie,high.eq,wax0,q0,f2,q3]
      ·linarith only[t9,w0,t5,w1,m1,m2,w9,t4,uv,q9,wax0,wax2,j2,q4,j0,q3]
   ·obtain ⟨q1,q6,j2,_⟩:=mixCell
    rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j6,j4⟩|⟨q0,q8,j6,j4⟩|⟨q0,q8,j6,j4,g3⟩|⟨q0,q8,j6,j4,g3⟩
    ·rcases h.cash67 with q4|⟨q4,j0⟩
     ·exfalso;linarith only[q0,q4]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
      ·rcases splitGap53 h.modT (by decide) (23) with q7|q7
       ·rcases step53 r (42) with j1|j1
        ·exfalso;linarith only[t7,t8,w4,hg,ie,lm,j1]
        ·rcases h.vCases with j5|⟨j5,g9,o1,o2,y4,y6⟩
         ·rcases h.uCases with j9|⟨j9,y3,y5,o3,y8⟩
          ·rcases step53 a (0) with f7|f7
           ·linarith only[t9,w1,m0,w9,high.eq,q9,wax1,wax2,q1,j2,j0,q3,q7,j1,j5,j9,f7]
           ·linarith only[t9,m0,w9,lm,high.eq,q9,wax0,wax1,wax2,j2,j0,q3,q7,j1,j5,j9,f7]
          ·exfalso;linarith only[t6,t7,t8,hg,lm,q3,y5]
         ·exfalso;linarith only[q0,y4]
       ·rcases step53 r (42) with j1|j1
        ·exfalso;linarith only[t7,t8,w4,hg,ie,lm,j1]
        ·rcases h.vCases with j5|⟨j5,g9,o1,o2,y4,y6⟩
         ·rcases h.uCases with j9|⟨j9,y3,y5,o3,y8⟩
          ·rcases step53 T (99) with f7|f7
           ·rcases splitGap53 h.modT (by decide) (24) with f5|f5
            ·rcases step53 p (30) with g6|g6
             ·rcases step53 b (0) with g0|g0
              ·rcases step53 i (0) with f8|f8
               ·exfalso;linarith only[t3,high.eq,high.w5,q9,wax0,q3,j1,g6,f8]
               ·linarith only[t9,w9,ie,lm,high.eq,q9,wax0,wax1,wax2,j2,j0,j1,j5,j9,f5,g0,f8]
              ·rcases step53 p (27) with f8|f8
               ·exfalso;linarith only[t7,un,ie,lm,high.eq,q9,wax0,j0,q3,j1,f5,f8]
               ·linarith only[t9,m0,w9,lm,high.eq,q9,wax0,wax1,wax2,j2,q3,q7,j1,j5,j9,g0,f8]
             ·rcases step53 b (0) with g0|g0
              ·rcases step53 i (0) with f8|f8
               ·rcases step53 k (53) with y9|y9
                ·exfalso;linarith only[lm,high.eq,q9,wax0,q3,j1,f8,y9]
                ·linarith only[t9,w1,w4,w9,t3,q9,wax1,wax2,q1,j2,q3,q7,j1,j5,j9,g0,y9]
               ·linarith only[t9,w9,ie,lm,high.eq,q9,wax0,wax1,wax2,j2,q7,j1,j5,j9,g6,g0,f8]
              ·linarith only[t9,m0,w9,lm,high.eq,q9,wax0,wax1,wax2,j2,q3,q7,j1,j5,j9,g6,g0]
            ·exfalso;linarith only[un,f7,f5]
           ·rcases step53 k (52) with f5|f5
            ·exfalso;linarith only[t7,t8,ie,lm,high.eq,q9,wax0,f5]
            ·rcases step53 p (27) with g6|g6
             ·rcases step53 b (0) with g0|g0
              ·rcases step53 i (0) with f8|f8
               ·exfalso;linarith only[t3,high.eq,high.w5,q9,wax0,q3,f5,g6,f8]
               ·linarith only[t9,w9,t3,ie,high.eq,q9,wax0,wax1,wax2,j2,j0,j1,j5,j9,f5,g0,f8]
              ·linarith only[t9,m0,w9,t3,high.eq,q9,wax0,wax1,wax2,j2,j0,q3,j1,j5,j9,f5,g0]
             ·rcases step53 b (0) with g0|g0
              ·rcases step53 i (0) with f8|f8
               ·linarith only[t9,w9,t3,lm,high.eq,q9,wax0,wax1,wax2,j2,q3,j1,j5,j9,f7,g0,f8]
               ·linarith only[t9,w9,ie,high.eq,q9,wax0,wax1,wax2,j2,j0,j1,j5,j9,f5,g6,g0,f8]
              ·linarith only[t9,m0,w9,high.eq,q9,wax0,wax1,wax2,j2,j0,q3,j1,j5,j9,f5,g6,g0]
          ·exfalso;linarith only[t6,t7,t8,hg,lm,q3,y5]
         ·exfalso;linarith only[un,q7,y4]
      ·rcases h.uCases with q7|⟨q7,f4,g1,g2,o0⟩
       ·rcases step53 p (48) with j1|j1
        ·rcases step53 T (84) with j5|j5
         ·rcases step53 k (53) with j9|j9
          ·exfalso;linarith only[t7,un,ie,lm,high.eq,high.w5,q9,wax0,j0,j1,j5,j9]
          ·linarith only[t9,m0,w9,t3,ie,high.eq,high.w5,q9,wax0,wax1,wax2,j2,j0,q7,j1,j5,j9]
         ·rcases step53 k (53) with j9|j9
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with f7|f7
           ·exfalso;linarith only[t7,ay,ie,lm,high.eq,q9,wax0,q3,j9,f7]
           ·rcases splitGap53 h.modT (by decide) (22) with f5|f5
            ·linarith only[t9,t7,m0,w9,ya,ie,high.eq,high.w5,q9,wax0,wax1,wax2,j2,j0,q7,j9,f7,f5]
            ·linarith only[t9,m0,w9,t3,ya,ie,high.eq,high.w5,q9,wax0,wax1,wax2,j2,q3,q7,j9,f7,f5]
          ·linarith only[t9,t8,m0,w9,t3,ie,high.eq,q9,wax0,wax1,wax2,j2,j0,q3,q7,j1,j9]
        ·rcases step53 k (53) with j5|j5
         ·linarith only[t9,t7,m0,w9,ie,high.eq,high.w5,q9,wax0,wax1,wax2,j2,j0,q3,q7,j1,j5]
         ·rcases h.vCases with j9|⟨j9,y3,y5,o3,y8,o9⟩
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f7|f7
           ·linarith only[t9,t5,w1,m0,w9,t3,ay,high.eq,q9,wax0,wax1,wax2,j2,j0,q3,q7,j9,f7]
           ·rcases step53 T (91) with f5|f5
            ·linarith only[t9,t5,w1,m0,w9,high.eq,q9,wax0,wax1,wax2,j2,j0,q3,q7,j5,j9,f5]
            ·linarith only[t9,t5,w1,m0,w9,t3,high.eq,q9,wax0,wax1,wax2,j2,q3,q7,j5,j9,f5]
          ·exfalso;linarith only[q0,y8]
       ·rcases step53 k (53) with j1|j1
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j5|j5
         ·exfalso;linarith only[t7,ay,ie,lm,high.eq,q9,wax0,q3,j1,j5]
         ·rcases step53 r (44) with j9|j9
          ·exfalso;linarith only[t7,ya,hg,ie,lm,q3,j5,j9]
          ·linarith only[t9,t7,m0,w9,t3,um,ie,high.eq,high.w5,q9,wax0,wax1,wax2,j2,j0,j1,j9]
        ·rcases step53 r (44) with j5|j5
         ·exfalso;linarith only[hg,high.eq,wax0,g1,j1,j5]
         ·rcases splitGap53 h.q.hp (by decide) (22) with j9|j9
          ·linarith only[t9,w1,m0,w9,t3,uv,high.eq,q9,wax0,wax1,wax2,j2,j0,q7,j1,j5,j9]
          ·linarith only[t9,t5,w1,m0,w9,t3,uv,high.eq,q9,wax0,wax1,wax2,j2,j0,q7,j1,j9]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
     ·rcases step53 r (42) with q3|q3
      ·exfalso;linarith only[t7,t8,w4,hg,lm,high.eq,q8,q3]
      ·rcases h.vCases with q7|⟨q7,f4,g1,g2,o0,o5⟩
       ·rcases step53 p (158) with j1|j1
        ·exfalso;linarith only[t6,t7,t8,high.eq,q9,wax0,q8,j4,q4,j1]
        ·rcases step53 k (53) with j5|j5
         ·linarith only[t9,m0,w9,ut,high.eq,q9,wax0,wax1,wax2,j2,q0,j6,q4,q3,q7,j1,j5]
         ·linarith only[t9,w1,w4,m0,w9,ut,q9,wax1,wax2,q1,j2,q0,j4,q4,q3,q7,j5]
       ·exfalso;linarith only[t6,t8,hg,high.eq,high.w2,q4,q7,f4]
     ·rcases h.vCases with q3|⟨q3,j3,j7,f0,y0,y1⟩
      ·rcases h.highCash64 high with ⟨q7,f4⟩|q7|⟨q7,f4,g1,g2⟩|⟨q7,f4,g1,g2⟩
       ·exfalso;linarith only[q0,q7]
       ·linarith only[t9,t5,w1,m0,w9,ut,high.eq,q9,wax0,wax1,wax2,j2,q0,j4,q4,q3,q7]
       ·linarith only[t9,t5,w1,m0,w9,ut,high.eq,q9,wax0,wax1,wax2,j2,q0,q8,q4,q3,g2]
       ·linarith only[t9,w1,m0,w9,ut,high.eq,q9,wax0,wax1,wax2,j2,q0,q8,q4,q3,g1,g2]
      ·linarith only[t9,w1,m0,w9,t1,ie,high.eq,q9,wax0,wax1,wax2,j2,j4,q4,q3,j3,y1]
    ·rcases h.vCases with q4|⟨q4,j0,f2,f1,g7,g4⟩
     ·rcases step53 k (53) with q3|q3
      ·exfalso;linarith only[t6,lm,high.eq,q9,wax0,q8,q4,q3]
      ·linarith only[t9,w1,w4,m0,w9,ut,high.eq,q9,wax0,wax1,wax2,j2,q0,j6,j4,q4,q3]
     ·exfalso;linarith only[t6,w1,high.w2,j6,q4,j0]
    ·linarith only[t9,t5,t7,m0,w9,ut,ie,lm,high.eq,q9,wax0,wax1,wax2,j2,q0,q8,j4]
    ·linarith only[t9,t5,t7,m0,w9,ut,ie,lm,high.eq,q9,wax0,wax1,wax2,j2,q0,q8,j4]
   ·rcases se q9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j2,j8⟩|⟨q1,q6,j2,j8⟩|⟨q1,q6,j2,j8,f9⟩|⟨q1,q6,j2,j8,f9⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q4,j0⟩:=mixCell
       rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
       ·rcases splitGap53 h.modT (by decide) (55) with q7|q7
        ·linarith only[t9,w0,w4,m0,w9,av,ie,lm,high.eq,high.w2,q9,wax0,y7,q8,j0,q3,q7]
        ·rcases step53 r (42) with j1|j1
         ·exfalso;linarith only[t7,t8,w4,hg,ie,lm,j1]
         ·linarith only[t9,w0,t8,m0,w9,t3,av,lm,high.eq,high.w2,q9,wax0,y7,q8,j0,q3,j1]
       ·rcases h.uCases with q7|⟨q7,f4,g1,g2,o0⟩
        ·linarith only[t9,w0,t5,w1,m0,w9,t3,ie,lm,high.eq,q9,wax0,y7,q8,j0,q3,q7]
        ·rcases step53 k (69) with j1|j1
         ·linarith only[t9,w0,t7,m0,w9,t3,um,ie,high.eq,high.w5,q9,wax0,y7,q8,j0,q3,j1]
         ·linarith only[t9,w0,t5,w1,m0,w9,t3,uv,high.eq,q9,eq7,y7,q8,j0,q7,g1,j1]
     ·obtain ⟨q0,q8⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
      ·linarith only[t9,w0,t7,m0,w9,ut,ie,high.eq,high.w2,q9,wax0,y7,q1,q6,j8,q8,q4]
      ·linarith only[t9,w0,w1,m0,w9,ut,ie,high.eq,q9,wax0,y7,q1,q6,j2,j8,q8,q4]
     ·obtain ⟨q0,q8⟩:=mixCell
      rcases h.vCases with q4|⟨q4,j0,f2,f1,g7,g4⟩
      ·linarith only[t9,w0,w1,w4,m0,w9,ut,lm,high.eq,q9,wax0,y7,q1,q6,j8,q8,q4]
      ·exfalso;linarith only[t6,w1,high.w2,j2,q4,j0]
     ·obtain ⟨q0,q8⟩:=mixCell
      linarith only[t9,w0,t5,t7,m0,w9,ut,ie,lm,high.eq,q9,wax0,y7,q1,q6,j8,q8]
     ·obtain ⟨q0,q8⟩:=mixCell
      linarith only[t9,w0,t5,t7,m0,w9,ut,ie,lm,high.eq,q9,wax0,y7,q1,q6,j8,q8]
    ·rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j2,j8⟩|⟨q1,q6,j2,j8⟩|⟨q1,q6,j2,j8,f9⟩|⟨q1,q6,j2,j8,f9⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q4,j0⟩:=mixCell
       linarith only[t9,w0,t5,w1,m0,w9,t3,av,ie,lm,high.eq,high.w2,q9,wax1,ge8,q8,j0]
     ·obtain ⟨q0,q8⟩:=mixCell
      linarith only[t9,w0,t5,w1,t7,m0,w9,ut,high.eq,high.w2,q9,wax1,ge8,q1,q6,j8,q8]
     ·obtain ⟨q0,q8⟩:=mixCell
      linarith only[t9,w0,w1,m0,w9,ut,ie,lm,high.w2,high.w5,q9,wax1,ge8,q1,q6,j8,q8]
     ·obtain ⟨q0,q8⟩:=mixCell
      linarith only[t9,w0,t5,t7,m0,w9,ut,ie,lm,high.eq,q9,wax1,ge8,q1,q6,j8,q8]
     ·obtain ⟨q0,q8⟩:=mixCell
      linarith only[t9,w0,t5,t7,m0,w9,ut,ie,lm,high.eq,q9,wax1,ge8,q1,q6,j8,q8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q9 with q1|⟨q1,q6⟩|q1
   ·linarith only[w0,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,high.eq,q9,f3,y,y2,q1]
   ·linarith only[t5,w1,t7,w4,m1,m2,w9,t4,t1,av,high.eq,q9,f3,y,y2,q1,q6]
   ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j6,j4⟩|⟨q0,q8,j6,j4⟩|⟨q0,q8,j6,j4,g3⟩|⟨q0,q8,j6,j4,g3⟩
    ·rcases h.cash67 with q4|⟨q4,j0⟩
     ·exfalso;linarith only[q0,q4]
     ·linarith only[w0,t5,w1,m0,w9,t3,av,ie,lm,high.eq,high.w2,q9,f3,y,y2,q1,j0]
    ·linarith only[w0,t5,w1,t7,m0,w9,ut,high.eq,high.w2,q9,f3,y,y2,q1,q0,q8,j4]
    ·linarith only[w0,w1,m0,w9,ut,ie,lm,high.w2,high.w5,q9,f3,y,y2,q1,q0,q8,j4]
    ·linarith only[w0,t5,t7,m0,w9,ut,ie,lm,high.eq,q9,f3,y,y2,q1,q0,q8,j4]
    ·linarith only[w0,t5,t7,m0,w9,ut,ie,lm,high.eq,q9,f3,y,y2,q1,q0,q8,j4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q9 with q1|⟨q1,q6,j2⟩|q1
   ·linarith only[w0,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,high.eq,q9,f3,y,y2,q1]
   ·linarith only[t5,w1,m2,w9,t4,t1,un,av,lm,high.eq,high.w2,q9,f3,y,y2,q1,q6]
   ·linarith only[w0,t5,m0,w9,t1,t3,ut,av,ie,lm,high.eq,high.w2,q9,f3,y,y2,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[w0,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,cm,high.eq,high.w2,f3,y,y2]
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
theorem pay71PriceCaseG64y60x745q0:MixRules62 .aux 64 ⟨65139364,63775727,-61212909,19400996,30615004,-50000000,-2735759,0,11492279,77876244,909591,63941622,-27353068,6092428,1744910,1032263,227980⟩ 1015388:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t5:=h.q.he.1;have t6:=h.q.he.2;have t7:=h.q.hv.1;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w3:=h.q.hr;have w6:=h.q.hX;have w7:=h.oddLimit;have w8:=h.limit;have w9:=h.cz;have m0:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q5,f6,g8⟩|⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q1,q6,j2,j8⟩|⟨q1,q6,j2,j8,f9⟩
   ·linarith only[t9,w1,m0,w9,t4,t1,un,ue,ezr,erz,kz,q2,q5,f6,g8,j8]
   ·linarith only[t9,w1,m0,t4,t1,un,ue,ezr,erz,kz,q2,q5,f6,g8,j8,f9]
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q1,q6⟩|⟨q1,q6,j2⟩
   ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
    ·linarith only[t9,w0,w6,t5,t7,m0,w9,t4,t1,ut,ez,erz,az,q2,q5,q6,q0]
    ·linarith only[t9,w0,w6,t5,t7,w3,m0,w9,av,ez,ezr,erz,q2,q5,q6,q0,q8]
    ·rcases h.zeros60 with ⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0,f2,f1⟩|⟨q4,j0,f2,f1⟩|⟨q4,j0,f2,f1⟩|⟨q4,j0,f2,f1⟩|⟨q4,j0,f2,f1⟩
     ·linarith only[t9,w0,w6,t5,t7,h.q.hv.2,w3,m0,w9,av,ezr,erz,q2,q5,q6,q4,j0]
     ·linarith only[t9,w0,w6,t6,w1,m0,w9,w8,t1,un,ez,ezr,q2,q5,q6,q0,j0]
     ·linarith only[t9,w0,w6,t5,w1,t7,w3,m0,w9,w8,t1,ut,erz,q2,q5,q6,f1]
     ·rcases h.zero66 with q3|q3|q3|q3
      ·exfalso;linarith only[q4,q3]
      ·exfalso;linarith only[j0,q3]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
       ·exfalso;linarith only[q4,q7]
       ·exfalso;linarith only[j0,q7]
       ·linarith only[t9,w0,w6,t5,w1,t7,w3,m0,w9,w8,t1,ut,erz,q2,q5,q6,q7]
       ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,w8,t1,ut,erz,q2,q5,q6,q3,f4]
       ·linarith only[t9,w0,w6,t5,w1,t7,h.q.ha,m0,w9,t1,ut,erz,q2,q5,q6,f1,q7]
       ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,w8,t1,ut,erz,q2,q5,q6,q3,q7]
       ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,w8,t1,ut,erz,q2,q5,q6,q3,q7]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
       ·exfalso;linarith only[q4,q7]
       ·exfalso;linarith only[j0,q7]
       ·linarith only[t9,w0,w6,t5,w1,t7,w3,m0,w9,t1,ut,erz,q2,q5,q6,q3,q7]
       ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,t1,un,ezr,erz,q2,q5,q6,q3,q7]
       ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,t1,ut,ue,erz,q2,q5,q6,f1,q7]
       ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,t1,ut,ue,erz,q2,q5,q6,q3,q7]
       ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,t1,ut,ue,erz,q2,q5,q6,q3,q7]
     ·linarith only[t9,w0,w6,t7,h.q.ha,m0,w9,t1,re,ut,ue,erz,q2,q5,q6,f2,f1]
     ·rcases h.neg hz with q3|⟨q3,j3⟩
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
       ·exfalso;linarith only[q4,q7]
       ·exfalso;linarith only[j0,q7]
       ·linarith only[t9,w0,w6,t5,w1,t7,w3,m0,w9,w8,t1,ut,erz,q2,q5,q6,q7]
       ·linarith only[t9,w0,w6,t5,t7,m0,w9,w8,t1,w7,ut,yn,ezr,erz,q2,q5,q6,f4]
       ·linarith only[t9,w0,w6,t5,t7,m0,w9,t1,w7,ut,yn,ezr,erz,q2,q5,q6,f1,q7]
       ·linarith only[t9,w0,w6,t5,t7,m0,w9,w8,t1,w7,ut,yn,ezr,erz,q2,q5,q6,q7]
       ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,w8,t1,ut,ue,erz,q2,q5,q6,q7]
      ·rcases h.zero67 with q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
       ·exfalso;linarith only[q4,q7]
       ·exfalso;linarith only[j0,q7]
       ·linarith only[t9,w0,w6,t5,w1,w3,m0,w9,w8,t1,un,ezr,q2,q5,q6,q3,q7]
       ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,w8,t1,un,ezr,q2,q5,q6,q3,f4]
       ·linarith only[t9,w0,w6,t5,w1,w3,h.q.ha,m0,w9,t1,un,ezr,q2,q5,q6,q3,q7]
       ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,w8,t1,un,ezr,q2,q5,q6,q3,q7]
       ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,w8,t1,un,ezr,q2,q5,q6,q3,q7]
     ·rcases h.zero67 with q3|q3|q3|⟨q3,j3⟩|q3|q3|q3
      ·exfalso;linarith only[q4,q3]
      ·exfalso;linarith only[j0,q3]
      ·linarith only[t9,w0,w6,t5,w1,t7,w3,m0,w9,w8,t1,ut,erz,q2,q5,q6,q3]
      ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,w8,t1,ut,ue,erz,q2,q5,q6,j3]
      ·linarith only[t9,w0,w6,t5,w1,t7,w3,m0,w9,t1,ut,erz,q2,q5,q6,f1,q3]
      ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,w8,t1,ut,ue,erz,q2,q5,q6,q3]
      ·linarith only[t9,w0,w6,w1,t7,w3,m0,w9,w8,t1,ut,ezr,erz,q2,q5,q6,q3]
   ·linarith only[t9,w0,w6,t5,t7,w3,m0,t1,ut,rb,ez,erz,q2,q5,q6,j2]
  ·have mixZ:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q1,q6⟩
   ·linarith only[t9,w0,w6,t5,t7,w3,m0,w9,t1,ut,rb,ez,erz,q2,q5,q6]
  ·have mixZ:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q1,q6⟩
   ·linarith only[t9,w0,w6,t5,t7,w3,m0,w9,t1,ut,rb,ez,erz,q2,q5,q6]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
    ·exfalso;linarith only[t7,ez,kwz,q2,q0]
    ·rcases h.vCases with q4|⟨q4,j0,f2,f1,g7,g4⟩
     ·rcases h.zeros60 with ⟨q3,j3⟩|⟨q3,j3⟩|⟨q3,j3,j7,f0⟩|⟨q3,j3,j7,f0⟩|⟨q3,j3,j7,f0⟩|⟨q3,j3,j7,f0⟩|⟨q3,j3,j7,f0⟩
      ·linarith only[t9,w0,t6,w1,m0,w9,t4,av,uk,q2,q5,q6,j2,q0,q4,q3,j3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
       ·rcases step53 r (16) with j1|j1
        ·linarith only[t9,w0,w1,h.q.hK,m0,w9,t4,t1,ut,q5,q1,q6,j2,q0,q4,j1]
        ·linarith only[t9,w0,t6,w1,m0,w9,t4,t1,ut,ay,q5,q1,q6,j2,q4,j3,q7,j1]
       ·rcases step53 w (0) with j1|j1
        ·linarith only[t9,w0,w1,h.q.hK,m0,w9,t4,t1,ut,q5,q1,q6,j2,q0,q4,j1]
        ·linarith only[t9,w0,t6,t7,h.b0,h.so,w9,t4,t1,ut,ez,q2,q5,q6,j2,j1]
      ·linarith only[t9,w0,t6,w1,h.b0,h.so,w9,t4,t1,ut,q2,q5,q6,j2,q4,j3,j7]
      ·linarith only[t9,w0,t6,w1,h.b0,h.so,w9,t1,ut,q2,q5,q6,j2,q4,j3,j7,f0]
      ·linarith only[t9,w0,t6,w1,h.b0,h.so,w9,t4,t1,ut,q2,q5,q6,j2,q4,j3,j7]
      ·linarith only[t9,w0,t6,w1,h.b0,h.so,w9,t1,ut,q2,q5,q6,j2,q4,j3,j7,f0]
      ·linarith only[t9,w0,t6,w1,h.b0,h.so,w9,t1,ut,q2,q5,q6,j2,q4,j3,j7,f0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      rcases h.neg hz with q3|⟨q3,j3⟩
      ·linarith only[t9,w0,w1,m0,w9,t4,t1,q2,q5,q6,j2,q4,f1,g4,ve,q3]
      ·linarith only[t9,w0,w1,m0,w9,t4,t1,kz,q2,q5,q6,j2,q4,g4,ve,j3]
   ·linarith only[t9,w0,w6,t6,w1,m0,t4,t1,ut,ez,kz,kwz,q2,q5,q6,j2]
   ·linarith only[t9,w0,w6,t6,w1,m0,w9,t4,t1,ut,ez,kz,kwz,q5,q1,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have w0:=h.q.hL;have w1:=h.q.hi;have w4:=h.q.ha;have w6:=h.q.hX;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5,f6⟩|⟨q2,q5,f6⟩|⟨q2,q5⟩
  ·rcases hf with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,j6⟩|⟨q0,q8,j6⟩|⟨q0,q8⟩
    ·linarith only[w0,w6,w1,t8,h.bi,w9,t4,t1,t3,ut,av,uk,cm,hg,ie,q5,q1,q8]
    ·linarith only[w0,w6,w1,t8,m1,m2,w9,t4,t1,ut,cm,hg,ie,q5,q1,q0,j6]
    ·exfalso;linarith only[q2,q0]
    ·exfalso;linarith only[q2,q0]
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,j6⟩|⟨q0,q8,j6⟩|⟨q0,q8⟩
    ·linarith only[w0,w6,w1,t7,w4,m1,m2,w9,t4,t1,ut,cm,hg,ie,q2,q5,q1,q8]
    ·linarith only[w0,w6,w1,t7,w4,m1,m2,w9,t4,t1,ut,cm,hg,ie,q2,q5,q1,j6]
    ·exfalso;linarith only[q2,q0]
    ·exfalso;linarith only[q2,q0]
  ·rcases h.far1 hg more q2 with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,j6⟩|⟨q0,q8,j6⟩|⟨q0,q8⟩
    ·exfalso;linarith only[q2,q0]
    ·rcases hf with q4|q4
     ·linarith only[w0,w1,t8,m1,m2,w9,t4,t1,ut,cm,hg,ie,q2,q5,q1,j6,q4]
     ·linarith only[w0,t5,w1,w4,m1,m2,w9,t4,t1,ut,av,cm,hg,q2,q5,q1,j6,q4]
    ·exfalso;linarith only[q2,q0]
    ·exfalso;linarith only[q2,q0]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q4|⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0⟩
     ·exfalso;linarith only[q1,q4]
     ·rcases costs53 mix hp with ⟨q3,j3⟩|⟨q3,j3,j7⟩|⟨q3,j3,j7⟩|⟨q3,j3⟩
      ·exfalso;linarith only[q2,q3]
      ·linarith only[w0,w6,w1,t8,m1,m2,w9,t4,t1,ut,ie,q2,q5,q1,q0,j0,j7]
      ·exfalso;linarith only[q2,q3]
      ·exfalso;linarith only[q2,q3]
     ·rcases costs53 mix hp with ⟨q3,j3⟩|⟨q3,j3,j7⟩|⟨q3,j3,j7⟩|⟨q3,j3⟩
      ·exfalso;linarith only[q2,q3]
      ·linarith only[w0,w6,w1,t8,m1,m2,w9,t4,t1,ut,ie,q2,q5,q0,q4,j0,j7]
      ·exfalso;linarith only[q2,q3]
      ·exfalso;linarith only[q2,q3]
     ·rcases costs53 mix hp with ⟨q3,j3⟩|⟨q3,j3,j7⟩|⟨q3,j3,j7⟩|⟨q3,j3⟩
      ·exfalso;linarith only[q2,q3]
      ·linarith only[w0,w6,w1,t8,m1,m2,w9,t4,t1,ut,ie,q2,q5,q0,q4,j0,j7]
      ·exfalso;linarith only[q2,q3]
      ·exfalso;linarith only[q2,q3]
    ·rcases h.bucket hg with q4|⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0⟩
     ·exfalso;linarith only[q1,q4]
     ·rcases costs53 mix hp with ⟨q3,j3⟩|⟨q3,j3,j7⟩|⟨q3,j3,j7⟩|⟨q3,j3⟩
      ·exfalso;linarith only[q2,q3]
      ·linarith only[w0,w6,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,q2,q5,q1,q0,j0,j7]
      ·exfalso;linarith only[q2,q3]
      ·exfalso;linarith only[q2,q3]
     ·rcases costs53 mix hp with ⟨q3,j3⟩|⟨q3,j3,j7⟩|⟨q3,j3,j7⟩|⟨q3,j3⟩
      ·exfalso;linarith only[q2,q3]
      ·linarith only[w0,w6,t5,w1,w4,m1,m2,w9,t4,t1,ut,av,q2,q5,q0,q4,j0,j7]
      ·exfalso;linarith only[q2,q3]
      ·exfalso;linarith only[q2,q3]
     ·rcases costs53 mix hp with ⟨q3,j3⟩|⟨q3,j3,j7⟩|⟨q3,j3,j7⟩|⟨q3,j3⟩
      ·exfalso;linarith only[q2,q3]
      ·linarith only[w0,w6,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,q2,q5,q0,q4,j0,j7]
      ·exfalso;linarith only[q2,q3]
      ·exfalso;linarith only[q2,q3]
  ·rcases id hp with q1|⟨q1,q6⟩|q1
   ·exfalso;linarith only[q2,q1]
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,j6⟩|⟨q0,q8,j6⟩|⟨q0,q8⟩
    ·exfalso;linarith only[q2,q0]
    ·exfalso;linarith only[q2,q8]
    ·linarith only[w6,w1,m1,m2,w9,t4,t1,ut,cm,hg,ie,gr,her,q2,f6,q6,j6]
    ·exfalso;linarith only[q1,q0]
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,j6⟩|⟨q0,q8,j6⟩|⟨q0,q8⟩
    ·exfalso;linarith only[q1,q0]
    ·exfalso;linarith only[q1,q8]
    ·exfalso;linarith only[q1,q0]
    ·linarith only[w0,w6,w1,t8,h.bi,w9,t1,t3,ut,av,cm,ie,gr,her,hw,f6,q1,q8]
  ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
   ·exfalso;linarith only[q2,q1]
   ·exfalso;linarith only[q2,q6]
   ·exfalso;linarith only[q2,q1]
   ·linarith only[w0,w6,w1,t8,h.bi,w9,t1,t3,ut,av,cm,ie,gr,her,hw,q2,f6,q6]
  ·rcases costs53 mix hp with ⟨q1,q6⟩|⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
   ·exfalso;linarith only[q2,q1]
   ·exfalso;linarith only[q2,q6]
   ·exfalso;linarith only[q2,q1]
   ·linarith only[w0,w6,w1,t8,h.bi,w9,t1,t3,ut,av,cm,ie,gr,her,hw,q2,q5,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t5:=h.q.he.1;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w1:=h.q.hi;have w4:=h.q.ha;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q9|q9
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) q9 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q4,j0⟩:=mixCell
     linarith only[t9,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,hg,hs,hL,hX,wax1,q1,q4,j0]
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q4:=q1
      obtain ⟨q3,j3⟩:=mixCell
      linarith only[t9,w1,t8,m1,m2,w9,t4,t1,ut,hg,ie,hk,hL,hX,wax1,q1,q3,j3]
     ·have q4:=q1
      obtain ⟨q3,j3⟩:=mixCell
      exfalso;linarith only[hg,q8,q3]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q4,j0,f2,f1⟩:=mixCell
     linarith only[t9,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,hg,hs,wax1,wax2,wax3,q1,q4,f1]
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q4:=q1
      obtain ⟨q3,j3,j7,f0⟩:=mixCell
      linarith only[t9,w1,t8,m1,m2,w9,t4,t1,ut,hg,ie,hk,wax1,wax2,wax3,q1,q3,f0]
     ·have q4:=q1
      obtain ⟨q3,j3,j7,f0⟩:=mixCell
      exfalso;linarith only[hg,q8,q3]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q4,j0,f2,f1⟩:=mixCell
     linarith only[t9,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,hg,hs,wax1,wax2,wax3,q1,q4,f1]
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q4:=q1
      obtain ⟨q3,j3,j7,f0⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (15) with q7|q7
      ·linarith only[t9,h.q.he.2,t8,m1,m2,w9,t4,t1,ut,hk,q9,wax1,wax2,wax3,q1,q0,f0,q7]
      ·rcases step53 k (10) with j1|j1
       ·linarith only[t9,t7,m1,m2,w9,t4,un,ut,ie,hk,q9,wax1,wax2,wax3,f0,q7,j1]
       ·rcases h.vCases with j5|⟨j5,g9,o1,o2,y4,y6⟩
        ·linarith only[t9,t5,w1,h.bi,w9,t4,t1,ut,hk,q9,wax1,wax2,wax3,f0,q7,j1,j5]
        ·have vr:=hv j5
         linarith only[t9,w1,m1,m2,w9,t4,t1,ie,hk,q9,wax1,wax2,wax3,f0,q7,j5,y6]
     ·have q4:=q1
      obtain ⟨q3,j3,j7,f0⟩:=mixCell
      exfalso;linarith only[hg,q8,q3]
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q4,j0,f2⟩:=mixCell
     linarith only[t9,t5,w1,h.q.hs,m1,m2,w9,t4,t1,un,av,hk,rv,lmu,xmu,q9,wax2,q1,f2]
    ·have q0:=q1
     obtain ⟨q4,j0,f2⟩:=mixCell
     linarith only[t9,t5,w1,h.q.hr,m1,m2,w9,t4,t1,ut,uk,rv,q9,wax0,wax1,wax2,f2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith only[t5,w1,w4,m1,m2,w9,t4,t1,ut,av,cm,hs,hX,lmu2,xmu2,q9,y2,y,q1,q0]
    ·linarith only[t5,w1,w4,m1,m2,w9,t4,t1,ut,cm,ie,hk,rv,lmu2,xmu2,q9,y2,y,q1,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q8⟩
    ·rcases nu with q4|q4
     ·linarith only[t5,w1,w4,m1,m2,w9,t4,t1,ut,cm,ie,hk,lmu,xmu,q9,y2,y,q1,q0,q4]
     ·linarith only[w1,t8,m1,m2,w9,t4,t1,ut,cm,ie,hk,lmu2,xmu2,q9,y2,y,q1,q0,q4]
    ·rcases nu with q4|q4
     ·linarith only[t5,w1,w4,h.q.hs,m1,m2,w9,t4,t1,av,cm,hk,rv,lmu,xmu,q9,y2,y,q1,q4]
     ·rcases h.bucket hg with q3|⟨q3,j3⟩|⟨q3,j3⟩|⟨q3,j3⟩
      ·exfalso;linarith only[q9,q3]
      ·linarith only[t5,w1,h.q.hr,m1,m2,w9,t4,t1,ut,uk,rv,xmu2,q9,y2,y,q0,q8,q4,j3]
      ·linarith only[t5,w1,h.q.hr,m1,m2,w9,t4,t1,ut,uk,rv,xmu2,y2,y,q0,q8,q4,q3,j3]
      ·linarith only[t5,w1,h.q.hs,m1,m2,w9,t4,t1,ut,cm,hk,rv,xmu,y2,y,q1,q0,q4,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t5:=h.q.he.1;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w4:=h.q.ha;have w6:=h.q.hX;have w9:=h.cz;have m0:=h.bi;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q9|⟨q9,f3⟩|⟨q9,f3⟩|⟨q9,f3⟩
  ·have oneAll:=mainBands73 (by decide) (one q9) (mainY q9) (mainY q9)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·obtain ⟨q1,q6,j2⟩:=mixCell
    linarith only[t9,w6,t7,w4,m1,m2,w9,t4,t1,ut,hg,ie,hw,high.eq,wax0,wax1,wax2,j2]
   ·obtain ⟨q1,q6⟩:=mixCell
    linarith only[t9,w0,w6,t5,w1,w4,m1,m2,w9,t4,t1,ut,av,hg,high.eq,wax0,wax1,q6]
   ·obtain ⟨q1,q6,j2,j8⟩:=mixCell
    linarith only[t9,t5,w1,w4,m1,m2,w9,t4,t1,ut,av,hg,high.eq,wax0,wax1,wax2,wax3,j8]
   ·obtain ⟨q1,q6,j2⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q4|q4
     ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,high.eq,wax0,q4]
     ·linarith only[t9,w0,w1,m1,w9,t4,un,ut,yn,ya,hg,la,high.eq,wax0,wax1,wax2,j2,q0,q4]
    ·linarith only[t9,w0,t5,w1,m1,m2,w9,t4,t1,ut,ie,q9,wax0,wax1,wax2,j2,q0]
   ·obtain ⟨q1,q6,j2,_⟩:=mixCell
    rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j6,j4⟩|⟨q0,q8,j6,j4⟩|⟨q0,q8,j6,j4,g3⟩|⟨q0,q8,j6,j4,g3⟩
    ·linarith only[t9,w6,t5,w1,m0,w9,av,ie,lm,high.eq,high.w2,q9,wax0,wax1,wax2,j2,q0,q8]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q4|q4
     ·rcases step53 r (42) with q3|q3
      ·exfalso;linarith only[t7,t8,w4,hg,lm,high.eq,q8,q3]
      ·rcases h.vCases with q7|⟨q7,f4,g1,g2,o0,o5⟩
       ·linarith only[t9,w6,w4,m0,w9,t1,ut,high.eq,q9,wax0,wax1,wax2,j2,j6,j4,q4,q3,q7]
       ·exfalso;linarith only[h.q.he.2,t8,hg,high.eq,high.w2,q4,q7,f4]
     ·rcases h.vCases with q3|⟨q3,j3,j7,f0,y0,y1⟩
      ·rcases h.highCash64 high with ⟨q7,f4⟩|q7|⟨q7,f4,g1,g2⟩|⟨q7,f4,g1,g2⟩
       ·exfalso;linarith only[q0,q7]
       ·linarith only[t9,w6,t5,w1,m0,w9,t1,ut,high.eq,q9,wax0,wax1,wax2,j2,j4,q4,q3,q7]
       ·linarith only[t9,w6,w1,m0,w9,t1,ut,high.eq,q9,wax0,wax1,wax2,j2,q8,q4,q3,f4,g2]
       ·linarith only[t9,w6,w1,m0,w9,t1,ut,high.eq,q9,wax0,wax1,wax2,j2,q8,q4,q3,g1,g2]
      ·linarith only[t9,w6,w1,m0,w9,t1,ie,high.eq,q9,wax0,wax1,wax2,j2,j4,q4,q3,j3,y1]
    ·rcases h.vCases with q4|⟨q4,j0,f2,f1,g7,g4⟩
     ·rcases step53 k (53) with q3|q3
      ·exfalso;linarith only[h.q.he.2,lm,high.eq,q9,wax0,q8,q4,q3]
      ·linarith only[t9,w6,w1,w4,m0,w9,t1,ut,high.eq,q9,wax0,wax1,wax2,j2,j6,j4,q4,q3]
     ·exfalso;linarith only[h.q.he.2,w1,high.w2,j6,q4,j0]
    ·linarith only[t9,w6,t5,t7,m0,w9,t1,ut,ie,lm,high.eq,q9,wax0,wax1,wax2,j2,q8,j4]
    ·linarith only[t9,w6,t5,t7,m0,w9,t1,ut,ie,lm,high.eq,q9,wax0,wax1,wax2,j2,q8,j4]
   ·rcases se q9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j2,j8⟩|⟨q1,q6,j2,j8⟩|⟨q1,q6,j2,j8,f9⟩|⟨q1,q6,j2,j8,f9⟩
     ·obtain ⟨q0,q8⟩:=mixCell
      linarith only[t9,w0,w6,t5,w1,m0,w9,av,ie,lm,high.eq,high.w2,q9,wax0,y7,q1,q6,q8]
     ·obtain ⟨q0,q8⟩:=mixCell
      linarith only[t9,w0,w6,t5,w1,t7,m0,w9,t1,ut,high.eq,high.w2,q9,wax0,y7,q6,j8,q8]
     ·obtain ⟨q0,q8⟩:=mixCell
      linarith only[t9,w0,w6,w1,m0,w9,t1,ut,ie,lm,high.w2,high.w5,q9,wax0,y7,q6,j8,q8]
     ·obtain ⟨q0,q8⟩:=mixCell
      linarith only[t9,w0,w6,t5,t7,m0,w9,t1,ut,ie,lm,high.eq,q9,wax0,y7,q6,j8,q8]
     ·obtain ⟨q0,q8⟩:=mixCell
      linarith only[t9,w0,w6,t5,t7,m0,w9,t1,ut,ie,lm,high.eq,q9,wax0,y7,q6,j8,q8]
    ·rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j2,j8⟩|⟨q1,q6,j2,j8⟩|⟨q1,q6,j2,j8,f9⟩|⟨q1,q6,j2,j8,f9⟩
     ·obtain ⟨q0,q8⟩:=mixCell
      linarith only[t9,w0,w6,t5,w1,m0,w9,av,ie,lm,high.eq,high.w2,q9,wax1,ge8,q1,q6,q8]
     ·obtain ⟨q0,q8⟩:=mixCell
      linarith only[t9,w0,w6,t5,w1,t7,m0,w9,t1,ut,high.eq,high.w2,q9,wax1,ge8,q6,j8,q8]
     ·obtain ⟨q0,q8⟩:=mixCell
      linarith only[t9,w0,w6,w1,m0,w9,t1,ut,ie,lm,high.w2,high.w5,q9,wax1,ge8,q6,j8,q8]
     ·obtain ⟨q0,q8⟩:=mixCell
      linarith only[t9,w0,w6,t5,t7,m0,w9,t1,ut,ie,lm,high.eq,q9,wax1,ge8,q6,j8,q8]
     ·obtain ⟨q0,q8⟩:=mixCell
      linarith only[t9,w0,w6,t5,t7,m0,w9,t1,ut,ie,lm,high.eq,q9,wax1,ge8,q6,j8,q8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[w0,w6,t5,w1,m1,m2,w9,t4,t1,un,av,lm,high.eq,high.w2,q9,f3,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[w0,w6,t5,w1,m1,m2,w9,t4,t1,un,av,lm,high.eq,high.w2,q9,f3,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[w0,w6,t5,w1,m1,m2,w9,t4,t1,un,av,lm,high.eq,high.w2,q9,f3,y,y2]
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
theorem pay71PriceCaseG32y60x91q3:MixRules62 .psi 32 ⟨1579128823,1429694177,-1597838869,344405010,958992610,1303381620,-264698386,0,86802531,5000,29142612,41897786,-542787096,100,65801673,0,31065156⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have t7:=h.q.hv.1;have t8:=h.q.hv.2;have t9:=h.q.hc;have w0:=h.q.hL;have w1:=h.q.hi;have w3:=h.q.hr;have w8:=h.limit;have w9:=h.cz;have m0:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q5,f6,g8⟩|⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5⟩
  ·linarith only[t9,t5,w1,w3,m0,w9,t4,t1,uk,ezr,erz,kwz,q5,g8]
  ·rcases h.noGPay with q1|⟨q1,q6⟩|q1
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j6,j4⟩|⟨q0,q8,j6,j4⟩|⟨q0,q8,j6,j4⟩|⟨q0,q8,j6,j4⟩|⟨q0,q8,j6,j4⟩
    ·rcases h.cash67 with q4|⟨q4,j0⟩
     ·exfalso;linarith only[q0,q4]
     ·linarith only[t9,w0,t5,w3,m0,w9,t4,av,ezr,erz,hz.hw,q2,q5,q1,j0]
    ·linarith only[t9,w0,t5,t7,t8,h.so,w9,w8,t4,ut,q2,q5,q1,q0,q8]
    ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j0⟩|q4|q4|q4
     ·exfalso;linarith only[q0,q4]
     ·exfalso;linarith only[q8,q4]
     ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q2,q5,q0,j6,j4,q4]
     ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q4]
     ·linarith only[t9,w0,t5,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q4,j0]
     ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,ut,erz,q2,q5,q0,j6,q4]
     ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q4]
     ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q4]
    ·rcases h.alignedZero73 q0 q8 with ⟨q4,alignedPay⟩|⟨⟨q4,j0⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
     ·rcases alignedPay with q3|q3
      ·linarith only[t9,w0,t5,w3,m0,w9,t1,ut,ezr,erz,q2,q5,q1,j4,q3]
      ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q3]
     ·rcases alignedPay with q3|⟨q3,j3⟩
      ·linarith only[t9,w0,t5,w3,m0,w9,t1,ut,ezr,erz,q2,q5,q1,j4,q3]
      ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,j3]
     ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,ut,erz,q2,q5,q0,j4,q4]
     ·rcases alignedPay with q3|q3
      ·linarith only[t9,w0,t5,w3,m0,w9,t1,ut,ezr,erz,q2,q5,q1,j4,q3]
      ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q3]
     ·rcases alignedPay with q3|q3
      ·linarith only[t9,w0,t5,w3,m0,w9,t1,ut,ezr,erz,q2,q5,q1,j4,q3]
      ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q3]
    ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,ut,erz,q2,q5,q0,j6,j4]
    ·rcases h.alignedZero73 q0 q8 with ⟨q4,alignedPay⟩|⟨⟨q4,j0⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
     ·rcases alignedPay with q3|q3
      ·linarith only[t9,w0,t5,w3,m0,w9,t1,un,ezr,erz,q2,q5,q1,j4,q3]
      ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q3]
     ·rcases alignedPay with q3|⟨q3,j3⟩
      ·linarith only[t9,w0,t5,w3,m0,w9,t1,un,ezr,erz,q2,q5,q1,j4,q3]
      ·linarith only[t9,w0,t5,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q3,j3]
     ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,ut,erz,q2,q5,q0,j4,q4]
     ·rcases alignedPay with q3|q3
      ·linarith only[t9,w0,t5,w3,m0,w9,t1,un,ezr,erz,q2,q5,q1,j4,q3]
      ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q3]
     ·rcases alignedPay with q3|q3
      ·linarith only[t9,w0,t5,w3,m0,w9,t1,un,ezr,erz,q2,q5,q1,j4,q3]
      ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q3]
    ·rcases h.vCases with q4|⟨q4,j0,f2,f1,g7,g4⟩
     ·rcases h.alignedZero73 q0 q8 with ⟨q3,alignedPay⟩|⟨⟨q3,j3⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
      ·rcases alignedPay with q7|q7
       ·linarith only[t9,w0,t5,w3,m0,w9,ut,erz,q2,q5,q1,q0,j4,q4,q7]
       ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q7]
      ·rcases alignedPay with q7|⟨q7,f4⟩
       ·linarith only[t9,w0,t5,w3,m0,w9,ut,erz,q2,q5,q1,q0,j4,q4,q7]
       ·linarith only[t9,w0,t5,w3,m0,w9,w8,ut,erz,q2,q5,q0,q4,q7,f4]
      ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,ut,erz,q2,q5,q0,j4,q3]
      ·rcases alignedPay with q7|q7
       ·linarith only[t9,w0,t5,w3,m0,w9,ut,erz,q2,q5,q1,q0,j4,q4,q7]
       ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q7]
      ·rcases alignedPay with q7|q7
       ·linarith only[t9,w0,t5,w3,m0,w9,ut,erz,q2,q5,q1,q0,j4,q4,q7]
       ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q7]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      exfalso;linarith only[t5,t8,q2,q1,j6,q4,vr,vw]
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exfalso;linarith only[q1,q0]
    ·linarith only[t9,w0,t5,w3,m0,w9,t4,t3,av,ezr,erz,hz.hw,q2,q5,q8]
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j6,j4⟩|⟨q0,q8,j6,j4⟩|⟨q0,q8,j6,j4⟩|⟨q0,q8,j6,j4⟩|⟨q0,q8,j6,j4⟩
    ·rcases h.cash67 with q4|⟨q4,j0⟩
     ·exfalso;linarith only[q0,q4]
     ·linarith only[t9,w0,t5,t8,w3,m0,w9,av,ezr,erz,hz.hw,q2,q5,q1,j0]
    ·linarith only[t9,w0,t5,t8,m0,w9,w8,t1,un,uv,ezr,q2,q5,q1,q8]
    ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j0⟩|q4|q4|q4
     ·exfalso;linarith only[q0,q4]
     ·exfalso;linarith only[q8,q4]
     ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q2,q5,q0,j6,j4,q4]
     ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q4]
     ·linarith only[t9,w0,t5,w3,m0,w9,w8,t1,un,ezr,erz,q2,q5,q4,j0]
     ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,ut,erz,q2,q5,q0,j6,q4]
     ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q4]
     ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q4]
    ·rcases h.alignedZero73 q0 q8 with ⟨q4,alignedPay⟩|⟨⟨q4,j0⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
     ·rcases alignedPay with q3|q3
      ·linarith only[t9,w0,t5,w3,m0,w9,ut,erz,hz.hw,q2,q5,q0,j4,q4,q3]
      ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q3]
     ·rcases alignedPay with q3|⟨q3,j3⟩
      ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q2,q5,q0,j4,j0,q3]
      ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,j3]
     ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,ut,erz,q2,q5,q0,j4,q4]
     ·rcases alignedPay with q3|q3
      ·linarith only[t9,w0,t5,w3,m0,w9,ut,ezr,erz,q2,q5,q0,j4,q4,q3]
      ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q3]
     ·rcases alignedPay with q3|q3
      ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q2,q5,q0,j4,q4,q3]
      ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q3]
    ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,ut,erz,q2,q5,q0,j6,j4]
    ·rcases h.vCases with q4|⟨q4,j0,f2,f1,g7,g4⟩
     ·rcases h.alignedZero73 q0 q8 with ⟨q3,alignedPay⟩|⟨⟨q3,j3⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
      ·rcases alignedPay with q7|q7
       ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q2,q5,q0,j4,q3,q7]
       ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q7]
      ·rcases alignedPay with q7|⟨q7,f4⟩
       ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q2,q5,q0,q3,j3,q7]
       ·linarith only[t9,w0,t5,w3,m0,w9,w8,ut,erz,q2,q5,q0,q4,q7,f4]
      ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,ut,erz,q2,q5,q0,j4,q3]
      ·rcases alignedPay with q7|q7
       ·linarith only[t9,w0,t5,w3,m0,w9,ut,erz,q2,q5,q0,j4,q4,q3,q7]
       ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q7]
      ·rcases alignedPay with q7|q7
       ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q2,q5,q0,j4,q3,q7]
       ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q7]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[t9,w0,t5,w1,m0,w9,t1,q2,q5,q1,j4,q4,j0,g4,vr]
    ·rcases h.vCases with q4|⟨q4,j0,f2,f1,g7,g4⟩
     ·rcases h.alignedZero73 q0 q8 with ⟨q3,alignedPay⟩|⟨⟨q3,j3⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
      ·rcases alignedPay with q7|q7
       ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q2,q5,q0,j4,q3,q7]
       ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q7]
      ·rcases alignedPay with q7|⟨q7,f4⟩
       ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q2,q5,q0,j4,j3,q7]
       ·linarith only[t9,w0,t5,w3,m0,w9,w8,ut,erz,q2,q5,q0,q4,q7,f4]
      ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,ut,erz,q2,q5,q0,j4,q3]
      ·rcases alignedPay with q7|q7
       ·linarith only[t9,w0,t5,w3,m0,w9,ut,erz,q2,q5,q0,j4,q4,q3,q7]
       ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q7]
      ·rcases alignedPay with q7|q7
       ·linarith only[t9,w0,t5,t7,w3,m0,w9,ut,erz,q2,q5,q0,j4,q3,q7]
       ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q0,q7]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[t9,w0,t5,w1,m0,w9,t1,q2,q5,j4,q4,j0,g4,vr,vw]
  ·rcases h.fix with q1|⟨q1,q6,j2⟩
   ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
    ·linarith only[t9,w0,t5,t7,t8,m0,w9,t4,ut,erz,az,q2,q5,q1,q0]
    ·exfalso;linarith only[q1,q0]
    ·rcases h.zeros60 with ⟨q4,j0⟩|⟨q4,j0⟩|⟨q4,j0,f2,f1⟩|⟨q4,j0,f2,f1⟩|⟨q4,j0,f2,f1⟩|⟨q4,j0,f2,f1⟩|⟨q4,j0,f2,f1⟩
     ·exfalso;linarith only[q1,q4]
     ·linarith only[t9,w0,t5,t8,m0,w9,w8,t1,un,uv,ezr,q2,q5,q0,j0]
     ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,w8,ut,erz,q2,q5,q1,f1]
     ·linarith only[t9,w0,t5,w1,w3,m0,w9,w8,t1,un,ezr,erz,q2,q5,f1]
     ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,ut,erz,q2,q5,q1,f2,f1]
     ·linarith only[t9,w0,t5,t8,m0,w9,w8,t1,un,ezr,erz,q2,q5,q0,f1]
     ·linarith only[t9,w0,t5,t8,m0,w9,w8,t1,un,uv,ezr,erz,q2,q5,f1]
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exfalso;linarith only[q1,q0]
    ·linarith only[t9,w0,t5,t7,t8,w3,h.q.ha,m0,w9,t3,ezr,erz,q2,q5,q8]
  ·rcases h.fix with q1|⟨q1,q6,j2⟩
   ·linarith only[t9,w0,t5,t7,t8,w3,m0,w9,ut,rb,erz,q2,q5,q1]
   ·linarith only[t9,w0,t5,t7,t8,w3,h.q.ha,m0,w9,t3,ezr,erz,q2,q5,j2]
  ·linarith only[t9,w0,t5,w1,m0,w9,t4,ut,uv,uk,kz,kwz,q2,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t3:=h.pay.floor;have t4:=h.pay.pos;have t5:=h.q.he.1;have w0:=h.q.hL;have w1:=h.q.hi;have w9:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5,f6⟩|⟨q2,q5,f6⟩|⟨q2,q5⟩
  ·rcases hf with q1|q1
   ·linarith only[w0,h.q.hv.2,h.q.hK,h.b0,h.bi,w9,t4,t1,t3,av,uk,cm,hg,ie,q5,q1]
   ·linarith only[w0,t5,w1,h.q.hv.1,h.q.ha,h.b0,h.so,w9,t4,t1,av,cm,hg,q2,q5,q1]
  ·rcases h.far1 hg more q2 with q1|q1
   ·rcases hf with q0|q0
    ·linarith only[w0,t5,w1,h.b0,h.so,w9,t4,um,ut,cm,hg,ie,q2,q5,q0]
    ·rcases splitGap53 h.q.hp (by decide) (17) with q4|q4
     ·linarith only[w0,h.q.hv.1,h.q.ha,h.b0,h.so,w9,t4,t1,av,cm,hg,ie,q2,q5,q0,q4]
     ·linarith only[w0,t5,w1,h.b0,h.so,w9,t4,t1,ut,av,cm,ie,q2,q5,q0,q4]
   ·linarith only[w0,t5,w1,h.b0,h.so,w9,t4,um,ut,cm,ie,gr,q2,q5,q1]
  ·rcases id hp with q1|⟨q1,q6⟩|q1
   ·exfalso;linarith only[q2,q1]
   ·linarith only[t5,w1,h.b0,h.so,w9,t4,um,ut,cm,hg,ie,gr,q2,f6,q6]
   ·linarith only[w0,w1,h.bi,w9,t3,um,ut,uv,av,cm,ie,gr,her,hw,f6,q1]
  ·linarith only[w0,w1,h.bi,w9,t3,um,ut,uv,av,cm,ie,gr,her,hw,q2,f6]
  ·linarith only[w0,w1,h.bi,w9,t3,um,ut,uv,av,cm,ie,gr,her,hw,q2,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.pay.pole.1;have t4:=h.pay.pos;have t5:=h.q.he.1;have t7:=h.q.hv.1;have t9:=h.q.hc;have w1:=h.q.hi;have w4:=h.q.ha;have w9:=h.cz;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q9|q9
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) q9 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q1|q1
    ·have q0:=q1
     linarith only[t9,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,hg,hs,lmu,wax0,wax1,q1]
    ·have q0:=q1
     linarith only[t9,t5,w1,m1,m2,w9,t4,um,ut,hg,ie,hs,lmu,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[t9,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,hg,hs,wax0,wax1,wax3,q1]
    ·linarith only[t9,t5,w1,m1,m2,w9,t4,um,ut,hg,ie,hs,wax0,wax1,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[t9,t5,w1,w4,m1,m2,w9,t4,t1,un,ur,ie,hs,lmu,q9,wax3,q1]
    ·obtain ⟨q0,q8,j6,j4⟩:=mixCell
     linarith only[t9,t5,w1,m1,m2,w9,t4,um,ut,hg,ie,hs,wax1,wax3,q1,q0]
   ·linarith only[t9,t5,w1,m1,m2,w9,t4,t1,un,ur,ie,hs,q9,wax0,wax2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith only[t5,w1,t7,w4,m1,m2,w9,t4,t1,av,cm,hs,hL,lmu,q9,y,q0]
    ·linarith only[t5,w1,w4,m1,m2,w9,t4,t1,av,ue,cm,ie,hs,lmu2,q9,y,q1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t5,w1,t7,w4,m1,m2,w9,t4,t1,av,cm,hs,lmu2,lmu,q9,y,q1,q0]
    ·linarith only[t5,w1,m2,w9,t4,t1,uk,ur,cm,ie,hs,rv,lmu,q9,y,q0]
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
  rcases h.bucket hg with q9|⟨q9,f3⟩|⟨q9,f3⟩|⟨q9,f3⟩
  ·have oneAll:=mainBands73 (by decide) (one q9) (mainY q9) (mainY q9)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,hw,high.eq,wax0]
   ·linarith only[t9,t7,w4,m1,m2,w9,t4,t1,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with q1|q1
    ·rcases step53 r (28) with q0|q0
     ·exfalso;linarith only[t7,t8,w4,m1,m2,hg,high.eq,wax0,q0]
     ·linarith only[t9,w0,t7,m1,m2,w9,t4,ut,av,hg,la,high.eq,wax0,wax1,q1,q0]
    ·rcases h.uCases with q0|⟨q0,q8,j6,j4,g3⟩
     ·linarith only[t9,w0,t5,w1,m1,m2,w9,t4,t1,ie,q9,wax0,wax1,q1,q0]
     ·rcases step53 r (30) with q4|q4
      ·exfalso;linarith only[t7,m1,m2,hg,ie,high.eq,wax0,q1,j6,q4]
      ·linarith only[t9,w0,t5,w1,m1,m2,w9,t4,uv,q9,wax0,wax1,q0,q8,q4]
   ·linarith only[t9,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,hg,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (22) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·exfalso;linarith only[t6,t7,t8,w4,m1,m2,hg,high.eq,wax0,q0]
     ·exfalso;linarith only[t7,w4,m1,m2,hg,ie,high.eq,wax0,q1,q0]
    ·rcases h.uCases with q0|⟨q0,q8,j6,j4,g3⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with q4|q4
      ·rcases h.vCases with q3|⟨q3,j3,j7,f0,y0,y1⟩
       ·linarith only[t9,w0,w1,m1,w9,t4,t1,hg,la,high.eq,wax0,wax2,q1,q0,q4,q3]
       ·exfalso;linarith only[t6,hg,high.eq,wax0,q4,j3,f0]
      ·rcases step53 w (42) with q3|q3
       ·linarith only[t9,w0,t5,w1,m0,w9,t4,t1,ie,q9,wax0,wax2,q0,q4,q3]
       ·linarith only[t9,w0,t5,t7,m1,m2,w9,t4,t1,ie,q9,wax0,wax2,q0,q3]
     ·rcases step53 k (21) with q4|q4
      ·rcases step53 e (0) with q3|q3
       ·exfalso;linarith only[t7,m1,m2,hg,ie,high.eq,wax0,j6,q4,q3]
       ·linarith only[t9,w0,t7,m1,m2,w9,t4,um,hg,high.eq,wax0,wax2,q8,j6,q4,q3]
      ·rcases h.fix with q3|⟨q3,j3,j7⟩
       ·exfalso;linarith only[q8,q3]
       ·rcases h.cash67 with q7|⟨q7,f4⟩
        ·exfalso;linarith only[q8,q7]
        ·rcases step53 r (24) with j1|j1
         ·exfalso;linarith only[hg,high.eq,wax0,j6,q4,j1]
         ·linarith only[t9,w0,t5,w1,m0,w9,t4,um,high.eq,q9,wax0,wax2,q4,j3,f4,j1]
   ·rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j2,j8⟩|⟨q1,q6,j2,j8⟩|⟨q1,q6,j2,j8,f9⟩|⟨q1,q6,j2,j8,f9⟩
    ·rcases h.cash67 with q0|⟨q0,q8⟩
     ·exfalso;linarith only[q1,q0]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q4|q4
      ·linarith only[t9,t6,t7,w4,m0,w9,t4,av,hg,lm,high.w2,wax0,wax1,wax2,q8,q4]
      ·rcases h.uCases with q3|⟨q3,j3,j7,f0,y0⟩
       ·rcases splitGap53 h.modT (by decide) (10) with q7|q7
        ·rcases step53 p (18) with j1|j1
         ·rcases step53 a (1) with j5|j5
          ·exfalso;linarith only[t5,w1,un,high.eq,q9,wax0,q8,q4,q7,j1,j5]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j9|j9
           ·exfalso;linarith only[ay,j5,j9]
           ·rcases step53 k (26) with f7|f7
            ·exfalso;linarith only[t7,un,ie,lm,high.eq,high.w5,q9,wax0,q8,q7,j1,f7]
            ·linarith only[t9,t5,w1,m0,w9,ie,high.eq,q9,wax0,wax1,wax2,q8,q3,q7,j1,f7]
         ·rcases step53 k (26) with j5|j5
          ·linarith only[t9,t7,m0,w9,ie,high.eq,high.w5,q9,wax0,wax1,wax2,q8,q4,q3,q7,j5]
          ·linarith only[t9,t5,w1,m0,w9,ie,high.eq,q9,wax0,wax1,wax2,q8,q4,q3,q7,j5]
        ·rcases step53 k (26) with j1|j1
         ·linarith only[t9,t7,m0,w9,t4,ie,high.eq,high.w5,q9,wax0,wax1,wax2,q8,q4,q3,j1]
         ·rcases step53 T (46) with j5|j5
          ·rcases splitGap53 h.modT (by decide) (11) with j9|j9
           ·linarith only[t9,t5,w1,m0,w9,ie,high.eq,q9,wax0,wax1,wax2,q8,q4,q3,j1,j9]
           ·exfalso;linarith only[un,j5,j9]
          ·rcases splitGap53 h.modT (by decide) (11) with j9|j9
           ·exfalso;linarith only[q3,j5,j9]
           ·linarith only[t9,t5,w1,m0,w9,t3,ie,high.eq,q9,wax0,wax1,wax2,q4,q3,j1,j9]
       ·rcases splitGap53 h.q.hp (by decide) (11) with q7|q7
        ·linarith only[t9,m0,w9,t4,uv,hg,ie,lm,high.eq,wax0,wax1,wax2,q8,q3,j7,q7]
        ·linarith only[t9,t5,m0,w9,t3,uv,ie,high.eq,high.w5,q9,wax0,wax1,wax2,q8,q3,q7]
    ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
     ·linarith only[t9,t7,w4,m0,w9,ut,ie,high.eq,high.w2,q9,wax0,wax1,wax2,q1,j8,q0]
     ·rcases step53 p (79) with q4|q4
      ·rcases h.vCases with q3|⟨q3,j3,j7,f0,y0,y1⟩
       ·linarith only[t9,m0,w9,ut,ie,high.eq,q9,wax0,wax1,wax2,q1,q6,j8,q0,q4,q3]
       ·exfalso;linarith only[t8,ie,high.eq,q9,wax0,j8,q0,q4,q3,j3]
      ·linarith only[t9,t5,w1,m0,w9,ut,ie,high.eq,q9,wax0,wax1,wax2,q1,q6,q0,q4]
    ·rcases h.vCases with q0|⟨q0,q8,j6,j4,g3,t0⟩
     ·linarith only[t9,w1,w4,m0,w9,ut,lm,high.eq,q9,wax0,wax1,wax2,q1,q6,j8,q0]
     ·exfalso;linarith only[t6,w1,high.w2,j2,q0,q8]
    ·linarith only[t9,t5,t7,m0,w9,ut,ie,lm,high.eq,q9,wax0,wax1,wax2,q1,q6,j8]
    ·linarith only[t9,t5,t7,m0,w9,ut,ie,lm,high.eq,q9,wax0,wax1,wax2,q1,q6,j8]
   ·rcases se q9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j2,j8⟩|⟨q1,q6,j2,j8⟩|⟨q1,q6,j2,j8,f9⟩|⟨q1,q6,j2,j8,f9⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exfalso;linarith only[q1,q0]
      ·linarith only[t9,w0,t5,w1,m0,w9,t3,av,ie,lm,high.eq,high.w2,q9,wax0,y7,q8]
     ·linarith only[t9,w0,t5,w1,t7,m0,w9,ut,high.eq,high.w2,q9,wax0,y7,q1,q6,j8]
     ·linarith only[t9,w0,w1,m0,w9,ut,ie,lm,high.w2,high.w5,q9,wax0,y7,q1,q6,j8]
     ·linarith only[t9,w0,t5,t7,m0,w9,ut,ie,lm,high.eq,q9,wax0,y7,q1,q6,j8]
     ·linarith only[t9,w0,t5,t7,m0,w9,ut,ie,lm,high.eq,q9,wax0,y7,q1,q6,j8]
    ·rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j2,j8⟩|⟨q1,q6,j2,j8⟩|⟨q1,q6,j2,j8,f9⟩|⟨q1,q6,j2,j8,f9⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exfalso;linarith only[q1,q0]
      ·linarith only[t9,w0,t5,w1,m0,w9,t3,av,ie,lm,high.eq,high.w2,q9,wax1,ge8,q8]
     ·linarith only[t9,w0,t5,w1,t7,m0,w9,ut,high.eq,high.w2,q9,wax1,ge8,q1,q6,j8]
     ·linarith only[t9,w0,w1,m0,w9,ut,ie,lm,high.w2,high.w5,q9,wax1,ge8,q1,q6,j8]
     ·linarith only[t9,w0,t5,t7,m0,w9,ut,ie,lm,high.eq,q9,wax1,ge8,q1,q6,j8]
     ·linarith only[t9,w0,t5,t7,m0,w9,ut,ie,lm,high.eq,q9,wax1,ge8,q1,q6,j8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q9 with q1|⟨q1,q6⟩|q1
   ·linarith only[w0,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,high.eq,q9,f3,y,q1]
   ·linarith only[t5,w1,t7,w4,m1,m2,w9,t4,t1,av,high.eq,q9,f3,y,q1,q6]
   ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j6,j4⟩|⟨q0,q8,j6,j4⟩|⟨q0,q8,j6,j4,g3⟩|⟨q0,q8,j6,j4,g3⟩
    ·rcases h.cash67 with q4|⟨q4,j0⟩
     ·exfalso;linarith only[q0,q4]
     ·linarith only[w0,t5,w1,m0,w9,t4,av,ie,lm,high.eq,high.w2,q9,f3,y,q1,j0]
    ·linarith only[w0,t5,w1,t7,m0,w9,ut,high.eq,high.w2,q9,f3,y,q1,q0,q8,j4]
    ·linarith only[w0,w1,m0,w9,t4,ut,lm,high.eq,high.w2,q9,f3,y,q1,q0,q8,j4]
    ·linarith only[w0,t5,t7,m0,w9,ut,ie,lm,high.eq,q9,f3,y,q1,q0,q8,j4]
    ·linarith only[w0,t5,t7,m0,w9,ut,ie,lm,high.eq,q9,f3,y,q1,q0,q8,j4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q9 with q1|⟨q1,q6,j2⟩|q1
   ·linarith only[w0,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,high.eq,q9,f3,y,q1]
   ·linarith only[t5,w1,w4,m1,m2,w9,t4,t1,av,lm,high.eq,high.w2,q9,f3,y,q6]
   ·linarith only[w0,t5,m0,w9,t1,t3,ut,av,ie,lm,high.eq,high.w2,q9,f3,y,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[w0,t5,w1,t7,w4,m1,m2,w9,t4,t1,av,cm,high.eq,high.w2,f3,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost700x120q3:MixRules62 .psi 64 ⟨1196884479,1146399999,-1600541442,329279545,976341998,-1305605544,-269169194,0,57932704,2012775348,29183047,40775735,-514948210,100,49585736,0,9682503⟩ 38244791:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t5:=h.pay.pos;have t6:=h.q.he.1;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have w4:=h.q.hr;have w9:=h.limit;have m0:=h.cz;have m1:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,f7,g5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·rcases compatibleZero67x0 (mix) q3 (by decide) with ⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f6⟩
   ·linarith only[w0,w3,m1,m0,t5,t2,un,ue,ezr,erz,kwz,q3,q5,g5,f0]
   ·linarith only[w0,w3,m1,t5,t2,un,ue,ezr,erz,kwz,q3,q5,g5,f0,f6]
  ·rcases compatibleZero67x1 (mix) q3 (by decide) with ⟨q1,q4⟩|⟨q1,q4,j2⟩
   ·rcases h.fix with q0|⟨q0,q6,f1⟩
    ·rcases h.noGPay with q2|⟨q2,j1⟩|q2
     ·linarith only[w0,w1,t6,t8,m1,m0,t5,ut,ez,erz,az,q3,q5,q4,q0,q2]
     ·exfalso;linarith only[q0,q2]
     ·rcases h.zeros60 with ⟨q8,j3⟩|⟨q8,j3⟩|⟨q8,j3,j5,j4⟩|⟨q8,j3,j5,j4⟩|⟨q8,j3,j5,j4⟩|⟨q8,j3,j5,j4⟩|⟨q8,j3,j5,j4⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[w0,w1,t7,t8,m1,m0,w9,t2,un,ez,ezr,q3,q5,q4,q2,j3]
      ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f5⟩|j0|j0|j0
       ·exfalso;linarith only[q0,j0]
       ·exfalso;linarith only[j3,j0]
       ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,ut,erz,q3,q5,q4,q0,j4,j0]
       ·linarith only[w0,w1,t6,t8,w4,m1,m0,w9,ut,ez,erz,q3,q5,q4,q0,j0]
       ·linarith only[w0,w1,t8,t9,w4,m1,m0,w9,t2,un,ezr,erz,q3,q5,q4,j0]
       ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,ut,erz,q3,q5,q4,q0,j5,j0]
       ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,j0]
       ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,j0]
      ·rcases h.zero66 with j0|j0|j0|j0
       ·exfalso;linarith only[q0,j0]
       ·exfalso;linarith only[j3,j0]
       ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
        ·exfalso;linarith only[q0,q7]
        ·exfalso;linarith only[j3,q7]
        ·linarith only[w0,w1,w3,w4,m1,m0,t2,un,ezr,erz,q3,q5,q4,j4,j0,q7]
        ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,q7]
        ·linarith only[w0,w1,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,j0,q7,f4]
        ·linarith only[w0,w1,t8,t9,w4,m1,m0,ut,erz,q3,q5,q4,q0,j4,j0,q7]
        ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,q7]
        ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,q7]
       ·linarith only[w0,w1,t7,w3,t8,m1,m0,t2,un,ezr,erz,q3,q5,q4,j4,j0]
      ·linarith only[w0,w1,t8,t9,w4,m1,m0,ut,ez,erz,q3,q5,q4,q0,j5,j4]
      ·rcases h.neg hz with j0|⟨j0,f5⟩
       ·rcases h.vCases with q7|⟨q7,f4,y3,y6,y8,g9⟩
        ·rcases h.alignedZero73 q8 j3 with ⟨j6,alignedPay⟩|⟨⟨j6,g4⟩,alignedPay⟩|⟨j6,alignedPay⟩|⟨j6,alignedPay⟩|⟨j6,alignedPay⟩
         ·rcases alignedPay with j9|j9
          ·linarith only[w0,w1,t6,t8,w4,m1,m0,ut,erz,q3,q5,q4,q0,j4,j6,j9]
          ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,j9]
         ·rcases alignedPay with j9|⟨j9,g8⟩
          ·linarith only[w0,w1,w4,m1,m0,re,ut,erz,q3,q5,q4,q0,j4,q7,g4,j9]
          ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,g8]
         ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,ut,erz,q3,q5,q4,q0,j4,j6]
         ·rcases alignedPay with j9|j9
          ·linarith only[w0,w1,w4,m1,m0,re,ut,erz,q3,q5,q4,q0,j4,q7,j6,j9]
          ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,j9]
         ·rcases alignedPay with j9|j9
          ·linarith only[w0,w1,w4,m1,m0,re,ut,erz,q3,q5,q4,q0,j4,q7,j6,j9]
          ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,j9]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
         linarith only[w0,w1,w3,m1,m0,t2,q5,q1,q4,j4,j0,q7,f4,g9,ve,vr]
       ·rcases h.zero67 with q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
        ·exfalso;linarith only[q0,q7]
        ·exfalso;linarith only[j3,q7]
        ·linarith only[w0,w1,t6,w3,w4,m1,m0,w9,t2,un,ezr,q3,q5,q4,j0,q7]
        ·linarith only[w0,w1,t6,w4,m1,m0,w9,t2,un,ue,ezr,q3,q5,q4,j0,f4]
        ·linarith only[w0,w1,t6,w3,w4,h.q.ha,m1,m0,t2,un,ezr,q3,q5,q4,j0,q7]
        ·linarith only[w0,w1,t6,w4,m1,m0,w9,t2,un,ue,ezr,q3,q5,q4,j0,q7]
        ·linarith only[w0,w1,t6,w4,m1,m0,w9,t2,un,ue,ezr,q3,q5,q4,j0,q7]
      ·rcases h.alignedZero73 q8 j3 with ⟨j0,alignedPay⟩|⟨⟨j0,f5⟩,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[w0,w1,t6,w4,m1,m0,ut,ezr,erz,q3,q5,q4,q0,j4,j0,q7]
        ·linarith only[w0,w1,t6,t8,w4,m1,m0,w9,ut,ez,erz,q3,q5,q4,q0,q7]
       ·rcases alignedPay with q7|⟨q7,f4⟩
        ·linarith only[w0,w1,w4,m1,m0,re,ut,ezr,erz,q3,q5,q4,q0,j4,f5,q7]
        ·linarith only[w0,w1,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,q7,f4]
       ·linarith only[w0,w1,t6,t8,w4,m1,m0,ut,ez,erz,q3,q5,q4,q0,j4,j0]
       ·rcases alignedPay with q7|q7
        ·linarith only[w0,w1,w4,m1,m0,re,ut,ezr,erz,q3,q5,q4,q0,j4,j0,q7]
        ·linarith only[w0,w1,t6,t8,w4,m1,m0,w9,ut,ez,erz,q3,q5,q4,q0,q7]
       ·rcases alignedPay with q7|q7
        ·linarith only[w0,w1,w4,m1,m0,re,ut,ezr,erz,q3,q5,q4,q0,j4,j0,q7]
        ·linarith only[w0,w1,t6,t8,w4,m1,m0,w9,ut,ez,erz,q3,q5,q4,q0,q7]
    ·rcases h.cash67 with q2|⟨q2,j1⟩
     ·exfalso;linarith only[q0,q2]
     ·rcases splitGap53 h.modT (by decide) (34) with q8|q8
      ·rcases step53 k (15) with j0|j0
       ·linarith only[w0,w1,t6,t8,w4,m1,m0,av,ezr,erz,q3,q5,q4,j1,q8,j0]
       ·linarith only[w0,w1,t8,m1,m0,t4,un,ue,ezr,erz,az,q3,q5,q4,j1,j0]
      ·linarith only[w0,w1,t8,t9,w4,h.q.ha,m1,m0,t4,un,ezr,erz,q3,q5,q4,q8]
   ·linarith only[w0,w1,t6,t8,w4,m1,t4,av,rb,ez,ezr,erz,q3,q5,q4,j2]
  ·rcases h.fix with q1|⟨q1,q4,j2⟩
   ·obtain ⟨q0,q6⟩:=compatibleZero67x2 (mix) q3 (by decide)
    rcases h.zeros60 with ⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8⟩
    ·exfalso;linarith only[q1,q2]
    ·linarith only[w0,w1,t6,w4,m1,m0,w9,ut,rb,ez,ezr,q3,q5,q1,q6,j1]
    ·linarith only[w0,w1,t6,t8,t9,m1,m0,w9,ut,ezr,erz,q3,q5,q1,q6,j8]
    ·linarith only[w0,w1,t7,t8,m1,m0,w9,t2,un,ez,ezr,erz,q3,q5,q6,j8]
    ·linarith only[w0,w1,t8,t9,w4,m1,m0,ut,ez,erz,q3,q5,q1,q6,j7,j8]
    ·linarith only[w0,w1,t7,w3,m1,m0,w9,ut,rb,ez,ezr,q3,q5,q1,q6,j8]
    ·linarith only[w0,w1,t7,w3,m1,m0,w9,t2,un,ez,ezr,erz,q3,q5,q6,j8]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·exfalso;linarith only[q1,q0]
    ·obtain ⟨q2,j1⟩:=compatibleZero67x2 (mix) q3 (by decide)
     linarith only[w0,w1,t6,t8,t9,w4,m1,m0,t4,av,ezr,erz,q3,q5,q6,j1]
  ·rcases h.noGPay with q1|⟨q1,q4⟩|q1
   ·exfalso;linarith only[t6,t8,t9,h.b0,h.so,az,hz.hw,q3,q1]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·exfalso;linarith only[q1,q0]
    ·obtain ⟨q2,j1⟩:=compatibleZero67x3 (mix) q3 (by decide)
     linarith only[w0,w1,t6,t8,w4,h.q.ha,m1,m0,t4,ez,ezr,erz,q3,q5,q6,j1]
   ·obtain ⟨q0,q6⟩:=compatibleZero67x3 (mix) q3 (by decide)
    linarith only[w0,w1,t6,t8,m1,m0,t2,ut,av,ez,ezr,erz,q3,q5,q1,q6]
  ·rcases compatibleZero67x4 (mix) q3 (by decide) with ⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩
   ·linarith only[w0,w1,w3,m1,m0,t5,ut,uv,uk,ez,kz,kwz,q3,q5,j2]
   ·linarith only[w0,w1,w3,m1,t5,ut,uv,uk,ez,kz,kwz,q3,q5,q4,j2]
   ·linarith only[w0,w1,w3,m1,m0,t5,ut,uv,uk,ez,kz,kwz,q5,q1,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t5:=h.pay.pos;have t6:=h.q.he.1;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w1:=h.q.hL;have w3:=h.q.hi;have w6:=h.q.ha;have m0:=h.cz;have m2:=h.b0;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,f7⟩|⟨q3,q5,f7⟩|⟨q3,q5⟩
  ·rcases hf with q1|q1
   ·rcases compatibleFar67x0 (costs53 mix hp) q3 (by decide) with ⟨q0,q6⟩|⟨q0,q6,f1⟩
    ·linarith only[w1,w3,t9,h.bi,m0,t5,t2,t4,uv,av,uk,cm,hg,ie,q5,q1,q6]
    ·linarith only[w1,t6,m2,m3,m0,t5,um,ut,uv,cm,hg,ie,q5,q1,q0,f1]
   ·rcases compatibleFar67x0 (costs53 mix hp) q3 (by decide) with ⟨q0,q6⟩|⟨q0,q6,f1⟩
    ·linarith only[w1,w3,t8,m2,m3,m0,t5,t2,un,av,cm,hg,ie,q3,q5,q1,q6]
    ·linarith only[w1,t6,w3,t8,w6,m2,m3,m0,t5,t2,av,cm,hg,q3,q5,q1,f1]
  ·rcases h.far1 hg more q3 with q1|q1
   ·obtain ⟨q0,q6,f1⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
    rcases hf with q2|q2
    ·linarith only[w1,t6,m2,m3,m0,t5,um,ut,uv,cm,hg,ie,q3,q5,f1,q2]
    ·linarith only[w1,t6,w3,t8,w6,m2,m3,m0,t5,t2,av,cm,hg,q3,q5,f1,q2]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q2|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
     ·exfalso;linarith only[q1,q2]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t6,m2,m3,m0,t5,um,ut,uv,ie,q3,q5,q1,q0,j1,j5]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t6,m2,m3,m0,t5,um,ut,uv,ie,q3,q5,q0,q2,j1,j5]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t6,m2,m3,m0,t5,um,ut,uv,ie,q3,q5,q0,q2,j1,j5]
    ·rcases h.bucket hg with q2|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
     ·exfalso;linarith only[q1,q2]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t6,w3,t8,w6,m2,m3,m0,t5,t2,av,q3,q5,q1,q0,j1,j5]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t6,w3,t8,w6,m2,m3,m0,t5,t2,av,q3,q5,q0,q2,j1,j5]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t6,w3,t8,w6,m2,m3,m0,t5,t2,av,q3,q5,q0,q2,j1,j5]
  ·rcases id hp with q1|⟨q1,q4⟩|q1
   ·exfalso;linarith only[q3,q1]
   ·rcases compatibleFar67x2 (costs53 mix hp) q3 (by decide) with ⟨q0,q6,f1⟩|⟨q0,q6⟩
    ·linarith only[t6,w3,m2,m0,t5,ut,uv,cm,hg,ie,ef,gr,q3,f7,q4,f1]
    ·exfalso;linarith only[q1,q0]
   ·rcases compatibleFar67x2 (costs53 mix hp) q3 (by decide) with ⟨q0,q6,f1⟩|⟨q0,q6⟩
    ·exfalso;linarith only[q1,q0]
    ·linarith only[w1,w3,t9,h.bi,m0,t2,t4,uv,av,cm,ie,gr,her,hw,f7,q1,q6]
  ·obtain ⟨q1,q4⟩:=compatibleFar67x3 (costs53 mix hp) q3 (by decide)
   linarith only[w1,w3,t9,h.bi,m0,t2,t4,uv,av,cm,ie,gr,her,hw,q3,f7,q4]
  ·obtain ⟨q1,q4⟩:=compatibleFar67x4 (costs53 mix hp) q3 (by decide)
   linarith only[w1,w3,t9,h.bi,m0,t2,t4,uv,av,cm,ie,gr,her,hw,q3,q5,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t5:=h.pay.pos;have t6:=h.q.he.1;have t8:=h.q.hv.1;have w0:=h.q.hc;have w3:=h.q.hi;have w6:=h.q.ha;have m0:=h.cz;have m2:=h.b0;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q9|q9
  ·specialize eqn2 q9
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn q9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j1⟩:=eqn2
      linarith only[w0,t6,w3,t8,w6,m2,m3,m0,t5,t2,av,hg,hs,hL,wax1,q1,q2,j1]
     ·obtain ⟨q2,j1⟩:=eqn2
      linarith only[w0,t6,m2,m3,m0,t5,um,ut,uv,hg,ie,hs,hL,wax0,wax1,q0,j1]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3⟩:=eqn2
       linarith only[w0,t6,m2,m3,m0,t5,um,ut,uv,hg,ie,hs,hL,wax1,q1,q8,j3]
      ·obtain ⟨q8,j3⟩:=eqn2
       linarith only[w0,t6,m2,m3,m0,t5,um,ut,uv,hg,ie,hs,hL,wax1,q1,q8,j3]
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
      ·obtain ⟨q8,j3⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j1,j7,j8⟩:=eqn2
      linarith only[w0,t6,w3,t8,w6,m2,m3,m0,t5,t2,av,hg,hs,wax1,wax3,q1,q2,j8]
     ·obtain ⟨q2,j1,j7,j8⟩:=eqn2
      linarith only[w0,t6,m2,m3,m0,t5,um,ut,uv,hg,ie,hs,wax0,wax1,wax3,q0,j8]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       linarith only[w0,t6,m2,m3,m0,t5,um,ut,uv,hg,ie,hs,wax1,wax3,q1,q8,j4]
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       linarith only[w0,t6,m2,m3,m0,t5,um,ut,uv,hg,ie,hs,wax1,wax3,q1,q8,j4]
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j1,j7,j8⟩:=eqn2
      linarith only[w0,t6,w3,t8,w6,m2,m3,m0,t5,t2,av,hg,hs,wax1,wax3,q1,q2,j8]
     ·obtain ⟨q2,j1,j7,j8⟩:=eqn2
      linarith only[w0,t6,w3,t8,w6,m2,m3,m0,t5,t2,av,hg,hs,wax1,wax3,q1,q2,j8]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       linarith only[w0,t6,w3,t8,w6,m2,m3,m0,t5,t2,av,hg,hs,wax0,wax1,wax3,q2,j4]
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       linarith only[w0,t6,m2,m3,m0,t5,um,ut,uv,ie,hs,q9,wax1,wax3,q1,q0,j4]
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j1,j7⟩:=eqn2
      linarith only[w0,t6,w3,h.q.hs,h.bi,m0,t5,t2,av,uk,ur,hs,rv,lmu2,q9,wax2,q1,j7]
     ·obtain ⟨q2,j1,j7⟩:=eqn2
      linarith only[w0,t6,w3,h.q.hs,h.bi,m0,t5,t2,av,uk,ur,hs,rv,lmu2,q9,wax2,q1,j7]
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j1,j7⟩:=eqn2
      linarith only[w0,t6,w3,h.q.hs,h.bi,m0,t5,t2,av,uk,ur,hs,rv,lmu,q9,wax2,q0,j7]
     ·obtain ⟨q2,j1,j7⟩:=eqn2
      linarith only[w0,t6,w3,h.bi,m0,t5,t2,ut,uk,ur,hs,rv,q9,wax0,wax2,j7]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith only[t6,w3,t8,w6,m2,m3,m0,t5,t2,av,cm,hs,hL,lmu2,q9,y2,y,q1,q0]
    ·linarith only[t6,w3,t8,w6,m2,m3,m0,t5,t2,av,ur,cm,hs,lmu2,q9,y2,y,q1,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
    ·rcases nu with q2|q2
     ·linarith only[w3,t8,w6,m2,m3,m0,t5,t2,av,cm,ie,hs,lmu,q9,y2,y,q1,q0,q2]
     ·linarith only[t6,h.bi,m0,t5,um,ut,uv,cm,ie,hk,hs,lmu2,q9,y2,y,q1,q0,q2]
    ·rcases nu with q2|q2
     ·linarith only[w3,w6,h.q.hs,h.bi,m0,t5,t2,un,av,ue,cm,ie,hs,lmu,q9,y2,y,q1,q2]
     ·linarith only[t6,w3,h.bi,m0,t5,ut,uk,ur,cm,ie,hs,rv,q9,y2,y,q0,q6,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t5:=h.pay.pos;have t6:=h.q.he.1;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have w6:=h.q.ha;have m0:=h.cz;have m1:=h.bi;have m2:=h.b0;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q9|⟨q9,f3⟩|⟨q9,f3⟩|⟨q9,f3⟩
  ·have extra:=mainY q9
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one q9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t8,t9,w6,m2,m3,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t8,t9,w6,m2,m3,hg,hw,high.eq,wax0]
   ·obtain ⟨q1,q4,j2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    linarith only[w0,t8,m2,m3,m0,t5,t2,un,av,hg,ie,hw,high.eq,wax0,wax1,wax2,j2]
   ·obtain ⟨q1,q4⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 r (57) with q0|q0
    ·linarith only[w0,w1,t8,m2,m3,m0,t5,t2,un,av,hg,ie,high.eq,wax0,wax1,q4,q0]
    ·rcases h.uCases with q2|⟨q2,j1,j7,j8,f9⟩
     ·rcases h.vCases with q8|⟨q8,j3,j5,j4,o1,y0⟩
      ·rcases step53 k (35) with j0|j0
       ·linarith only[w0,w1,t8,m2,m3,m0,t5,t2,ie,q9,wax0,wax1,q4,q0,q2,j0]
       ·linarith only[w0,w1,t6,w3,m1,m0,t5,t2,q9,wax0,wax1,q4,q0,q2,q8,j0]
      ·linarith only[w0,w1,w3,m2,m3,m0,t5,t2,hg,ie,high.eq,wax0,wax1,q4,q2,q8,j3]
     ·linarith only[w0,w1,t6,w3,m2,m3,m0,t5,um,uv,hg,high.eq,wax0,wax1,q4,j1,j7]
   ·obtain ⟨q1,q4,j2,f0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith only[w0,t6,t8,m2,m3,m0,t5,t2,un,av,hg,la,high.eq,wax0,wax1,wax3,f0]
   ·obtain ⟨q1,q4,j2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q2|q2
     ·exfalso;linarith only[t8,t9,w6,m2,m3,hg,high.eq,wax0,q2]
     ·rcases h.vCases with q8|⟨q8,j3,j5,j4,o1,y0⟩
      ·rcases h.uCases with j0|⟨j0,f5,g6,y4,y5⟩
       ·linarith only[w0,w1,m2,m3,m0,t5,t2,hg,la,high.eq,wax0,wax2,j2,q0,q2,q8,j0]
       ·exfalso;linarith only[t7,t8,t9,m2,m3,hg,high.eq,wax0,q0,g6]
      ·exfalso;linarith only[t7,hg,high.eq,wax0,q0,j3,j4]
    ·rcases h.uCases with q2|⟨q2,j1,j7,j8,f9⟩
     ·linarith only[w0,w1,t6,w3,m2,m3,m0,t5,t2,ie,q9,wax0,wax2,j2,q0,q2]
     ·rcases step53 r (46) with q8|q8
      ·exfalso;linarith only[t8,m2,m3,hg,ie,high.eq,wax0,q0,j7,q8]
      ·linarith only[w0,w1,t6,w3,m2,m3,m0,t5,uv,q9,wax0,wax2,j2,q2,j1,q8]
   ·obtain ⟨q1,q4,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,f1,f2⟩|⟨q0,q6,f1,f2⟩|⟨q0,q6,f1,f2,g1⟩|⟨q0,q6,f1,f2,g1⟩
    ·rcases h.cash67 with q2|⟨q2,j1⟩
     ·exfalso;linarith only[q0,q2]
     ·rcases splitGap53 h.q.hp (by decide) (21) with q8|q8
      ·rcases splitGap53 h.modT (by decide) (23) with j0|j0
       ·rcases step53 r (42) with q7|q7
        ·exfalso;linarith only[t8,t9,w6,hg,ie,lm,q7]
        ·rcases h.vCases with j6|⟨j6,g4,o6,o7,o2,o8⟩
         ·rcases h.uCases with j9|⟨j9,g8,o3,o9,t0⟩
          ·rcases step53 a (0) with g2|g2
           ·linarith only[w0,w3,m1,m0,high.eq,q9,wax1,wax2,q1,j2,j1,q8,j0,q7,j6,j9,g2]
           ·linarith only[w0,m1,m0,lm,high.eq,q9,wax0,wax1,wax2,j2,j1,q8,j0,q7,j6,j9,g2]
          ·exfalso;linarith only[t7,t8,t9,hg,lm,q8,o3]
         ·exfalso;linarith only[q0,o2]
       ·rcases step53 r (42) with q7|q7
        ·exfalso;linarith only[t8,t9,w6,hg,ie,lm,q7]
        ·rcases h.vCases with j6|⟨j6,g4,o6,o7,o2,o8⟩
         ·rcases h.uCases with j9|⟨j9,g8,o3,o9,t0⟩
          ·rcases step53 T (99) with g2|g2
           ·rcases splitGap53 h.modT (by decide) (24) with g3|g3
            ·rcases step53 p (30) with g7|g7
             ·rcases step53 b (0) with g0|g0
              ·rcases step53 i (0) with f8|f8
               ·exfalso;linarith only[t4,high.eq,high.w5,q9,wax0,q8,q7,g7,f8]
               ·rcases step53 p (27) with y1|y1
                ·exfalso;linarith only[t8,un,ie,lm,high.eq,q9,wax0,j1,q8,q7,g3,y1]
                ·rcases step53 k (52) with o4|o4
                 ·exfalso;linarith only[t8,t9,ie,lm,high.eq,q9,wax0,o4]
                 ·exfalso;linarith only[t7,un,high.eq,q9,wax0,j1,q8,g3,g7,f8,o4]
              ·rcases step53 p (27) with f8|f8
               ·exfalso;linarith only[t8,un,ie,lm,high.eq,q9,wax0,j1,q8,q7,g3,f8]
               ·rcases step53 k (52) with y1|y1
                ·exfalso;linarith only[t8,t9,ie,lm,high.eq,q9,wax0,y1]
                ·exfalso;linarith only[t7,m1,un,high.eq,q9,wax0,j1,q8,g3,g7,g0,y1]
             ·rcases step53 b (0) with g0|g0
              ·rcases step53 i (0) with f8|f8
               ·linarith only[w0,m0,t4,lm,high.eq,q9,wax0,wax1,wax2,j2,q8,j0,q7,j6,j9,g0,f8]
               ·linarith only[w0,m0,ie,lm,high.eq,q9,wax0,wax1,wax2,j2,j0,q7,j6,j9,g7,g0,f8]
              ·rcases step53 k (52) with f8|f8
               ·exfalso;linarith only[t8,t9,ie,lm,high.eq,q9,wax0,f8]
               ·linarith only[w0,m1,m0,high.eq,q9,wax0,wax1,wax2,j2,j1,q8,q7,j6,j9,g3,g0,f8]
            ·exfalso;linarith only[un,g2,g3]
           ·rcases step53 k (52) with g3|g3
            ·exfalso;linarith only[t8,t9,ie,lm,high.eq,q9,wax0,g3]
            ·rcases step53 p (27) with g7|g7
             ·rcases step53 b (0) with g0|g0
              ·rcases step53 i (0) with f8|f8
               ·exfalso;linarith only[t4,high.eq,high.w5,q9,wax0,q8,g3,g7,f8]
               ·linarith only[w0,m0,t4,ie,high.eq,q9,wax0,wax1,wax2,j2,j1,q7,j6,j9,g3,g0,f8]
              ·linarith only[w0,m1,m0,t4,high.eq,q9,wax0,wax1,wax2,j2,j1,q8,q7,j6,j9,g3,g0]
             ·rcases step53 b (0) with g0|g0
              ·rcases step53 i (0) with f8|f8
               ·linarith only[w0,m0,t4,lm,high.eq,q9,wax0,wax1,wax2,j2,q8,q7,j6,j9,g2,g0,f8]
               ·linarith only[w0,m0,ie,high.eq,q9,wax0,wax1,wax2,j2,j1,q7,j6,j9,g3,g7,g0,f8]
              ·linarith only[w0,m1,m0,high.eq,q9,wax0,wax1,wax2,j2,j1,q8,q7,j6,j9,g3,g7,g0]
          ·exfalso;linarith only[t7,t8,t9,hg,lm,q8,o3]
         ·exfalso;linarith only[un,j0,o2]
      ·rcases h.uCases with j0|⟨j0,f5,g6,y4,y5⟩
       ·rcases step53 p (48) with q7|q7
        ·rcases step53 T (84) with j6|j6
         ·rcases step53 k (53) with j9|j9
          ·exfalso;linarith only[t8,un,ie,lm,high.eq,high.w5,q9,wax0,j1,q7,j6,j9]
          ·linarith only[w0,m1,m0,t4,ie,high.eq,high.w5,q9,wax0,wax1,wax2,j2,j1,j0,q7,j6,j9]
         ·rcases step53 k (53) with j9|j9
          ·linarith only[w0,t8,m1,m0,t4,ie,high.eq,high.w5,q9,wax0,wax1,wax2,j2,j1,q8,j0,j9]
          ·linarith only[w0,t7,m1,m0,t4,ie,high.eq,q9,wax0,wax1,wax2,j2,j1,q8,j0,q7,j9]
        ·rcases step53 k (53) with j6|j6
         ·linarith only[w0,t8,m1,m0,ie,high.eq,high.w5,q9,wax0,wax1,wax2,j2,j1,q8,j0,q7,j6]
         ·linarith only[w0,w3,m1,m0,t4,ie,high.eq,high.w2,q9,wax0,wax1,wax2,j2,j1,q8,j0,j6]
       ·rcases step53 k (53) with q7|q7
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j6|j6
         ·exfalso;linarith only[t8,ay,ie,lm,high.eq,q9,wax0,q8,q7,j6]
         ·rcases step53 r (44) with j9|j9
          ·exfalso;linarith only[t8,ya,hg,ie,lm,q8,j6,j9]
          ·rcases step53 e (0) with g2|g2
           ·exfalso;linarith only[t8,ie,high.w5,q9,wax0,q7,j9,g2]
           ·linarith only[w0,m1,m0,t4,uv,ie,high.eq,high.w5,q9,wax0,wax1,wax2,j2,j1,j0,j9,g2]
        ·rcases step53 r (44) with j6|j6
         ·exfalso;linarith only[hg,high.eq,wax0,g6,q7,j6]
         ·linarith only[w0,t6,w3,m1,m0,t4,uv,high.eq,q9,wax0,wax1,wax2,j2,j1,j0,q7,j6]
    ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
     ·rcases step53 r (42) with q8|q8
      ·exfalso;linarith only[t8,t9,w6,hg,lm,high.eq,q6,q8]
      ·rcases h.vCases with j0|⟨j0,f5,g6,y4,y5,y9⟩
       ·rcases step53 p (158) with q7|q7
        ·exfalso;linarith only[t7,t8,t9,high.eq,q9,wax0,q6,f2,q2,q7]
        ·rcases step53 k (53) with j6|j6
         ·linarith only[w0,m1,m0,ut,high.eq,q9,wax0,wax1,wax2,j2,q0,f1,q2,q8,j0,q7,j6]
         ·linarith only[w0,w3,w6,m1,m0,ut,q9,wax1,wax2,q1,j2,q0,f2,q2,q8,j0,j6]
       ·exfalso;linarith only[t7,t9,hg,high.eq,high.w2,q2,j0,f5]
     ·linarith only[w0,w3,m1,m0,ut,ie,high.eq,q9,wax0,wax1,wax2,j2,q0,q6,f1,f2,q2]
    ·rcases h.vCases with q2|⟨q2,j1,j7,j8,f9,o0⟩
     ·rcases step53 b (0) with q8|q8
      ·rcases step53 i (0) with j0|j0
       ·rcases step53 k (53) with q7|q7
        ·exfalso;linarith only[lm,high.eq,q9,wax0,q6,q2,j0,q7]
        ·linarith only[w0,w3,w6,m0,ut,high.eq,q9,wax0,wax1,wax2,j2,q0,f1,f2,q2,q8,q7]
       ·exfalso;linarith only[t7,q6,q2,j0]
      ·exfalso;linarith only[t7,m1,q6,q2,q8]
     ·exfalso;linarith only[t7,w3,high.w2,f1,q2,j1]
    ·linarith only[w0,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,wax0,wax1,wax2,j2,q0,q6,f2]
    ·linarith only[w0,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,wax0,wax1,wax2,j2,q0,q6,f2]
   ·rcases se q9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f6⟩|⟨q1,q4,j2,f0,f6⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q2,j1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       rcases splitGap53 h.q.hp (by decide) (21) with q8|q8
       ·linarith only[w0,w1,w6,m1,m0,t4,av,ie,lm,high.eq,high.w2,q9,wax0,y7,q6,j1,q8]
       ·rcases h.uCases with j0|⟨j0,f5,g6,y4,y5⟩
        ·linarith only[w0,w1,t6,w3,m1,m0,t4,ie,lm,high.eq,q9,wax0,y7,q6,j1,q8,j0]
        ·rcases step53 k (69) with q7|q7
         ·linarith only[w0,w1,t8,m1,m0,t4,um,ie,high.eq,high.w5,q9,wax0,y7,q6,j1,q8,q7]
         ·linarith only[w0,w1,t6,w3,m1,m0,t4,uv,high.eq,q9,eq7,y7,q6,j1,j0,g6,q7]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t6,t8,m1,m0,ut,ie,high.eq,high.w2,q9,wax0,y7,q1,q4,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,w3,m1,m0,ut,ie,lm,high.w2,high.w5,q9,wax0,y7,q1,q4,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,wax0,y7,q1,q4,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,wax0,y7,q1,q4,f0,q6]
    ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f6⟩|⟨q1,q4,j2,f0,f6⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q2,j1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[w0,w1,t6,w3,m1,m0,t4,av,ie,lm,high.eq,high.w2,q9,wax1,ge8,q6,j1]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t6,t8,m1,m0,ut,ie,high.eq,high.w2,q9,wax1,ge8,q1,q4,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,w3,m1,m0,ut,ie,lm,high.w2,high.w5,q9,wax1,ge8,q1,q4,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,wax1,ge8,q1,q4,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,wax1,ge8,q1,q4,f0,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q9 with q1|⟨q1,q4⟩|q1
   ·linarith only[w1,t6,t8,m2,m3,m0,t5,t2,un,av,la,high.eq,q9,f3,y,y2,q1]
   ·linarith only[t6,t8,m2,m3,m0,t5,t2,un,av,la,high.eq,q9,f3,y,y2,q1,q4]
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,f1,f2⟩|⟨q0,q6,f1,f2⟩|⟨q0,q6,f1,f2,g1⟩|⟨q0,q6,f1,f2,g1⟩
    ·rcases h.cash67 with q2|⟨q2,j1⟩
     ·exfalso;linarith only[q0,q2]
     ·linarith only[w1,t6,w3,m1,m0,t4,av,ie,lm,high.eq,high.w2,q9,f3,y,y2,q1,j1]
    ·linarith only[w1,t6,t8,m1,m0,ut,ie,high.eq,high.w2,q9,f3,y,y2,q1,q0,q6,f2]
    ·linarith only[w1,w3,m1,m0,ut,ie,lm,high.w2,high.w5,q9,f3,y,y2,q1,q0,q6,f2]
    ·linarith only[w1,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,f3,y,y2,q1,q0,q6,f2]
    ·linarith only[w1,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,f3,y,y2,q1,q0,q6,f2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q9 with q1|⟨q1,q4,j2⟩|q1
   ·linarith only[w1,t6,t8,m2,m3,m0,t5,t2,un,av,la,high.eq,q9,f3,y,y2,q1]
   ·linarith only[t6,w3,m2,m3,m0,t5,t2,av,lm,high.eq,high.w2,q9,f3,y,y2,q1,q4]
   ·linarith only[w1,t6,m1,m0,t2,t4,un,av,ie,lm,high.eq,high.w2,q9,f3,y,y2,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[w1,t6,w3,t8,m2,m3,m0,t5,t2,av,cm,la,high.eq,high.w2,f3,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost700x92q4:MixRules62 .psi 64 ⟨1605016368,1216364328,-1615945489,320828657,999914474,-1320727132,-258686936,0,44459767,1288935010,28754150,60584976,-528375681,100,49234664,0,28556658⟩ 12405517:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t5:=h.pay.pos;have t6:=h.q.he.1;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have w4:=h.q.hr;have w9:=h.limit;have m0:=h.cz;have m1:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,f7,g5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·rcases compatibleZero67x0 (mix) q3 (by decide) with ⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f6⟩
   ·linarith only[w0,w3,m1,m0,t5,t2,un,ue,ezr,erz,kwz,q3,q5,g5,f0]
   ·linarith only[w0,w3,m1,t5,t2,un,ue,ezr,erz,kwz,q3,q5,g5,f0,f6]
  ·rcases compatibleZero67x1 (mix) q3 (by decide) with ⟨q1,q4⟩|⟨q1,q4,j2⟩
   ·rcases h.fix with q0|⟨q0,q6,f1⟩
    ·rcases h.noGPay with q2|⟨q2,j1⟩|q2
     ·linarith only[w0,w1,t6,t8,t9,m1,m0,t5,ut,erz,az,q3,q5,q4,q0,q2]
     ·exfalso;linarith only[q0,q2]
     ·rcases h.zeros60 with ⟨q8,j3⟩|⟨q8,j3⟩|⟨q8,j3,j5,j4⟩|⟨q8,j3,j5,j4⟩|⟨q8,j3,j5,j4⟩|⟨q8,j3,j5,j4⟩|⟨q8,j3,j5,j4⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[w0,w1,t7,w3,m1,m0,w9,t2,un,ez,ezr,q3,q5,q4,q2,j3]
      ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f5⟩|j0|j0|j0
       ·exfalso;linarith only[q0,j0]
       ·exfalso;linarith only[j3,j0]
       ·linarith only[w0,w1,t8,w4,m1,m0,ut,ez,erz,q3,q5,q4,q0,j5,j4,j0]
       ·linarith only[w0,w1,t6,t8,w4,m1,m0,w9,ut,ez,erz,q3,q5,q4,q0,j0]
       ·linarith only[w0,w1,t8,t9,w4,m1,m0,w9,re,ut,erz,q3,q5,q4,q0,f5]
       ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,ut,erz,q3,q5,q4,q0,j5,j0]
       ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,j0]
       ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,j0]
      ·rcases h.zero66 with j0|j0|j0|j0
       ·exfalso;linarith only[q0,j0]
       ·exfalso;linarith only[j3,j0]
       ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
        ·exfalso;linarith only[q0,q7]
        ·exfalso;linarith only[j3,q7]
        ·rcases h.zero67 with j6|j6|j6|⟨j6,g4⟩|j6|j6|j6
         ·exfalso;linarith only[q0,j6]
         ·exfalso;linarith only[j3,j6]
         ·linarith only[w0,w1,w4,m1,m0,ut,erz,hz.hw,q3,q5,q4,q0,j4,j0,q7,j6]
         ·linarith only[w0,w1,w4,m1,m0,ut,ezr,erz,q3,q5,q4,q0,j4,j0,q7,g4]
         ·linarith only[w0,w1,w4,m1,m0,ut,ezr,erz,q3,q5,q4,q0,j4,j0,q7,j6]
         ·linarith only[w0,w1,w4,m1,m0,ut,ezr,erz,q3,q5,q4,q0,j4,j0,q7,j6]
         ·linarith only[w0,w1,w4,m1,m0,ut,ezr,erz,q3,q5,q4,q0,j4,j0,q7,j6]
        ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,q7]
        ·linarith only[w0,w1,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,j0,q7,f4]
        ·linarith only[w0,w1,t8,t9,w4,m1,m0,ut,erz,q3,q5,q4,q0,j4,j0,q7]
        ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,q7]
        ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,q7]
       ·linarith only[w0,w1,t7,w3,t8,m1,m0,t2,un,ezr,erz,q3,q5,q4,j4,j0]
      ·linarith only[w0,w1,t8,t9,w4,m1,m0,ut,ez,erz,q3,q5,q4,q0,j5,j4]
      ·rcases h.neg hz with j0|⟨j0,f5⟩
       ·rcases h.vCases with q7|⟨q7,f4,y3,y6,y8,g9⟩
        ·rcases h.alignedZero73 q8 j3 with ⟨j6,alignedPay⟩|⟨⟨j6,g4⟩,alignedPay⟩|⟨j6,alignedPay⟩|⟨j6,alignedPay⟩|⟨j6,alignedPay⟩
         ·rcases alignedPay with j9|j9
          ·linarith only[w0,w1,t6,t8,w4,m1,m0,ut,erz,q3,q5,q4,q0,j4,j6,j9]
          ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,j9]
         ·rcases alignedPay with j9|⟨j9,g8⟩
          ·linarith only[w0,w1,w4,m1,m0,re,ut,erz,q3,q5,q4,q0,q7,j6,g4,j9]
          ·linarith only[w0,w1,w4,m1,m0,w9,ut,ez,erz,q3,q5,q4,q0,q7,j9,g8]
         ·linarith only[w0,w1,w4,m1,m0,ut,ez,erz,hz.hw,q3,q5,q4,q0,j4,q7,j6]
         ·rcases alignedPay with j9|j9
          ·linarith only[w0,w1,w4,m1,m0,re,ut,erz,q3,q5,q4,q0,j4,q7,j6,j9]
          ·linarith only[w0,w1,w4,m1,m0,w9,ut,ez,erz,hz.hw,q3,q5,q4,q0,q7,j9]
         ·rcases alignedPay with j9|j9
          ·linarith only[w0,w1,w4,m1,m0,re,ut,erz,q3,q5,q4,q0,j4,q7,j6,j9]
          ·linarith only[w0,w1,w4,m1,m0,w9,ut,ez,erz,hz.hw,q3,q5,q4,q0,q7,j9]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
         linarith only[w0,w1,w3,m1,m0,t2,q5,q1,q4,j4,j0,q7,f4,g9,ve,vr]
       ·rcases h.zero67 with q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
        ·exfalso;linarith only[q0,q7]
        ·exfalso;linarith only[j3,q7]
        ·linarith only[w0,w1,t6,w3,w4,m1,m0,w9,t2,un,ezr,q3,q5,q4,j0,q7]
        ·linarith only[w0,w1,w3,t8,w4,m1,m0,w9,t2,un,ezr,q3,q5,q4,j0,f4]
        ·linarith only[w0,w1,w3,w4,m1,m0,t2,un,av,ue,ezr,q3,q5,q4,j0,q7]
        ·linarith only[w0,w1,w3,t8,w4,m1,m0,w9,t2,un,ezr,q3,q5,q4,j0,q7]
        ·linarith only[w0,w1,t6,w4,m1,m0,w9,t2,un,ue,ezr,q3,q5,q4,j0,q7]
      ·rcases h.alignedZero73 q8 j3 with ⟨j0,alignedPay⟩|⟨⟨j0,f5⟩,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[w0,w1,t6,t8,w4,m1,m0,ut,erz,q3,q5,q4,q0,j4,j0,q7]
        ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,q7]
       ·rcases alignedPay with q7|⟨q7,f4⟩
        ·linarith only[w0,w1,w4,m1,m0,re,ut,ezr,erz,q3,q5,q4,q0,j4,f5,q7]
        ·linarith only[w0,w1,t8,t9,w4,m1,m0,w9,ut,ez,erz,q3,q5,q4,q0,f4]
       ·linarith only[w0,w1,t8,t9,w4,m1,m0,ut,erz,hz.hw,q3,q5,q4,q0,j4,j0]
       ·rcases alignedPay with q7|q7
        ·linarith only[w0,w1,w4,m1,m0,re,ut,ezr,erz,q3,q5,q4,q0,j4,j0,q7]
        ·linarith only[w0,w1,t8,t9,w4,m1,m0,w9,ut,erz,hz.hw,q3,q5,q4,q0,q7]
       ·rcases alignedPay with q7|q7
        ·linarith only[w0,w1,w4,m1,m0,re,ut,ezr,erz,q3,q5,q4,q0,j4,j0,q7]
        ·linarith only[w0,w1,t6,t8,w4,m1,m0,w9,ut,ez,erz,q3,q5,q4,q0,q7]
    ·rcases h.cash67 with q2|⟨q2,j1⟩
     ·exfalso;linarith only[q0,q2]
     ·linarith only[w0,w1,t6,t8,t9,w4,h.q.ha,m1,m0,t4,ezr,erz,q3,q5,q4,j1]
   ·rcases h.fix with q0|⟨q0,q6,f1⟩
    ·rcases h.noGPay with q2|⟨q2,j1⟩|q2
     ·linarith only[w0,w1,t6,t8,t9,m1,t5,ut,erz,az,q3,q5,q4,j2,q0,q2]
     ·exfalso;linarith only[q0,q2]
     ·rcases h.zeros60 with ⟨q8,j3⟩|⟨q8,j3⟩|⟨q8,j3,j5,j4⟩|⟨q8,j3,j5,j4⟩|⟨q8,j3,j5,j4⟩|⟨q8,j3,j5,j4⟩|⟨q8,j3,j5,j4⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[w0,w1,t7,w3,m1,w9,t2,un,ez,ezr,q3,q5,q4,j2,q2,j3]
      ·linarith only[w0,w1,t6,t8,t9,w4,m1,w9,ut,erz,q3,q5,q4,j2,q0,j4]
      ·linarith only[w0,w1,t7,t8,m1,w9,t2,un,ez,ezr,erz,q3,q5,q4,j2,j4]
      ·linarith only[w0,w1,t8,t9,w4,m1,ut,ez,erz,q3,q5,q4,j2,q0,j5,j4]
      ·linarith only[w0,w1,w3,m1,w9,t2,un,ue,ez,ezr,q3,q5,q4,j2,q2,j4]
      ·linarith only[w0,w1,w3,m1,w9,t2,un,ue,ez,ezr,erz,q3,q5,q4,j2,j4]
    ·rcases h.cash67 with q2|⟨q2,j1⟩
     ·exfalso;linarith only[q0,q2]
     ·linarith only[w0,w1,t6,t8,t9,w4,h.q.ha,m1,t4,ezr,erz,q3,q5,q4,j2,j1]
  ·rcases h.fix with q1|⟨q1,q4,j2⟩
   ·obtain ⟨q0,q6⟩:=compatibleZero67x2 (mix) q3 (by decide)
    rcases h.zeros60 with ⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8⟩
    ·exfalso;linarith only[q1,q2]
    ·linarith only[w0,w1,t8,t9,m1,m0,w9,ut,rb,ez,ezr,q3,q5,q1,q6,j1]
    ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q1,q6,j8]
    ·linarith only[w0,w1,t7,t8,m1,m0,w9,t2,un,ez,ezr,erz,q3,q5,q6,j8]
    ·linarith only[w0,w1,t8,t9,w4,m1,m0,ut,ez,erz,q3,q5,q1,q6,j7,j8]
    ·linarith only[w0,w1,t7,w3,m1,m0,w9,t2,un,rb,ez,ezr,q3,q5,q6,j8]
    ·linarith only[w0,w1,t7,w3,m1,m0,w9,t2,un,ez,ezr,erz,q3,q5,q6,j8]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·exfalso;linarith only[q1,q0]
    ·obtain ⟨q2,j1⟩:=compatibleZero67x2 (mix) q3 (by decide)
     linarith only[w0,w1,t6,t8,t9,w4,h.q.ha,m1,m0,t4,ezr,erz,q3,q5,q6,j1]
  ·rcases h.noGPay with q1|⟨q1,q4⟩|q1
   ·exfalso;linarith only[t6,t8,t9,h.b0,h.so,az,hz.hw,q3,q1]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·exfalso;linarith only[q1,q0]
    ·obtain ⟨q2,j1⟩:=compatibleZero67x3 (mix) q3 (by decide)
     linarith only[w0,w1,t8,w4,m1,m0,t4,ez,ezr,erz,az,hz.hw,q3,q5,q6,j1]
   ·obtain ⟨q0,q6⟩:=compatibleZero67x3 (mix) q3 (by decide)
    linarith only[w0,w1,t6,t8,w4,m1,m0,t2,av,ez,ezr,erz,q3,q5,q1,q6]
  ·rcases compatibleZero67x4 (mix) q3 (by decide) with ⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩
   ·linarith only[w0,w1,w3,m1,m0,t5,ut,uv,uk,ez,kz,kwz,q3,q5,j2]
   ·linarith only[w0,w1,w3,m1,t5,ut,uv,uk,ez,kz,kwz,q3,q5,q4,j2]
   ·linarith only[w0,w1,w3,m1,m0,t5,ut,uv,uk,ez,kz,kwz,q5,q1,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t5:=h.pay.pos;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w1:=h.q.hL;have w3:=h.q.hi;have w6:=h.q.ha;have m0:=h.cz;have m1:=h.bi;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,f7⟩|⟨q3,q5,f7⟩|⟨q3,q5⟩
  ·rcases hf with q1|q1
   ·rcases compatibleFar67x0 (costs53 mix hp) q3 (by decide) with ⟨q0,q6⟩|⟨q0,q6,f1⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with q2|q2
     ·rcases step53 p (2509) with q8|q8
      ·rcases splitMultiple53 hb0 (by decide) (-49) with j0|j0
       ·exfalso;linarith only[t7,t8,t9,w6,h.q.hK,t4,q2,q8,j0]
       ·linarith only[w1,t7,t9,w6,m1,m0,t2,t4,un,uk,cm,hg,q5,q1,q6,q2,j0]
      ·rcases h.fix with j0|⟨j0,f5,g6⟩
       ·rcases step53 w (-646) with q7|q7
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j6|j6
         ·linarith only[w1,t7,t8,t9,h.q.hK,m1,m0,ut,cm,lf,q5,q1,q6,q2,j0,j6]
         ·linarith only[w1,t7,t9,m1,m0,ut,cm,hg,lf,q5,q1,q6,q2,j0,q7,j6]
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j6|j6
         ·exfalso;linarith only[t7,t8,t9,h.q.hK,q2,q7,j6]
         ·linarith only[w1,t7,t9,h.q.hK,m1,m0,ut,cm,hg,q5,q1,q6,q2,q8,j0,j6]
       ·linarith only[w1,t9,h.q.hK,m1,m0,t4,av,uk,cm,hg,ie,q5,q1,q6,q8,f5,g6]
     ·rcases h.bucket hg with q8|⟨q8,j3⟩|⟨q8,j3⟩|⟨q8,j3⟩
      ·linarith only[h.q.hc,w1,t9,h.q.hK,h.b0,m1,m0,t2,t4,av,uk,ie,lf,q5,q6,q2,q8]
      ·linarith only[w1,t7,t9,h.q.hK,h.b0,m1,m0,t2,t4,av,uk,lf,q5,q1,q6,q8,j3]
      ·linarith only[w1,t7,t9,h.q.hK,h.b0,m1,m0,t2,t4,av,uk,lf,q5,q1,q6,q8,j3]
      ·linarith only[w1,t7,w3,t9,m1,m0,t2,t4,un,av,uk,lf,q5,q1,q6,q8,j3]
    ·linarith only[w1,t7,t9,m1,m3,m0,t5,t2,ut,uv,cm,hg,q5,q1,q0,f1]
   ·rcases compatibleFar67x0 (costs53 mix hp) q3 (by decide) with ⟨q0,q6⟩|⟨q0,q6,f1⟩
    ·linarith only[w1,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,cm,hg,q3,q5,q1,q6]
    ·linarith only[w1,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,cm,hg,q3,q5,q1,f1]
  ·rcases h.far1 hg more q3 with q1|q1
   ·obtain ⟨q0,q6,f1⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
    rcases hf with q2|q2
    ·linarith only[w1,t7,t9,m1,m3,m0,t5,t2,ut,uv,cm,hg,q3,q5,f1,q2]
    ·linarith only[w1,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,cm,hg,q3,q5,f1,q2]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q2|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
     ·exfalso;linarith only[q1,q2]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t7,t9,m1,m3,m0,t5,t2,ut,uv,q3,q5,q1,q0,j1,j5]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t7,t9,m1,m3,m0,t5,t2,ut,uv,q3,q5,q0,q2,j1,j5]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t7,t9,m1,m3,m0,t5,t2,ut,uv,q3,q5,q0,q2,j1,j5]
    ·rcases h.bucket hg with q2|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
     ·exfalso;linarith only[q1,q2]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,q3,q5,q1,q0,j1,j5]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,q3,q5,q0,q2,j1,j5]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,q3,q5,q0,q2,j1,j5]
  ·rcases id hp with q1|⟨q1,q4⟩|q1
   ·exfalso;linarith only[q3,q1]
   ·rcases compatibleFar67x2 (costs53 mix hp) q3 (by decide) with ⟨q0,q6,f1⟩|⟨q0,q6⟩
    ·linarith only[w3,m1,m3,m0,t5,ut,uv,cm,hg,ie,gr,her,q3,f7,q4,f1]
    ·exfalso;linarith only[q1,q0]
   ·rcases compatibleFar67x2 (costs53 mix hp) q3 (by decide) with ⟨q0,q6,f1⟩|⟨q0,q6⟩
    ·exfalso;linarith only[q1,q0]
    ·linarith only[w1,t9,h.b0,m1,m0,t4,ut,uv,av,cm,ie,gr,her,hw,f7,q1,q6]
  ·obtain ⟨q1,q4⟩:=compatibleFar67x3 (costs53 mix hp) q3 (by decide)
   linarith only[w1,t9,h.b0,m1,m0,t4,ut,uv,av,cm,ie,gr,her,hw,q3,f7,q4]
  ·obtain ⟨q1,q4⟩:=compatibleFar67x4 (costs53 mix hp) q3 (by decide)
   linarith only[w1,t9,h.b0,m1,m0,t4,ut,uv,av,cm,ie,gr,her,hw,q3,q5,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t5:=h.pay.pos;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w3:=h.q.hi;have w6:=h.q.ha;have m0:=h.cz;have m1:=h.bi;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q9|q9
  ·specialize eqn2 q9
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn q9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j1⟩:=eqn2
      linarith only[w0,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,hg,hs,hL,wax1,q1,q2,j1]
     ·obtain ⟨q2,j1⟩:=eqn2
      linarith only[w0,t7,w3,t9,m1,m3,m0,t5,ut,uv,hg,hs,hL,wax0,wax1,q0,j1]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3⟩:=eqn2
       linarith only[w0,t7,w3,t9,m1,m3,m0,t5,ut,uv,hg,hs,hL,wax1,q1,q8,j3]
      ·obtain ⟨q8,j3⟩:=eqn2
       linarith only[w0,t7,w3,t9,m1,m3,m0,t5,ut,uv,hg,hs,hL,wax1,q1,q8,j3]
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
      ·obtain ⟨q8,j3⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j1,j7,j8⟩:=eqn2
      linarith only[w0,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,hg,hs,wax1,wax3,q1,q2,j8]
     ·obtain ⟨q2,j1,j7,j8⟩:=eqn2
      linarith only[w0,t7,w3,t9,m1,m3,m0,t5,ut,uv,hg,hs,wax0,wax1,wax3,q0,j8]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       linarith only[w0,t7,w3,t9,m1,m3,m0,t5,ut,uv,hg,hs,wax1,wax3,q1,q8,j4]
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       linarith only[w0,t7,w3,t9,m1,m3,m0,t5,ut,uv,hg,hs,wax1,wax3,q1,q8,j4]
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j1,j7,j8⟩:=eqn2
      linarith only[w0,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,hg,hs,wax1,wax3,q1,q2,j8]
     ·obtain ⟨q2,j1,j7,j8⟩:=eqn2
      linarith only[w0,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,hg,hs,wax1,wax3,q1,q2,j8]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       linarith only[w0,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,hg,hs,wax0,wax1,wax3,q2,j4]
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       linarith only[w0,t7,w3,t9,m1,m3,m0,t5,ut,uv,hs,q9,wax1,wax3,q1,q0,j4]
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j1,j7⟩:=eqn2
      linarith only[w0,w3,h.q.hs,m1,m0,t5,t2,av,uk,ur,ue,hs,rv,lmu2,q9,wax2,q1,j7]
     ·obtain ⟨q2,j1,j7⟩:=eqn2
      linarith only[w0,w3,h.q.hs,m1,m0,t5,t2,av,uk,ur,ue,hs,rv,lmu2,q9,wax2,q1,j7]
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j1,j7⟩:=eqn2
      linarith only[w0,w3,h.q.hs,m1,m0,t5,t2,av,uk,ur,ue,hs,rv,lmu,q9,wax2,q0,j7]
     ·obtain ⟨q2,j1,j7⟩:=eqn2
      linarith only[w0,w3,m1,m0,t5,t2,ut,uk,ur,ue,hs,rv,q9,wax0,wax2,j7]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith only[t7,w3,t8,w6,m1,m3,m0,t5,t2,av,cm,hs,hL,lmu2,q9,y2,y,q1,q0]
    ·linarith only[w3,h.q.hr,m1,m3,m0,t5,t2,un,av,ue,cm,hs,rv,lmu2,q9,y2,y,q1,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
    ·rcases nu with q2|q2
     ·linarith only[t7,w3,t8,w6,m1,m3,m0,t5,t2,av,cm,hs,lmu2,lmu,q9,y2,y,q1,q2]
     ·linarith only[t7,w3,t9,m1,m3,m0,t5,ut,uv,cm,hs,lmu2,q9,y2,y,q1,q0,q2]
    ·rcases nu with q2|q2
     ·linarith only[w3,t8,w6,m1,m3,m0,t5,t2,av,uk,ue,cm,hs,lmu,q9,y2,y,q6,q2]
     ·linarith only[w3,m1,m3,m0,t5,t2,ut,ur,ue,cm,hs,rv,q9,y2,y,q0,q6,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t5:=h.pay.pos;have t6:=h.q.he.1;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have w6:=h.q.ha;have m0:=h.cz;have m1:=h.bi;have m2:=h.b0;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q9|⟨q9,f3⟩|⟨q9,f3⟩|⟨q9,f3⟩
  ·have extra:=mainY q9
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one q9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t8,t9,w6,m2,m3,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t8,t9,w6,m2,m3,hg,hw,high.eq,wax0]
   ·obtain ⟨q1,q4,j2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    linarith only[w0,t8,m2,m3,m0,t5,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,j2]
   ·obtain ⟨q1,q4⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 w (70) with q0|q0
    ·linarith only[w0,w1,t7,w3,m1,m3,m0,t5,t2,un,av,hg,la,high.eq,wax1,q4,q0]
    ·linarith only[w0,w1,t7,t8,w6,m2,m3,m0,t5,t2,av,high.eq,q9,wax0,wax1,q4,q0]
   ·obtain ⟨q1,q4,j2,f0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith only[w0,t6,w3,t8,m2,m3,m0,t5,ut,av,hg,la,high.eq,wax0,wax1,wax3,f0]
   ·obtain ⟨q1,q4,j2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q2|q2
     ·exfalso;linarith only[t8,t9,w6,m2,m3,hg,high.eq,wax0,q2]
     ·linarith only[w0,w1,t8,w6,m2,m0,t5,ut,av,hg,la,high.eq,wax0,wax2,j2,q0,q2]
    ·linarith only[w0,w1,t6,w3,m1,m3,m0,t5,ut,av,ie,high.eq,q9,wax0,wax2,j2,q0]
   ·obtain ⟨q1,q4,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,f1,f2⟩|⟨q0,q6,f1,f2⟩|⟨q0,q6,f1,f2,g1⟩|⟨q0,q6,f1,f2,g1⟩
    ·rcases h.cash67 with q2|⟨q2,j1⟩
     ·exfalso;linarith only[q0,q2]
     ·linarith only[w0,w3,m1,m0,t4,uv,av,ie,lm,high.eq,high.w2,q9,wax0,wax1,wax2,j2,j1]
    ·rcases splitGap53 h.q.hp (by decide) (20) with q2|q2
     ·exfalso;linarith only[t7,t8,t9,w6,hg,lm,q2]
     ·rcases step53 r (42) with q8|q8
      ·exfalso;linarith only[w6,hg,high.eq,q6,q2,q8]
      ·rcases h.vCases with j0|⟨j0,f5,g6,y4,y5,y9⟩
       ·rcases step53 e (0) with q7|q7
        ·rcases splitGap53 h.q.hp (by decide) (21) with j6|j6
         ·exfalso;linarith only[q8,q7,j6]
         ·linarith only[w0,t6,w3,m1,m0,ut,high.eq,q9,wax0,wax1,wax2,j2,q0,q6,f2,j0,j6]
        ·rcases step53 p (158) with j6|j6
         ·linarith only[w0,t7,t8,t9,m1,m0,ut,high.eq,q9,wax0,wax1,wax2,j2,q0,q6,f2,j6]
         ·rcases step53 k (53) with j9|j9
          ·linarith only[w0,m1,m0,ut,high.eq,q9,wax0,wax1,wax2,j2,q0,f1,q8,j0,q7,j6,j9]
          ·linarith only[w0,w3,m1,m0,ut,high.eq,q9,wax1,wax2,j2,q0,f1,f2,q8,j0,q7,j9]
       ·linarith only[w0,t7,t9,m1,m0,t2,high.eq,high.w2,q9,wax0,wax1,wax2,j2,f2,j0,f5,y9]
    ·rcases h.vCases with q2|⟨q2,j1,j7,j8,f9,o0⟩
     ·rcases step53 b (0) with q8|q8
      ·rcases step53 i (0) with j0|j0
       ·rcases step53 k (53) with q7|q7
        ·exfalso;linarith only[lm,high.eq,q9,wax0,q6,q2,j0,q7]
        ·linarith only[w0,t7,w3,w6,m0,ut,high.eq,q9,wax0,wax1,wax2,j2,q0,f2,q2,q8,q7]
       ·exfalso;linarith only[t7,q6,q2,j0]
      ·exfalso;linarith only[t7,m1,q6,q2,q8]
     ·exfalso;linarith only[t7,w3,high.w2,f1,q2,j1]
    ·linarith only[w0,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,wax0,wax1,wax2,j2,q0,q6,f2]
    ·linarith only[w0,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,wax0,wax1,wax2,j2,q0,q6,f2]
   ·rcases se q9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f6⟩|⟨q1,q4,j2,f0,f6⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q2,j1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[w0,w1,w3,m1,m0,t4,uv,av,ie,lm,high.eq,high.w2,q9,wax0,y7,q6,j1]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t8,t9,m1,m0,ut,lm,high.eq,high.w2,q9,wax0,y7,q1,q4,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t7,m1,m0,ut,ie,lm,high.eq,high.w2,high.w5,q9,wax0,y7,q1,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,wax0,y7,q1,q4,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,wax0,y7,q1,q4,f0,q6]
    ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f6⟩|⟨q1,q4,j2,f0,f6⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q2,j1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[w0,w1,w3,m1,m0,t4,uv,av,ie,lm,high.eq,high.w2,q9,wax1,ge8,q6,j1]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t8,t9,m1,m0,ut,high.eq,high.w2,q9,wax1,ge8,q1,q4,j2,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t7,m1,m0,ut,ie,lm,high.eq,high.w2,high.w5,q9,wax1,ge8,q1,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,wax1,ge8,q1,q4,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,wax1,ge8,q1,q4,f0,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q9 with q1|⟨q1,q4⟩|q1
   ·linarith only[w1,t6,w3,t8,m2,m3,m0,t5,ut,av,la,high.eq,q9,f3,y,y2,q1]
   ·linarith only[t6,w3,t8,m2,m3,m0,t5,ut,av,la,high.eq,q9,f3,y,y2,q1,q4]
   ·rcases h.vCases with q0|⟨q0,q6,f1,f2,g1,t1⟩
    ·rcases h.mains60 high with ⟨q2,j1⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8,f9⟩|⟨q2,j1,j7,j8,f9⟩
     ·rcases h.cash67 with q8|⟨q8,j3⟩
      ·exfalso;linarith only[q2,q8]
      ·linarith only[w1,t6,m1,m0,t4,av,ie,lm,high.eq,high.w2,q9,f3,y,y2,q1,q0,j3]
     ·linarith only[w1,t7,t8,t9,m1,m0,ut,high.eq,high.w2,q9,f3,y,y2,q1,q2,j1,j8]
     ·linarith only[w1,t7,w6,m1,m0,ut,lm,high.eq,q9,f3,y,y2,q1,q0,q2,j1,j8]
     ·linarith only[w1,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,f3,y,y2,q1,q2,j1,j8]
     ·linarith only[w1,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,f3,y,y2,q1,q2,j1,j8]
    ·rcases h.mains60 high with ⟨q2,j1⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8,f9⟩|⟨q2,j1,j7,j8,f9⟩
     ·exfalso;linarith only[g1,q2]
     ·linarith only[w1,t7,t9,m1,m0,t2,high.eq,high.w2,q9,f3,y,y2,q1,q0,q6,t1,j8]
     ·exfalso;linarith only[t7,w3,high.w2,q0,q6,j7]
     ·exfalso;linarith only[ie,high.w2,q0,q6,j1]
     ·exfalso;linarith only[ie,high.w2,q0,q6,j1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q9 with q1|⟨q1,q4,j2⟩|q1
   ·linarith only[w1,t6,w3,t8,m2,m3,m0,t5,ut,av,la,high.eq,q9,f3,y,y2,q1]
   ·linarith only[t6,w3,m1,m3,m0,t5,t2,av,lm,la,high.w2,q9,f3,y,y2,q1,q4]
   ·linarith only[w1,t8,t9,m1,m0,t4,ut,av,ie,lm,high.eq,high.w2,q9,f3,y,y2,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[w1,t6,w3,m1,m3,m0,t5,t2,un,av,lm,high.eq,high.w2,q9,f3,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost700x130q3:MixRules62 .psi 64 ⟨1590495906,1139752228,-1594252406,338254307,962192043,-1300430350,-245641305,0,27642504,5000,29088953,63060361,-510404977,100,49213526,0,1872617⟩ 49450554:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t5:=h.pay.pos;have t6:=h.q.he.1;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have w4:=h.q.hr;have w9:=h.limit;have m0:=h.cz;have m1:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,f7,g5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·rcases compatibleZero67x0 (mix) q3 (by decide) with ⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f6⟩
   ·linarith only[w0,w3,m1,m0,t5,t2,un,ue,ezr,erz,kwz,q3,q5,g5,f0]
   ·linarith only[w0,w3,m1,t5,t2,un,ue,ezr,erz,kwz,q3,q5,g5,f0,f6]
  ·rcases compatibleZero67x1 (mix) q3 (by decide) with ⟨q1,q4⟩|⟨q1,q4,j2⟩
   ·rcases h.fix with q0|⟨q0,q6,f1⟩
    ·rcases h.noGPay with q2|⟨q2,j1⟩|q2
     ·linarith only[w0,w1,t6,t8,t9,m1,m0,t5,ut,erz,az,q3,q5,q4,q0,q2]
     ·exfalso;linarith only[q0,q2]
     ·rcases h.zeros60 with ⟨q8,j3⟩|⟨q8,j3⟩|⟨q8,j3,j5,j4⟩|⟨q8,j3,j5,j4⟩|⟨q8,j3,j5,j4⟩|⟨q8,j3,j5,j4⟩|⟨q8,j3,j5,j4⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[w0,w1,t7,t8,m1,m0,w9,t2,un,ez,ezr,q3,q5,q4,q2,j3]
      ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f5⟩|j0|j0|j0
       ·exfalso;linarith only[q0,j0]
       ·exfalso;linarith only[j3,j0]
       ·linarith only[w0,w1,t8,w4,m1,m0,ut,ez,erz,q3,q5,q4,q0,j5,j4,j0]
       ·linarith only[w0,w1,t6,t8,w4,m1,m0,w9,ut,ez,erz,q3,q5,q4,q0,j0]
       ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,f5]
       ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,ut,erz,q3,q5,q4,q0,j5,j0]
       ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,j0]
       ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,j0]
      ·rcases h.zero66 with j0|j0|j0|j0
       ·exfalso;linarith only[q0,j0]
       ·exfalso;linarith only[j3,j0]
       ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
        ·exfalso;linarith only[q0,q7]
        ·exfalso;linarith only[j3,q7]
        ·linarith only[w0,w1,w3,w4,m1,m0,t2,un,ezr,erz,q3,q5,q4,j4,j0,q7]
        ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,q7]
        ·linarith only[w0,w1,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,j0,q7,f4]
        ·linarith only[w0,w1,t8,t9,w4,m1,m0,ut,erz,q3,q5,q4,q0,j4,j0,q7]
        ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,q7]
        ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,q7]
       ·linarith only[w0,w1,t7,w3,t8,m1,m0,t2,un,ezr,erz,q3,q5,q4,j4,j0]
      ·linarith only[w0,w1,t8,t9,w4,m1,m0,ut,ez,erz,q3,q5,q4,q0,j5,j4]
      ·rcases h.neg hz with j0|⟨j0,f5⟩
       ·rcases h.vCases with q7|⟨q7,f4,y3,y6,y8,g9⟩
        ·rcases h.alignedZero73 q8 j3 with ⟨j6,alignedPay⟩|⟨⟨j6,g4⟩,alignedPay⟩|⟨j6,alignedPay⟩|⟨j6,alignedPay⟩|⟨j6,alignedPay⟩
         ·rcases alignedPay with j9|j9
          ·linarith only[w0,w1,t6,t8,w4,m1,m0,ut,erz,q3,q5,q4,q0,j4,j6,j9]
          ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,j9]
         ·rcases alignedPay with j9|⟨j9,g8⟩
          ·linarith only[w0,w1,w4,m1,m0,re,ut,erz,q3,q5,q4,q0,q7,j6,g4,j9]
          ·linarith only[w0,w1,w4,m1,m0,w9,ut,ez,erz,q3,q5,q4,q0,q7,j9,g8]
         ·linarith only[w0,w1,w4,m1,m0,ut,ez,erz,hz.hw,q3,q5,q4,q0,j4,q7,j6]
         ·rcases alignedPay with j9|j9
          ·linarith only[w0,w1,w4,m1,m0,re,ut,erz,q3,q5,q4,q0,j4,q7,j6,j9]
          ·linarith only[w0,w1,w4,m1,m0,w9,ut,ez,erz,hz.hw,q3,q5,q4,q0,q7,j9]
         ·rcases alignedPay with j9|j9
          ·linarith only[w0,w1,w4,m1,m0,re,ut,erz,q3,q5,q4,q0,j4,q7,j6,j9]
          ·linarith only[w0,w1,w4,m1,m0,w9,ut,ez,erz,hz.hw,q3,q5,q4,q0,q7,j9]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
         linarith only[w0,w1,w3,m1,m0,t2,q5,q1,q4,j4,j0,q7,f4,g9,ve,vr]
       ·rcases h.zero67 with q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
        ·exfalso;linarith only[q0,q7]
        ·exfalso;linarith only[j3,q7]
        ·linarith only[w0,w1,t6,w3,w4,m1,m0,w9,t2,un,ezr,q3,q5,q4,j0,q7]
        ·linarith only[w0,w1,w3,t8,w4,m1,m0,w9,t2,un,ezr,q3,q5,q4,j0,f4]
        ·linarith only[w0,w1,t6,w3,w4,m1,m0,t2,un,av,ezr,q3,q5,q4,j0,q7]
        ·linarith only[w0,w1,w3,t8,w4,m1,m0,w9,t2,un,ezr,q3,q5,q4,j0,q7]
        ·linarith only[w0,w1,t6,w4,m1,m0,w9,t2,un,ue,ezr,q3,q5,q4,j0,q7]
      ·rcases h.alignedZero73 q8 j3 with ⟨j0,alignedPay⟩|⟨⟨j0,f5⟩,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[w0,w1,t6,w4,m1,m0,ut,ezr,erz,q3,q5,q4,q0,j4,j0,q7]
        ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,q7]
       ·rcases alignedPay with q7|⟨q7,f4⟩
        ·linarith only[w0,w1,w4,m1,m0,re,ut,ezr,erz,q3,q5,q4,q0,j4,f5,q7]
        ·linarith only[w0,w1,t8,t9,w4,m1,m0,w9,ut,erz,hz.hw,q3,q5,q4,q0,f4]
       ·linarith only[w0,w1,t8,t9,w4,m1,m0,ut,erz,hz.hw,q3,q5,q4,q0,j4,j0]
       ·rcases alignedPay with q7|q7
        ·linarith only[w0,w1,w4,m1,m0,t2,re,ut,ezr,erz,q3,q5,q4,j4,j0,q7]
        ·linarith only[w0,w1,t8,t9,w4,m1,m0,w9,ut,erz,hz.hw,q3,q5,q4,q0,q7]
       ·rcases alignedPay with q7|q7
        ·linarith only[w0,w1,w4,m1,m0,re,ut,ezr,erz,q3,q5,q4,q0,j4,j0,q7]
        ·linarith only[w0,w1,t6,t8,w4,m1,m0,w9,ut,ez,erz,q3,q5,q4,q0,q7]
    ·rcases h.cash67 with q2|⟨q2,j1⟩
     ·exfalso;linarith only[q0,q2]
     ·linarith only[w0,w1,t6,t8,t9,w4,h.q.ha,m1,m0,t4,ezr,erz,q3,q5,q4,j1]
   ·linarith only[w0,w1,t6,t8,t9,w4,h.q.ha,m1,t4,rb,ezr,erz,q3,q5,q4,j2]
  ·rcases h.fix with q1|⟨q1,q4,j2⟩
   ·obtain ⟨q0,q6⟩:=compatibleZero67x2 (mix) q3 (by decide)
    rcases h.zeros60 with ⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8⟩
    ·exfalso;linarith only[q1,q2]
    ·linarith only[w0,w1,t8,t9,m1,m0,w9,ut,rb,ez,ezr,q3,q5,q1,q6,j1]
    ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q1,q6,j8]
    ·linarith only[w0,w1,t7,t8,m1,m0,w9,t2,un,ez,ezr,erz,q3,q5,q6,j8]
    ·linarith only[w0,w1,t8,t9,w4,m1,m0,ut,ez,erz,q3,q5,q1,q6,j7,j8]
    ·linarith only[w0,w1,t7,w3,m1,m0,w9,t2,ut,rb,ez,ezr,q3,q5,q6,j8]
    ·linarith only[w0,w1,t7,w3,m1,m0,w9,t2,un,ez,ezr,erz,q3,q5,q6,j8]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·exfalso;linarith only[q1,q0]
    ·obtain ⟨q2,j1⟩:=compatibleZero67x2 (mix) q3 (by decide)
     linarith only[w0,w1,t6,t8,t9,w4,h.q.ha,m1,m0,t4,ezr,erz,q3,q5,q6,j1]
  ·rcases h.noGPay with q1|⟨q1,q4⟩|q1
   ·exfalso;linarith only[t6,t8,t9,h.b0,h.so,az,hz.hw,q3,q1]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·exfalso;linarith only[q1,q0]
    ·obtain ⟨q2,j1⟩:=compatibleZero67x3 (mix) q3 (by decide)
     linarith only[w0,w1,t8,w4,m1,m0,t4,ez,ezr,erz,az,hz.hw,q3,q5,q6,j1]
   ·obtain ⟨q0,q6⟩:=compatibleZero67x3 (mix) q3 (by decide)
    linarith only[w0,w1,t6,t8,m1,m0,t2,ut,av,ez,ezr,erz,q3,q5,q1,q6]
  ·rcases compatibleZero67x4 (mix) q3 (by decide) with ⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩
   ·linarith only[w0,w1,w3,m1,m0,t5,ut,uv,uk,ez,kz,kwz,q3,q5,j2]
   ·linarith only[w0,w1,w3,m1,t5,ut,uv,uk,ez,kz,kwz,q3,q5,q4,j2]
   ·linarith only[w0,w1,w3,m1,m0,t5,ut,uv,uk,ez,kz,kwz,q5,q1,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t5:=h.pay.pos;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w1:=h.q.hL;have w3:=h.q.hi;have w6:=h.q.ha;have m0:=h.cz;have m1:=h.bi;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,f7⟩|⟨q3,q5,f7⟩|⟨q3,q5⟩
  ·rcases hf with q1|q1
   ·rcases compatibleFar67x0 (costs53 mix hp) q3 (by decide) with ⟨q0,q6⟩|⟨q0,q6,f1⟩
    ·linarith only[w1,t7,w3,m1,m3,m0,t5,t2,uv,uk,cm,hg,ie,q5,q1,q6]
    ·linarith only[w1,t7,w3,t9,m1,m3,m0,t5,ut,uv,cm,hg,q3,q5,q1,f1]
   ·rcases compatibleFar67x0 (costs53 mix hp) q3 (by decide) with ⟨q0,q6⟩|⟨q0,q6,f1⟩
    ·linarith only[w1,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,cm,hg,q3,q5,q1,q6]
    ·linarith only[w1,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,cm,hg,q3,q5,q1,f1]
  ·rcases h.far1 hg more q3 with q1|q1
   ·obtain ⟨q0,q6,f1⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
    rcases hf with q2|q2
    ·linarith only[w1,t7,w3,t9,m1,m3,m0,t5,ut,uv,cm,hg,q3,q5,f1,q2]
    ·linarith only[w1,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,cm,hg,q3,q5,f1,q2]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q2|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
     ·exfalso;linarith only[q1,q2]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t7,w3,t9,m1,m3,m0,t5,ut,uv,q3,q5,q1,q0,j1,j5]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t7,w3,t9,m1,m3,m0,t5,ut,uv,q3,q5,q0,q2,j1,j5]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t7,w3,t9,m1,m3,m0,t5,ut,uv,q3,q5,q0,q2,j1,j5]
    ·rcases h.bucket hg with q2|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
     ·exfalso;linarith only[q1,q2]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,q3,q5,q1,q0,j1,j5]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,q3,q5,q0,q2,j1,j5]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,q3,q5,q0,q2,j1,j5]
  ·rcases id hp with q1|⟨q1,q4⟩|q1
   ·exfalso;linarith only[q3,q1]
   ·rcases compatibleFar67x2 (costs53 mix hp) q3 (by decide) with ⟨q0,q6,f1⟩|⟨q0,q6⟩
    ·linarith only[t7,w3,t9,m1,m3,m0,t5,ut,uv,cm,gr,her,f7,q1,q4,f1]
    ·exfalso;linarith only[q1,q0]
   ·rcases compatibleFar67x2 (costs53 mix hp) q3 (by decide) with ⟨q0,q6,f1⟩|⟨q0,q6⟩
    ·exfalso;linarith only[q1,q0]
    ·linarith only[w1,t7,w3,t9,m1,m0,t4,ut,uv,av,cm,gr,her,hw,f7,q1,q6]
  ·obtain ⟨q1,q4⟩:=compatibleFar67x3 (costs53 mix hp) q3 (by decide)
   linarith only[w1,t7,w3,t9,m1,m0,t4,ut,uv,av,cm,gr,her,hw,q3,f7,q4]
  ·obtain ⟨q1,q4⟩:=compatibleFar67x4 (costs53 mix hp) q3 (by decide)
   linarith only[w1,t7,w3,t9,m1,m0,t4,ut,uv,av,cm,gr,her,hw,q3,q5,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t5:=h.pay.pos;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w3:=h.q.hi;have w6:=h.q.ha;have m0:=h.cz;have m1:=h.bi;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q9|q9
  ·specialize eqn2 q9
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn q9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j1⟩:=eqn2
      linarith only[w0,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,hg,hs,hL,wax1,q1,q2,j1]
     ·obtain ⟨q2,j1⟩:=eqn2
      linarith only[w0,t7,m1,m3,m0,t5,t2,ut,uv,hg,ie,hs,hL,wax0,wax1,q0,j1]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3⟩:=eqn2
       linarith only[w0,t7,m1,m3,m0,t5,t2,ut,uv,hg,ie,hs,hL,wax1,q1,q8,j3]
      ·obtain ⟨q8,j3⟩:=eqn2
       linarith only[w0,t7,m1,m3,m0,t5,t2,ut,uv,hg,ie,hs,hL,wax1,q1,q8,j3]
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
      ·obtain ⟨q8,j3⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j1,j7,j8⟩:=eqn2
      linarith only[w0,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,hg,hs,wax1,wax3,q1,q2,j8]
     ·obtain ⟨q2,j1,j7,j8⟩:=eqn2
      linarith only[w0,t7,m1,m3,m0,t5,t2,ut,uv,hg,ie,hs,wax0,wax1,wax3,q0,j8]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       linarith only[w0,t7,m1,m3,m0,t5,t2,ut,uv,hg,ie,hs,wax1,wax3,q1,q8,j4]
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       linarith only[w0,t7,m1,m3,m0,t5,t2,ut,uv,hg,ie,hs,wax1,wax3,q1,q8,j4]
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j1,j7,j8⟩:=eqn2
      linarith only[w0,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,hg,hs,wax1,wax3,q1,q2,j8]
     ·obtain ⟨q2,j1,j7,j8⟩:=eqn2
      linarith only[w0,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,hg,hs,wax1,wax3,q1,q2,j8]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       linarith only[w0,t7,w3,t8,w6,m1,m3,m0,t5,t2,av,hg,hs,wax0,wax1,wax3,q2,j4]
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       linarith only[w0,t7,m1,m3,m0,t5,t2,ut,uv,ie,hs,q9,wax1,wax3,q1,q0,j4]
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j1,j7⟩:=eqn2
      linarith only[w0,t7,w3,m1,m3,m0,t5,t2,un,av,ue,hs,rv,lmu2,q9,wax2,q1,j7]
     ·obtain ⟨q2,j1,j7⟩:=eqn2
      linarith only[w0,t7,w3,m1,m3,m0,t5,t2,un,av,ue,hs,rv,lmu2,q9,wax2,q1,j7]
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j1,j7⟩:=eqn2
      linarith only[w0,t7,w3,m1,m3,m0,t5,t2,un,av,ue,hs,rv,lmu,q9,wax2,q0,j7]
     ·obtain ⟨q2,j1,j7⟩:=eqn2
      rcases h.vCases with q8|⟨q8,j3,j5,j4,o1,y0⟩
      ·rcases step53 w (0) with j0|j0
       ·linarith only[w0,w3,m1,m0,t5,t2,re,uk,ue,hk,q9,wax0,wax2,j7,q8,j0]
       ·rcases h.uCases with q7|⟨q7,f4,y3,y6,y8⟩
        ·rcases step53 i (0) with j6|j6
         ·linarith only[w0,t7,t8,m1,m3,m0,t5,t2,hs,q9,wax0,wax2,j7,j0,q7,j6]
         ·linarith only[w0,t7,m1,m3,m0,t5,t2,re,hk,q9,wax0,wax2,j7,q8,q7,j6]
        ·rcases h.cash67 with j6|⟨j6,g4⟩
         ·exfalso;linarith only[f4,j6]
         ·linarith only[w0,t7,t9,m1,m0,t5,uk,ur,hk,q9,wax0,wax2,j7,q8,q7,y3,g4]
      ·have vr:=hv q8
       rcases nearDiv53 nuq2 with j0|⟨j0,f5⟩
       ·linarith only[w0,t7,t9,m1,m3,m0,t5,t2,hs,q9,wax0,wax2,q1,j7,q8,y0,j0]
       ·rcases splitGap53 h.q.hp (by decide) (0) with q7|q7
        ·exfalso;linarith only[t7,vr,q7]
        ·linarith only[w0,t7,w3,m1,m3,m0,t5,t2,hs,q9,wax0,wax2,j7,q8,y0,q7]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith only[t7,w3,t8,w6,m1,m3,m0,t5,t2,av,cm,hs,hL,lmu2,q9,y2,y,q1,q0]
    ·linarith only[t7,w3,t8,w6,m1,m3,m0,t5,t2,av,cm,hs,lmu2,lmu,q9,y2,y,q1,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
    ·rcases nu with q2|q2
     ·linarith only[t7,w3,t9,m1,m3,m0,t5,t2,ut,av,cm,hs,lmu,q9,y2,y,q1,q0,q2]
     ·linarith only[t7,t9,m1,m3,m0,t5,t2,ut,uv,cm,hs,lmu2,q9,y2,y,q1,q0,q2]
    ·rcases nu with q2|q2
     ·linarith only[t7,w3,m1,m3,m0,t5,t2,un,av,ue,cm,hs,rv,lmu,q9,y2,y,q6,q2]
     ·linarith only[t7,w3,m1,m3,m0,t5,ut,uv,ue,cm,hs,rv,q9,y2,y,q0,q6,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t5:=h.pay.pos;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have w6:=h.q.ha;have m0:=h.cz;have m1:=h.bi;have m2:=h.b0;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q9|⟨q9,f3⟩|⟨q9,f3⟩|⟨q9,f3⟩
  ·have extra:=mainY q9
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one q9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t8,t9,w6,m2,m3,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t8,t9,w6,m2,m3,hg,hw,high.eq,wax0]
   ·obtain ⟨q1,q4,j2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    linarith only[w0,t7,t8,m2,m3,m0,t5,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2,j2]
   ·obtain ⟨q1,q4⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases h.uCases with q0|⟨q0,q6,f1,f2,g1⟩
    ·rcases splitGap53 h.q.hp (by decide) (28) with q2|q2
     ·linarith only[w0,w1,t7,w6,m2,m0,t5,t2,av,hg,la,high.eq,wax0,wax1,q4,q0,q2]
     ·linarith only[w0,w1,t7,w3,m2,m0,t5,t2,av,hg,la,high.eq,wax0,wax1,q4,q0,q2]
    ·linarith only[w0,w1,t7,w3,m1,m3,m0,t5,um,uv,hg,high.eq,wax0,wax1,q4,q6,f1]
   ·obtain ⟨q1,q4,j2,f0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith only[w0,t7,w3,t8,m2,m3,m0,t5,ut,av,hg,la,high.eq,wax0,wax1,wax3,f0]
   ·obtain ⟨q1,q4,j2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with q0|⟨q0,q6,f1,f2,g1⟩
    ·linarith only[w0,w1,t7,w3,w6,m2,m0,t5,t2,av,hg,la,high.eq,wax0,wax2,j2,q0]
    ·linarith only[w0,w1,t7,w3,m1,m3,m0,t5,um,uv,hg,high.eq,wax0,wax2,j2,q6,f1]
   ·obtain ⟨q1,q4,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,f1,f2⟩|⟨q0,q6,f1,f2⟩|⟨q0,q6,f1,f2,g1⟩|⟨q0,q6,f1,f2,g1⟩
    ·rcases h.cash67 with q2|⟨q2,j1⟩
     ·exfalso;linarith only[q0,q2]
     ·linarith only[w0,t7,t9,m1,m0,t4,uv,av,lm,high.eq,high.w2,q9,wax0,wax1,wax2,j2,j1]
    ·rcases splitGap53 h.q.hp (by decide) (20) with q2|q2
     ·exfalso;linarith only[t7,t8,t9,w6,hg,lm,q2]
     ·rcases h.vCases with q8|⟨q8,j3,j5,j4,o1,y0⟩
      ·rcases step53 p (158) with j0|j0
       ·linarith only[w0,t7,t8,t9,m1,m0,ut,high.eq,q9,wax0,wax1,wax2,j2,q0,q6,f2,j0]
       ·rcases step53 a (0) with q7|q7
        ·linarith only[w0,m1,m0,ut,ie,lm,high.eq,q9,wax0,wax1,wax2,j2,q0,f2,q2,q8,q7]
        ·linarith only[w0,t7,t9,m1,m0,ut,high.eq,q9,wax0,wax1,wax2,j2,q0,f1,q8,j0,q7]
      ·linarith only[w0,t7,t9,m1,m0,t2,high.eq,high.w2,q9,wax0,wax1,wax2,j2,f2,q8,j3,y0]
    ·rcases h.vCases with q2|⟨q2,j1,j7,j8,f9,o0⟩
     ·rcases step53 b (0) with q8|q8
      ·rcases step53 i (0) with j0|j0
       ·rcases step53 k (53) with q7|q7
        ·exfalso;linarith only[lm,high.eq,q9,wax0,q6,q2,j0,q7]
        ·linarith only[w0,t7,w3,w6,m0,ut,high.eq,q9,wax0,wax1,wax2,j2,q0,f2,q2,q8,q7]
       ·exfalso;linarith only[t7,q6,q2,j0]
      ·exfalso;linarith only[t7,m1,q6,q2,q8]
     ·exfalso;linarith only[t7,w3,high.w2,f1,q2,j1]
    ·linarith only[w0,t7,t8,m1,m0,ut,ie,lm,high.eq,q9,wax0,wax1,wax2,j2,q0,q6,f2]
    ·linarith only[w0,t7,t8,m1,m0,ut,ie,lm,high.eq,q9,wax0,wax1,wax2,j2,q0,q6,f2]
   ·rcases se q9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f6⟩|⟨q1,q4,j2,f0,f6⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q2,j1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[w0,w1,t7,t9,m1,m0,t4,uv,av,lm,high.eq,high.w2,q9,wax0,y7,q6,j1]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t7,t8,t9,m1,m0,ut,high.eq,high.w2,q9,wax0,y7,q1,j2,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t7,m1,m0,ut,ie,lm,high.eq,high.w2,high.w5,q9,wax0,y7,q1,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t7,t8,m1,m0,ut,ie,lm,high.eq,q9,wax0,y7,q1,q4,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t7,t8,m1,m0,ut,ie,lm,high.eq,q9,wax0,y7,q1,q4,f0,q6]
    ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f6⟩|⟨q1,q4,j2,f0,f6⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q2,j1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[w0,w1,t7,t9,m1,m0,t4,uv,av,lm,high.eq,high.w2,q9,wax1,ge8,q6,j1]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t7,t8,t9,m1,m0,ut,high.eq,high.w2,q9,wax1,ge8,q1,j2,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t7,t9,m1,m0,ut,lm,high.eq,high.w2,high.w5,q9,wax1,ge8,q1,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t7,t8,m1,m0,ut,ie,lm,high.eq,q9,wax1,ge8,q1,q4,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t8,t9,m1,m0,ut,ie,lm,high.eq,q9,wax1,ge8,q1,q4,f0,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with q1|⟨q1,q4,j2,f0,f6,o5⟩
   ·rcases hb2 q9 with q0|⟨q0,q6⟩|q0
    ·linarith only[w1,t7,w3,t8,m2,m3,m0,t5,ut,av,la,high.eq,q9,f3,y,y2,q0]
    ·linarith only[t7,w3,t8,m2,m3,m0,t5,ut,av,la,high.eq,q9,f3,y,y2,q0,q6]
    ·rcases h.mains60 high with ⟨q2,j1⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8,f9⟩|⟨q2,j1,j7,j8,f9⟩
     ·rcases h.cash67 with q8|⟨q8,j3⟩
      ·exfalso;linarith only[q2,q8]
      ·linarith only[w1,t7,w6,m1,m0,t5,t4,av,lm,high.eq,q9,f3,y,y2,q1,q0,j3]
     ·rcases step53 p (53) with q8|q8
      ·linarith only[w1,t8,t9,m1,m0,ut,high.eq,q9,f3,y,y2,q0,q2,j1,j7,j8,q8]
      ·linarith only[w1,t7,w6,m1,m0,ut,lm,high.w2,q9,f3,y,y2,q1,q0,q2,j7,q8]
     ·linarith only[w1,t7,w6,m1,m0,ut,lm,high.eq,q9,f3,y,y2,q1,q0,q2,j1,j8]
     ·linarith only[w1,t8,t9,m1,m0,ut,ie,lm,high.eq,q9,f3,y,y2,q0,q2,j1,j8]
     ·linarith only[w1,t8,t9,m1,m0,ut,ie,lm,high.eq,q9,f3,y,y2,q0,q2,j1,j8]
   ·rcases hb2 q9 with q0|⟨q0,q6⟩|q0
    ·linarith only[w1,t7,w3,m1,m3,m0,t5,t2,high.eq,q9,f3,y,y2,q1,q4,o5,q0]
    ·linarith only[t7,w3,m1,m3,m0,t5,t2,high.eq,q9,f3,y,y2,q1,q4,o5,q0,q6]
    ·rcases h.mains60 high with ⟨q2,j1⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8,f9⟩|⟨q2,j1,j7,j8,f9⟩
     ·exfalso;linarith only[f6,q2]
     ·linarith only[w1,t7,t9,m1,m0,t2,high.eq,high.w2,q9,f3,y,y2,q1,q4,o5,q0,j8]
     ·exfalso;linarith only[t7,w3,high.w2,q1,q4,j7]
     ·exfalso;linarith only[ie,high.w2,q1,q4,j1]
     ·exfalso;linarith only[ie,high.w2,q1,q4,j1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q9 with q1|⟨q1,q4,j2⟩|q1
   ·linarith only[w1,t7,w3,t8,m2,m3,m0,t5,ut,av,la,high.eq,q9,f3,y,y2,q1]
   ·linarith only[t7,w3,m2,m3,m0,t5,ut,av,lm,la,high.eq,q9,f3,y,y2,q1,q4]
   ·linarith only[w1,t7,t8,t9,m1,m0,t4,ut,av,lm,high.eq,high.w2,q9,f3,y,y2,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[w1,t7,w3,m1,m3,m0,t5,ut,av,lm,la,high.eq,high.w2,q9,f3,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost700x129q3:MixRules62 .psi 64 ⟨1600091663,1136551943,-1591224819,336504563,961450413,-1297938975,-258941968,0,45294185,1505229988,29043655,64509888,-514933251,100,49324293,0,7863430⟩ 41145201:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t5:=h.pay.pos;have t6:=h.q.he.1;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have w4:=h.q.hr;have w9:=h.limit;have m0:=h.cz;have m1:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q5,f7,g5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
  ·rcases compatibleZero67x0 (mix) q3 (by decide) with ⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f6⟩
   ·linarith only[w0,w3,m1,h.so,m0,t5,t2,un,ue,ezr,erz,q3,q5,g5,f0]
   ·linarith only[w0,w3,m1,h.so,t5,t2,un,ue,ezr,erz,q3,q5,g5,f0,f6]
  ·rcases compatibleZero67x1 (mix) q3 (by decide) with ⟨q1,q4⟩|⟨q1,q4,j2⟩
   ·rcases h.fix with q0|⟨q0,q6,f1⟩
    ·rcases h.noGPay with q2|⟨q2,j1⟩|q2
     ·linarith only[w0,w1,t6,t8,t9,m1,m0,t5,ut,erz,az,q3,q5,q4,q0,q2]
     ·exfalso;linarith only[q0,q2]
     ·rcases h.zeros60 with ⟨q8,j3⟩|⟨q8,j3⟩|⟨q8,j3,j5,j4⟩|⟨q8,j3,j5,j4⟩|⟨q8,j3,j5,j4⟩|⟨q8,j3,j5,j4⟩|⟨q8,j3,j5,j4⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[w0,w1,t7,t8,m1,m0,w9,t2,un,ez,ezr,q3,q5,q4,q2,j3]
      ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,f5⟩|j0|j0|j0
       ·exfalso;linarith only[q0,j0]
       ·exfalso;linarith only[j3,j0]
       ·linarith only[w0,w1,t8,w4,m1,m0,ut,ez,erz,q3,q5,q4,q0,j5,j4,j0]
       ·linarith only[w0,w1,t6,t8,w4,m1,m0,w9,ut,ez,erz,q3,q5,q4,q0,j0]
       ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,f5]
       ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,ut,erz,q3,q5,q4,q0,j5,j0]
       ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,j0]
       ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,j0]
      ·rcases h.zero66 with j0|j0|j0|j0
       ·exfalso;linarith only[q0,j0]
       ·exfalso;linarith only[j3,j0]
       ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
        ·exfalso;linarith only[q0,q7]
        ·exfalso;linarith only[j3,q7]
        ·linarith only[w0,w1,w3,w4,m1,m0,t2,un,ezr,erz,q3,q5,q4,j4,j0,q7]
        ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,q7]
        ·linarith only[w0,w1,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,j0,q7,f4]
        ·linarith only[w0,w1,t8,t9,w4,m1,m0,ut,erz,q3,q5,q4,q0,j4,j0,q7]
        ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,q7]
        ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,q7]
       ·linarith only[w0,w1,t7,w3,t8,m1,m0,t2,un,ezr,erz,q3,q5,q4,j4,j0]
      ·linarith only[w0,w1,t8,t9,w4,m1,m0,ut,ez,erz,q3,q5,q4,q0,j5,j4]
      ·rcases h.neg hz with j0|⟨j0,f5⟩
       ·rcases h.vCases with q7|⟨q7,f4,y3,y6,y8,g9⟩
        ·rcases h.alignedZero73 q8 j3 with ⟨j6,alignedPay⟩|⟨⟨j6,g4⟩,alignedPay⟩|⟨j6,alignedPay⟩|⟨j6,alignedPay⟩|⟨j6,alignedPay⟩
         ·rcases alignedPay with j9|j9
          ·linarith only[w0,w1,t6,t8,w4,m1,m0,ut,erz,q3,q5,q4,q0,j4,j6,j9]
          ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,j9]
         ·rcases alignedPay with j9|⟨j9,g8⟩
          ·linarith only[w0,w1,w4,m1,m0,re,ut,erz,q3,q5,q4,q0,q7,j6,g4,j9]
          ·linarith only[w0,w1,w4,m1,m0,w9,ut,ez,erz,q3,q5,q4,q0,q7,j9,g8]
         ·linarith only[w0,w1,w4,m1,m0,ut,ez,erz,hz.hw,q3,q5,q4,q0,j4,q7,j6]
         ·rcases alignedPay with j9|j9
          ·linarith only[w0,w1,w4,m1,m0,re,ut,erz,q3,q5,q4,q0,j4,q7,j6,j9]
          ·linarith only[w0,w1,w4,m1,m0,w9,ut,ez,erz,hz.hw,q3,q5,q4,q0,q7,j9]
         ·rcases alignedPay with j9|j9
          ·linarith only[w0,w1,w4,m1,m0,re,ut,erz,q3,q5,q4,q0,j4,q7,j6,j9]
          ·linarith only[w0,w1,w4,m1,m0,w9,ut,ez,erz,hz.hw,q3,q5,q4,q0,q7,j9]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
         linarith only[w0,w1,w3,m1,m0,t2,q5,q1,q4,j4,j0,q7,f4,g9,ve,vr]
       ·rcases h.zero67 with q7|q7|q7|⟨q7,f4⟩|q7|q7|q7
        ·exfalso;linarith only[q0,q7]
        ·exfalso;linarith only[j3,q7]
        ·linarith only[w0,w1,t6,w3,w4,m1,m0,w9,t2,un,ezr,q3,q5,q4,j0,q7]
        ·linarith only[w0,w1,w3,t8,w4,m1,m0,w9,t2,un,ezr,q3,q5,q4,j0,f4]
        ·linarith only[w0,w1,t6,w3,w4,m1,m0,t2,un,av,ezr,q3,q5,q4,j0,q7]
        ·linarith only[w0,w1,w3,t8,w4,m1,m0,w9,t2,un,ezr,q3,q5,q4,j0,q7]
        ·linarith only[w0,w1,t6,w4,m1,m0,w9,t2,un,ue,ezr,q3,q5,q4,j0,q7]
      ·rcases h.alignedZero73 q8 j3 with ⟨j0,alignedPay⟩|⟨⟨j0,f5⟩,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[w0,w1,t6,w4,m1,m0,ut,ezr,erz,q3,q5,q4,q0,j4,j0,q7]
        ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q4,q0,q7]
       ·rcases alignedPay with q7|⟨q7,f4⟩
        ·linarith only[w0,w1,w4,m1,m0,re,ut,ezr,erz,q3,q5,q4,q0,j4,f5,q7]
        ·linarith only[w0,w1,t8,t9,w4,m1,m0,w9,ut,erz,hz.hw,q3,q5,q4,q0,f4]
       ·linarith only[w0,w1,t8,t9,w4,m1,m0,ut,erz,hz.hw,q3,q5,q4,q0,j4,j0]
       ·rcases alignedPay with q7|q7
        ·linarith only[w0,w1,w4,m1,m0,t2,re,ut,ezr,erz,q3,q5,q4,j4,j0,q7]
        ·linarith only[w0,w1,t8,t9,w4,m1,m0,w9,ut,erz,hz.hw,q3,q5,q4,q0,q7]
       ·rcases alignedPay with q7|q7
        ·linarith only[w0,w1,w4,m1,m0,re,ut,ezr,erz,q3,q5,q4,q0,j4,j0,q7]
        ·linarith only[w0,w1,t6,t8,w4,m1,m0,w9,ut,ez,erz,q3,q5,q4,q0,q7]
    ·rcases h.cash67 with q2|⟨q2,j1⟩
     ·exfalso;linarith only[q0,q2]
     ·linarith only[w0,w1,t6,t8,t9,w4,h.q.ha,m1,m0,t4,ezr,erz,q3,q5,q4,j1]
   ·linarith only[w0,w1,t6,t8,w4,h.q.ha,m1,t4,rb,ez,ezr,erz,q3,q5,q4,j2]
  ·rcases h.fix with q1|⟨q1,q4,j2⟩
   ·obtain ⟨q0,q6⟩:=compatibleZero67x2 (mix) q3 (by decide)
    rcases h.zeros60 with ⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8⟩|⟨q2,j1,j7,j8⟩
    ·exfalso;linarith only[q1,q2]
    ·linarith only[w0,w1,t8,t9,m1,m0,w9,ut,rb,ez,ezr,q3,q5,q1,q6,j1]
    ·linarith only[w0,w1,t6,t8,t9,w4,m1,m0,w9,ut,erz,q3,q5,q1,q6,j8]
    ·linarith only[w0,w1,t7,t8,m1,m0,w9,t2,un,ez,ezr,erz,q3,q5,q6,j8]
    ·linarith only[w0,w1,t8,t9,w4,m1,m0,ut,ez,erz,q3,q5,q1,q6,j7,j8]
    ·linarith only[w0,w1,t7,w3,m1,m0,w9,t2,ut,rb,ez,ezr,q3,q5,q6,j8]
    ·linarith only[w0,w1,t7,w3,m1,m0,w9,t2,un,ez,ezr,erz,q3,q5,q6,j8]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·exfalso;linarith only[q1,q0]
    ·obtain ⟨q2,j1⟩:=compatibleZero67x2 (mix) q3 (by decide)
     linarith only[w0,w1,t6,t8,t9,w4,h.q.ha,m1,m0,t4,ezr,erz,q3,q5,q6,j1]
  ·rcases h.noGPay with q1|⟨q1,q4⟩|q1
   ·exfalso;linarith only[t6,t8,t9,h.b0,h.so,az,hz.hw,q3,q1]
   ·rcases h.cash67 with q0|⟨q0,q6⟩
    ·exfalso;linarith only[q1,q0]
    ·obtain ⟨q2,j1⟩:=compatibleZero67x3 (mix) q3 (by decide)
     linarith only[w0,w1,t8,w4,m1,m0,t4,ez,ezr,erz,az,hz.hw,q3,q5,q6,j1]
   ·obtain ⟨q0,q6⟩:=compatibleZero67x3 (mix) q3 (by decide)
    linarith only[w0,w1,t6,t8,m1,m0,t2,ut,av,ez,ezr,erz,q3,q5,q1,q6]
  ·rcases compatibleZero67x4 (mix) q3 (by decide) with ⟨q1,q4,j2⟩|⟨q1,q4,j2⟩|⟨q1,q4⟩
   ·linarith only[w0,w1,w3,m1,m0,t5,ut,uv,uk,ez,kz,kwz,q3,q5,j2]
   ·linarith only[w0,w1,w3,m1,t5,ut,uv,uk,ez,kz,kwz,q3,q5,q4,j2]
   ·linarith only[w0,w1,w3,m1,m0,t5,ut,uv,uk,ez,kz,kwz,q5,q1,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t5:=h.pay.pos;have t6:=h.q.he.1;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w1:=h.q.hL;have w3:=h.q.hi;have w6:=h.q.ha;have m0:=h.cz;have m1:=h.bi;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5,f7⟩|⟨q3,q5,f7⟩|⟨q3,q5⟩
  ·rcases hf with q1|q1
   ·rcases compatibleFar67x0 (costs53 mix hp) q3 (by decide) with ⟨q0,q6⟩|⟨q0,q6,f1⟩
    ·linarith only[w1,w3,t9,m1,m3,m0,t5,t2,uv,uk,cm,hg,ie,q5,q1,q6]
    ·linarith only[w1,h.q.he.2,w3,m1,m3,m0,t5,ut,uv,cm,hg,ie,q5,q1,q0,f1]
   ·rcases compatibleFar67x0 (costs53 mix hp) q3 (by decide) with ⟨q0,q6⟩|⟨q0,q6,f1⟩
    ·linarith only[w1,w3,t8,w6,m1,m3,m0,t5,t2,av,cm,hg,ie,q3,q5,q1,q6]
    ·linarith only[w1,t6,w3,t8,w6,m1,m3,m0,t5,t2,av,cm,hg,q3,q5,q1,f1]
  ·rcases h.far1 hg more q3 with q1|q1
   ·obtain ⟨q0,q6,f1⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
    rcases hf with q2|q2
    ·linarith only[w1,h.q.he.2,w3,m1,m3,m0,t5,ut,uv,cm,hg,ie,q3,q5,f1,q2]
    ·linarith only[w1,t6,w3,t8,w6,m1,m3,m0,t5,t2,av,cm,hg,q3,q5,f1,q2]
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q2|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
     ·exfalso;linarith only[q1,q2]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,w3,t9,m1,m3,m0,t5,ut,uv,ie,q3,q5,q1,q0,j1,j5]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,w3,t9,m1,m3,m0,t5,ut,uv,ie,q3,q5,q0,q2,j1,j5]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,h.q.he.2,w3,m1,m3,m0,t5,ut,uv,ie,q3,q5,q0,q2,j1,j5]
    ·rcases h.bucket hg with q2|⟨q2,j1⟩|⟨q2,j1⟩|⟨q2,j1⟩
     ·exfalso;linarith only[q1,q2]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t6,w3,t8,w6,m1,m3,m0,t5,t2,av,q3,q5,q1,q0,j1,j5]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t6,w3,t8,w6,m1,m3,m0,t5,t2,av,q3,q5,q0,q2,j1,j5]
     ·obtain ⟨q8,j3,j5⟩:=compatibleFar67x1 (costs53 mix hp) q3 (by decide)
      linarith only[w1,t6,w3,t8,w6,m1,m3,m0,t5,t2,av,q3,q5,q0,q2,j1,j5]
  ·rcases id hp with q1|⟨q1,q4⟩|q1
   ·exfalso;linarith only[q3,q1]
   ·rcases compatibleFar67x2 (costs53 mix hp) q3 (by decide) with ⟨q0,q6,f1⟩|⟨q0,q6⟩
    ·linarith only[w3,m1,m0,t5,ut,uv,cm,hg,ie,ef,gr,her,q3,f7,q4,f1]
    ·exfalso;linarith only[q1,q0]
   ·rcases compatibleFar67x2 (costs53 mix hp) q3 (by decide) with ⟨q0,q6,f1⟩|⟨q0,q6⟩
    ·exfalso;linarith only[q1,q0]
    ·linarith only[w1,w3,t9,m1,m0,t4,ut,uv,av,cm,ie,gr,her,hw,f7,q1,q6]
  ·obtain ⟨q1,q4⟩:=compatibleFar67x3 (costs53 mix hp) q3 (by decide)
   linarith only[w1,w3,t9,m1,m0,t4,ut,uv,av,cm,ie,gr,her,hw,q3,f7,q4]
  ·obtain ⟨q1,q4⟩:=compatibleFar67x4 (costs53 mix hp) q3 (by decide)
   linarith only[w1,w3,t9,m1,m0,t4,ut,uv,av,cm,ie,gr,her,hw,q3,q5,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t5:=h.pay.pos;have t6:=h.q.he.1;have t8:=h.q.hv.1;have w0:=h.q.hc;have w3:=h.q.hi;have w6:=h.q.ha;have m0:=h.cz;have m1:=h.bi;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q9|q9
  ·specialize eqn2 q9
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn q9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j1⟩:=eqn2
      linarith only[w0,t6,w3,t8,w6,m1,m3,m0,t5,t2,av,hg,hs,hL,wax1,q1,q2,j1]
     ·obtain ⟨q2,j1⟩:=eqn2
      linarith only[w0,w3,m1,m3,m0,t5,t2,ut,uv,hg,ie,hs,hL,wax0,wax1,q0,j1]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3⟩:=eqn2
       linarith only[w0,w3,m1,m3,m0,t5,t2,ut,uv,hg,ie,hs,hL,wax1,q1,q8,j3]
      ·obtain ⟨q8,j3⟩:=eqn2
       linarith only[w0,w3,m1,m3,m0,t5,t2,ut,uv,hg,ie,hs,hL,wax1,q1,q8,j3]
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
      ·obtain ⟨q8,j3⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j1,j7,j8⟩:=eqn2
      linarith only[w0,t6,w3,t8,w6,m1,m3,m0,t5,t2,av,hg,hs,wax1,wax3,q1,q2,j8]
     ·obtain ⟨q2,j1,j7,j8⟩:=eqn2
      linarith only[w0,w3,m1,m3,m0,t5,t2,ut,uv,hg,ie,hs,wax0,wax1,wax3,q0,j8]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       linarith only[w0,w3,m1,m3,m0,t5,t2,ut,uv,hg,ie,hs,wax1,wax3,q1,q8,j4]
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       linarith only[w0,w3,m1,m3,m0,t5,t2,ut,uv,hg,ie,hs,wax1,wax3,q1,q8,j4]
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j1,j7,j8⟩:=eqn2
      linarith only[w0,t6,w3,t8,w6,m1,m3,m0,t5,t2,av,hg,hs,wax1,wax3,q1,q2,j8]
     ·obtain ⟨q2,j1,j7,j8⟩:=eqn2
      linarith only[w0,t6,w3,t8,w6,m1,m3,m0,t5,t2,av,hg,hs,wax1,wax3,q1,q2,j8]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       linarith only[w0,t6,w3,t8,w6,m1,m3,m0,t5,t2,av,hg,hs,wax0,wax1,wax3,q2,j4]
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       linarith only[w0,w3,m1,m3,m0,t5,t2,ut,uv,ie,hs,q9,wax1,wax3,q1,q0,j4]
     ·rcases nu with q2|q2
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
      ·obtain ⟨q8,j3,j5,j4⟩:=eqn2
       exfalso;linarith only[hg,q6,q8]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j1,j7⟩:=eqn2
      linarith only[w0,t6,w3,m1,m3,m0,t5,t2,un,av,ur,hs,rv,lmu2,q9,wax2,q1,j7]
     ·obtain ⟨q2,j1,j7⟩:=eqn2
      linarith only[w0,t6,w3,m1,m3,m0,t5,t2,un,av,ur,hs,rv,lmu2,q9,wax2,q1,j7]
    ·rcases nu with q0|q0
     ·obtain ⟨q2,j1,j7⟩:=eqn2
      linarith only[w0,t6,w3,m1,m3,m0,t5,t2,un,av,ur,hs,rv,lmu,q9,wax2,q0,j7]
     ·obtain ⟨q2,j1,j7⟩:=eqn2
      linarith only[w0,t6,w3,h.q.hr,m1,m3,m0,t5,t2,ur,hs,rv,q9,wax0,wax2,j7]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith only[t6,w3,t8,w6,m1,m3,m0,t5,t2,av,cm,hs,hL,lmu2,q9,y2,y,q1,q0]
    ·linarith only[t6,w3,t8,w6,m1,m3,m0,t5,t2,av,cm,hs,lmu2,lmu,q9,y2,y,q1,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q6⟩
    ·rcases nu with q2|q2
     ·linarith only[t6,w3,m1,m3,m0,t5,t2,un,av,cm,ie,hs,lmu,q9,y2,y,q1,q0,q2]
     ·linarith only[w3,m1,m3,m0,t5,t2,ut,uv,cm,ie,hs,lmu2,q9,y2,y,q1,q0,q2]
    ·rcases nu with q2|q2
     ·linarith only[t6,w3,m1,m3,m0,t5,t2,un,av,ur,cm,ie,hs,lmu,q9,y2,y,q1,q2]
     ·linarith only[t6,w3,m1,m3,m0,t5,t2,ur,cm,ie,hs,rv,q9,y2,y,q1,q0,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t4:=h.pay.floor;have t5:=h.pay.pos;have t6:=h.q.he.1;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have w6:=h.q.ha;have m0:=h.cz;have m1:=h.bi;have m2:=h.b0;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q9|⟨q9,f3⟩|⟨q9,f3⟩|⟨q9,f3⟩
  ·have extra:=mainY q9
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one q9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[t8,t9,w6,m2,m3,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[t8,t9,w6,m2,m3,hg,hw,high.eq,wax0]
   ·obtain ⟨q1,q4,j2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    linarith only[w0,t8,m2,m3,m0,t5,t2,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,j2]
   ·obtain ⟨q1,q4⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 w (70) with q0|q0
    ·linarith only[w0,w1,t7,w3,m1,m0,t5,t2,un,av,hg,ie,high.eq,wax0,wax1,q4,q0]
    ·rcases h.uCases with q2|⟨q2,j1,j7,j8,f9⟩
     ·linarith only[w0,w1,t8,w6,m2,m3,m0,t5,t2,ie,high.eq,q9,wax0,wax1,q4,q0,q2]
     ·linarith only[w0,w1,t6,w3,m1,m3,m0,t5,um,uv,hg,high.eq,wax0,wax1,q4,j1,j7]
   ·obtain ⟨q1,q4,j2,f0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith only[w0,t6,w3,t8,m2,m3,m0,t5,t2,av,hg,la,high.eq,wax0,wax1,wax3,f0]
   ·obtain ⟨q1,q4,j2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q2|q2
     ·exfalso;linarith only[t8,t9,w6,m2,m3,hg,high.eq,wax0,q2]
     ·linarith only[w0,w1,w3,t8,m2,m0,t5,ut,av,hg,la,high.eq,wax0,wax2,j2,q0,q2]
    ·linarith only[w0,w1,t6,w3,m1,m3,m0,t5,ut,av,ie,high.eq,q9,wax0,wax2,j2,q0]
   ·obtain ⟨q1,q4,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,f1,f2⟩|⟨q0,q6,f1,f2⟩|⟨q0,q6,f1,f2,g1⟩|⟨q0,q6,f1,f2,g1⟩
    ·rcases h.cash67 with q2|⟨q2,j1⟩
     ·exfalso;linarith only[q0,q2]
     ·linarith only[w0,t6,w3,m1,m0,t4,av,ie,lm,high.eq,high.w2,q9,wax0,wax1,wax2,j2,j1]
    ·rcases splitGap53 h.q.hp (by decide) (20) with q2|q2
     ·exfalso;linarith only[t7,t8,t9,w6,hg,lm,q2]
     ·rcases step53 r (42) with q8|q8
      ·exfalso;linarith only[w6,hg,high.eq,q6,q2,q8]
      ·rcases h.vCases with j0|⟨j0,f5,g6,y4,y5,y9⟩
       ·rcases step53 p (185) with q7|q7
        ·rcases splitGap53 h.q.hp (by decide) (21) with j6|j6
         ·rcases step53 p (158) with j9|j9
          ·exfalso;linarith only[t7,t8,t9,high.eq,q9,wax0,q6,f2,j6,j9]
          ·rcases step53 k (53) with g2|g2
           ·linarith only[w0,m1,m0,ut,high.eq,q9,wax0,wax1,wax2,j2,q0,f1,q8,j0,j6,j9,g2]
           ·linarith only[w0,t7,w6,m1,m0,ut,q9,wax1,wax2,q1,j2,q0,f2,j0,q7,j6,g2]
         ·linarith only[w0,t6,w3,m1,m0,ut,high.eq,q9,wax0,wax1,wax2,j2,q0,q6,f2,j0,j6]
        ·rcases splitGap53 h.q.hp (by decide) (21) with j6|j6
         ·linarith only[w0,m1,m0,ut,high.eq,q9,wax0,wax1,wax2,j2,q0,f1,f2,q8,j0,q7,j6]
         ·linarith only[w0,t6,w3,m1,m0,ut,high.eq,q9,wax0,wax1,wax2,j2,q0,q6,j0,q7,j6]
       ·linarith only[w0,t9,m1,m0,t2,ie,high.eq,high.w2,q9,wax0,wax1,wax2,j2,f2,j0,f5,y9]
    ·rcases h.vCases with q2|⟨q2,j1,j7,j8,f9,o0⟩
     ·rcases step53 b (0) with q8|q8
      ·rcases step53 k (53) with j0|j0
       ·exfalso;linarith only[t7,lm,high.eq,q9,wax0,q6,q2,j0]
       ·linarith only[w0,t7,w3,w6,m0,ut,high.eq,q9,wax0,wax1,wax2,j2,q0,f2,q2,q8,j0]
      ·exfalso;linarith only[t7,m1,q6,q2,q8]
     ·exfalso;linarith only[t7,w3,high.w2,f1,q2,j1]
    ·linarith only[w0,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,wax0,wax1,wax2,j2,q0,q6,f2]
    ·linarith only[w0,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,wax0,wax1,wax2,j2,q0,q6,f2]
   ·rcases se q9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f6⟩|⟨q1,q4,j2,f0,f6⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q2,j1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[w0,w1,t6,w3,m1,m0,t4,av,ie,lm,high.eq,high.w2,q9,wax0,y7,q6,j1]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t8,m1,m0,ut,ie,high.eq,high.w2,q9,wax0,y7,q1,q4,j2,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t7,m1,m0,ut,ie,lm,high.eq,high.w2,high.w5,q9,wax0,y7,q1,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,wax0,y7,q1,q4,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,wax0,y7,q1,q4,f0,q6]
    ·rcases h.mains60 high with ⟨q1,q4⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0⟩|⟨q1,q4,j2,f0,f6⟩|⟨q1,q4,j2,f0,f6⟩
     ·rcases h.cash67 with q0|⟨q0,q6⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q2,j1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[w0,w1,t6,w3,m1,m0,t4,av,ie,lm,high.eq,high.w2,q9,wax1,ge8,q6,j1]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t8,m1,m0,ut,ie,high.eq,high.w2,q9,wax1,ge8,q1,q4,j2,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t9,m1,m0,ut,ie,lm,high.eq,high.w2,high.w5,q9,wax1,ge8,q1,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,wax1,ge8,q1,q4,f0,q6]
     ·obtain ⟨q0,q6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[w0,w1,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,wax1,ge8,q1,q4,f0,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q9 with q1|⟨q1,q4⟩|q1
   ·linarith only[w1,t6,w3,t8,m2,m3,m0,t5,t2,av,la,high.eq,q9,f3,y,y2,q1]
   ·linarith only[t6,w3,t8,m2,m3,m0,t5,t2,av,la,high.eq,q9,f3,y,y2,q1,q4]
   ·rcases h.mains60 high with ⟨q0,q6⟩|⟨q0,q6,f1,f2⟩|⟨q0,q6,f1,f2⟩|⟨q0,q6,f1,f2,g1⟩|⟨q0,q6,f1,f2,g1⟩
    ·rcases h.vCases with q2|⟨q2,j1,j7,j8,f9,o0⟩
     ·rcases h.cash67 with q8|⟨q8,j3⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[w1,t6,m1,m0,t4,av,ie,lm,high.eq,high.w2,q9,f3,y,y2,q1,q2,j3]
     ·exfalso;linarith only[q0,f9]
    ·linarith only[w1,t7,t8,m1,m0,ut,ie,high.eq,high.w2,q9,f3,y,y2,q1,q0,q6,f2]
    ·linarith only[w1,t7,m1,m0,ut,ie,lm,high.eq,high.w2,high.w5,q9,f3,y,y2,q1,q0,f2]
    ·linarith only[w1,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,f3,y,y2,q1,q0,q6,f2]
    ·linarith only[w1,t6,t8,m1,m0,ut,ie,lm,high.eq,q9,f3,y,y2,q1,q0,q6,f2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q9 with q1|⟨q1,q4,j2⟩|q1
   ·linarith only[w1,t6,w3,t8,m2,m3,m0,t5,t2,av,la,high.eq,q9,f3,y,y2,q1]
   ·linarith only[t6,w3,m1,m3,m0,t5,t2,av,lm,la,high.w2,q9,f3,y,y2,q1,q4]
   ·linarith only[w1,t7,m1,m0,t2,t4,un,av,ie,lm,high.eq,high.w2,q9,f3,y,y2,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[w1,t6,w3,m1,m3,m0,t5,t2,av,lm,la,high.eq,high.w2,q9,f3,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

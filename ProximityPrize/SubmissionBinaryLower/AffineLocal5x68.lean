import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 8000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cashG32x68pc70e8dc82a:MixRules62 .psi 32 ⟨1833653422,1833653422,-1722762757,437384641,985830724,-1423199365,-315404317,0,58134158,1519145907,25892654,33750900,-531538527,100,53073984,0,17371865⟩ 27150301:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t1:=h.pay.pos;have t2:=h.q.he.1;have t4:=h.q.hv.1;have t5:=h.q.hv.2;have t6:=h.q.hc;have t7:=h.q.hL;have t8:=h.q.hi;have t9:=h.q.hr;have w0:=h.q.ha;have w4:=h.limit;have w6:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q5,q6,f6,g9⟩|⟨q5,q6⟩|⟨q5,q6⟩|⟨q5,q6⟩|⟨q5,q6⟩
  ·rcases compatibleZero67x0 (mix) q5 (by decide) with ⟨q3,q9,j4,j8⟩|⟨q3,q9,j4,j8,f9⟩
   ·linarith only[q5,ezr,erz,ue,kwz,t8,o7,w6,q6,g9,j8,un,t6,t1]
   ·linarith only[q5,ezr,erz,ue,kwz,t8,o7,q6,g9,un,t6,t1,j8,f9]
  ·rcases compatibleZero67x1 (mix) q5 (by decide) with ⟨q3,q9⟩|⟨q3,q9,j4⟩
   ·rcases h.noGPay with q1|⟨q1,q8⟩|q1
    ·rcases h.zeros60 with ⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5⟩
     ·rcases h.cash67 with q4|⟨q4,j7⟩
      ·exfalso;linarith only[q2,q4]
      ·linarith only[q5,q1,ezr,av,erz,t7,w6,t4,t9,t6,t1,q9,q6,j7,hz.hw]
     ·linarith only[q5,q1,ez,t5,t7,w6,t4,t6,t1,q9,q6,ut,q2,w4,j0]
     ·linarith only[q5,q1,erz,t7,w6,t4,t9,t2,t6,q9,q6,ut,j5,q2,w4]
     ·linarith only[q5,q1,ezr,ez,erz,t7,o7,w6,t4,un,t6,q9,q6,j5,w4]
     ·linarith only[q5,q1,f1,erz,t7,w6,t4,t9,t6,q9,q6,ut,j5,q2,re]
     ·rcases h.zero66 with q4|q4|q4|q4
      ·exfalso;linarith only[q4,q2]
      ·exfalso;linarith only[j0,q4]
      ·rcases h.vCases with q0|⟨q0,j9,g3,y1,o1,o4⟩
       ·rcases h.zero67 with j2|j2|j2|⟨j2,g0⟩|j2|j2|j2
        ·exfalso;linarith only[j2,q2]
        ·exfalso;linarith only[j0,j2]
        ·linarith only[q5,q1,erz,t7,j2,w6,t4,t9,t2,t6,q9,q6,ut,q2,w4]
        ·linarith only[q5,q1,erz,t7,g0,w6,t4,t9,t2,t6,q9,q6,ut,q2,w4]
        ·linarith only[q5,q1,erz,t7,j2,w6,t4,t9,t2,t6,q9,q6,ut,j5,q2]
        ·linarith only[q5,q1,erz,t7,j2,w6,t4,t9,t2,t6,q9,q6,ut,q2,w4]
        ·linarith only[q5,q1,erz,t7,j2,w6,t4,t9,t2,t6,q9,q6,ut,q2,w4]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
        exfalso;linarith only[q5,q0,q1,t5,f1,t2,vr,vw]
      ·linarith only[q5,q1,ez,t5,f1,erz,t7,w6,t6,q9,q6,ut,j5,q2,q4]
     ·rcases h.zero66 with q4|q4|q4|q4
      ·exfalso;linarith only[q4,q2]
      ·exfalso;linarith only[j0,q4]
      ·rcases h.vCases with q0|⟨q0,j9,g3,y1,o1,o4⟩
       ·rcases h.zero67 with j2|j2|j2|⟨j2,g0⟩|j2|j2|j2
        ·exfalso;linarith only[j2,q2]
        ·exfalso;linarith only[j0,j2]
        ·linarith only[q5,q1,erz,t7,j2,w6,t4,t9,t2,t6,q9,q6,ut,q2,w4]
        ·linarith only[q5,q1,erz,t7,g0,w6,t4,t9,t2,t6,q9,q6,ut,q2,w4]
        ·linarith only[q5,q1,erz,t7,j2,w6,t4,t9,t2,t6,q9,q6,ut,j5,q2]
        ·linarith only[q5,q1,erz,t7,j2,w6,t4,t9,t2,t6,q9,q6,ut,q2,w4]
        ·linarith only[q5,q1,erz,t7,j2,w6,t4,t9,t2,t6,q9,q6,ut,q2,w4]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
        exfalso;linarith only[q5,q0,q1,t5,f1,t2,vr,vw]
      ·linarith only[q5,q1,ez,t5,f1,erz,t7,w6,t6,q9,q6,ut,j5,q2,q4]
    ·rcases h.cash67 with q2|⟨q2,j0⟩
     ·exfalso;linarith only[q1,q2]
     ·rcases step53 T (65) with q4|q4
      ·rcases splitGap53 h.modT (by decide) (16) with q0|q0
       ·linarith only[q5,ezr,av,erz,t7,t8,w6,w0,t4,t2,t6,q9,q6,j0,q0]
       ·exfalso;linarith only[un,q0,q4]
      ·rcases splitGap53 h.modT (by decide) (16) with q0|q0
       ·linarith only[q5,o9,ezr,q4,erz,t7,w6,t4,t2,t6,q9,q6,j0,az,q0]
       ·linarith only[q5,o9,ezr,erz,t7,w6,w0,t4,t9,t2,t6,q9,q6,q0,j0]
    ·rcases h.zeros60 with ⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5⟩
     ·rcases h.cash67 with q4|⟨q4,j7⟩
      ·exfalso;linarith only[q2,q4]
      ·linarith only[q5,ezr,erz,ue,t7,w6,t4,un,t6,q9,q6,j7,q1,az,hz.hw]
     ·linarith only[q5,ezr,ez,t7,t8,o7,w6,un,t6,q9,q6,q1,w4,j0,h.q.he.2]
     ·linarith only[q5,erz,t7,t8,w6,t4,t9,t2,t6,q9,q6,ut,j5,q2,w4]
     ·rcases h.zero66 with q4|q4|q4|q4
      ·exfalso;linarith only[q4,q2]
      ·exfalso;linarith only[j0,q4]
      ·rcases h.zero67 with q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q2]
       ·exfalso;linarith only[j0,q0]
       ·linarith only[q5,erz,t7,q0,t8,w6,t4,t9,t2,t6,q9,q6,ut,q2,w4]
       ·linarith only[q5,erz,t7,j9,t8,w6,t4,t9,t6,q9,q6,ut,q2,w4,q4]
       ·linarith only[q5,erz,t7,q0,w6,w0,t4,t9,t2,t6,q9,q6,ut,j5,q2]
       ·linarith only[q5,erz,t7,q0,t8,w6,t4,t9,t2,t6,q9,q6,ut,q2,w4]
       ·linarith only[q5,erz,t7,q0,t8,w6,t4,t9,t2,t6,q9,q6,ut,q2,w4]
      ·rcases h.zero67 with q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q2]
       ·exfalso;linarith only[j0,q0]
       ·linarith only[q5,ezr,erz,t7,q0,t8,o7,w6,t4,un,t6,q9,q6,j5,q4]
       ·linarith only[q5,ezr,erz,t7,q0,t8,o7,w6,t4,t9,un,t6,q9,q6,q4]
       ·linarith only[q5,erz,t7,q0,t8,w6,w0,t4,t9,t6,q9,q6,ut,j5,q2]
       ·linarith only[q5,ezr,erz,t7,q0,t8,o7,w6,t4,un,t2,t6,q9,q6,q4]
       ·linarith only[q5,erz,t7,q0,t8,w6,t4,t9,t2,t6,q9,q6,ut,q2,q4]
     ·linarith only[q5,f1,erz,t7,t8,w6,w0,t4,t6,q9,q6,ut,j5,q2,re]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q2]
      ·exfalso;linarith only[j0,q4]
      ·linarith only[q5,erz,t7,q4,t8,w6,t4,t9,t2,t6,q9,q6,ut,q2,w4]
      ·linarith only[q5,erz,ue,t7,j7,t8,w6,t4,t9,t6,q9,q6,ut,q2,w4]
      ·linarith only[q5,erz,t7,q4,t8,w6,t4,t9,t6,q9,q6,ut,j5,q2,hz.hw]
      ·linarith only[q5,erz,t7,q4,t8,w6,t4,t9,t6,q9,q6,ut,q2,w4,hz.hw]
      ·linarith only[q5,erz,t7,q4,t8,w6,t4,t9,t6,q9,q6,ut,q2,w4,hz.hw]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q2]
      ·exfalso;linarith only[j0,q4]
      ·linarith only[q5,erz,t7,q4,t8,w6,t4,t9,t2,t6,q9,q6,ut,q2,w4]
      ·linarith only[q5,erz,ue,t7,j7,t8,w6,t4,t9,t6,q9,q6,ut,q2,w4]
      ·linarith only[q5,erz,t7,q4,t8,w6,t4,t9,t6,q9,q6,ut,j5,q2,hz.hw]
      ·linarith only[q5,erz,t7,q4,t8,w6,t4,t9,t6,q9,q6,ut,q2,w4,hz.hw]
      ·linarith only[q5,erz,t7,q4,t8,w6,t4,t9,t2,t6,q9,q6,ut,q2,w4]
   ·linarith only[q5,o9,ezr,erz,t7,o7,w0,t4,t9,un,t6,t1,q9,q6,j4]
  ·obtain ⟨q3,q9⟩:=compatibleZero67x2 (mix) q5 (by decide)
   rcases h.fix with q1|⟨q1,q8,f2⟩
   ·rcases h.noGPay with q2|⟨q2,j0⟩|q2
    ·linarith only[q5,q2,t5,erz,t7,w6,t4,t2,t6,t1,q9,q6,ut,az,q1]
    ·exfalso;linarith only[q2,q1]
    ·linarith only[q5,t5,erz,t7,w6,w0,t4,t9,t6,q9,q6,ut,q2,q1,re]
   ·rcases h.cash67 with q2|⟨q2,j0⟩
    ·exfalso;linarith only[q1,q2]
    ·linarith only[q5,o9,ezr,erz,t7,w6,w0,t4,t9,t2,t6,q9,q6,ur,j0]
  ·rcases h.fix with q3|⟨q3,q9,j4⟩
   ·obtain ⟨q1,q8⟩:=compatibleZero67x3 (mix) q5 (by decide)
    linarith only[ez,t5,erz,t7,w6,t4,t9,t6,q6,q8,ut,q5,rb,q3]
   ·rcases h.cash67 with q1|⟨q1,q8⟩
    ·exfalso;linarith only[q3,q1]
    ·obtain ⟨q2,j0⟩:=compatibleZero67x3 (mix) q5 (by decide)
     linarith only[o9,ezr,erz,ue,t7,w6,t4,un,t6,q6,j0,q5,q8,az,hz.hw]
  ·rcases compatibleZero67x4 (mix) q5 (by decide) with ⟨q3,q9,j4⟩|⟨q3,q9,j4⟩|⟨q3,q9⟩
   ·linarith only[ez,t7,kwz,t8,o7,w6,t6,t1,j4,kz,ut,q6,q5,uk]
   ·linarith only[ez,t7,kwz,t8,o7,t6,t1,q9,j4,kz,ut,q6,q5,uk]
   ·linarith only[ez,q9,t7,kwz,t8,w6,t6,t1,kz,ut,q6,q3,uk,h.q.he.2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t1:=h.pay.pos;have t2:=h.q.he.1;have t4:=h.q.hv.1;have t5:=h.q.hv.2;have t7:=h.q.hL;have t8:=h.q.hi;have w0:=h.q.ha;have w6:=h.cz;have w8:=h.b0;have w9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,q6⟩|⟨q5,q6⟩|⟨q5,q6,f6⟩|⟨q5,q6,f6⟩|⟨q5,q6⟩
  ·rcases hf with q3|q3
   ·rcases compatibleFar67x0 (costs53 mix hp) q5 (by decide) with ⟨q1,q8⟩|⟨q1,q8,f2⟩
    ·linarith only[o9,q6,q8,t5,ie,av,uv,t7,t8,o7,w6,t1,hg,h.q.hK,q3,cm]
    ·linarith only[q6,w9,ie,uv,t7,q1,t8,w8,o7,w6,t1,hg,f2,ut,q3,cm]
   ·rcases compatibleFar67x0 (costs53 mix hp) q5 (by decide) with ⟨q1,q8⟩|⟨q1,q8,f2⟩
    ·linarith only[q6,q8,q3,w9,av,t7,t8,w8,o7,w6,w0,t4,t2,t1,hg,q5,cm]
    ·linarith only[q6,q3,w9,av,t7,t8,w8,o7,w6,w0,t4,t2,t1,hg,f2,q5,cm]
  ·rcases h.far1 hg more q5 with q3|q3
   ·obtain ⟨q1,q8,f2⟩:=compatibleFar67x1 (costs53 mix hp) q5 (by decide)
    rcases hf with q2|q2
    ·linarith only[q5,w9,ie,uv,t7,t8,w8,o7,w6,t1,hg,q6,f2,ut,q2,cm]
    ·linarith only[q5,q2,w9,av,t7,t8,w8,o7,w6,w0,t4,t2,t1,hg,q6,f2,cm]
   ·rcases hf with q1|q1
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·exfalso;linarith only[q2,q3]
     ·obtain ⟨q4,j7,f7⟩:=compatibleFar67x1 (costs53 mix hp) q5 (by decide)
      linarith only[q5,j0,w9,ie,uv,t7,t8,w8,o7,w6,t1,q6,f7,q3,ut,q1]
     ·obtain ⟨q4,j7,f7⟩:=compatibleFar67x1 (costs53 mix hp) q5 (by decide)
      linarith only[q5,q2,w9,ie,uv,t7,t8,w8,o7,w6,t1,q6,f7,j0,ut,q1]
     ·obtain ⟨q4,j7,f7⟩:=compatibleFar67x1 (costs53 mix hp) q5 (by decide)
      linarith only[q5,w9,ie,uv,t7,t8,w8,o7,w6,t1,q6,f7,ut,q2,j0,q1]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·exfalso;linarith only[q2,q3]
     ·obtain ⟨q4,j7,f7⟩:=compatibleFar67x1 (costs53 mix hp) q5 (by decide)
      linarith only[q5,j0,q1,w9,av,t7,t8,w8,o7,w6,w0,t4,t2,t1,q6,f7,q3]
     ·obtain ⟨q4,j7,f7⟩:=compatibleFar67x1 (costs53 mix hp) q5 (by decide)
      linarith only[q5,q2,q1,w9,av,t7,t8,w8,o7,w6,w0,t4,t2,t1,q6,f7,j0]
     ·obtain ⟨q4,j7,f7⟩:=compatibleFar67x1 (costs53 mix hp) q5 (by decide)
      linarith only[q5,q1,w9,av,t7,t8,w8,o7,w6,w0,t4,t2,t1,q6,f7,q2,j0]
  ·rcases compatibleFar67x2 (costs53 mix hp) q5 (by decide) with ⟨q3,q9,j4⟩|⟨q3,q9⟩
   ·linarith only[her,ie,uv,t8,w8,w6,q9,t1,hg,j4,q5,ut,f6,cm,gr,ef]
   ·linarith only[o9,her,t5,ie,av,uv,t7,t8,o7,w6,q9,q3,f6,cm,gr,hw]
  ·obtain ⟨q3,q9⟩:=compatibleFar67x3 (costs53 mix hp) q5 (by decide)
   linarith only[o9,her,t5,ie,av,uv,t7,t8,o7,w6,f6,q9,q5,cm,gr,hw]
  ·obtain ⟨q3,q9⟩:=compatibleFar67x4 (costs53 mix hp) q5 (by decide)
   linarith only[o9,her,t5,ie,av,uv,t7,t8,o7,w6,q6,q9,q5,cm,gr,hw]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t1:=h.pay.pos;have t2:=h.q.he.1;have t4:=h.q.hv.1;have t6:=h.q.hc;have t8:=h.q.hi;have w0:=h.q.ha;have w6:=h.cz;have w8:=h.b0;have w9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn2 q7
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q3|q3
    ·obtain ⟨q2,j0⟩:=eqn2
     linarith only[w9,av,t8,w8,o7,w6,hL,w0,t4,t2,t6,t1,hg,j0,wax1,hs,q3,q2]
    ·obtain ⟨q2,j0⟩:=eqn2
     linarith only[w9,ie,uv,t8,w8,o7,w6,hL,t6,t1,hg,j0,wax1,ut,hs,q3,q2]
   ·rcases nu2 with q3|q3
    ·obtain ⟨q2,j0,f1,j5⟩:=eqn2
     linarith only[w9,av,t8,w8,o7,w6,w0,t4,t2,t6,t1,hg,j5,wax1,wax3,hs,q3,q2]
    ·obtain ⟨q2,j0,f1,j5⟩:=eqn2
     linarith only[w9,ie,uv,t8,w8,o7,w6,t6,t1,hg,j5,wax1,wax3,ut,hs,q3,q2]
   ·rcases nu2 with q3|q3
    ·obtain ⟨q2,j0,f1,j5⟩:=eqn2
     linarith only[w9,av,t8,w8,o7,w6,w0,t4,t2,t6,t1,hg,j5,wax1,hs,q3,wax3,q2]
    ·obtain ⟨q2,j0,f1,j5⟩:=eqn2
     linarith only[w9,ie,uv,t8,w8,o7,w6,t6,t1,hg,j5,wax1,ut,hs,wax3,q3,q2]
   ·rcases nu2 with q3|q3
    ·obtain ⟨q2,j0,f1⟩:=eqn2
     linarith only[q7,av,t8,o7,w6,h.q.hr,un,t2,t6,t1,rv,hs,q3,f1,wax2,lmu2,uk]
    ·obtain ⟨q2,j0,f1⟩:=eqn2
     linarith only[q7,t8,o7,w6,t2,t6,t1,rv,ur,hs,wax0,f1,wax2,h.q.hs,uk]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·rcases nu with q1|q1
    ·linarith only[hk,y2,y,w9,av,t8,w8,o7,w6,hL,w0,t4,t2,t1,q7,q3,q1,cm,lmu2]
    ·linarith only[hk,y2,y,w9,av,t8,w8,o7,w6,w0,t2,t1,q7,ur,q3,q1,cm,lmu2,uk]
   ·rcases nu with q1|q1
    ·linarith only[hk,y2,y,w9,av,t8,w8,o7,w6,w0,t2,t1,q7,rv,ur,q1,q3,cm,lmu]
    ·linarith only[y2,y,w9,ie,uv,t8,w8,w6,t1,q7,rv,ur,ut,hs,q3,q1,cm,lmu2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t1:=h.pay.pos;have t2:=h.q.he.1;have t3:=h.q.he.2;have t4:=h.q.hv.1;have t5:=h.q.hv.2;have t6:=h.q.hc;have t7:=h.q.hL;have t8:=h.q.hi;have w0:=h.q.ha;have w6:=h.cz;have w8:=h.b0;have w9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,f3⟩|⟨q7,f3⟩|⟨q7,f3⟩
  ·have extra:=mainY q7
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[wax0,high.eq,w9,t5,hw,w8,t4,w0,hg]
   ·exfalso;linarith only[wax0,high.eq,w9,t5,hw,w8,t4,w0,hg]
   ·obtain ⟨q3,q9,j4⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    linarith only[wax0,high.eq,w9,ie,av,hw,la,w8,o7,w6,wax1,t4,t6,t1,hg,j4,wax2]
   ·obtain ⟨q3,q9⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (14) with q1|q1
    ·rcases step53 r (28) with q2|q2
     ·exfalso;linarith only[wax0,high.eq,w9,t5,w8,t4,w0,hg,q2]
     ·rcases h.uCases with q4|⟨q4,j7,f7,g2,y3⟩
      ·linarith only[wax0,high.eq,q2,la,t7,t8,w8,o7,w6,w0,t6,t1,hg,q9,wax1,q1,q4]
      ·exfalso;linarith only[wax0,high.eq,w9,t5,w8,t4,f7,hg,q1,t3]
    ·linarith only[wax0,q7,high.eq,w9,ie,av,t7,t8,w8,w6,t2,t6,t1,q9,wax1,q1,ut]
   ·obtain ⟨q3,q9,j4,j8⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith only[wax0,high.eq,w9,av,la,t8,w8,o7,w6,wax1,t4,t2,t6,t1,hg,j8,wax3]
   ·obtain ⟨q3,q9,j4⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (22) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
     ·exfalso;linarith only[wax0,high.eq,w9,t5,w8,t4,w0,hg,q2,t3]
     ·exfalso;linarith only[wax0,high.eq,w9,ie,w8,t4,w0,hg,q2,q1]
    ·rcases h.vCases with q2|⟨q2,j0,f1,j5,f8,g1⟩
     ·rcases h.uCases with q4|⟨q4,j7,f7,g2,y3⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with q0|q0
       ·linarith only[wax0,q7,q1,w9,t7,t8,w8,o7,w6,t6,t1,wax2,j4,q0,q2,q4]
       ·linarith only[wax0,q7,w9,t7,t8,w8,o7,w6,t2,t6,t1,wax2,j4,q0,q2,q4]
      ·linarith only[wax0,high.eq,w9,t7,t8,w8,w6,t4,t2,t6,t1,j7,f7,hg,wax2,j4,um]
     ·linarith only[wax0,j0,q2,high.eq,w9,ie,t7,t8,w8,o7,w6,t6,t1,hg,wax2,j4,g1]
   ·obtain ⟨q3,q9,j4,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with q1|⟨q1,q8,f2,j3,g5,g7⟩
    ·rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5,f8⟩|⟨q2,j0,f1,j5,f8⟩
     ·rcases h.cash67 with q4|⟨q4,j7⟩
      ·exfalso;linarith only[q2,q4]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
       ·linarith only[wax0,q7,high.eq,lm,av,w6,wax1,w0,t6,t1,j4,wax2,j7,q0,q1,t3]
       ·rcases h.uCases with j2|⟨j2,g0,g8,y5,y6⟩
        ·rcases splitGap53 h.modT (by decide) (10) with j1|j1
         ·rcases step53 p (18) with j6|j6
          ·rcases step53 a (1) with f0|f0
           ·exfalso;linarith only[wax0,high.eq,q7,t8,un,t2,q0,j7,j1,j6,f0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with f4|f4
            ·exfalso;linarith only[f0,f4,ay]
            ·rcases step53 k (26) with f5|f5
             ·exfalso;linarith only[wax0,high.eq,q7,lm,ie,t4,un,high.w5,j7,j1,f5,j6]
             ·linarith only[wax0,q7,high.eq,f5,t8,w6,wax1,t2,t6,j4,wax2,j7,j1,q1,j2,j6]
          ·rcases step53 k (26) with f0|f0
           ·linarith only[wax0,q7,high.eq,ie,w6,wax1,t4,t6,j4,wax2,q0,high.w5,j7,j1,f0,j2]
           ·linarith only[wax0,q7,high.eq,f0,t8,w6,wax1,t2,t6,j4,wax2,q0,j7,j1,q1,j2]
         ·rcases step53 k (26) with j6|j6
          ·linarith only[wax0,q7,high.eq,ie,w6,wax1,t4,t6,t1,j4,wax2,q0,high.w5,j7,j6,j2]
          ·rcases step53 T (46) with f0|f0
           ·rcases splitGap53 h.modT (by decide) (11) with f4|f4
            ·linarith only[wax0,q7,high.eq,j6,t8,w6,wax1,t2,t6,j4,wax2,q0,j7,f4,q1,j2]
            ·exfalso;linarith only[un,f4,f0]
           ·rcases splitGap53 h.modT (by decide) (11) with f4|f4
            ·exfalso;linarith only[f0,f4,j2]
            ·linarith only[wax0,q7,high.eq,o9,j6,t8,w6,wax1,t2,t6,j4,wax2,q0,f4,q1,j2]
        ·rcases splitGap53 h.q.hp (by decide) (11) with j1|j1
         ·rcases step53 T (49) with j6|j6
          ·linarith only[wax0,q7,high.eq,lm,o9,w6,wax1,t6,g8,j4,wax2,j7,j1,j6,q1,um]
          ·rcases step53 k (26) with f0|f0
           ·linarith only[wax0,q7,j6,ie,w6,wax1,t4,t6,t1,j4,wax2,q0,high.w5,f0,um]
           ·linarith only[q7,lm,o9,f0,j6,t8,w6,wax1,t6,g8,j4,wax2,high.w5,j1,q1,um]
         ·linarith only[wax0,q7,high.eq,o9,t8,w6,wax1,t2,t6,j4,wax2,j1,high.w5,j7,q1,um]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q4|q4
      ·rcases step53 p (53) with q0|q0
       ·exfalso;linarith only[wax0,high.eq,q7,t5,j0,t4,j5,q4,t3,q0]
       ·linarith only[wax0,high.eq,q0,w6,wax1,w0,t4,t6,hg,j4,wax2,ut,q4,q2,t3,high.w2]
      ·linarith only[wax0,q7,high.eq,j0,t8,w6,wax1,t2,t6,j4,wax2,q4,ut,j5,q2,q1]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q4|q4
      ·exfalso;linarith only[lm,w0,j0,hg,q4,q1,t3]
      ·linarith only[wax0,q7,high.eq,lm,t8,w6,wax1,t6,j0,j4,wax2,q4,ut,j5,q2,q1]
     ·linarith only[wax0,q7,high.eq,lm,ie,w6,wax1,t2,t6,j4,wax2,ut,j0,j5,q2,q1]
     ·linarith only[wax0,q7,high.eq,lm,ie,w6,wax1,t2,t6,j4,wax2,ut,j0,j5,q2,q1]
    ·rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5,f8⟩|⟨q2,j0,f1,j5,f8⟩
     ·exfalso;linarith only[q2,g5]
     ·linarith only[wax0,q7,q8,q1,high.eq,ie,t8,o7,w6,wax1,t6,j4,wax2,j5,g7,high.w2]
     ·exfalso;linarith only[q1,q8,t8,f1,t3,high.w2]
     ·exfalso;linarith only[q1,q8,ie,j0,high.w2]
     ·exfalso;linarith only[q1,q8,ie,j0,high.w2]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q3,q9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨q1,q8⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3,g5⟩|⟨q1,q8,f2,j3,g5⟩
     ·rcases h.cash67 with q2|⟨q2,j0⟩
      ·exfalso;linarith only[q1,q2]
      ·rcases h.vCases with q4|⟨q4,j7,f7,g2,y3,y8⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with q0|q0
        ·linarith only[q7,lm,o9,av,t7,w6,w0,t4,t6,q9,y7,wax0,j0,q0,t3,high.w2]
        ·linarith only[q7,high.eq,lm,o9,av,t7,t8,w6,t2,t6,q9,y7,q0,wax0,j0,q4]
       ·exfalso;linarith only[q1,y3]
     ·linarith only[q7,high.eq,lm,t7,q8,t8,w6,t4,t6,q9,y7,ut,wax0,j3,q1,high.w2]
     ·linarith only[q7,high.eq,ie,uv,t7,t8,w6,t6,q9,y7,ut,high.w5,wax0,j3,q1,high.w2]
     ·linarith only[q7,high.eq,lm,ie,t7,t8,w6,t2,t6,q9,y7,ut,wax0,q8,j3,q1]
     ·linarith only[q7,high.eq,lm,ie,t7,t8,w6,t2,t6,q9,y7,ut,wax0,q8,j3,q1]
    ·rcases h.mains60 high with ⟨q3,q9⟩|⟨q3,q9,j4,j8⟩|⟨q3,q9,j4,j8⟩|⟨q3,q9,j4,j8,f9⟩|⟨q3,q9,j4,j8,f9⟩
     ·rcases h.cash67 with q1|⟨q1,q8⟩
      ·exfalso;linarith only[q3,q1]
      ·obtain ⟨q2,j0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[q7,high.eq,lm,o9,ie,av,uv,t7,t8,w6,t6,wax1,j0,ge8,q8,high.w2]
     ·obtain ⟨q1,q8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[q7,high.eq,lm,t7,q9,t8,w6,t4,t6,wax1,q8,ut,ge8,j8,q3,high.w2]
     ·rcases h.vCases with q1|⟨q1,q8,f2,j3,g5,g7⟩
      ·obtain ⟨q2,j0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[q7,high.eq,lm,t7,t8,w6,w0,t6,q9,wax1,j0,ut,ge8,j8,q3,q1]
      ·exfalso;linarith only[q1,q8,t8,j4,t3,high.w2]
     ·obtain ⟨q1,q8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[q7,high.eq,lm,ie,t7,t8,w6,t2,t6,wax1,q8,ut,ge8,q9,j8,q3]
     ·obtain ⟨q1,q8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[q7,high.eq,lm,ie,t7,t8,w6,t2,t6,wax1,q8,ut,ge8,q9,j8,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q7 with q3|⟨q3,q9⟩|q3
   ·linarith only[q7,high.eq,f3,w9,av,la,t7,t8,w8,o7,w6,t4,t2,t1,y2,y,q3]
   ·linarith only[q3,q7,high.eq,f3,w9,av,la,t8,w8,o7,w6,q9,t4,t2,t1,y2,y]
   ·rcases h.vCases with q1|⟨q1,q8,f2,j3,g5,g7⟩
    ·rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5,f8⟩|⟨q2,j0,f1,j5,f8⟩
     ·rcases h.cash67 with q4|⟨q4,j7⟩
      ·exfalso;linarith only[q2,q4]
      ·linarith only[q7,high.eq,f3,lm,av,t7,t8,w6,t2,t1,y2,y,q3,j7,q1,high.w2]
     ·linarith only[q7,high.eq,f3,lm,t7,j0,t8,w6,t4,y2,y,q3,ut,j5,q2,high.w2]
     ·linarith only[q7,high.eq,f3,lm,t7,t8,w6,w0,j0,y2,y,q3,ut,j5,q2,q1]
     ·linarith only[q7,high.eq,f3,lm,ie,t7,w6,t2,y2,y,q3,ut,j0,j5,q2,q1]
     ·linarith only[q7,high.eq,f3,lm,ie,t7,w6,t2,y2,y,q3,ut,j0,j5,q2,q1]
    ·linarith only[q7,q8,q1,high.eq,f3,o9,ie,t7,t8,o7,w6,y2,y,q3,g7,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q7 with q3|⟨q3,q9,j4⟩|q3
   ·linarith only[q7,high.eq,w9,av,la,t7,t8,w8,o7,w6,t4,t2,t1,y2,y,f3,q3]
   ·linarith only[q3,q7,lm,w9,av,t8,w8,o7,w6,q9,un,t2,t1,y2,y,f3,high.w2]
   ·linarith only[q7,high.eq,lm,o9,ie,av,uv,t7,t8,w6,y2,y,q3,f3,ut,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[high.eq,w9,av,t7,t8,w8,o7,w6,w0,t4,t2,t1,y2,y,f3,cm,high.w2]
theorem cashG32x68p11897e1fef:MixRules62 .skip 32 ⟨1731521856,1176525461,-1704341222,360745012,989038132,1349767145,-368606339,0,141251002,5000,27476527,40484075,-467620194,100,38357282,0,34910785⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t1:=h.pay.pos;have t2:=h.q.he.1;have t4:=h.q.hv.1;have t5:=h.q.hv.2;have t6:=h.q.hc;have t7:=h.q.hL;have t9:=h.q.hr;have w4:=h.limit;have w6:=h.cz;have w7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q5,q6,f6,g9⟩|⟨q5,q6⟩|⟨q5,q6⟩|⟨q5,q6⟩|⟨q5,q6⟩
  ·linarith only[ezr,erz,kwz,h.q.hi,o7,w6,q6,g9,t9,t2,t6,t1,w7,uk]
  ·rcases h.noGPay with q3|⟨q3,q9⟩|q3
   ·rcases h.zeros60 with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩
    ·rcases h.cash67 with q2|⟨q2,j0⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[q5,q3,ezr,erz,t7,w6,h.q.ha,t4,t9,t2,t6,t1,q6,j0,w7]
    ·linarith only[q5,q3,h.so,t5,t7,w6,t4,t2,t6,t1,q6,ut,q1,w4,q8]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·exfalso;linarith only[q2,q1]
     ·exfalso;linarith only[q8,q2]
     ·linarith only[q5,f2,erz,t7,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1,q2]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
     ·linarith only[q5,t5,erz,t7,j0,q2,w6,t9,t2,t6,q6,ut,w7,q1,w4]
     ·linarith only[q5,t5,f2,erz,t7,q2,w6,t4,t9,t2,t6,q6,ut,w7,q1]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·exfalso;linarith only[q2,q1]
     ·exfalso;linarith only[q8,q2]
     ·linarith only[q5,q3,ezr,erz,t7,o7,w6,t9,un,t2,t6,q6,j3,w7,q2]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
     ·linarith only[q5,t5,erz,t7,j0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
    ·linarith only[q5,t5,f2,erz,t7,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
    ·rcases h.vCases with q2|⟨q2,j0,f1,j5,f8,g1⟩
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q1]
      ·exfalso;linarith only[q8,q4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,q3,erz,t7,w6,t9,t2,t6,q6,ut,j3,w7,q1,q0,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t9,t2,t6,q6,ut,w7,q1,w4,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,q3,erz,t7,w6,t9,t2,t6,q6,ut,j3,w7,q1,q0,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t9,t2,t6,q6,ut,w7,q1,w4,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
      ·linarith only[q5,t5,erz,t7,q4,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,q3,erz,t7,w6,t9,t2,t6,q6,ut,j3,w7,q1,q0,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,j9,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,q3,erz,t7,w6,t9,t2,t6,q6,ut,j3,w7,q1,q0,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,j9,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      exfalso;linarith only[q5,q2,q3,t5,f2,t2,vr,vw]
    ·rcases h.vCases with q2|⟨q2,j0,f1,j5,f8,g1⟩
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q1]
      ·exfalso;linarith only[q8,q4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,q3,erz,t7,w6,t9,t2,t6,q6,ut,j3,w7,q1,q0,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t9,t2,t6,q6,ut,w7,q1,w4,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,q3,erz,t7,w6,t9,t2,t6,q6,ut,j3,w7,q1,q0,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,j9,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
      ·linarith only[q5,t5,erz,t7,q4,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,q3,erz,t7,w6,t9,t2,t6,q6,ut,j3,w7,q1,q0,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,j9,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,q3,erz,t7,w6,t9,t2,t6,q6,ut,j3,w7,q1,q0,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,j9,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      exfalso;linarith only[q5,q2,q3,t5,f2,t2,vr,vw]
   ·rcases h.cash67 with q1|⟨q1,q8⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[q5,o9,ezr,av,erz,t7,w6,t4,t9,t2,t6,t1,q6,q8,w7]
   ·rcases h.zeros60 with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩
    ·rcases h.cash67 with q2|⟨q2,j0⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[q5,ezr,t5,av,erz,t7,w6,t4,t9,t2,t6,q6,j0,q3,w7]
    ·linarith only[q5,ezr,t5,uv,t7,o7,w6,un,t2,t6,q6,q3,w7,w4,q8]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·exfalso;linarith only[q2,q1]
     ·exfalso;linarith only[q8,q2]
     ·linarith only[q5,f2,erz,t7,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1,q2]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
     ·linarith only[q5,ezr,t5,erz,t7,q2,w6,t9,t2,t6,q6,ut,w7,q1,w4]
     ·linarith only[q5,t5,f2,erz,t7,q2,w6,t4,t9,t2,t6,q6,ut,w7,q1]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·exfalso;linarith only[q2,q1]
     ·exfalso;linarith only[q8,q2]
     ·linarith only[q5,ezr,erz,t7,h.q.hi,o7,w6,t9,un,t2,t6,q6,j3,w7,q2]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
     ·linarith only[q5,t5,erz,t7,j0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
    ·linarith only[q5,t5,f2,erz,t7,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
    ·rcases h.vCases with q2|⟨q2,j0,f1,j5,f8,g1⟩
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q1]
      ·exfalso;linarith only[q8,q4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,erz,t7,q4,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1,q0]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t9,t2,t6,q6,ut,w7,q1,w4,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,erz,t7,j7,q4,w6,t9,t2,t6,q6,ut,w7,q1,q0,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t9,t2,t6,q6,ut,w7,q1,w4,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
      ·linarith only[q5,t5,erz,t7,q4,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,erz,t7,q4,w6,t9,t2,t6,q6,ut,j3,w7,q1,q0,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,j9,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,erz,t7,q4,w6,t9,t2,t6,q6,ut,j3,w7,q1,q0,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,j9,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith only[q5,j0,q2,t7,h.q.hi,o7,w6,t2,t6,vr,q6,q3,j3,w7,g1]
    ·rcases h.vCases with q2|⟨q2,j0,f1,j5,f8,g1⟩
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q1]
      ·exfalso;linarith only[q8,q4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,erz,t7,q4,w6,t9,t2,t6,q6,ut,j3,w7,q1,q0,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t9,t2,t6,q6,ut,w7,q1,w4,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,erz,t7,j7,w6,t9,t2,t6,q6,ut,j3,w7,q1,q0,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,j9,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
      ·linarith only[q5,t5,erz,t7,q4,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,erz,t7,q4,w6,t9,t2,t6,q6,ut,j3,w7,q1,q0,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,j9,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,erz,t7,q4,w6,t9,t2,t6,q6,ut,j3,w7,q1,q0,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,j9,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,j3,w7,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,q6,ut,w7,q1,w4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith only[q5,j0,q2,t7,h.q.hi,o7,w6,t2,t6,vr,q6,j3,w7,g1,vw]
  ·rcases h.fix with q3|⟨q3,q9,j4⟩
   ·rcases h.noGPay with q1|⟨q1,q8⟩|q1
    ·linarith only[q5,q1,t5,erz,t7,w6,t4,t2,t6,t1,q6,ut,az,w7,q3]
    ·exfalso;linarith only[q1,q3]
    ·rcases h.zeros60 with ⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5⟩
     ·exfalso;linarith only[q2,q3]
     ·linarith only[q5,ezr,t5,uv,t7,o7,w6,un,t2,t6,q6,q1,w7,w4,j0]
     ·linarith only[q5,t5,erz,t7,w6,t4,t9,t2,t6,q6,ut,j5,w7,q3,w4]
     ·linarith only[q5,ezr,t5,erz,t7,w6,t9,t2,t6,q6,ut,j5,w7,q3,w4]
     ·linarith only[q5,t5,f1,erz,t7,w6,t4,t9,t2,t6,q6,ut,j5,w7,q3]
     ·linarith only[q5,ezr,t5,erz,t7,o7,w6,un,t2,t6,q6,q1,j5,w7,w4]
     ·linarith only[q5,ezr,t5,uv,erz,t7,o7,w6,un,t2,t6,q6,j5,w7,w4]
   ·rcases h.cash67 with q1|⟨q1,q8⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[q5,o9,ezr,t5,erz,t7,w6,h.q.ha,t4,t9,t2,t6,q6,q8,w7]
  ·rcases h.fix with q3|⟨q3,q9,j4⟩
   ·rcases h.noGPay with q1|⟨q1,q8⟩|q1
    ·exfalso;linarith only[q1,h.so,t5,h.b0,t4,t2,q5,az,hz.hw]
    ·exfalso;linarith only[q1,q3]
    ·linarith only[t5,erz,t7,w6,h.q.ha,t4,t9,t2,t6,q6,ut,q5,q1,w7,q3]
   ·rcases h.cash67 with q1|⟨q1,q8⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[o9,ezr,t5,erz,t7,w6,h.q.ha,t4,t9,t2,t6,q6,q5,q8,w7]
  ·linarith only[t5,uv,t7,kwz,w6,t2,t6,t1,kz,ut,q6,q5,w7,uk]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t1:=h.pay.pos;have t2:=h.q.he.1;have t7:=h.q.hL;have t8:=h.q.hi;have w6:=h.cz;have w7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,q6⟩|⟨q5,q6⟩|⟨q5,q6,f6⟩|⟨q5,q6,f6⟩|⟨q5,q6⟩
  ·rcases hf with q3|q3
   ·linarith only[o9,q6,ie,av,t7,t8,o7,w6,t1,hg,h.q.hK,q3,cm,w7,uk,h.q.he.2]
   ·linarith only[q6,q3,h.so,av,t7,t8,o7,w6,h.q.ha,h.q.hv.1,t2,t1,hg,q5,cm,w7]
  ·rcases h.far1 hg more q5 with q3|q3
   ·rcases hf with q1|q1
    ·linarith only[q5,h.so,ie,t7,t8,w6,t2,t1,hg,q6,ut,q1,cm,w7,um]
    ·rcases splitGap53 h.q.hp (by decide) (17) with q2|q2
     ·linarith only[q5,q1,h.so,ie,av,t7,h.b0,o7,w6,h.q.ha,h.q.hv.1,t1,hg,q6,cm,q2]
     ·linarith only[q5,q1,h.so,ie,av,t7,t8,w6,t2,t1,hg,q6,q2,ut,cm,w7]
   ·linarith only[q5,h.so,ie,t7,t8,w6,t2,t1,q6,q3,ut,cm,w7,gr,um]
  ·rcases id hp with q3|⟨q3,q9⟩|q3
   ·exfalso;linarith only[q5,q3]
   ·linarith only[ie,t8,w6,q9,t2,t1,hg,q5,ut,f6,cm,w7,gr,um,ef]
   ·linarith only[o9,her,ie,av,uv,t7,t8,w6,ut,q3,f6,cm,w7,gr,um,hw]
  ·linarith only[o9,ie,av,uv,t7,t8,w6,hg,f6,ut,q5,cm,w7,gr,um,hw]
  ·linarith only[o9,her,ie,av,uv,t7,h.b0,w6,q6,ut,q5,cm,w7,gr,um,hw]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t1:=h.pay.pos;have t2:=h.q.he.1;have t4:=h.q.hv.1;have t6:=h.q.hc;have t8:=h.q.hi;have w6:=h.cz;have w7:=h.bi;have w9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[w9,av,t8,o7,w6,hL,h.q.ha,t4,t2,t6,t1,hg,wax1,hs,q3,w7,wax0]
    ·linarith only[w9,ie,t8,w6,hL,t2,t6,t1,hg,wax1,ut,hs,q3,w7,wax0,um]
   ·rcases nu with q3|q3
    ·linarith only[w9,av,t8,o7,w6,h.q.ha,t4,t2,t6,t1,hg,wax1,wax3,hs,q3,w7,wax0]
    ·linarith only[w9,ie,t8,w6,t2,t6,t1,hg,wax1,wax3,ut,hs,q3,w7,wax0,um]
   ·rcases nu with q3|q3
    ·linarith only[w9,av,t8,o7,w6,h.q.ha,t4,t2,t6,t1,hg,wax1,hs,q3,wax3,w7,wax0]
    ·linarith only[w9,ie,t8,w6,t2,t6,t1,hg,wax1,ut,hs,wax3,q3,w7,wax0,um]
   ·linarith only[q7,w9,ie,t8,o7,w6,un,t2,t6,t1,ur,hs,wax0,wax2,w7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[y,w9,av,t8,o7,w6,hL,h.q.ha,t4,t2,t1,q7,hs,q3,cm,lmu,w7]
   ·linarith only[y,w9,ie,t8,o7,w6,un,t2,t1,q7,ur,hs,q3,cm,lmu,w7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t1:=h.pay.pos;have t2:=h.q.he.1;have t4:=h.q.hv.1;have t5:=h.q.hv.2;have t6:=h.q.hc;have t7:=h.q.hL;have t8:=h.q.hi;have w0:=h.q.ha;have w6:=h.cz;have w7:=h.bi;have w8:=h.b0;have w9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,f3⟩|⟨q7,f3⟩|⟨q7,f3⟩
  ·have extra:=mainY q7
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[wax0,high.eq,w9,t5,hw,w8,t4,w0,hg]
   ·exfalso;linarith only[wax0,high.eq,w9,t5,hw,w8,t4,w0,hg]
   ·linarith only[wax0,high.eq,w9,ie,av,hw,la,w8,o7,w6,wax1,t4,t6,t1,hg,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with q3|q3
    ·rcases step53 r (28) with q1|q1
     ·exfalso;linarith only[wax0,high.eq,w9,t5,w8,t4,w0,hg,q1]
     ·linarith only[wax0,high.eq,q1,w9,av,la,t7,w8,w6,t4,t6,t1,hg,wax1,ut,q3]
    ·rcases h.uCases with q1|⟨q1,q8,f2,j3,g5⟩
     ·linarith only[wax0,q7,w9,ie,t7,t8,o7,w6,t2,t6,t1,wax1,q3,w7,q1]
     ·rcases step53 r (30) with q2|q2
      ·exfalso;linarith only[wax0,high.eq,w9,ie,w8,t4,f2,hg,q3,q2]
      ·linarith only[wax0,q7,q2,w9,uv,t7,t8,w6,t2,t6,t1,q1,q8,wax1,w7]
   ·rcases step53 r (25) with q3|q3
    ·linarith only[wax0,high.eq,w9,ie,av,w8,o7,w6,wax1,t4,un,t6,t1,hg,wax3,q3]
    ·linarith only[wax0,q7,high.eq,q3,w9,ie,av,t8,w6,wax1,t2,t6,t1,wax3,ut,w7]
   ·rcases step53 r (22) with q3|q3
    ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
     ·exfalso;linarith only[wax0,high.eq,w9,t5,w8,t4,w0,hg,q1,h.q.he.2]
     ·exfalso;linarith only[wax0,high.eq,w9,ie,w8,t4,w0,hg,q1,q3]
    ·rcases h.uCases with q1|⟨q1,q8,f2,j3,g5⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with q2|q2
      ·rcases h.vCases with q4|⟨q4,j7,f7,g2,y3,y8⟩
       ·linarith only[wax0,high.eq,q3,la,t7,t8,w8,o7,w6,t6,t1,hg,wax2,q2,q4,q1]
       ·exfalso;linarith only[wax0,high.eq,j7,hg,g2,q2,h.q.he.2]
      ·rcases step53 w (42) with q4|q4
       ·linarith only[wax0,q7,ie,t7,t8,o7,w6,t2,t6,t1,wax2,q2,w7,q1,q4]
       ·rcases step53 k (21) with q0|q0
        ·linarith only[wax0,q7,w9,ie,t7,w8,o7,w6,t4,t6,t1,wax2,q2,q0,q1]
        ·linarith only[wax0,q7,q0,q4,w9,ie,t7,t8,o7,w6,t6,t1,wax2,w7,q1]
     ·rcases step53 k (21) with q2|q2
      ·rcases step53 e (0) with q4|q4
       ·exfalso;linarith only[wax0,high.eq,w9,ie,w8,t4,f2,hg,q2,q4]
       ·linarith only[wax0,high.eq,q4,w9,t7,w8,w6,t4,t6,t1,q8,f2,hg,wax2,q2,um]
      ·rcases h.fix with q4|⟨q4,j7,f7⟩
       ·exfalso;linarith only[q8,q4]
       ·rcases h.cash67 with q0|⟨q0,j9⟩
        ·exfalso;linarith only[q8,q0]
        ·rcases step53 r (24) with j2|j2
         ·exfalso;linarith only[wax0,high.eq,q2,f2,hg,j2]
         ·linarith only[wax0,q7,high.eq,q2,j2,t7,t8,w6,t2,t6,t1,wax2,j9,w7,j7,um]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,q9⟩|⟨q3,q9,j4,j8⟩|⟨q3,q9,j4,j8⟩|⟨q3,q9,j4,j8,f9⟩|⟨q3,q9,j4,j8,f9⟩
     ·rcases h.cash67 with q1|⟨q1,q8⟩
      ·exfalso;linarith only[q3,q1]
      ·rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
       ·linarith only[q7,high.eq,lm,o9,ie,av,t7,w6,w0,t6,y7,wax0,q8,q2,w7,high.w2]
       ·rcases h.uCases with q4|⟨q4,j7,f7,g2,y3⟩
        ·rcases splitGap53 h.modT (by decide) (26) with q0|q0
         ·rcases step53 k (34) with j2|j2
          ·linarith only[q7,high.eq,ie,t7,w6,t4,t6,y7,q2,high.w5,wax0,q8,q0,w7,j2,q4]
          ·linarith only[eq7,q7,high.eq,j2,ie,t7,t8,w6,t2,t6,y7,q2,q8,q0,w7,q4]
         ·rcases step53 k (34) with j2|j2
          ·linarith only[q7,high.eq,o9,ie,t7,w6,t4,t6,y7,q2,high.w5,wax0,q8,w7,j2,q4]
          ·rcases step53 T (110) with j1|j1
           ·rcases splitGap53 h.modT (by decide) (27) with j6|j6
            ·linarith only[eq7,q7,high.eq,j2,ie,t7,t8,w6,t2,t6,y7,q2,q8,j6,w7,q4]
            ·exfalso;linarith only[un,j6,j1]
           ·rcases splitGap53 h.modT (by decide) (27) with j6|j6
            ·exfalso;linarith only[j1,j6,q4]
            ·linarith only[eq7,q7,high.eq,o9,j2,ie,t7,t8,w6,t2,t6,y7,q2,j6,w7,q4]
        ·rcases splitGap53 h.q.hp (by decide) (11) with q0|q0
         ·linarith only[q7,high.eq,lm,o9,ie,uv,t7,w6,t6,q4,f7,y7,wax0,q8,q0,w7]
         ·linarith only[q7,high.eq,o9,ie,uv,t7,w6,t2,t6,q4,y7,q0,high.w5,wax0,q8,w7]
     ·rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
      ·linarith only[q7,high.eq,ie,t7,w6,w0,t4,t6,y7,ut,wax0,j8,q1,w7,q3,high.w2]
      ·rcases h.vCases with q2|⟨q2,j0,f1,j5,f8,g1⟩
       ·rcases step53 p (239) with q4|q4
        ·linarith only[q7,high.eq,ie,t7,q9,w6,t6,y7,q1,ut,wax0,j8,w7,q3,q2,q4]
        ·linarith only[q7,high.eq,q4,t7,q9,t8,w6,t2,t6,y7,q1,ut,wax0,w7,q3,q2]
       ·linarith only[q7,j0,q2,high.eq,ie,t7,t8,o7,w6,t6,y7,q1,wax0,j8,w7,g1]
     ·rcases h.vCases with q1|⟨q1,q8,f2,j3,g5,g7⟩
      ·linarith only[q7,high.eq,lm,t7,t8,w6,w0,t6,q9,y7,ut,wax0,j8,w7,q3,q1]
      ·exfalso;linarith only[q1,q8,t8,j4,h.q.he.2,high.w2]
     ·linarith only[q7,high.eq,lm,ie,t7,w6,t4,t2,t6,y7,ut,wax0,q9,j8,w7,q3]
     ·linarith only[q7,high.eq,lm,ie,t7,w6,t4,t2,t6,y7,ut,wax0,q9,j8,w7,q3]
    ·rcases h.mains60 high with ⟨q3,q9⟩|⟨q3,q9,j4,j8⟩|⟨q3,q9,j4,j8⟩|⟨q3,q9,j4,j8,f9⟩|⟨q3,q9,j4,j8,f9⟩
     ·rcases h.cash67 with q1|⟨q1,q8⟩
      ·exfalso;linarith only[q3,q1]
      ·linarith only[q7,high.eq,lm,o9,ie,av,t7,t8,w6,t2,t6,wax1,ge8,q8,w7,high.w2]
     ·linarith only[q7,high.eq,ie,t7,q9,w6,t4,t2,t6,wax1,ut,ge8,j8,w7,q3,high.w2]
     ·linarith only[q7,lm,ie,t7,t8,w6,t6,q9,wax1,ut,high.w5,ge8,j8,w7,q3,high.w2]
     ·linarith only[q7,high.eq,lm,ie,t7,w6,t4,t2,t6,wax1,ut,ge8,q9,j8,w7,q3]
     ·linarith only[q7,high.eq,lm,ie,t7,w6,t4,t2,t6,wax1,ut,ge8,q9,j8,w7,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[q7,high.eq,f3,lm,w9,av,la,t7,t8,o7,w6,t2,t1,y,w7,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q7 with q3|⟨q3,q9,j4⟩|q3
   ·linarith only[q7,high.eq,w9,av,la,t7,t8,w8,o7,w6,t4,t2,t1,y,f3,q3]
   ·linarith only[q7,high.eq,lm,w9,av,la,t8,o7,w6,q9,t2,t1,y,f3,w7,high.w2]
   ·linarith only[q7,high.eq,lm,o9,ie,av,t7,o7,w6,un,t2,y,q3,f3,w7,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,lm,w9,av,la,t7,t8,o7,w6,t2,t1,y,f3,cm,w7,high.w2]
theorem cashG256x68pb9177ed997:MixRules62 .skip 256 ⟨1726137347,1178321251,-1706040105,308905305,1042275835,-1351165141,-411672558,0,124931685,5000,27501945,40816631,-392002642,100,894040,52558944,25639517⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t2:=h.q.he.1;have t4:=h.q.hv.1;have t5:=h.q.hv.2;have t6:=h.q.hc;have t7:=h.q.hL;have t9:=h.q.hr;have w1:=h.q.hX;have w4:=h.limit;have w6:=h.cz;have w7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q5,q6,f6,g9⟩|⟨q5,q6⟩|⟨q5,q6⟩|⟨q5,q6⟩|⟨q5,q6⟩
  ·linarith only[q5,ezr,erz,ue,kwz,o7,w6,q6,f6,g9,t4,un,t6,h.pay.pos,w7]
  ·rcases h.noGPay with q3|⟨q3,q9⟩|q3
   ·exfalso;linarith only[q5,q3,h.so,t5,h.b0,t4,t2,az,hz.hw]
   ·rcases h.cash67 with q1|⟨q1,q8⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[q5,o9,ezr,t5,av,erz,t7,w6,t4,t9,t2,t6,w1,q6,q8,w7]
   ·rcases h.zeros60 with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩
    ·rcases h.cash67 with q2|⟨q2,j0⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[q5,ezr,ez,av,erz,t7,w6,t4,t9,t2,t6,w1,q6,j0,q3,w7]
    ·linarith only[q5,ezr,ez,uv,t7,h.q.hi,o7,w6,un,t6,w1,q6,q3,w7,w4,q8]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·exfalso;linarith only[q2,q1]
     ·exfalso;linarith only[q8,q2]
     ·linarith only[q5,ez,f2,erz,t7,w6,t4,t9,t6,w1,q6,ut,j3,w7,q1,q2]
     ·linarith only[q5,ez,erz,t7,q2,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
     ·linarith only[q5,t5,erz,t7,j0,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
     ·linarith only[q5,t5,f2,erz,t7,q2,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·exfalso;linarith only[q2,q1]
     ·exfalso;linarith only[q8,q2]
     ·linarith only[q5,ezr,t7,h.q.hi,o7,w6,t4,t9,un,t6,w1,q6,j3,w7,q2,hz.hw]
     ·linarith only[q5,ez,erz,t7,q2,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
     ·linarith only[q5,ezr,t5,erz,t7,q2,o7,w6,t4,un,t2,t6,w1,q6,w7,w4]
     ·linarith only[q5,ezr,t5,erz,t7,q2,o7,w6,t4,un,t2,t6,w1,q6,j3,w7]
     ·linarith only[q5,ezr,t5,erz,t7,q2,o7,w6,t4,un,t2,t6,w1,q6,w7,w4]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
    ·linarith only[q5,ez,t5,f2,erz,t7,w6,t4,t9,t6,w1,q6,ut,j3,w7,q1]
    ·rcases h.vCases with q2|⟨q2,j0,f1,j5,f8,g1⟩
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q1]
      ·exfalso;linarith only[q8,q4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,j3,w7,q1,q0]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t9,t6,w1,q6,ut,w7,q1,w4,q2,re]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,w1,q6,ut,j3,w7,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,erz,t7,j7,q4,w6,t9,t6,w1,q6,ut,w7,q1,q0,q2,re]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
       ·linarith only[q5,ez,erz,t7,j9,q0,w6,t9,t6,w1,q6,ut,w7,q1,w4,q2]
       ·linarith only[q5,ez,erz,t7,q0,w6,t9,t6,w1,q6,ut,j3,w7,q1,q2,hz.hw]
       ·linarith only[q5,ez,erz,t7,q0,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
       ·linarith only[q5,ez,erz,t7,q0,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
      ·linarith only[q5,ez,erz,t7,q4,w6,t9,t6,w1,q6,ut,j3,w7,q1,q2,hz.hw]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,erz,t7,q4,w6,t9,t6,w1,q6,ut,j3,w7,q1,q0,q2,re]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
       ·linarith only[q5,ez,erz,t7,j9,q0,w6,t9,t6,w1,q6,ut,w7,q1,w4,q2]
       ·linarith only[q5,ez,erz,t7,q0,w6,t9,t6,w1,q6,ut,j3,w7,q1,q2,hz.hw]
       ·linarith only[q5,ez,erz,t7,q0,w6,t9,t6,w1,q6,ut,w7,q1,w4,q2,hz.hw]
       ·linarith only[q5,ez,erz,t7,q0,w6,t9,t6,w1,q6,ut,w7,q1,w4,q2,hz.hw]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,erz,t7,q4,w6,t9,t6,w1,q6,ut,j3,w7,q1,q0,q2,re]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
       ·linarith only[q5,ez,erz,t7,j9,q0,w6,t9,t6,w1,q6,ut,w7,q1,w4,q2]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,w1,q6,ut,j3,w7,q1]
       ·linarith only[q5,ez,erz,t7,q0,w6,t9,t6,w1,q6,ut,w7,q1,w4,q2,hz.hw]
       ·linarith only[q5,ez,erz,t7,q0,w6,t9,t6,w1,q6,ut,w7,q1,w4,q2,hz.hw]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith only[q5,j0,q2,ve,t7,h.q.hi,o7,w6,t6,vr,w1,q6,q3,j3,w7,g1]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·exfalso;linarith only[q2,q1]
     ·exfalso;linarith only[q8,q2]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q1]
      ·exfalso;linarith only[q8,q4]
      ·linarith only[q5,ezr,erz,t7,q2,w6,t9,t6,w1,q6,ut,j3,w7,q1,q4,re]
      ·linarith only[q5,t5,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
      ·linarith only[q5,ez,erz,t7,j7,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
      ·linarith only[q5,ez,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,j3,w7,q1]
      ·linarith only[q5,ez,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
      ·linarith only[q5,ez,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q1]
      ·exfalso;linarith only[q8,q4]
      ·linarith only[q5,ezr,erz,t7,j0,w6,t9,t6,w1,q6,ut,j3,w7,q1,q4,re]
      ·linarith only[q5,ez,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
      ·linarith only[q5,t5,erz,t7,j7,w6,t4,t9,t6,w1,q6,ut,w7,q1,w4,hz.hw]
      ·linarith only[q5,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,j3,w7,q1,hz.hw]
      ·linarith only[q5,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,w7,q1,w4,hz.hw]
      ·linarith only[q5,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,w7,q1,w4,hz.hw]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t6,w1,q6,ut,j3,w7,q1,hz.hw]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q1]
      ·exfalso;linarith only[q8,q4]
      ·linarith only[q5,ezr,erz,t7,q2,o7,w6,t9,t6,w1,q6,ut,j3,w7,q4,re]
      ·linarith only[q5,ez,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
      ·linarith only[q5,t5,erz,t7,j7,w6,t4,t9,t6,w1,q6,ut,w7,q1,w4,hz.hw]
      ·linarith only[q5,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,j3,w7,q1,hz.hw]
      ·linarith only[q5,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,w7,q1,w4,hz.hw]
      ·linarith only[q5,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,w7,q1,w4,hz.hw]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q1]
      ·exfalso;linarith only[q8,q4]
      ·linarith only[q5,ezr,erz,t7,q2,w6,t9,t6,w1,q6,ut,j3,w7,q1,q4,re]
      ·linarith only[q5,ez,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1,w4]
      ·linarith only[q5,t5,erz,t7,j7,w6,t4,t9,t6,w1,q6,ut,w7,q1,w4,hz.hw]
      ·linarith only[q5,t5,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,j3,w7,q1]
      ·linarith only[q5,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,w7,q1,w4,hz.hw]
      ·linarith only[q5,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,w7,q1,w4,hz.hw]
  ·rcases h.noGPay with q3|⟨q3,q9⟩|q3
   ·exfalso;linarith only[q5,q3,h.so,t5,h.b0,t4,t2,az,hz.hw]
   ·rcases h.cash67 with q1|⟨q1,q8⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[q5,o9,ezr,t5,av,erz,t7,w6,t4,t9,t2,t6,w1,q6,q8,w7]
   ·linarith only[q5,ezr,ez,av,erz,t7,o7,w6,t4,t2,t6,w1,q6,ut,q3,w7]
  ·rcases h.noGPay with q3|⟨q3,q9⟩|q3
   ·exfalso;linarith only[q3,h.so,t5,h.b0,t4,t2,q5,az,hz.hw]
   ·linarith only[o9,ezr,ez,q9,erz,t7,w6,t4,t9,t2,t6,q6,w1,q5,az,w7]
   ·linarith only[ezr,ez,av,erz,t7,o7,w6,t4,t2,t6,q6,w1,ut,q5,q3,w7]
  ·linarith only[ez,uv,t7,kwz,h.q.hi,w6,t6,h.pay.pos,w1,kz,ut,q6,q5,w7,uk]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t1:=h.pay.pos;have t3:=h.q.he.2;have t5:=h.q.hv.2;have t7:=h.q.hL;have t8:=h.q.hi;have w1:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,q6⟩|⟨q5,q6⟩|⟨q5,q6,f6⟩|⟨q5,q6,f6⟩|⟨q5,q6⟩
  ·rcases hf with q3|q3
   ·linarith only[q6,h.so,t5,uv,t7,t8,o7,h.cz,t1,hg,w1,q3,cm,h.bi,uk,t3]
   ·linarith only[q6,q3,h.so,av,t7,t8,o7,h.cz,h.q.ha,h.q.hv.1,t1,hg,w1,q5,cm,h.bi,t3]
  ·linarith only[q5,her,h.so,t5,uv,t7,t8,o7,h.cz,t1,q6,w1,cm,h.bi,gr,t3]
  ·linarith only[her,h.so,t5,uv,t7,t8,o7,h.cz,t1,w1,q5,f6,cm,h.bi,gr,t3]
  ·linarith only[h.pay.floor,her,t5,av,uv,t7,t8,o7,h.cz,w1,f6,q5,cm,h.bi,gr,t3,hw]
  ·linarith only[h.pay.floor,her,t5,av,uv,t7,t8,o7,h.cz,q6,w1,q5,cm,h.bi,gr,t3,hw]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t1:=h.pay.pos;have t3:=h.q.he.2;have t4:=h.q.hv.1;have t6:=h.q.hc;have t8:=h.q.hi;have w6:=h.cz;have w7:=h.bi;have w9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[w9,av,hX,t8,o7,w6,hL,h.q.ha,t4,t6,t1,hg,wax1,hs,q3,w7,wax0,t3]
    ·linarith only[hk,w9,ie,uv,hX,w6,hL,t6,t1,hg,wax1,ut,hs,q3,w7,wax0,t3]
   ·rcases nu with q3|q3
    ·linarith only[w9,av,t8,o7,w6,wax2,h.q.ha,t4,t6,t1,hg,wax1,wax3,hs,q3,w7,wax0,t3]
    ·linarith only[hk,w9,ie,uv,w6,wax2,t6,t1,hg,wax1,wax3,ut,hs,q3,w7,wax0,t3]
   ·rcases nu with q3|q3
    ·linarith only[w9,av,t8,o7,w6,h.q.ha,t4,t6,t1,hg,wax2,wax1,hs,q3,wax3,w7,wax0,t3]
    ·linarith only[hk,w9,ie,uv,w6,t6,t1,hg,wax2,wax1,ut,hs,wax3,q3,w7,wax0,t3]
   ·rcases h.vCases with q3|⟨q3,q9,j4,j8,f9,o0⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith only[q7,hk,ue,o7,w6,un,t6,t1,wax1,wax0,wax2,w7,q3,uk,re,q1]
     ·rcases h.uCases with q2|⟨q2,j0,f1,j5,f8⟩
      ·rcases step53 i (0) with q4|q4
       ·rcases step53 k (0) with q0|q0
        ·exfalso;linarith only[q1,w9,h.b0,t4,q4,q0]
        ·linarith only[q7,hk,q0,q1,t8,o7,w6,t6,t1,wax1,wax0,wax2,w7,q3,q2,t3]
       ·linarith only[q7,hk,q4,w9,o7,w6,t6,t1,wax1,wax0,wax2,w7,q3,q2,t3,re]
      ·rcases h.cash67 with q4|⟨q4,j7⟩
       ·exfalso;linarith only[j0,q4]
       ·linarith only[q7,hk,h.q.hv.2,ue,w6,t6,t1,q2,f1,wax1,wax0,wax2,j7,w7,q3,uk,t3]
    ·have vr:=hv q3
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exfalso;linarith only[vr,q1,t3]
     ·linarith only[q7,q3,w9,t8,o7,w6,t6,t1,q1,wax1,hs,wax0,wax2,w7,o0,t3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[hk,y,w9,av,ue,t8,o7,w6,h.q.ha,t4,t1,q7,q3,cm,lmu,xmu,w7,t3]
   ·linarith only[hk,y,w9,uv,ue,t8,w6,t1,q7,rv,ut,q3,cm,lmu,xmu,w7,t3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t1:=h.pay.pos;have t3:=h.q.he.2;have t4:=h.q.hv.1;have t5:=h.q.hv.2;have t6:=h.q.hc;have t7:=h.q.hL;have t8:=h.q.hi;have w0:=h.q.ha;have w1:=h.q.hX;have w6:=h.cz;have w7:=h.bi;have w8:=h.b0;have w9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,f3⟩|⟨q7,f3⟩|⟨q7,f3⟩
  ·have extra:=mainY q7
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[wax0,high.eq,w9,t5,hw,w8,t4,w0,hg]
   ·exfalso;linarith only[wax0,high.eq,w9,t5,hw,w8,t4,w0,hg]
   ·linarith only[wax0,high.eq,w9,av,hw,la,w8,w6,wax1,t4,t6,t1,hg,w1,wax2,ut,t3]
   ·rcases h.uCases with q3|⟨q3,q9,j4,j8,f9⟩
    ·rcases step53 r (230) with q1|q1
     ·rcases splitGap53 h.q.hp (by decide) (114) with q2|q2
      ·exfalso;linarith only[wax0,high.eq,w9,t5,w8,t4,w0,hg,q2,t3]
      ·exfalso;linarith only[wax0,high.eq,w9,ie,w8,t4,w0,hg,q2,q1]
     ·rcases h.vCases with q2|⟨q2,j0,f1,j5,f8,g1⟩
      ·linarith only[wax0,high.eq,q1,w9,la,t7,t8,o7,w6,t6,t1,hg,w1,wax1,q2,q3,t3]
      ·rcases splitGap53 h.q.hp (by decide) (115) with q4|q4
       ·exfalso;linarith only[wax0,high.eq,j0,hg,j5,q4,t3]
       ·linarith only[wax0,q7,j0,q2,high.eq,o9,ie,t7,t8,o7,w6,t6,w1,wax1,q4,w7,q3]
    ·linarith only[wax0,high.eq,w9,uv,t7,t8,w6,t6,t1,q9,hg,j4,w1,wax1,w7,um,t3]
   ·rcases h.uCases with q3|⟨q3,q9,j4,j8,f9⟩
    ·linarith only[wax0,high.eq,av,la,wax2,t8,w8,o7,w6,wax1,w0,t6,t1,hg,wax3,q3,t3]
    ·linarith only[wax0,high.eq,w9,uv,wax2,t8,w6,wax1,t6,t1,q9,hg,j4,wax3,w7,um,t3]
   ·rcases h.uCases with q3|⟨q3,q9,j4,j8,f9⟩
    ·rcases step53 r (179) with q1|q1
     ·rcases step53 i (0) with q2|q2
      ·exfalso;linarith only[wax0,high.eq,w9,w8,t4,w0,hg,q2,q1]
      ·rcases step53 r (178) with q4|q4
       ·exfalso;linarith only[wax0,high.eq,w9,t5,w8,t4,w0,hg,q4]
       ·rcases step53 w (333) with q0|q0
        ·linarith only[wax0,q7,q2,q4,t5,t7,o7,w6,wax1,t6,t1,wax2,w7,q3,t3,q0]
        ·exfalso;linarith only[wax0,q0,w9,t5,w8,t4,q1]
     ·rcases h.vCases with q2|⟨q2,j0,f1,j5,f8,g1⟩
      ·rcases h.highCash64 high with ⟨q4,j7⟩|q4|⟨q4,j7,f7,g2⟩|⟨q4,j7,f7,g2⟩
       ·linarith only[wax0,q7,q1,w9,t7,t8,w6,wax1,t6,t1,q4,wax2,w7,q2,q3,t3]
       ·linarith only[wax0,q7,high.eq,q1,t7,t8,o7,w6,wax1,t6,t1,wax2,w7,q4,q2,q3,t3]
       ·linarith only[wax0,high.eq,w9,t7,t8,o7,w6,wax1,t6,t1,j7,hg,wax2,w7,q2,q3,t3]
       ·linarith only[wax0,high.eq,o9,w9,t5,t7,w8,o7,w6,wax1,t4,t6,hg,wax2,f7,q3,t3]
      ·rcases step53 r (180) with q4|q4
       ·exfalso;linarith only[wax0,high.eq,j0,hg,j5,q4]
       ·linarith only[wax0,q7,j0,q2,high.eq,q4,t7,t8,o7,w6,wax1,t6,t1,wax2,w7,q3,t3]
    ·linarith only[wax0,high.eq,w9,uv,t7,t8,w6,wax1,t6,t1,q9,hg,j4,wax2,w7,um,t3]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,q9⟩|⟨q3,q9,j4,j8⟩|⟨q3,q9,j4,j8⟩|⟨q3,q9,j4,j8,f9⟩|⟨q3,q9,j4,j8,f9⟩
     ·rcases h.cash67 with q1|⟨q1,q8⟩
      ·exfalso;linarith only[q3,q1]
      ·rcases h.vCases with q2|⟨q2,j0,f1,j5,f8,g1⟩
       ·rcases splitGap53 h.q.hp (by decide) (84) with q4|q4
        ·exfalso;linarith only[lm,t5,t4,w0,hg,q4,t3]
        ·rcases h.uCases with q0|⟨q0,j9,g3,y1,o1⟩
         ·rcases step53 T (867) with j2|j2
          ·rcases splitGap53 h.modT (by decide) (216) with j1|j1
           ·rcases step53 p (798) with j6|j6
            ·rcases step53 b (0) with f0|f0
             ·rcases step53 i (0) with f4|f4
              ·exfalso;linarith only[high.eq,q7,lm,o9,h.q.he.1,high.w5,wax0,f4,j6]
              ·linarith only[q7,high.eq,lm,f4,t7,w6,t6,w1,y7,q4,wax0,q8,j1,f0,q2,q0,t3]
             ·rcases step53 p (795) with f4|f4
              ·rcases step53 a (1) with f5|f5
               ·exfalso;linarith only[q7,high.eq,f0,ie,t4,un,q4,wax0,q8,j1,w7,f5,f4]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with g4|g4
                ·exfalso;linarith only[f5,g4,ay]
                ·rcases step53 k (276) with g6|g6
                 ·exfalso;linarith only[high.eq,q7,lm,t5,ie,t4,wax0,g6]
                 ·linarith only[eq7,q7,high.eq,f0,g6,t7,w6,t6,w1,y7,q8,j1,w7,q2,q0,t3,f4]
              ·rcases step53 k (276) with f5|f5
               ·exfalso;linarith only[high.eq,q7,lm,t5,ie,t4,wax0,f5]
               ·linarith only[eq7,q7,high.eq,f0,f5,t7,w6,t6,w1,y7,q8,j1,w7,q2,q0,t3,j6]
            ·rcases step53 b (0) with f0|f0
             ·rcases splitGap53 h.modT (by decide) (214) with f4|f4
              ·linarith only[q7,high.eq,lm,t7,t8,w6,t6,w1,y7,q4,wax0,q8,f4,f0,q2,q0,t3]
              ·rcases step53 k (277) with f5|f5
               ·linarith only[q7,high.eq,lm,j6,t7,w6,t6,w1,y7,q4,wax0,q8,f0,q2,f5,q0,t3]
               ·linarith only[eq7,q7,high.eq,o9,f5,t7,t8,w6,w0,t6,w1,y7,q8,f0,q2,q0,t3]
             ·rcases step53 k (276) with f4|f4
              ·exfalso;linarith only[high.eq,q7,lm,t5,ie,t4,wax0,f4]
              ·linarith only[eq7,q7,high.eq,f0,f4,t7,w6,t6,w1,y7,q4,q8,j1,w7,q2,q0,t3]
           ·exfalso;linarith only[un,j1,j2]
          ·rcases step53 k (276) with j1|j1
           ·exfalso;linarith only[high.eq,q7,lm,t5,ie,t4,wax0,j1]
           ·rcases step53 p (795) with j6|j6
            ·rcases step53 b (0) with f0|f0
             ·linarith only[eq7,q7,high.eq,o9,j1,j2,t7,w6,t6,w1,y7,q4,f0,q2,q0,t3,j6]
             ·rcases step53 T (871) with f4|f4
              ·rcases splitGap53 h.modT (by decide) (217) with f5|f5
               ·linarith only[eq7,q7,high.eq,f0,j1,t7,w6,t6,w1,y7,q8,f5,w7,q2,q0,t3,j6]
               ·exfalso;linarith only[un,f5,f4]
              ·linarith only[eq7,q7,high.eq,o9,f0,j1,f4,t7,w6,t6,w1,y7,q4,w7,q2,q0,t3]
            ·rcases step53 b (0) with f0|f0
             ·linarith only[q7,high.eq,lm,o9,j6,j2,t7,w6,t6,w1,y7,q4,wax0,f0,q2,q0,t3]
             ·linarith only[eq7,q7,high.eq,f0,j1,j6,t7,w6,t6,w1,y7,q4,q8,w7,q2,q0,t3]
         ·rcases splitGap53 h.q.hp (by decide) (85) with j2|j2
          ·exfalso;linarith only[lm,t5,t4,hg,g3,j2,t3]
          ·linarith only[q7,high.eq,o9,t5,ie,t7,w6,t6,w1,y7,j2,high.w5,wax0,q8,w7,q2,um]
       ·exfalso;linarith only[q3,f8]
     ·rcases splitGap53 h.q.hp (by decide) (84) with q1|q1
      ·exfalso;linarith only[lm,t5,t4,w0,hg,q1,t3]
      ·rcases h.vCases with q2|⟨q2,j0,f1,j5,f8,g1⟩
       ·rcases step53 p (2078) with q4|q4
        ·linarith only[q7,high.eq,t5,t7,q9,w6,t4,t6,w1,y7,ut,wax0,j8,w7,q3,t3,q4]
        ·rcases step53 a (0) with q0|q0
         ·linarith only[q7,high.eq,lm,ie,t7,w6,t6,w1,y7,q1,ut,wax0,j8,w7,q3,q0,q2]
         ·linarith only[q7,high.eq,q0,q4,t7,q9,w6,t6,w1,y7,ut,wax0,j4,w7,q3,q2,t3]
       ·linarith only[q7,j0,q2,high.eq,t5,t7,o7,w6,t6,w1,y7,wax0,j8,w7,g1,t3,high.w2]
     ·rcases h.vCases with q1|⟨q1,q8,f2,j3,g5,g7⟩
      ·rcases step53 b (0) with q2|q2
       ·rcases step53 i (0) with q4|q4
        ·rcases step53 k (277) with q0|q0
         ·exfalso;linarith only[high.eq,q7,lm,q9,wax0,q4,q1,q0]
         ·linarith only[eq7,q7,high.eq,q0,t7,t8,w6,w0,t6,w1,y7,ut,j8,q2,q3,q1,t3]
        ·exfalso;linarith only[q4,q9,q1,t3]
       ·exfalso;linarith only[q2,q9,w7,q1,t3]
      ·exfalso;linarith only[q1,q8,t8,j4,t3,high.w2]
     ·linarith only[q7,high.eq,lm,ie,t7,w6,t4,t6,w1,y7,ut,wax0,q9,j8,w7,q3,t3]
     ·linarith only[q7,high.eq,lm,ie,t7,w6,t4,t6,w1,y7,ut,wax0,q9,j8,w7,q3,t3]
    ·rcases h.mains60 high with ⟨q3,q9⟩|⟨q3,q9,j4,j8⟩|⟨q3,q9,j4,j8⟩|⟨q3,q9,j4,j8,f9⟩|⟨q3,q9,j4,j8,f9⟩
     ·rcases h.cash67 with q1|⟨q1,q8⟩
      ·exfalso;linarith only[q3,q1]
      ·linarith only[q7,high.eq,lm,o9,t5,av,uv,t7,w6,t6,wax1,w1,ge8,q8,w7,t3,high.w2]
     ·linarith only[q7,high.eq,t5,t7,w6,t4,t6,wax1,w1,ut,ge8,j4,j8,w7,q3,t3,high.w2]
     ·linarith only[q7,high.eq,t5,uv,t7,w6,t6,wax1,w1,ut,high.w5,ge8,j8,w7,q3,t3,high.w2]
     ·linarith only[q7,high.eq,lm,ie,t7,w6,t4,t6,wax1,w1,ut,ge8,q9,j8,w7,q3,t3]
     ·linarith only[q7,high.eq,lm,t5,ie,t7,w6,t4,t6,wax1,w1,ut,ge8,q9,j8,w7,q3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q7 with q3|⟨q3,q9⟩|q3
   ·linarith only[q7,high.eq,f3,w9,av,la,t7,t8,w8,w6,t4,t1,w1,y,ut,q3,t3]
   ·linarith only[q3,q7,high.eq,f3,w9,av,la,t8,w8,w6,q9,t4,t1,w1,y,ut,t3]
   ·linarith only[q7,high.eq,f3,lm,o9,ie,av,t7,o7,w6,w0,w1,y,q3,w7,t3,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q7 with q3|⟨q3,q9,j4⟩|q3
   ·linarith only[q7,high.eq,w9,av,la,t7,t8,w8,w6,t4,t1,w1,y,f3,ut,q3,t3]
   ·rcases h.vCases with q1|⟨q1,q8,f2,j3,g5,g7⟩
    ·rcases h.uCases with q2|⟨q2,j0,f1,j5,f8⟩
     ·rcases splitGap53 h.q.hp (by decide) (255) with q4|q4
      ·exfalso;linarith only[q7,lm,t5,t4,w0,q4,t3]
      ·rcases h.highCash64 high with ⟨q0,j9⟩|q0|⟨q0,j9,g3,y1⟩|⟨q0,j9,g3,y1⟩
       ·rcases splitGap53 h.modT (by decide) (0) with j2|j2
        ·exfalso;linarith only[q0,j2,q2]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j1|j1
         ·rcases step53 r (512) with j6|j6
          ·linarith only[q3,q7,j4,t8,w6,q9,t4,t1,y,q4,f3,j2,w7,j6,q2,high.w2]
          ·linarith only[q3,q7,high.eq,j6,j4,t8,w6,q9,t1,y,f3,j2,j1,w7,ay,q1,q2,t3]
         ·rcases step53 k (512) with j6|j6
          ·linarith only[q3,q7,high.eq,lm,w9,j4,w6,q9,t4,t1,y,j1,f3,j2,ya,j6,q2,t3]
          ·linarith only[q3,q7,high.eq,j6,j4,t8,w6,q9,t1,y,j1,f3,j2,ya,w7,q1,q2,t3]
       ·rcases h.mains60 high with ⟨j2,g0⟩|⟨j2,g0,g8,y5⟩|⟨j2,g0,g8,y5⟩|⟨j2,g0,g8,y5,y6⟩|⟨j2,g0,g8,y5,y6⟩
        ·rcases splitGap53 h.modT (by decide) (0) with j1|j1
         ·exfalso;linarith only[j2,j1,q2]
         ·rcases step53 r (512) with j6|j6
          ·linarith only[q3,q7,j4,t8,w6,q9,t4,t1,y,q4,f3,j1,w7,j6,q2,high.w2]
          ·linarith only[q3,q7,high.eq,j6,j4,t8,w6,q9,t1,y,f3,j1,w7,q0,q1,q2,t3]
        ·rcases step53 r (512) with j1|j1
         ·linarith only[q3,q7,j4,t8,o7,w6,q9,t4,t1,y,q4,f3,w7,j1,q2,high.w2]
         ·linarith only[q3,q7,high.eq,j1,j4,t8,o7,w6,q9,t1,y,f3,w7,q0,q1,q2,t3]
        ·rcases step53 w (1024) with j1|j1
         ·linarith only[q3,q7,high.eq,j4,t8,o7,w6,q9,t1,y,q4,f3,g8,w7,q1,q2,j1]
         ·exfalso;linarith only[q3,high.eq,q7,j1,w9,w8,t4,g0,q4,q0]
        ·exfalso;linarith only[high.eq,lm,ie,t4,g0,q0]
        ·exfalso;linarith only[high.eq,lm,ie,t4,g0,q0]
       ·linarith only[q3,q7,high.eq,t5,ie,j4,o7,w6,q9,t1,j9,y,f3,g3,w7,q1,q2]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j2|j2
        ·exfalso;linarith only[j9,j2,ay]
        ·rcases step53 k (512) with j1|j1
         ·rcases step53 i (0) with j6|j6
          ·exfalso;linarith only[q3,high.eq,q7,w9,w8,t4,j9,j6,j1]
          ·linarith only[q3,q7,j6,w9,j4,o7,w6,q9,t1,y,q4,f3,w7,q1,q2,t3]
         ·linarith only[q3,q7,high.eq,j1,j4,t8,o7,w6,q9,t1,j9,y,f3,w7,q1,q2,t3]
     ·rcases splitGap53 h.q.hp (by decide) (256) with q4|q4
      ·exfalso;linarith only[q7,lm,t5,t4,f1,q4,t3]
      ·linarith only[q3,q7,w9,j4,t8,w6,q9,t1,j0,y,q4,f3,w7,q1,um,t3]
    ·rcases splitGap53 h.q.hp (by decide) (256) with q2|q2
     ·exfalso;linarith only[q1,high.eq,q7,q8,t5,q2,t3,high.w2]
     ·linarith only[q3,q7,q8,q1,high.eq,o9,ie,j4,t8,o7,w6,q9,y,q2,f3,w7,g7]
   ·linarith only[q7,high.eq,lm,o9,ie,av,t7,o7,w6,w0,w1,y,q3,f3,w7,t3,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,lm,w9,av,la,t7,t8,w6,t1,w1,y,ut,f3,cm,w7,t3,high.w2]
theorem cashA256x68p95f3ae9b55:Rules53 .a 256 ⟨1571799652,1229824034,-1695153956,485738397,905521193,-1391243589,0,0,419989068,2427798556,28230416,42026393,-831276806,209424966,52461058,32625470,34904144⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t1:=h.pay.pos;have t2:=h.q.he.1;have t3:=h.q.he.2;have t4:=h.q.hv.1;have t5:=h.q.hv.2;have t6:=h.q.hc;have t7:=h.q.hL;have t8:=h.q.hi;have t9:=h.q.hr;have w1:=h.q.hX;have w4:=h.limit;have w6:=h.cz;have w7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q5,q6,f6,g9⟩|⟨q5,q6,f6,g9,o5⟩|⟨q5,q6⟩|⟨q5,q6,f6⟩|⟨q5,q6⟩|⟨q5,q6,f6⟩|⟨q5,q6,f6⟩|⟨q5,q6⟩
  ·linarith only[q5,ezr,h.so,erz,ue,t8,w6,q6,f6,g9,un,t6,t1,o7,w7]
  ·linarith only[q5,ezr,h.so,erz,ue,t8,q6,f6,un,t6,t1,o7,g9,o5,w7]
  ·rcases h.noGPay with q3|⟨q3,q9⟩|q3
   ·exfalso;linarith only[q5,q3,h.so,t5,h.b0,t4,t2,az,hz.hw]
   ·rcases h.cash67 with q1|⟨q1,q8⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[q5,o9,ezr,ez,erz,t7,w6,t4,t9,t6,w1,q6,q8,az,w7,hz.hw]
   ·rcases h.zeros60 with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩
    ·rcases h.cash67 with q2|⟨q2,j0⟩
     ·exfalso;linarith only[q1,q2]
     ·linarith only[q5,ezr,ez,erz,t7,w6,t4,t9,t6,w1,q6,j0,q3,az,w7,hz.hw]
    ·linarith only[q5,ezr,ez,t7,w6,t4,un,t6,o7,w1,q6,q3,w7,w4,q8,t3]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·exfalso;linarith only[q2,q1]
     ·exfalso;linarith only[q8,q2]
     ·linarith only[q5,ez,f2,erz,t7,w6,t4,t9,t6,w1,q6,ut,j3,w7,q2,q1]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t2,t6,w1,q6,ut,w7,w4,q1]
     ·linarith only[q5,ezr,t5,erz,t7,j0,w6,t4,un,t2,t6,o7,w1,q6,w7,w4]
     ·linarith only[q5,t5,f2,erz,t7,q2,w6,t4,t9,t2,t6,w1,q6,ut,w7,q1]
     ·linarith only[q5,ezr,t5,erz,t7,q2,w6,t4,un,t2,t6,o7,w1,q6,w7,w4]
     ·linarith only[q5,ezr,t5,erz,t7,q2,w6,t4,un,t2,t6,o7,w1,q6,w7,w4]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·exfalso;linarith only[q2,q1]
     ·exfalso;linarith only[q8,q2]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q1]
      ·exfalso;linarith only[q8,q4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,erz,t7,q4,w6,t9,t2,t6,w1,q6,ut,j3,w7,hz.hw,q0,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t9,t2,t6,w1,q6,ut,w7,w4,hz.hw,q1]
       ·linarith only[q5,ezr,erz,t7,j9,q0,w6,t9,un,t6,o7,w1,q6,w7,w4,q2]
       ·linarith only[q5,ezr,t5,erz,t7,q0,w6,t9,t6,w1,q6,ut,j3,w7,q2,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t6,w1,q6,ut,w7,w4,q2,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t6,w1,q6,ut,w7,w4,q2,q1]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,ezr,erz,t7,j7,w6,t9,t6,w1,q6,ut,j3,w7,q0,q2,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t9,t2,t6,w1,q6,ut,w7,w4,hz.hw,q1]
       ·linarith only[q5,t5,erz,t7,j9,q0,w6,t9,t6,w1,q6,ut,w7,w4,q2,q1]
       ·linarith only[q5,ezr,t5,erz,t7,q0,w6,t9,t6,w1,q6,ut,j3,w7,q2,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t6,w1,q6,ut,w7,w4,q2,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t9,t6,w1,q6,ut,w7,w4,hz.hw,q2,q1]
      ·linarith only[q5,ezr,t5,erz,t7,q4,w6,t9,t6,w1,q6,ut,j3,w7,q2,q1]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,ezr,erz,t7,q4,w6,t9,t6,w1,q6,ut,j3,w7,q0,q2,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t9,t2,t6,w1,q6,ut,w7,w4,hz.hw,q1]
       ·linarith only[q5,t5,erz,t7,j9,w6,t4,t9,t6,w1,q6,ut,w7,w4,q2,q1]
       ·linarith only[q5,ezr,t5,erz,t7,q0,w6,t9,t6,w1,q6,ut,j3,w7,q2,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t6,w1,q6,ut,w7,w4,q2,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t6,w1,q6,ut,w7,w4,q2,q1]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q1]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[q5,ezr,erz,t7,q4,w6,t9,t6,w1,q6,ut,j3,w7,q0,q2,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t2,t6,w1,q6,ut,w7,w4,q1]
       ·linarith only[q5,t5,erz,t7,j9,w6,t9,t6,w1,q6,ut,w7,w4,hz.hw,q2,q1]
       ·linarith only[q5,ezr,t5,erz,t7,q0,w6,t9,t6,w1,q6,ut,j3,w7,q2,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t6,w1,q6,ut,w7,w4,q2,q1]
       ·linarith only[q5,t5,erz,t7,q0,w6,t4,t9,t6,w1,q6,ut,w7,w4,q2,q1]
     ·linarith only[q5,ezr,erz,t7,t8,w6,t4,un,t6,o7,w1,q6,j3,w7,q2,t3]
    ·linarith only[q5,ezr,ez,f2,erz,t7,w6,t4,t6,o7,w1,q6,ut,j3,w7,hz.hw]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·exfalso;linarith only[q2,q1]
     ·exfalso;linarith only[q8,q2]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q1]
      ·exfalso;linarith only[q8,q4]
      ·linarith only[q5,erz,t7,q2,w6,t4,t9,t2,t6,w1,q6,ut,j3,w7,q4,q1]
      ·linarith only[q5,ez,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,ezr,erz,t7,j7,q4,w6,t4,t9,un,t6,o7,w1,q6,w7,w4]
      ·linarith only[q5,ez,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,j3,w7,q1]
      ·linarith only[q5,ez,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,ez,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,w4,q1]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q1]
      ·exfalso;linarith only[q8,q4]
      ·linarith only[q5,ezr,erz,t7,j0,q2,w6,t4,t9,t6,w1,q6,ut,w7,q4,q1]
      ·linarith only[q5,t5,erz,t7,q4,w6,t9,t2,t6,w1,q6,ut,w7,w4,hz.hw,q1]
      ·linarith only[q5,ez,erz,t7,j7,q4,w6,t9,t2,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,ez,t5,erz,t7,q4,w6,t9,t6,w1,q6,ut,j3,w7,hz.hw,q1]
      ·linarith only[q5,ez,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,ez,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,w7,w4,q1]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t6,w1,q6,ut,j3,w7,hz.hw,q1]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q1]
      ·exfalso;linarith only[q8,q4]
      ·linarith only[q5,ezr,erz,t7,q2,w6,t9,t6,w1,q6,ut,j3,w7,q4,re,q1]
      ·linarith only[q5,ez,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,ez,t5,erz,t7,j7,w6,t4,t9,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,t5,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,j3,w7,q1]
      ·linarith only[q5,ez,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,ez,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,w7,w4,q1]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q1]
      ·exfalso;linarith only[q8,q4]
      ·linarith only[q5,ezr,erz,t7,q2,w6,t9,t6,w1,q6,ut,j3,w7,q4,re,q1]
      ·linarith only[q5,ez,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,ez,t5,erz,t7,j7,w6,t4,t9,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,t5,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,j3,w7,q1]
      ·linarith only[q5,ez,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,ez,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,w7,w4,q1]
    ·rcases h.zero67 with q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·exfalso;linarith only[q2,q1]
     ·exfalso;linarith only[q8,q2]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q1]
      ·exfalso;linarith only[q8,q4]
      ·linarith only[q5,erz,t7,q2,w6,t4,t9,t2,t6,w1,q6,ut,j3,w7,q4,q1]
      ·linarith only[q5,ez,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,ezr,erz,t7,j7,q4,w6,t4,t9,un,t6,o7,w1,q6,w7,w4]
      ·linarith only[q5,ez,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,j3,w7,q1]
      ·linarith only[q5,ez,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,ez,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,w4,q1]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q1]
      ·exfalso;linarith only[q8,q4]
      ·linarith only[q5,ezr,erz,t7,j0,w6,t4,t9,t6,w1,q6,ut,j3,w7,q4,q1]
      ·linarith only[q5,t5,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,ez,erz,t7,j7,q4,w6,t9,t2,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,j3,w7,hz.hw,q1]
      ·linarith only[q5,ez,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,ez,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,w7,w4,q1]
     ·linarith only[q5,t5,erz,t7,q2,w6,t4,t9,t6,w1,q6,ut,j3,w7,hz.hw,q1]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q1]
      ·exfalso;linarith only[q8,q4]
      ·linarith only[q5,ezr,erz,t7,q2,w6,t9,t6,w1,q6,ut,j3,w7,q4,re,q1]
      ·linarith only[q5,ez,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,ez,t5,erz,t7,j7,w6,t4,t9,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,j3,w7,hz.hw,q1]
      ·linarith only[q5,ez,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,ez,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,w7,w4,q1]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q1]
      ·exfalso;linarith only[q8,q4]
      ·linarith only[q5,ezr,erz,t7,q2,w6,t9,t6,w1,q6,ut,j3,w7,q4,re,q1]
      ·linarith only[q5,ez,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,ez,t5,erz,t7,j7,w6,t4,t9,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,t5,erz,t7,q4,w6,t4,t9,t2,t6,w1,q6,ut,j3,w7,q1]
      ·linarith only[q5,ez,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,w7,w4,q1]
      ·linarith only[q5,ez,t5,erz,t7,q4,w6,t4,t9,t6,w1,q6,ut,w7,w4,q1]
  ·linarith only[q5,o9,ezr,ez,erz,t7,t9,t6,q6,w1,f6,az,rb,w7,hz.hw,re]
  ·linarith only[o9,ezr,ez,erz,t7,w6,t9,t6,w1,q6,q5,az,rb,w7,hz.hw,re]
  ·rcases h.fix with q3|⟨q3,q9,j4⟩
   ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
    ·exfalso;linarith only[q5,ez,kwz,t4,q1]
    ·rcases h.neg hz with q2|⟨q2,j0⟩
     ·rcases h.vCases with q4|⟨q4,j7,f7,g2,y3,y8⟩
      ·linarith only[q5,h.so,t7,q6,t8,w6,t6,t1,f6,q1,ut,w7,q4,t3,q3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
       linarith only[q5,q4,ve,t7,q6,t8,w6,q2,t6,t1,o7,g2,f6,w7,y8]
     ·linarith only[q5,ez,t7,q6,t8,w6,t6,t1,f6,q1,ut,w7,q2,j0,q3]
   ·rcases h.cash67 with q1|⟨q1,q8⟩
    ·exfalso;linarith only[q3,q1]
    ·rcases h.uCases with q2|⟨q2,j0,f1,j5,f8⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with q4|q4
      ·exfalso;linarith only[q5,ez,kwz,t4,q4]
      ·linarith only[q5,h.so,t7,q6,t8,w6,t6,t1,q3,f6,q4,w7,q9,q2,t3]
     ·rcases splitGap53 h.q.hp (by decide) (31) with q4|q4
      ·exfalso;linarith only[q5,ez,kwz,t4,q4]
      ·rcases step53 T (10) with q0|q0
       ·linarith only[q5,t7,q6,t8,w6,t6,q2,f1,f6,q4,q8,w7,q9,uk,t3,q0]
       ·rcases splitGap53 h.modT (by decide) (2) with j2|j2
        ·exfalso;linarith only[q0,j2,um]
        ·linarith only[t7,q6,t8,w6,t6,t1,f6,q4,j2,w7,q9,uk,um,t3]
  ·linarith only[q5,ez,uv,t7,kwz,t8,t6,t1,q6,w1,f6,ut,w7,uk,um]
  ·linarith only[ez,q6,uv,t7,kwz,t8,w6,t6,t1,w1,ut,q5,w7,uk,um]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t1:=h.pay.pos;have t7:=h.q.hL;have t8:=h.q.hi;have w1:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q5,q6⟩|⟨q5,q6,f6⟩|⟨q5,q6,f6⟩|⟨q5,q6⟩
  ·rcases hf with q3|q3
   ·linarith only[q6,h.q.hv.2,ie,uv,t7,t8,h.cz,t1,o7,hg,w1,q3,cm,h.bi,uk]
   ·linarith only[q6,q3,h.so,av,t7,t8,h.b0,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,t1,o7,hg,w1,q5,cm]
  ·rcases hf with q3|q3
   ·linarith only[h.so,ie,uv,t7,q5,t8,h.cz,t1,hg,w1,f6,ut,q3,cm,h.bi,um]
   ·linarith only[q3,h.so,av,t7,t8,h.b0,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,t1,o7,hg,w1,f6,q6,cm]
  ·linarith only[q5,her,h.so,ie,t8,h.cz,q6,t1,hg,w1,f6,ut,cm,h.bi,gr,um]
  ·linarith only[h.pay.floor,her,ie,av,uv,t7,t8,h.cz,w1,q6,ut,q5,cm,h.bi,gr,hw,um]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t1:=h.pay.pos;have t2:=h.q.he.1;have t6:=h.q.hc;have t8:=h.q.hi;have w6:=h.cz;have w7:=h.bi;have w9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[hk,w9,av,hX,t8,h.b0,w6,hL,h.q.ha,h.q.hv.1,t2,t6,t1,o7,hg,wax1,q3,wax0]
    ·linarith only[hk,w9,ie,uv,hX,t8,w6,hL,t6,t1,hg,wax1,ut,q3,w7,wax0,um]
   ·rcases nu with q3|q3
    ·linarith only[hk,w9,av,t8,h.b0,w6,wax2,h.q.ha,h.q.hv.1,t2,t6,t1,o7,hg,wax3,wax1,q3,wax0]
    ·linarith only[hk,w9,ie,uv,t8,w6,wax2,t6,t1,hg,wax3,wax1,ut,q3,w7,wax0,um]
   ·rcases nu with q3|q3
    ·linarith only[hk,w9,av,t8,h.b0,w6,h.q.ha,h.q.hv.1,t2,t6,t1,o7,hg,wax2,wax1,q3,wax3,wax0]
    ·linarith only[hk,w9,ie,uv,t8,w6,t6,t1,hg,wax2,wax1,ut,wax3,q3,w7,wax0,um]
   ·linarith only[q7,hk,w9,ie,t8,w6,un,t6,t1,o7,wax2,rv,ur,wax1,wax0,w7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[hk,y,w9,av,t8,w6,h.q.ha,t2,t1,o7,q7,ur,hs,q3,cm,lmu,xmu,uk]
   ·rcases nearDiv53 nuq with q1|⟨q1,q8⟩
    ·linarith only[hk,y,w9,ie,uv,t8,w6,t1,q7,ut,q3,cm,lmu,xmu,w7,q1,um]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·exfalso;linarith only[q2,q7]
     ·linarith only[hk,j0,y,w9,ie,t8,w6,un,t1,o7,q7,rv,ur,q1,q8,xmu,w7]
     ·linarith only[q2,hk,y,w9,ie,t8,w6,un,t1,o7,j0,rv,ur,q1,q8,xmu,w7]
     ·linarith only[hk,y,w9,ie,ue,t8,w6,t2,t1,o7,ut,j0,q1,q3,cm,xmu,w7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t1:=h.pay.pos;have t2:=h.q.he.1;have t3:=h.q.he.2;have t4:=h.q.hv.1;have t5:=h.q.hv.2;have t6:=h.q.hc;have t7:=h.q.hL;have t8:=h.q.hi;have w0:=h.q.ha;have w1:=h.q.hX;have w6:=h.cz;have w7:=h.bi;have w8:=h.b0;have w9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,f3⟩|⟨q7,f3⟩|⟨q7,f3⟩
  ·specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[wax0,high.eq,w9,t5,hw,w8,t4,w0,hg]
   ·exfalso;linarith only[wax0,high.eq,w9,t5,hw,w8,t4,w0,hg]
   ·linarith only[wax0,high.eq,w9,ie,av,hw,la,w8,w6,wax1,t4,t6,t1,o7,hg,w1,wax2]
   ·linarith only[wax0,high.eq,w9,av,la,t7,t8,w8,w6,t4,t2,t6,t1,o7,hg,w1,wax1]
   ·linarith only[wax0,high.eq,w9,av,la,wax2,t8,w8,w6,wax1,t4,t2,t6,t1,o7,hg,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (89) with q3|q3
    ·linarith only[wax0,high.eq,w9,ie,av,t7,w8,w6,wax1,t4,un,t6,t1,o7,hg,wax2,q3]
    ·rcases h.uCases with q1|⟨q1,q8,f2,j3,g5⟩
     ·rcases h.highCash64 high with ⟨q2,j0⟩|q2|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·exfalso;linarith only[q2,q4,q1]
       ·linarith only[wax0,q7,w9,ie,t7,t8,w6,wax1,t2,t6,t1,wax2,q3,q4,w7,q1]
      ·linarith only[wax0,q7,high.eq,ie,t7,t8,w6,wax1,t2,t6,t1,o7,wax2,q3,w7,q2,q1]
      ·linarith only[wax0,high.eq,w9,ie,t7,t8,w8,w6,wax1,t2,t6,t1,o7,j0,hg,wax2,q1]
      ·linarith only[wax0,high.eq,o9,w9,t5,t7,w8,w6,wax1,t4,t6,o7,hg,wax2,f1,q1,t3]
     ·linarith only[wax0,high.eq,w9,uv,t7,t8,w8,w6,wax1,t2,t6,t1,q8,hg,f2,wax2,um]
   ·rcases h.mains60 high with ⟨q3,q9⟩|⟨q3,q9,j4,j8⟩|⟨q3,q9,j4,j8⟩|⟨q3,q9,j4,j8,f9⟩|⟨q3,q9,j4,j8,f9⟩
    ·rcases h.cash67 with q1|⟨q1,q8⟩
     ·exfalso;linarith only[q3,q1]
     ·rcases splitGap53 h.q.hp (by decide) (85) with q2|q2
      ·rcases splitGap53 h.modT (by decide) (87) with q4|q4
       ·rcases step53 r (170) with q0|q0
        ·exfalso;linarith only[lm,t5,ie,t4,w0,hg,q0]
        ·rcases h.vCases with j2|⟨j2,g0,g8,y5,y6,o6⟩
         ·rcases h.uCases with j1|⟨j1,y4,y9,o2,o3⟩
          ·rcases step53 a (0) with j6|j6
           ·linarith only[wax0,q7,high.eq,q0,t8,w6,wax1,t6,w1,wax2,q8,q2,q4,w7,j6,j2,j1]
           ·linarith only[wax0,q7,high.eq,lm,j6,q0,w6,wax1,t6,w1,wax2,q8,q2,q4,w7,j2,j1]
          ·exfalso;linarith only[lm,t5,t4,hg,y9,q2,t3]
         ·exfalso;linarith only[q3,y6]
       ·rcases step53 r (170) with q0|q0
        ·exfalso;linarith only[lm,t5,ie,t4,w0,hg,q0]
        ·rcases h.vCases with j2|⟨j2,g0,g8,y5,y6,o6⟩
         ·rcases h.uCases with j1|⟨j1,y4,y9,o2,o3⟩
          ·rcases step53 T (355) with j6|j6
           ·rcases splitGap53 h.modT (by decide) (88) with f0|f0
            ·rcases step53 p (286) with f4|f4
             ·rcases step53 b (0) with f5|f5
              ·linarith only[wax0,q7,high.eq,lm,q0,w6,wax1,t6,w1,wax2,q8,q2,f0,f5,j2,j1,f4]
              ·linarith only[wax0,q7,high.eq,lm,f5,q0,w6,wax1,t6,w1,wax2,q8,q2,f0,w7,j2,j1]
             ·rcases step53 b (0) with f5|f5
              ·linarith only[wax0,q7,high.eq,lm,o9,q0,f4,w6,wax1,t6,w1,wax2,q4,q2,f5,j2,j1]
              ·linarith only[wax0,q7,high.eq,lm,f5,q0,f4,w6,wax1,t6,w1,wax2,q4,q2,w7,j2,j1]
            ·exfalso;linarith only[un,f0,j6]
           ·rcases step53 k (212) with f0|f0
            ·exfalso;linarith only[wax0,q7,high.eq,lm,t5,ie,t4,f0]
            ·rcases step53 p (283) with f4|f4
             ·linarith only[wax0,q7,high.eq,o9,q0,f0,j6,w6,wax1,t6,w1,wax2,q2,w7,j2,j1,f4]
             ·linarith only[wax0,q7,high.eq,lm,o9,q0,f4,j6,w6,wax1,t6,w1,wax2,q2,w7,j2,j1]
          ·exfalso;linarith only[lm,t5,t4,hg,y9,q2,t3]
         ·exfalso;linarith only[un,q4,y6]
      ·rcases h.uCases with q4|⟨q4,j7,f7,g2,y3⟩
       ·rcases step53 p (304) with q0|q0
        ·rcases step53 T (340) with j2|j2
         ·rcases step53 k (213) with j1|j1
          ·exfalso;linarith only[wax0,high.eq,q7,lm,ie,t4,un,high.w5,q8,j1,q0,j2]
          ·linarith only[wax0,q7,high.eq,o9,j1,ie,w6,wax1,t6,w1,wax2,high.w5,q8,w7,q4,q0,j2]
         ·rcases step53 k (213) with j1|j1
          ·linarith only[wax0,q7,high.eq,o9,ie,w6,wax1,t4,t6,w1,wax2,q2,high.w5,q8,w7,j1,q4]
          ·linarith only[wax0,q7,high.eq,o9,j1,ie,w6,wax1,t4,t6,w1,wax2,q2,q8,w7,q4,q0]
        ·rcases step53 k (213) with j2|j2
         ·linarith only[wax0,q7,high.eq,q0,ie,w6,wax1,t4,t6,w1,wax2,q2,high.w5,q8,w7,j2,q4]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j1|j1
          ·linarith only[wax0,q7,high.eq,o9,ie,t8,w6,wax1,t2,t6,w1,wax2,q2,q8,j1,w7,ay,q4]
          ·rcases step53 T (347) with j6|j6
           ·linarith only[wax0,q7,high.eq,j2,ie,t8,w6,wax1,t6,w1,wax2,j1,q2,q8,ya,w7,q4,j6]
           ·linarith only[wax0,q7,high.eq,o9,j2,j6,ie,t8,w6,wax1,t6,w1,wax2,j1,q2,ya,w7,q4]
       ·rcases step53 k (213) with q0|q0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j2|j2
         ·exfalso;linarith only[wax0,q7,high.eq,lm,ie,t4,q2,j2,q0,ay]
         ·rcases step53 r (172) with j1|j1
          ·exfalso;linarith only[lm,ie,t4,hg,j2,q2,ya,j1]
          ·linarith only[wax0,q7,high.eq,o9,j1,ie,w6,wax1,t4,t6,w1,wax2,high.w5,q8,w7,q0,um]
        ·rcases step53 r (172) with j2|j2
         ·exfalso;linarith only[wax0,high.eq,q0,hg,f7,j2]
         ·rcases splitGap53 h.q.hp (by decide) (86) with j1|j1
          ·linarith only[wax0,q7,high.eq,o9,j2,q0,uv,t8,w6,wax1,t6,q4,w1,wax2,q8,j1,w7]
          ·linarith only[wax0,q7,high.eq,o9,q0,uv,t8,w6,wax1,t2,t6,q4,w1,wax2,j1,q8,w7]
    ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
     ·rcases step53 r (170) with q2|q2
      ·exfalso;linarith only[high.eq,lm,t5,q9,t4,w0,hg,q2]
      ·rcases h.vCases with q4|⟨q4,j7,f7,g2,y3,y8⟩
       ·rcases step53 p (798) with q0|q0
        ·exfalso;linarith only[wax0,q7,high.eq,t5,q9,t4,j8,q1,t3,q0]
        ·rcases step53 k (213) with j2|j2
         ·linarith only[wax0,q7,high.eq,q2,q0,w6,wax1,t6,w1,wax2,ut,j4,q1,w7,q4,j2,q3]
         ·linarith only[q7,q2,j2,t8,w6,wax1,w0,t6,w1,wax2,ut,j8,q1,w7,q4,q3]
       ·exfalso;linarith only[q4,high.eq,j7,t5,hg,q1,t3,high.w2]
     ·rcases h.vCases with q2|⟨q2,j0,f1,j5,f8,g1⟩
      ·rcases h.highCash64 high with ⟨q4,j7⟩|q4|⟨q4,j7,f7,g2⟩|⟨q4,j7,f7,g2⟩
       ·exfalso;linarith only[q4,q3]
       ·linarith only[wax0,q7,high.eq,t8,w6,wax1,t2,t6,w1,wax2,q1,ut,j8,w7,q4,q2,q3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q0|q0
        ·exfalso;linarith only[j7,q0,ay]
        ·rcases step53 p (829) with j2|j2
         ·linarith only[wax0,q7,high.eq,ie,q9,w6,wax1,t6,w1,wax2,q1,ut,g2,w7,q2,j2,q3]
         ·linarith only[wax0,q7,high.eq,j2,q9,t8,w6,wax1,t2,t6,j7,w1,wax2,ut,w7,q2,q3]
       ·linarith only[wax0,q7,high.eq,q9,t8,w6,wax1,t6,w1,wax2,q1,ut,f7,g2,w7,q2,q3]
      ·linarith only[wax0,q7,high.eq,j0,q2,ie,t8,w6,wax1,t6,o7,w1,wax2,q1,j8,w7,g1]
    ·rcases h.vCases with q1|⟨q1,q8,f2,j3,g5,g7⟩
     ·rcases step53 k (213) with q2|q2
      ·exfalso;linarith only[wax0,q7,high.eq,lm,q9,q1,q2,t3]
      ·linarith only[wax0,high.eq,q2,t8,w6,wax1,w0,t6,hg,w1,wax2,ut,j4,j8,w7,q1,q3]
     ·exfalso;linarith only[q1,q8,t8,j4,t3,high.w2]
    ·linarith only[wax0,q7,high.eq,lm,ie,w6,wax1,t4,t2,t6,w1,wax2,ut,q9,j8,w7,q3]
    ·linarith only[wax0,q7,high.eq,lm,ie,w6,wax1,t4,t2,t6,w1,wax2,ut,q9,j8,w7,q3]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[q7,high.eq,lm,o9,ie,av,t7,w6,w0,t2,t6,o7,w1,wax1,wax0,w7,high.w2]
    ·linarith only[q7,high.eq,lm,o9,ie,av,t7,w6,w0,t2,t6,o7,w1,wax1,ge8,w7,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[q7,high.eq,f3,lm,ie,av,la,t7,t8,w8,w6,w0,t2,t1,o7,w1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[q7,high.eq,lm,ie,av,la,t7,t8,w8,w6,w0,t2,t1,o7,w1,y,f3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,lm,ie,av,la,t7,t8,w8,w6,un,t2,t1,o7,w1,y,q7,f3]
theorem cashG64x68p1667fda45c:MixRules62 .skip 64 ⟨1747436726,1171217687,-1699319872,334145618,1011505502,-1345635119,-421231938,0,132257242,1157177304,27401399,39453846,-381251092,100,0,38859892,29408602⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t1:=h.pay.pos;have t2:=h.q.he.1;have t4:=h.q.hv.1;have t5:=h.q.hv.2;have t6:=h.q.hc;have t8:=h.q.hi;have t9:=h.q.hr;have w1:=h.q.hX;have w4:=h.limit;have w6:=h.cz;have w7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q5,q6,f6,g9⟩|⟨q5,q6⟩|⟨q5,q6⟩|⟨q5,q6⟩|⟨q5,q6⟩
  ·linarith only[q5,ezr,erz,ue,o7,w6,f6,g9,t4,un,t6,t1,w7,uk]
  ·rcases h.fix with q3|⟨q3,q9,j4⟩
   ·rcases h.noGPay with q1|⟨q1,q8⟩|q1
    ·linarith only[q5,q1,t5,erz,w6,t4,t2,t6,t1,w1,q6,ut,az,w7,q3]
    ·exfalso;linarith only[q1,q3]
    ·rcases h.zeros60 with ⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5⟩|⟨q2,j0,f1,j5⟩
     ·exfalso;linarith only[q2,q3]
     ·linarith only[q5,ezr,ez,uv,t8,o7,w6,un,t6,w1,q6,q1,w7,w4,j0]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q3]
      ·exfalso;linarith only[j0,q4]
      ·linarith only[q5,ez,f1,erz,w6,t4,t9,t6,w1,q6,ut,j5,w7,q3,q4]
      ·linarith only[q5,ez,erz,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,q3,w4]
      ·linarith only[q5,t5,erz,j7,w6,t4,t9,t2,t6,w1,q6,ut,w7,q3,w4]
      ·linarith only[q5,t5,f1,erz,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,q3]
      ·linarith only[q5,t5,erz,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,q3,w4]
      ·linarith only[q5,t5,erz,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,q3,w4]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q3]
      ·exfalso;linarith only[j0,q4]
      ·linarith only[q5,ezr,t8,o7,w6,t4,t9,un,t6,w1,q6,j5,w7,q4,hz.hw]
      ·linarith only[q5,ez,erz,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,q3,w4]
      ·linarith only[q5,ezr,t5,erz,q4,o7,w6,t4,un,t2,t6,w1,q6,w7,w4]
      ·linarith only[q5,ezr,t5,erz,q4,o7,w6,t4,un,t2,t6,w1,q6,j5,w7]
      ·linarith only[q5,ezr,t5,erz,q4,o7,w6,t4,un,t2,t6,w1,q6,w7,w4]
      ·linarith only[q5,t5,erz,q4,w6,t4,t9,t2,t6,w1,q6,ut,w7,q3,w4]
     ·linarith only[q5,ez,t5,f1,erz,w6,t4,t9,t6,w1,q6,ut,j5,w7,q3]
     ·rcases h.vCases with q4|⟨q4,j7,f7,g2,y3,y8⟩
      ·rcases h.neg hz with q0|⟨q0,j9⟩
       ·rcases h.zero67 with j2|j2|j2|⟨j2,g0⟩|j2|j2|j2
        ·exfalso;linarith only[j2,q3]
        ·exfalso;linarith only[j0,j2]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,y4⟩|j1|j1|j1
         ·exfalso;linarith only[j1,q3]
         ·exfalso;linarith only[j0,j1]
         ·linarith only[q5,erz,j2,w6,t9,t2,t6,w1,q6,ut,j5,w7,q3,j1,q4]
         ·linarith only[q5,t5,erz,j1,w6,t4,t9,t2,t6,w1,q6,ut,w7,q3,w4]
         ·linarith only[q5,t5,erz,j1,w6,t9,t6,w1,q6,ut,w7,q3,w4,q4,re]
         ·linarith only[q5,t5,erz,j1,w6,t4,t9,t2,t6,w1,q6,ut,j5,w7,q3]
         ·linarith only[q5,t5,erz,j1,w6,t4,t9,t2,t6,w1,q6,ut,w7,q3,w4]
         ·linarith only[q5,t5,erz,j1,w6,t4,t9,t2,t6,w1,q6,ut,w7,q3,w4]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,y4⟩|j1|j1|j1
         ·exfalso;linarith only[j1,q3]
         ·exfalso;linarith only[j0,j1]
         ·linarith only[q5,erz,g0,j2,w6,t9,t6,w1,q6,ut,w7,q3,j1,q4,re]
         ·linarith only[q5,t5,erz,j1,w6,t4,t9,t2,t6,w1,q6,ut,w7,q3,w4]
         ·linarith only[q5,ez,erz,y4,j1,w6,t9,t6,w1,q6,ut,w7,q3,w4,q4]
         ·linarith only[q5,ez,erz,j1,w6,t9,t6,w1,q6,ut,j5,w7,q3,q4,hz.hw]
         ·linarith only[q5,ez,erz,j1,w6,t9,t6,w1,q6,ut,w7,q3,w4,q4,hz.hw]
         ·linarith only[q5,ez,erz,j1,w6,t9,t6,w1,q6,ut,w7,q3,w4,q4,hz.hw]
        ·linarith only[q5,ez,erz,j2,w6,t9,t6,w1,q6,ut,j5,w7,q3,q4,hz.hw]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,y4⟩|j1|j1|j1
         ·exfalso;linarith only[j1,q3]
         ·exfalso;linarith only[j0,j1]
         ·linarith only[q5,erz,j2,w6,t9,t6,w1,q6,ut,j5,w7,q3,j1,q4,re]
         ·linarith only[q5,t5,erz,j1,w6,t4,t9,t2,t6,w1,q6,ut,w7,q3,w4]
         ·linarith only[q5,ez,erz,y4,w6,t9,t6,w1,q6,ut,w7,q3,w4,q4,hz.hw]
         ·linarith only[q5,ez,erz,j1,w6,t9,t6,w1,q6,ut,j5,w7,q3,q4,hz.hw]
         ·linarith only[q5,ez,erz,j1,w6,t9,t6,w1,q6,ut,w7,q3,w4,q4,hz.hw]
         ·linarith only[q5,ez,erz,j1,w6,t9,t6,w1,q6,ut,w7,q3,w4,q4,hz.hw]
        ·rcases h.zero67plus with j1|j1|j1|j1|⟨j1,y4⟩|j1|j1|j1
         ·exfalso;linarith only[j1,q3]
         ·exfalso;linarith only[j0,j1]
         ·linarith only[q5,erz,j2,w6,t9,t6,w1,q6,ut,j5,w7,q3,j1,q4,re]
         ·linarith only[q5,t5,erz,j1,w6,t4,t9,t2,t6,w1,q6,ut,w7,q3,w4]
         ·linarith only[q5,ez,erz,y4,w6,t9,t6,w1,q6,ut,w7,q3,w4,q4,hz.hw]
         ·linarith only[q5,t5,erz,j1,w6,t4,t9,t2,t6,w1,q6,ut,j5,w7,q3]
         ·linarith only[q5,ez,erz,j1,w6,t9,t6,w1,q6,ut,w7,q3,w4,q4,hz.hw]
         ·linarith only[q5,ez,erz,j1,w6,t9,t6,w1,q6,ut,w7,q3,w4,q4,hz.hw]
       ·rcases h.zero67 with j2|j2|j2|⟨j2,g0⟩|j2|j2|j2
        ·exfalso;linarith only[j2,q3]
        ·exfalso;linarith only[j0,j2]
        ·linarith only[q5,j2,t8,w6,t9,t6,w1,q6,ut,w7,q3,w4,q4,re,q0]
        ·linarith only[q5,ue,g0,w6,t9,t6,w1,q6,ut,w7,q3,w4,q4,re,q0]
        ·linarith only[q5,ue,j2,o7,w6,h.q.ha,t9,un,t6,w1,q6,w7,q4,re,q0]
        ·linarith only[q5,ue,j2,w6,t9,t6,w1,q6,ut,w7,q3,w4,q4,re,q0]
        ·linarith only[q5,ue,j2,o7,w6,t9,t6,w1,q6,ut,w7,w4,q4,re,q0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
       linarith only[q5,j7,q4,ve,t8,o7,w6,t6,vr,w1,q6,q1,j5,w7,y8]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q3]
      ·exfalso;linarith only[j0,q4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[j0,q0]
       ·linarith only[q5,ezr,erz,q4,w6,t9,t6,w1,q6,ut,j5,w7,q3,q0,re]
       ·linarith only[q5,t5,erz,q0,w6,t4,t9,t2,t6,w1,q6,ut,w7,q3,w4]
       ·linarith only[q5,ez,erz,j9,w6,t4,t9,t2,t6,w1,q6,ut,w7,q3,w4]
       ·linarith only[q5,ez,erz,q0,w6,t4,t9,t2,t6,w1,q6,ut,j5,w7,q3]
       ·linarith only[q5,ez,erz,q0,w6,t4,t9,t2,t6,w1,q6,ut,w7,q3,w4]
       ·linarith only[q5,ez,erz,q0,w6,t4,t9,t2,t6,w1,q6,ut,w7,q3,w4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[j0,q0]
       ·linarith only[q5,ezr,erz,j7,w6,t9,t6,w1,q6,ut,j5,w7,q3,q0,re]
       ·linarith only[q5,ez,erz,q0,w6,t4,t9,t2,t6,w1,q6,ut,w7,q3,w4]
       ·linarith only[q5,t5,erz,j9,w6,t4,t9,t6,w1,q6,ut,w7,q3,w4,hz.hw]
       ·linarith only[q5,t5,erz,q0,w6,t4,t9,t6,w1,q6,ut,j5,w7,q3,hz.hw]
       ·linarith only[q5,t5,erz,q0,w6,t4,t9,t6,w1,q6,ut,w7,q3,w4,hz.hw]
       ·linarith only[q5,t5,erz,q0,w6,t4,t9,t6,w1,q6,ut,w7,q3,w4,hz.hw]
      ·linarith only[q5,t5,erz,q4,w6,t4,t9,t6,w1,q6,ut,j5,w7,q3,hz.hw]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[j0,q0]
       ·linarith only[q5,ezr,erz,q4,o7,w6,t9,t6,w1,q6,ut,j5,w7,q0,re]
       ·linarith only[q5,ez,erz,q0,w6,t4,t9,t2,t6,w1,q6,ut,w7,q3,w4]
       ·linarith only[q5,t5,erz,j9,w6,t4,t9,t6,w1,q6,ut,w7,q3,w4,hz.hw]
       ·linarith only[q5,t5,erz,q0,w6,t4,t9,t6,w1,q6,ut,j5,w7,q3,hz.hw]
       ·linarith only[q5,t5,erz,q0,w6,t4,t9,t6,w1,q6,ut,w7,q3,w4,hz.hw]
       ·linarith only[q5,t5,erz,q0,w6,t4,t9,t6,w1,q6,ut,w7,q3,w4,hz.hw]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[j0,q0]
       ·linarith only[q5,ezr,erz,q4,w6,t9,t6,w1,q6,ut,j5,w7,q3,q0,re]
       ·linarith only[q5,ez,erz,q0,w6,t4,t9,t2,t6,w1,q6,ut,w7,q3,w4]
       ·linarith only[q5,t5,erz,j9,w6,t4,t9,t6,w1,q6,ut,w7,q3,w4,hz.hw]
       ·linarith only[q5,ez,erz,q0,w6,t4,t9,t2,t6,w1,q6,ut,j5,w7,q3]
       ·linarith only[q5,t5,erz,q0,w6,t4,t9,t6,w1,q6,ut,w7,q3,w4,hz.hw]
       ·linarith only[q5,t5,erz,q0,w6,t4,t9,t6,w1,q6,ut,w7,q3,w4,hz.hw]
   ·rcases h.cash67 with q1|⟨q1,q8⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[q5,o9,ezr,t5,av,erz,w6,t4,t9,t2,t6,w1,q6,q8,w7]
  ·rcases h.fix with q3|⟨q3,q9,j4⟩
   ·rcases h.zeros60 with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩
    ·exfalso;linarith only[q1,q3]
    ·linarith only[q5,ezr,ez,t5,uv,w6,t6,w1,q6,ut,rb,w7,q3,w4,q8]
    ·linarith only[q5,t5,erz,w6,t4,t9,t2,t6,w1,q6,ut,j3,w7,q3,w4]
    ·linarith only[q5,ezr,ez,t5,erz,o7,w6,t4,un,t6,w1,q6,j3,w7,w4]
    ·linarith only[q5,ez,t5,f2,erz,w6,t4,t9,t6,w1,q6,ut,j3,w7,q3]
    ·linarith only[q5,ezr,ez,uv,t8,o7,w6,un,t6,w1,q6,rb,j3,w7,w4]
    ·linarith only[q5,ezr,ez,erz,t8,o7,w6,un,t6,w1,q6,j3,w7,w4,h.q.he.2]
   ·rcases h.cash67 with q1|⟨q1,q8⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[q5,o9,ezr,t5,av,erz,w6,t4,t9,t2,t6,w1,q6,q8,w7]
  ·rcases h.noGPay with q3|⟨q3,q9⟩|q3
   ·exfalso;linarith only[q3,h.so,t5,h.b0,t4,t2,q5,az,hz.hw]
   ·linarith only[o9,ezr,ez,q9,erz,w6,t4,t9,t6,q6,w1,q5,az,w7,hz.hw]
   ·linarith only[ezr,ez,av,erz,w6,t4,t2,t6,q6,w1,ut,q5,q3,az,w7]
  ·linarith only[ez,kwz,t8,o7,w6,t6,t1,w1,kz,ut,q6,q5,w7,uk]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t1:=h.pay.pos;have t3:=h.q.he.2;have t8:=h.q.hi;have w1:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,q6⟩|⟨q5,q6⟩|⟨q5,q6,f6⟩|⟨q5,q6,f6⟩|⟨q5,q6⟩
  ·rcases hf with q3|q3
   ·linarith only[q6,h.so,h.q.hv.2,uv,t8,o7,h.cz,t1,hg,w1,q3,cm,h.bi,uk,t3]
   ·linarith only[q6,q3,h.so,av,t8,o7,h.cz,h.q.ha,h.q.hv.1,t1,hg,w1,q5,cm,h.bi,t3]
  ·rcases h.far1 hg more q5 with q3|q3
   ·linarith only[q5,her,h.so,ie,uv,t8,h.cz,q3,t1,q6,ut,cm,h.bi,gr,um]
   ·linarith only[q5,h.so,ie,uv,t8,o7,h.cz,t1,q6,w1,q3,cm,h.bi,gr,t3]
  ·linarith only[her,ie,uv,t8,h.cz,t1,hg,w1,q5,ut,f6,cm,h.bi,gr,ef]
  ·linarith only[h.pay.floor,her,ie,av,uv,t8,o7,h.cz,w1,f6,q5,cm,h.bi,gr,t3,hw]
  ·linarith only[h.pay.floor,her,ie,av,uv,t8,o7,h.cz,q6,w1,q5,cm,h.bi,gr,t3,hw]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t1:=h.pay.pos;have t3:=h.q.he.2;have t4:=h.q.hv.1;have t6:=h.q.hc;have t8:=h.q.hi;have w6:=h.cz;have w7:=h.bi;have w9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[w9,av,hX,t8,o7,w6,h.q.ha,t4,t6,t1,hg,wax1,hs,q3,w7,wax0,t3]
    ·linarith only[hk,w9,h.q.hv.2,uv,hX,w6,t6,t1,hg,wax1,ut,hs,q3,w7,wax0,t3]
   ·rcases nu with q3|q3
    ·linarith only[w9,av,t8,o7,w6,wax2,h.q.ha,t4,t6,t1,hg,wax3,hs,q3,w7,wax0,t3]
    ·linarith only[hk,w9,h.q.hv.2,uv,w6,wax2,t6,t1,hg,wax3,ut,hs,q3,w7,wax0,t3]
   ·rcases nu with q3|q3
    ·linarith only[w9,av,t8,o7,w6,h.q.ha,t4,t6,t1,hg,wax2,hs,q3,wax3,w7,wax0,t3]
    ·linarith only[hk,w9,h.q.hv.2,uv,w6,t6,t1,hg,wax2,ut,hs,wax3,q3,w7,wax0,t3]
   ·linarith only[q7,w9,ue,t8,o7,w6,un,t6,t1,rv,ur,wax1,hs,wax2,w7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[y,w9,av,hX,t8,o7,w6,h.q.ha,t4,t1,q7,hs,q3,cm,xmu,w7,t3]
   ·linarith only[y,w9,ie,uv,ue,t8,w6,t1,q7,rv,ut,hs,q3,cm,xmu,w7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t1:=h.pay.pos;have t2:=h.q.he.1;have t3:=h.q.he.2;have t4:=h.q.hv.1;have t5:=h.q.hv.2;have t6:=h.q.hc;have t8:=h.q.hi;have w0:=h.q.ha;have w1:=h.q.hX;have w6:=h.cz;have w7:=h.bi;have w8:=h.b0;have w9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,f3⟩|⟨q7,f3⟩|⟨q7,f3⟩
  ·have extra:=mainY q7
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[wax0,high.eq,w9,t5,hw,w8,t4,w0,hg]
   ·exfalso;linarith only[wax0,high.eq,w9,t5,hw,w8,t4,w0,hg]
   ·linarith only[wax0,high.eq,w9,av,hw,la,w8,o7,w6,w0,t4,t6,t1,hg,w1,wax2]
   ·rcases step53 r (57) with q3|q3
    ·linarith only[wax0,high.eq,w9,av,w8,o7,w6,w0,t4,t6,t1,hg,w1,wax1,q3,t3]
    ·rcases h.vCases with q1|⟨q1,q8,f2,j3,g5,g7⟩
     ·rcases h.uCases with q2|⟨q2,j0,f1,j5,f8⟩
      ·rcases splitGap53 h.q.hp (by decide) (28) with q4|q4
       ·exfalso;linarith only[q3,q4,t3]
       ·linarith only[wax0,q7,q3,w9,t8,o7,w6,t6,t1,w1,wax1,q4,w7,q1,q2]
      ·linarith only[wax0,high.eq,w9,t8,w6,t6,t1,j0,f1,hg,w1,wax1,w7,q1,um,t3]
     ·linarith only[wax0,q8,q1,high.eq,w9,t8,o7,w6,t6,t1,hg,w1,wax1,w7,g7,t3]
   ·rcases splitGap53 h.q.hp (by decide) (25) with q3|q3
    ·rcases step53 k (37) with q1|q1
     ·exfalso;linarith only[wax0,high.eq,w9,t5,w8,t4,w0,hg,q1]
     ·linarith only[wax0,high.eq,q1,av,la,wax2,w8,o7,w6,w0,t4,t6,t1,hg,wax3,q3]
    ·linarith only[wax0,q7,high.eq,w9,ie,av,wax2,t8,w6,t2,t6,t1,wax3,q3,ut,w7]
   ·rcases splitGap53 h.q.hp (by decide) (22) with q3|q3
    ·rcases step53 r (44) with q1|q1
     ·exfalso;linarith only[wax0,high.eq,w9,t5,w8,t4,w0,hg,q1]
     ·rcases h.uCases with q2|⟨q2,j0,f1,j5,f8⟩
      ·linarith only[wax0,high.eq,q1,la,yn,t8,w8,o7,w6,wax1,t6,t1,hg,wax2,ya,q3,q2]
      ·exfalso;linarith only[wax0,high.eq,w9,t5,w8,t4,f1,hg,q3,t3]
    ·linarith only[wax0,q7,high.eq,w9,ie,av,t8,w6,wax1,t4,t6,t1,wax2,q3,ut,w7]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q3,q9⟩|⟨q3,q9,j4,j8⟩|⟨q3,q9,j4,j8⟩|⟨q3,q9,j4,j8,f9⟩|⟨q3,q9,j4,j8,f9⟩
     ·rcases h.cash67 with q1|⟨q1,q8⟩
      ·exfalso;linarith only[q3,q1]
      ·rcases h.vCases with q2|⟨q2,j0,f1,j5,f8,g1⟩
       ·rcases splitGap53 h.q.hp (by decide) (20) with q4|q4
        ·exfalso;linarith only[lm,t5,t4,w0,hg,q4,t3]
        ·rcases splitGap53 h.modT (by decide) (55) with q0|q0
         ·rcases step53 w (85) with j2|j2
          ·linarith only[high.eq,av,t8,w6,w0,t6,hg,w1,y7,wax0,q8,q0,w7,q2,t3,j2]
          ·rcases h.uCases with j1|⟨j1,y4,y9,o2,o3⟩
           ·rcases step53 b (0) with j6|j6
            ·rcases step53 T (213) with f0|f0
             ·rcases splitGap53 h.q.hp (by decide) (21) with f4|f4
              ·linarith only[q7,high.eq,lm,j2,ie,w6,t6,w1,y7,wax0,q8,f4,j6,f0,q2,j1]
              ·rcases step53 p (176) with f5|f5
               ·rcases step53 T (212) with g4|g4
                ·linarith only[q7,high.eq,lm,o9,ie,w6,t6,w1,y7,wax0,q8,j6,g4,q2,j1,f5]
                ·rcases step53 k (69) with g6|g6
                 ·exfalso;linarith only[high.eq,q7,lm,ie,t4,un,high.w5,wax0,q8,g6,f5,f0]
                 ·linarith only[eq7,q7,high.eq,o9,g6,ie,w6,t6,w1,y7,q8,j6,f0,q2,j1,f5]
               ·rcases step53 k (69) with g4|g4
                ·linarith only[q7,high.eq,f5,ie,w6,t4,t6,w1,y7,f4,high.w5,wax0,q8,j6,g4,j1]
                ·linarith only[eq7,q7,high.eq,g4,t8,w6,t2,t6,w1,y7,f4,q8,j6,f0,q2,j1]
             ·rcases splitGap53 h.modT (by decide) (53) with f4|f4
              ·exfalso;linarith only[f0,f4,j1]
              ·rcases splitGap53 h.q.hp (by decide) (21) with f5|f5
               ·linarith only[q7,high.eq,lm,j2,ie,w6,t6,w1,y7,wax0,q8,q0,f5,j6,q2,j1]
               ·linarith only[q7,high.eq,lm,o9,ie,w6,t2,t6,w1,y7,f5,f4,wax0,j6,q2,j1]
            ·linarith only[q7,high.eq,lm,j6,ie,w6,t6,w1,y7,q4,wax0,q8,q0,w7,q2,j1]
           ·rcases step53 b (0) with j6|j6
            ·rcases step53 k (69) with f0|f0
             ·rcases step53 e (0) with f4|f4
              ·exfalso;linarith only[high.eq,q7,lm,ie,t4,wax0,f0,f4]
              ·linarith only[q7,high.eq,lm,f4,w6,t6,y9,w1,y7,wax0,q8,q0,j6,q2,f0,um]
             ·linarith only[eq7,q7,high.eq,o9,f0,t8,w6,t6,y9,w1,y7,q8,j6,q2,um,t3]
            ·rcases splitGap53 h.q.hp (by decide) (21) with f0|f0
             ·exfalso;linarith only[lm,t5,t4,y9,hg,f0,t3]
             ·linarith only[q7,high.eq,j6,ie,w6,t6,w1,y7,f0,high.w5,wax0,q8,q0,w7,q2,um]
         ·rcases h.uCases with j2|⟨j2,g0,g8,y5,y6⟩
          ·rcases step53 a (0) with j1|j1
           ·rcases step53 r (42) with j6|j6
            ·exfalso;linarith only[lm,ie,t4,w0,hg,q4,j6]
            ·linarith only[q7,high.eq,o9,j6,t8,w6,t6,w1,y7,q0,wax0,w7,j1,q2,j2,t3]
           ·rcases splitGap53 h.modT (by decide) (56) with j6|j6
            ·rcases step53 b (0) with f0|f0
             ·rcases step53 i (0) with f4|f4
              ·rcases splitGap53 h.q.hp (by decide) (21) with f5|f5
               ·exfalso;linarith only[lm,j1,hg,f5,f4,t3]
               ·linarith only[q7,high.eq,lm,o9,w6,t2,t6,w1,y7,f5,q0,wax0,f4,f0,q2,j2]
              ·linarith only[q7,high.eq,lm,f4,ie,w6,t6,w1,y7,q4,wax0,q8,j6,f0,q2,j2]
             ·rcases step53 p (155) with f4|f4
              ·rcases step53 a (1) with f5|f5
               ·exfalso;linarith only[q7,high.eq,f0,ie,t4,un,q4,wax0,q8,j6,w7,f5,f4]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with g4|g4
                ·exfalso;linarith only[f5,g4,ay]
                ·rcases step53 k (68) with g6|g6
                 ·exfalso;linarith only[high.eq,q7,lm,t5,ie,t4,wax0,g6]
                 ·linarith only[eq7,q7,high.eq,f0,g6,ie,w6,t6,w1,y7,q8,j6,w7,q2,j2,f4]
              ·rcases step53 k (68) with f5|f5
               ·exfalso;linarith only[high.eq,q7,lm,t5,ie,t4,wax0,f5]
               ·linarith only[eq7,q7,f0,j1,f5,w6,t6,w1,y7,q4,q8,j6,w7,q2,j2,t3]
            ·rcases step53 k (68) with f0|f0
             ·exfalso;linarith only[high.eq,q7,lm,t5,ie,t4,wax0,f0]
             ·rcases step53 p (155) with f4|f4
              ·rcases step53 b (0) with f5|f5
               ·linarith only[eq7,q7,high.eq,o9,j1,f0,w6,t6,w1,y7,j6,f5,q2,j2,t3,f4]
               ·rcases step53 T (231) with g4|g4
                ·rcases splitGap53 h.modT (by decide) (57) with g6|g6
                 ·linarith only[eq7,q7,high.eq,f5,f0,ie,w6,t6,w1,y7,q8,g6,w7,q2,j2,f4]
                 ·exfalso;linarith only[un,g6,g4]
                ·linarith only[eq7,q7,o9,f5,j1,g4,f0,ie,w6,t6,w1,y7,q4,w7,q2,j2]
              ·rcases step53 b (0) with f5|f5
               ·linarith only[q7,high.eq,lm,o9,j1,f0,ie,w6,t6,w1,y7,j6,wax0,f5,q2,j2]
               ·linarith only[eq7,q7,f5,j1,f4,f0,ie,w6,t6,w1,y7,q4,q8,w7,q2,j2]
          ·rcases splitGap53 h.q.hp (by decide) (21) with j1|j1
           ·exfalso;linarith only[lm,t5,t4,g8,hg,j1,t3]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j6|j6
            ·rcases step53 k (69) with f0|f0
             ·exfalso;linarith only[high.eq,q7,lm,ie,t4,j1,wax0,j6,f0,ay]
             ·linarith only[eq7,q7,high.eq,o9,f0,t8,w6,t6,g8,w1,y7,j1,q0,w7,q2,um]
            ·rcases step53 r (44) with f0|f0
             ·exfalso;linarith only[lm,ie,t4,hg,j6,j1,ya,f0]
             ·linarith only[q7,high.eq,o9,f0,ie,w6,t6,w1,y7,q0,high.w5,wax0,q8,w7,q2,um]
       ·exfalso;linarith only[q3,f8]
     ·rcases splitGap53 h.q.hp (by decide) (20) with q1|q1
      ·exfalso;linarith only[lm,t5,t4,w0,hg,q1,t3]
      ·rcases h.vCases with q2|⟨q2,j0,f1,j5,f8,g1⟩
       ·rcases step53 r (42) with q4|q4
        ·exfalso;linarith only[high.eq,q9,w0,hg,q1,q4]
        ·rcases step53 e (0) with q0|q0
         ·linarith only[q7,high.eq,q4,q9,t8,w6,t6,w1,y7,ut,wax0,j8,w7,q3,q2,q0]
         ·rcases step53 p (478) with j2|j2
          ·linarith only[q7,high.eq,t5,q9,w6,t4,t6,w1,y7,ut,wax0,j8,w7,q3,t3,j2]
          ·rcases step53 k (69) with j1|j1
           ·linarith only[q7,high.eq,q0,q4,j2,w6,t6,w1,y7,ut,wax0,j4,w7,q3,q2,j1]
           ·linarith only[q7,high.eq,q0,q4,j1,t8,w6,t6,w1,y7,ut,j4,j8,w7,q3,q2]
       ·linarith only[q7,j0,q2,high.eq,t5,o7,w6,t6,w1,y7,wax0,j8,w7,g1,t3,high.w2]
     ·rcases h.vCases with q1|⟨q1,q8,f2,j3,g5,g7⟩
      ·rcases step53 b (0) with q2|q2
       ·rcases step53 i (0) with q4|q4
        ·rcases step53 k (69) with q0|q0
         ·exfalso;linarith only[high.eq,q7,lm,q9,wax0,q4,q1,q0]
         ·linarith only[eq7,q7,high.eq,q0,t8,w6,w0,t6,w1,y7,ut,j8,q2,q3,q1,t3]
        ·exfalso;linarith only[q4,q9,q1,t3]
       ·exfalso;linarith only[q2,q9,w7,q1,t3]
      ·exfalso;linarith only[q1,q8,t8,j4,t3,high.w2]
     ·linarith only[q7,high.eq,lm,t5,ie,w6,t4,t6,w1,y7,ut,wax0,q9,j8,w7,q3]
     ·linarith only[q7,high.eq,lm,ie,w6,t4,t6,w1,y7,ut,wax0,q9,j8,w7,q3,t3]
    ·rcases h.mains60 high with ⟨q3,q9⟩|⟨q3,q9,j4,j8⟩|⟨q3,q9,j4,j8⟩|⟨q3,q9,j4,j8,f9⟩|⟨q3,q9,j4,j8,f9⟩
     ·rcases h.cash67 with q1|⟨q1,q8⟩
      ·exfalso;linarith only[q3,q1]
      ·linarith only[q7,high.eq,lm,o9,t5,ie,av,uv,w6,t6,wax1,w1,ge8,q8,w7,high.w2]
     ·linarith only[q7,high.eq,t5,ie,w6,t4,t6,wax1,w1,ut,ge8,j4,j8,w7,q3,high.w2]
     ·linarith only[q7,high.eq,t5,uv,w6,t6,wax1,w1,ut,high.w5,ge8,j8,w7,q3,t3,high.w2]
     ·linarith only[q7,high.eq,lm,t5,ie,w6,t4,t6,wax1,w1,ut,ge8,q9,j8,w7,q3]
     ·linarith only[q7,high.eq,lm,ie,w6,t4,t6,wax1,w1,ut,ge8,q9,j8,w7,q3,t3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[q7,high.eq,f3,lm,w9,av,la,t8,o7,w6,t1,w1,y,ut,w7,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q7 with q3|⟨q3,q9,j4⟩|q3
   ·linarith only[q7,high.eq,w9,av,la,t8,w8,o7,w6,w0,t4,t1,w1,y,f3,q3]
   ·linarith only[q3,q7,lm,w9,av,la,j4,t8,o7,w6,t4,t1,y,f3,w7,high.w2]
   ·linarith only[q7,high.eq,lm,o9,ie,av,o7,w6,w1,y,q3,f3,ut,w7,t3,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,lm,w9,av,la,t8,o7,w6,t1,w1,y,ut,f3,cm,w7,high.w2]
theorem cashF128x68p76ca51c093:Rules53 .f 128 ⟨1626599904,1211547583,-1677863760,374482787,1002548850,-1377015637,-110623549,0,237842541,5000,27971726,83603485,-698319815,100,54277718,22125057,13827944⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t1:=h.pay.pos;have t2:=h.q.he.1;have t3:=h.q.he.2;have t4:=h.q.hv.1;have t5:=h.q.hv.2;have t6:=h.q.hc;have t7:=h.q.hL;have t8:=h.q.hi;have t9:=h.q.hr;have w1:=h.q.hX;have w4:=h.limit;have w6:=h.cz;have w7:=h.bi;have w9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[t0,ezr,w9,erz,ue,t8,o7,w6,l0,x0,y0,un,t6,t1,w7]
  ·rcases h.fix with q3|⟨q3,q9,j4⟩
   ·rcases h.zeros60 with ⟨q1,q8⟩|⟨q1,q8⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩|⟨q1,q8,f2,j3⟩
    ·exfalso;linarith only[q1,q3]
    ·linarith only[ezr,ez,t5,t7,w6,t4,t6,t0,w1,y0,ut,rb,w7,q3,w4,q8]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
     ·exfalso;linarith only[q2,q3]
     ·exfalso;linarith only[q8,q2]
     ·linarith only[ezr,f2,erz,t7,o7,w6,t4,un,t6,t0,w1,y0,j3,w7,q2,hz.hw]
     ·linarith only[ez,erz,t7,q2,w6,t4,t9,t2,t6,t0,w1,y0,ut,w7,q3,w4]
     ·linarith only[ezr,t5,erz,t7,q2,o7,w6,t4,t9,un,t6,t0,w1,y0,w7,w4]
     ·linarith only[ezr,t5,f2,erz,t7,q2,o7,w6,t2,t6,t0,w1,y0,ut,w7,hz.hw]
     ·linarith only[ezr,t5,erz,t7,q2,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4]
     ·linarith only[ezr,t5,erz,t7,q2,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·exfalso;linarith only[q2,q3]
     ·exfalso;linarith only[q8,q2]
     ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q3]
      ·exfalso;linarith only[q8,q4]
      ·rcases h.zero67 with q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[erz,t7,q0,w6,t9,t2,t6,t0,w1,y0,ut,j3,w7,q3,q4,hz.hw]
       ·linarith only[ezr,erz,t7,j9,w6,t9,t6,t0,w1,y0,ut,j3,w7,q3,q4,q2]
       ·linarith only[ezr,erz,t7,q0,w6,t9,t6,t0,w1,y0,ut,j3,w7,q3,q4,q2]
       ·linarith only[ezr,erz,t7,q0,w6,t9,t6,t0,w1,y0,ut,j3,w7,q3,q4,q2]
       ·linarith only[ezr,erz,t7,q0,w6,t9,t6,t0,w1,y0,ut,j3,w7,q3,q4,q2]
      ·linarith only[t5,erz,t7,q4,w6,t9,t2,t6,t0,w1,y0,ut,w7,q3,w4,hz.hw]
      ·linarith only[t5,erz,t7,j7,q4,w6,t9,t6,t0,w1,y0,ut,w7,q3,w4,q2]
      ·linarith only[ezr,t5,erz,t7,q4,w6,t9,t6,t0,w1,y0,ut,j3,w7,q3,q2]
      ·linarith only[t5,erz,t7,q4,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4,q2]
      ·linarith only[t5,erz,t7,q4,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4,q2]
     ·linarith only[ezr,erz,t7,t8,o7,w6,t4,un,t6,t0,w1,y0,j3,w7,q2,t3]
    ·linarith only[ez,f2,erz,t7,w6,t4,t9,t6,t0,w1,y0,ut,j3,w7,q3,re]
    ·rcases h.noGPay with q2|⟨q2,j0⟩|q2
     ·exfalso;linarith only[q2,w9,t5,h.b0,t4,t2,t0,az,hz.hw]
     ·exfalso;linarith only[q2,q3]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q3]
      ·exfalso;linarith only[q8,q4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[erz,t7,q4,w6,t4,t9,t2,t6,t0,w1,y0,ut,j3,w7,q3,q0]
       ·linarith only[ez,erz,t7,q0,w6,t4,t9,t2,t6,t0,w1,y0,ut,w7,q3,w4]
       ·linarith only[ez,erz,t7,j9,w6,t4,t9,t2,t6,t0,w1,y0,ut,w7,q3,w4]
       ·linarith only[ezr,ez,erz,t7,q0,o7,w6,un,t2,t6,t0,w1,y0,j3,w7,hz.hw]
       ·linarith only[ezr,ez,erz,t7,q0,o7,w6,t4,un,t2,t6,t0,w1,y0,w7,w4]
       ·linarith only[ezr,ez,erz,t7,q0,o7,w6,un,t2,t6,t0,w1,y0,w7,w4,hz.hw]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[ezr,erz,t7,j7,q4,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,q0]
       ·linarith only[ez,erz,t7,q0,w6,t4,t9,t2,t6,t0,w1,y0,ut,w7,q3,w4]
       ·linarith only[ez,t5,erz,t7,j9,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4]
       ·linarith only[t5,erz,t7,q0,w6,t4,t9,t6,t0,w1,y0,ut,j3,w7,q3,hz.hw]
       ·linarith only[ez,t5,erz,t7,q0,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4]
       ·linarith only[ez,t5,erz,t7,q0,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4]
      ·linarith only[t5,erz,t7,q4,w6,t4,t9,t2,t6,t0,w1,y0,ut,j3,w7,q3]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[ezr,erz,t7,q4,w6,t9,t6,t0,w1,y0,ut,j3,w7,q3,q0,re]
       ·linarith only[ezr,ez,erz,t7,q0,w6,t4,t2,t6,t0,w1,y0,ut,w7,q3,w4]
       ·linarith only[ez,t5,erz,t7,j9,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4]
       ·linarith only[t5,erz,t7,q0,w6,t4,t9,t2,t6,t0,w1,y0,ut,j3,w7,q3]
       ·linarith only[ez,t5,erz,t7,q0,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4]
       ·linarith only[ez,t5,erz,t7,q0,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[ezr,erz,t7,q4,w6,t9,t6,t0,w1,y0,ut,j3,w7,q3,q0,re]
       ·linarith only[ezr,ez,erz,t7,q0,w6,t2,t6,t0,w1,y0,ut,w7,q3,w4,hz.hw]
       ·linarith only[ez,t5,erz,t7,j9,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4]
       ·linarith only[t5,erz,t7,q0,w6,t4,t9,t2,t6,t0,w1,y0,ut,j3,w7,q3]
       ·linarith only[ez,t5,erz,t7,q0,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4]
       ·linarith only[ez,t5,erz,t7,q0,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4]
    ·rcases h.noGPay with q2|⟨q2,j0⟩|q2
     ·exfalso;linarith only[q2,w9,t5,h.b0,t4,t2,t0,az,hz.hw]
     ·exfalso;linarith only[q2,q3]
     ·rcases h.zero67 with q4|q4|q4|⟨q4,j7⟩|q4|q4|q4
      ·exfalso;linarith only[q4,q3]
      ·exfalso;linarith only[q8,q4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[erz,t7,q4,w6,t4,t9,t2,t6,t0,w1,y0,ut,j3,w7,q3,q0]
       ·linarith only[ez,erz,t7,q0,w6,t4,t9,t2,t6,t0,w1,y0,ut,w7,q3,w4]
       ·linarith only[ezr,ez,erz,t7,q0,o7,w6,t4,t9,un,t6,t0,w1,y0,w7,w4]
       ·linarith only[ez,erz,t7,q0,w6,t4,t9,t2,t6,t0,w1,y0,ut,j3,w7,q3]
       ·linarith only[ez,erz,t7,q0,w6,t4,t9,t2,t6,t0,w1,y0,ut,w7,q3,w4]
       ·linarith only[ezr,ez,erz,t7,q0,o7,w6,un,t2,t6,t0,w1,y0,w7,w4,hz.hw]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[ezr,erz,t7,j7,o7,w6,t4,t9,t6,t0,w1,y0,ut,j3,w7,q0]
       ·linarith only[ez,erz,t7,q0,w6,t4,t9,t2,t6,t0,w1,y0,ut,w7,q3,w4]
       ·linarith only[ez,t5,erz,t7,j9,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4]
       ·linarith only[t5,erz,t7,q0,w6,t4,t9,t6,t0,w1,y0,ut,j3,w7,q3,hz.hw]
       ·linarith only[ez,t5,erz,t7,q0,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4]
       ·linarith only[ez,t5,erz,t7,q0,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4]
      ·linarith only[t5,erz,t7,q4,w6,t4,t9,t2,t6,t0,w1,y0,ut,j3,w7,q3]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[ezr,erz,t7,q4,w6,t9,t6,t0,w1,y0,ut,j3,w7,q3,q0,re]
       ·linarith only[ez,erz,t7,q0,w6,t4,t9,t2,t6,t0,w1,y0,ut,w7,q3,w4]
       ·linarith only[ez,t5,erz,t7,j9,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4]
       ·linarith only[t5,erz,t7,q0,w6,t4,t9,t2,t6,t0,w1,y0,ut,j3,w7,q3]
       ·linarith only[ez,t5,erz,t7,q0,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4]
       ·linarith only[ez,t5,erz,t7,q0,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4]
      ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j9⟩|q0|q0|q0
       ·exfalso;linarith only[q0,q3]
       ·exfalso;linarith only[q8,q0]
       ·linarith only[ezr,erz,t7,q4,w6,t9,t6,t0,w1,y0,ut,j3,w7,q3,q0,re]
       ·linarith only[ezr,ez,erz,t7,q0,w6,t2,t6,t0,w1,y0,ut,w7,q3,w4,hz.hw]
       ·linarith only[ez,t5,erz,t7,j9,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4]
       ·linarith only[t5,erz,t7,q0,w6,t4,t9,t2,t6,t0,w1,y0,ut,j3,w7,q3]
       ·linarith only[ez,t5,erz,t7,q0,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4]
       ·linarith only[ez,t5,erz,t7,q0,w6,t4,t9,t6,t0,w1,y0,ut,w7,q3,w4]
   ·rcases h.cash67 with q1|⟨q1,q8⟩
    ·exfalso;linarith only[q3,q1]
    ·linarith only[o9,ezr,av,erz,t7,w6,t4,t9,t2,t6,t0,w1,y0,ur,q8,w7]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.vCases with q3|⟨q3,q9,j4,j8,f9,o0⟩
   ·rcases h.fix with q1|⟨q1,q8,f2⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q2|q2
     ·exfalso;linarith only[ez,kwz,t4,tf,q2]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with q4|q4
      ·linarith only[ez,w9,t7,kwz,w6,t6,t1,w1,y0,ut,q4,w7,q1,q3,t3]
      ·rcases h.zeros60 with ⟨q0,j9⟩|⟨q0,j9⟩|⟨q0,j9,g3,y1⟩|⟨q0,j9,g3,y1⟩|⟨q0,j9,g3,y1⟩|⟨q0,j9,g3,y1⟩|⟨q0,j9,g3,y1⟩
       ·exfalso;linarith only[q0,q1]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j2|j2
        ·rcases step53 w (0) with j1|j1
         ·linarith only[t7,kwz,t8,w6,t6,t1,w1,y0,q4,q2,ut,w7,q1,q3,j1]
         ·linarith only[ez,j1,w9,t7,w6,t4,t6,t1,w1,y0,q2,ut,h.q.hK,j2,q1,ay,j9]
        ·rcases step53 w (0) with j1|j1
         ·linarith only[t7,kwz,t8,w6,t6,t1,w1,y0,q4,q2,ut,w7,q1,q3,j1]
         ·linarith only[ez,j1,w9,t7,h.b0,w6,t4,t6,t1,w1,y0,ut,tf,q1,t3]
       ·linarith only[o9,ez,w9,j9,g3,t7,w6,t6,w1,y0,ut,tf,w7,q1,q3,t3]
       ·linarith only[w9,j9,g3,t7,t8,w6,t6,w1,y0,ut,tf,y1,w7,q1,q3,t3]
       ·linarith only[o9,ez,w9,j9,g3,t7,w6,t6,w1,y0,ut,tf,w7,q1,q3,t3]
       ·linarith only[w9,j9,g3,t7,t8,w6,t6,w1,y0,ut,tf,y1,w7,q1,q3,t3]
       ·linarith only[w9,j9,g3,t7,t8,w6,t6,w1,y0,ut,tf,y1,w7,q1,q3,t3]
    ·rcases h.cash67 with q2|⟨q2,j0⟩
     ·exfalso;linarith only[q1,q2]
     ·rcases h.uCases with q4|⟨q4,j7,f7,g2,y3⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
       ·exfalso;linarith only[ez,kwz,t4,tf,q0]
       ·rcases splitGap53 h.modT (by decide) (0) with j2|j2
        ·exfalso;linarith only[q1,j2,q4]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with j1|j1
         ·linarith only[ez,w9,t7,kwz,w6,t6,t1,w1,y0,j2,j1,w7,q3,q4,t3]
         ·linarith only[w9,t7,t8,w6,t6,t1,w1,y0,j1,q0,j2,w7,q3,q4,t3]
      ·rcases splitGap53 h.q.hp (by decide) (15) with q0|q0
       ·exfalso;linarith only[ez,kwz,t4,tf,q0]
       ·rcases step53 T (15) with j2|j2
        ·rcases h.neg hz with j1|⟨j1,y4⟩
         ·rcases step53 T (10) with j6|j6
          ·linarith only[t7,t8,w6,t6,q4,f7,w1,y0,q0,tf,j0,w7,j6,q3,uk,t3]
          ·linarith only[j6,t7,t8,w6,j1,t6,t1,q4,w1,y0,q0,w7,q3,uk,t3]
         ·rcases splitGap53 h.modT (by decide) (3) with j6|j6
          ·rcases splitMultiple53 hb0 (by decide) (-2) with f0|f0
           ·linarith only[t7,kwz,t8,w6,t6,f7,w1,y0,f0,j0,j6,w7,q3,um,t3,j1]
           ·linarith only[t7,kwz,t8,w6,t6,f7,w1,y0,f0,q0,j0,j6,w7,q3,um,j1]
          ·exfalso;linarith only[q4,j6,j2]
        ·rcases splitGap53 h.modT (by decide) (3) with j1|j1
         ·exfalso;linarith only[j2,j1,um]
         ·linarith only[t7,kwz,t8,w6,t6,t1,w1,y0,q0,j1,w7,q3,uk,um,t3]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
    rcases h.neg hz with q1|⟨q1,q8⟩
    ·linarith only[q3,ve,t7,t8,o7,w6,q1,t6,t1,j8,w1,y0,tf,w7,o0]
    ·linarith only[q3,ve,t7,t8,o7,w6,t6,t1,w1,y0,kz,tf,w7,q8,o0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t1:=h.pay.pos;have t3:=h.q.he.2;have t5:=h.q.hv.2;have t7:=h.q.hL;have t8:=h.q.hi;have w1:=h.q.hX;have w6:=h.cz;have w9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,q6⟩|⟨q5,q6⟩
  ·rcases h.fix with q3|⟨q3,q9,j4⟩
   ·rcases hf with q1|q1
    ·rcases more (by omega) with q2|q2
     ·linarith only[w9,q2,av,uv,t7,t8,o7,w6,un,t1,hg,w1,q6,q1,cm,h.bi,t3]
     ·linarith only[w9,t5,uv,t7,o7,w6,t1,hg,w1,ut,q5,q2,q6,cm,h.bi,t3]
    ·rcases more (by omega) with q2|q2
     ·linarith only[w9,q2,av,t7,t8,w6,h.q.ha,t1,hg,w1,ut,q5,q6,cm,h.bi,q3,t3]
     ·linarith only[w9,t5,uv,t7,o7,w6,t1,hg,w1,ut,q5,q2,q6,cm,h.bi,t3]
   ·rcases h.cash67 with q1|⟨q1,q8⟩
    ·exfalso;linarith only[q3,q1]
    ·rcases hf with q2|q2
     ·rcases more (by omega) with q4|q4
      ·linarith only[w9,q4,av,t7,t8,w6,h.q.ha,t1,hg,q3,w1,q6,q2,cm,h.bi,q9,t3]
      ·linarith only[w9,t5,av,t7,w6,h.q.hv.1,t1,hg,q3,w1,q5,q8,q4,q6,cm,um,t3]
     ·rcases more (by omega) with q4|q4
      ·linarith only[w9,q4,av,t7,t8,w6,h.q.ha,h.q.hv.1,t1,hg,q3,w1,q5,q6,cm,h.bi,t3]
      ·linarith only[w9,t5,av,t7,w6,h.q.hv.1,t1,hg,q3,w1,q5,q8,q4,q6,cm,um,t3]
  ·linarith only[her,w9,t5,uv,t7,q5,t8,o7,w6,t1,q6,w1,cm,h.bi,gr,t3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have t1:=h.pay.pos;have t3:=h.q.he.2;have t4:=h.q.hv.1;have t5:=h.q.hv.2;have t6:=h.q.hc;have t8:=h.q.hi;have w6:=h.cz;have w7:=h.bi;have w9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q3|q3
    ·linarith only[hk,w9,av,hX,t8,o7,w6,hL,h.q.ha,t4,t6,t1,hg,wax1,q3,w7,wax0,t3]
    ·linarith only[hk,w9,t5,uv,hX,o7,w6,hL,t6,t1,hg,wax1,ut,q3,w7,wax0,t3]
   ·rcases nu with q3|q3
    ·linarith only[hk,w9,av,t8,o7,w6,wax2,h.q.ha,t4,t6,t1,hg,wax3,wax1,q3,w7,wax0,t3]
    ·linarith only[hk,w9,t5,uv,o7,w6,wax2,t6,t1,hg,wax3,wax1,ut,q3,w7,wax0,t3]
   ·rcases nu with q3|q3
    ·linarith only[hk,w9,av,t8,o7,w6,h.q.ha,t4,t6,t1,hg,wax2,wax1,q3,wax3,w7,wax0,t3]
    ·linarith only[hk,w9,t5,uv,o7,w6,t6,t1,hg,wax2,wax1,ut,wax3,q3,w7,wax0,t3]
   ·rcases h.vCases with q3|⟨q3,q9,j4,j8,f9,o0⟩
    ·rcases step53 w (0) with q1|q1
     ·linarith only[q7,hk,w9,ue,t8,o7,w6,t6,t1,wax1,wax2,wax0,w7,q3,re,q1]
     ·rcases h.uCases with q2|⟨q2,j0,f1,j5,f8⟩
      ·linarith only[q7,hk,q1,w9,o7,w6,t4,t6,t1,wax1,hs,wax2,wax0,q2,t3,re]
      ·linarith only[q7,hk,t5,w6,t6,t1,q2,j0,ur,wax1,wax2,wax0,w7,q3,uk,t3]
    ·have vr:=hv q3
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exfalso;linarith only[vr,q1,t3]
     ·linarith only[q7,q3,hk,w9,t8,o7,w6,t6,t1,q1,wax1,wax2,wax0,w7,o0,t3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q3|q3
   ·linarith only[y,w9,av,ue,t8,o7,w6,h.q.ha,t4,t1,q7,hs,q3,cm,lmu,xmu,w7,t3]
   ·rcases nearDiv53 nuq with q1|⟨q1,q8⟩
    ·linarith only[hk,y,w9,ie,uv,o7,w6,t1,q7,ut,q3,cm,lmu,xmu,w7,q1,t3]
    ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
     ·exfalso;linarith only[q2,q7]
     ·linarith only[hk,j0,y,w9,uv,ue,t8,w6,t1,q7,rv,ut,q1,q8,xmu,w7,t3]
     ·rcases h.vCases with q4|⟨q4,j7,f7,g2,y3,y8⟩
      ·rcases step53 w (0) with q0|q0
       ·linarith only[q2,hk,y,w9,ue,t8,o7,w6,t1,j0,q1,q8,xmu,w7,q4,re,q0]
       ·rcases h.uCases with j2|⟨j2,g0,g8,y5,y6⟩
        ·linarith only[q2,hk,q0,y,w9,o7,w6,t4,t1,j0,hs,q1,q8,xmu,j2,t3,re]
        ·linarith only[q2,hk,y,t5,w6,t1,j2,g0,j0,ur,q1,q8,xmu,w7,q4,uk,t3]
      ·have vr:=hv q4
       rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
       ·exfalso;linarith only[vr,q0,t3]
       ·linarith only[q2,q4,hk,y,w9,t8,o7,w6,t1,q0,j0,q1,q8,xmu,w7,y8,t3]
     ·linarith only[hk,y,w9,uv,ue,t8,w6,t1,rv,ut,j0,q1,q8,cm,xmu,w7,t3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.pole.1;have o9:=h.pay.floor;have t1:=h.pay.pos;have t3:=h.q.he.2;have t4:=h.q.hv.1;have t5:=h.q.hv.2;have t6:=h.q.hc;have t7:=h.q.hL;have t8:=h.q.hi;have w1:=h.q.hX;have w6:=h.cz;have w7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,f3⟩|⟨q7,f3⟩|⟨q7,f3⟩
  ·specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[wax0,high.eq,h.so,t5,hw,h.b0,t4,h.q.ha,hg]
   ·exfalso;linarith only[wax0,high.eq,h.so,t5,hw,h.b0,t4,h.q.ha,hg]
   ·linarith only[wax0,high.eq,av,hw,la,h.b0,o7,w6,wax1,t4,t6,t1,hg,w1,wax2,ut,t3]
   ·linarith only[wax0,high.eq,av,la,t7,t8,h.b0,o7,w6,t4,t6,t1,hg,wax1,w1,ut,t3]
   ·linarith only[wax0,high.eq,av,la,wax2,t8,h.b0,o7,w6,wax1,t4,t6,t1,hg,wax3,ut,t3]
   ·rcases splitGap53 h.q.hp (by decide) (44) with q3|q3
    ·linarith only[wax0,high.eq,av,la,t7,h.b0,o7,w6,wax1,t4,un,t6,t1,hg,wax2,q3,t3]
    ·linarith only[wax0,high.eq,h.so,av,la,t7,t8,h.b0,w6,wax1,t6,t1,hg,wax2,q3,ut,t3]
   ·rcases h.mains60 high with ⟨q3,q9⟩|⟨q3,q9,j4,j8⟩|⟨q3,q9,j4,j8⟩|⟨q3,q9,j4,j8,f9⟩|⟨q3,q9,j4,j8,f9⟩
    ·rcases h.cash67 with q1|⟨q1,q8⟩
     ·exfalso;linarith only[q3,q1]
     ·linarith only[wax0,q7,high.eq,lm,o9,av,uv,t8,w6,wax1,t6,wax2,w1,q8,w7,t3,high.w2]
    ·rcases step53 p (373) with q1|q1
     ·linarith only[wax0,q7,high.eq,t5,q9,w6,wax1,t4,t6,wax2,w1,ut,j4,j8,w7,q3,q1]
     ·linarith only[wax0,q7,high.eq,q1,av,o7,w6,wax1,un,t6,wax2,w1,j4,j8,w7,t3,high.w2]
    ·rcases h.vCases with q1|⟨q1,q8,f2,j3,g5,g7⟩
     ·linarith only[wax0,q7,high.eq,lm,w6,wax1,h.q.ha,t6,q9,wax2,w1,ut,j8,w7,q3,q1,t3]
     ·exfalso;linarith only[q1,q8,t8,j4,t3,high.w2]
    ·linarith only[wax0,q7,high.eq,lm,t5,ie,w6,wax1,t4,t6,wax2,w1,ut,q9,j8,w7,q3]
    ·linarith only[wax0,q7,high.eq,lm,ie,w6,wax1,t4,t6,wax2,w1,ut,q9,j8,w7,q3,t3]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[q7,high.eq,lm,o9,t5,av,t7,o7,w6,t4,t6,w1,y7,wax0,w7,t3,high.w2]
    ·linarith only[q7,high.eq,lm,o9,t5,av,t7,o7,w6,t4,t6,wax1,w1,ge8,w7,t3,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[q7,high.eq,f3,lm,av,la,t7,t8,o7,w6,t1,w1,y,ut,w7,t3,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[q7,high.eq,lm,av,la,t7,t8,o7,w6,t1,w1,y,f3,ut,w7,t3,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,lm,av,la,t7,t8,o7,w6,t1,w1,y,ut,q7,f3,w7,t3,high.w2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

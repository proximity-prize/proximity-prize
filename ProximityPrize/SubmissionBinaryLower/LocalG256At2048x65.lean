import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalG256At2048x65_1:MixRules62 .psi 2048 ⟨1771353450,1855393781,-1743325238,381148608,1058989629,-1440122238,-279789945,0,30901059,1144552644,26200349,39213121,-568803875,3449999826,56109577,0,8312594⟩ 45009703:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o4:=h.q.hr;have o5:=h.q.ha;have o8:=h.limit;have o9:=h.cz;have t1:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q7,f2,g2⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩
  ·rcases compatibleZero67x0 (mix) q2 (by omega) with ⟨q1,q9,j2,j5⟩|⟨q1,q9,j2,j5,f3⟩
   ·linarith only[o1,o3,y9,h.q.hs,t1,o9,y5,y1,re,ezr,erz,q2,q7,g2,j5]
   ·linarith only[lev,o1,o3,y9,h.q.hs,t1,y5,y1,re,ezr,erz,q2,q7,g2,j5,f3]
  ·rcases h.noGPay with q1|⟨q1,q9⟩|q1
   ·exfalso;linarith only[lev,y6,y9,h.q.hv.2,t1,h.so,az,hz.hw,q2,q1]
   ·rcases h.cash67 with q0|⟨q0,q5⟩
    ·exfalso;linarith only[q1,q0]
    ·rcases compatibleZero67x1 (mix) q2 (by omega) with ⟨q3,q4⟩|⟨q3,q4,j3⟩
     ·linarith only[lev,o1,o2,o3,y9,t1,o9,y4,un,ezr,erz,az,hz.hw,q2,q7,q5,q4]
     ·linarith only[lev,o1,o2,o3,y9,t1,y4,un,ezr,erz,az,hz.hw,q2,q7,q5,q4,j3]
   ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩
    ·rcases h.cash67 with q3|⟨q3,q4⟩
     ·exfalso;linarith only[q0,q3]
     ·rcases compatibleZero67x1 (mix) q2 (by omega) with ⟨q6,j4⟩|⟨q6,j4,j7⟩
      ·linarith only[lev,o1,o2,o3,y9,t1,o9,un,ezr,erz,az,hz.hw,q2,q7,q1,q4,j4]
      ·linarith only[lev,o1,o2,o3,y9,t1,un,ezr,erz,az,hz.hw,q2,q7,q1,q4,j4,j7]
    ·rcases compatibleZero67x1 (mix) q2 (by omega) with ⟨q3,q4⟩|⟨q3,q4,j3⟩
     ·linarith only[lev,o1,o2,y8,o3,t1,o9,o8,y1,un,ez,ezr,q2,q7,q1,q5,q4]
     ·linarith only[lev,o1,o2,y8,o3,t1,o8,y1,un,ez,ezr,q2,q7,q1,q5,q4,j3]
    ·rcases compatibleZero67x1 (mix) q2 (by omega) with ⟨q3,q4⟩|⟨q3,q4,j3⟩
     ·linarith only[lev,o1,o2,o3,y9,t1,o9,o8,ut,ezr,erz,hz.hw,q2,q7,q0,j0,q4]
     ·linarith only[lev,o1,o2,o3,y9,t1,o8,ut,ezr,erz,hz.hw,q2,q7,q0,j0,q4,j3]
    ·rcases compatibleZero67x1 (mix) q2 (by omega) with ⟨q3,q4⟩|⟨q3,q4,j3⟩
     ·linarith only[lev,o1,o2,y8,o3,y9,t1,o9,o8,y1,un,ezr,erz,q2,q7,j0,q4]
     ·linarith only[lev,o1,o2,y8,o3,y9,t1,o8,y1,un,ezr,erz,q2,q7,j0,q4,j3]
    ·rcases compatibleZero67x1 (mix) q2 (by omega) with ⟨q3,q4⟩|⟨q3,q4,j3⟩
     ·linarith only[lev,o1,o2,y9,o5,t1,o9,re,ut,ue,erz,q2,q7,q0,j1,j0,q4]
     ·linarith only[lev,o1,o2,y9,o5,t1,re,ut,ue,erz,q2,q7,q0,j1,j0,q4,j3]
    ·rcases compatibleZero67x1 (mix) q2 (by omega) with ⟨q3,q4⟩|⟨q3,q4,j3⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j4⟩|q6|q6|q6
      ·exfalso;linarith only[q0,q6]
      ·exfalso;linarith only[q5,q6]
      ·linarith only[lev,o1,o2,y6,o3,y9,o4,t1,o9,o8,ut,erz,q2,q7,q0,q4,q6]
      ·linarith only[lev,o1,o2,o3,y9,o4,t1,o9,o8,re,ut,erz,q2,q7,q0,q4,j4]
      ·linarith only[lev,o1,o2,y6,o3,y9,o4,t1,o9,ut,erz,q2,q7,q0,j0,q4,q6]
      ·linarith only[lev,o1,o2,o3,y9,o4,t1,o9,o8,re,ut,erz,q2,q7,q0,q4,q6]
      ·linarith only[lev,o1,o2,y6,o3,y9,o4,t1,o9,o8,ut,erz,q2,q7,q0,q4,q6]
     ·linarith only[lev,o1,o2,y8,o3,t1,o8,y1,un,ez,ezr,q2,q7,q1,j0,q4,j3]
    ·rcases compatibleZero67x1 (mix) q2 (by omega) with ⟨q3,q4⟩|⟨q3,q4,j3⟩
     ·linarith only[lev,o1,o2,y8,o3,t1,o9,o8,y1,un,ez,ezr,erz,q2,q7,j0,q4]
     ·linarith only[lev,o1,o2,y8,o3,t1,o8,y1,un,ez,ezr,erz,q2,q7,j0,q4,j3]
  ·rcases h.noGPay with q1|⟨q1,q9⟩|q1
   ·exfalso;linarith only[lev,y6,y9,h.q.hv.2,t1,h.so,az,hz.hw,q2,q1]
   ·rcases h.cash67 with q0|⟨q0,q5⟩
    ·exfalso;linarith only[q1,q0]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x2 (mix) q2 (by omega)
     linarith only[lev,o1,o2,o3,y9,t1,o9,y4,un,ezr,erz,az,hz.hw,q2,q7,q5,q4]
   ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩
    ·rcases h.cash67 with q3|⟨q3,q4⟩
     ·exfalso;linarith only[q0,q3]
     ·obtain ⟨q6,j4⟩:=compatibleZero67x2 (mix) q2 (by omega)
      linarith only[lev,o1,o2,o3,y9,t1,o9,un,ezr,erz,az,hz.hw,q2,q7,q1,q4,j4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x2 (mix) q2 (by omega)
     linarith only[lev,o1,o2,y8,o3,t1,o9,o8,y1,un,ez,ezr,q2,q7,q1,q5,q4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x2 (mix) q2 (by omega)
     linarith only[lev,o1,o2,o3,y9,t1,o9,o8,ut,ezr,erz,hz.hw,q2,q7,q0,j0,q4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x2 (mix) q2 (by omega)
     linarith only[lev,o1,o2,y8,o3,y9,t1,o9,o8,y1,un,ezr,erz,q2,q7,j0,q4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x2 (mix) q2 (by omega)
     linarith only[lev,o1,o2,y9,o5,t1,o9,re,ut,ue,erz,q2,q7,q0,j1,j0,q4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x2 (mix) q2 (by omega)
     linarith only[lev,o1,o2,y8,o3,t1,o9,o8,y1,un,ez,ezr,q2,q7,q1,j0,q4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x2 (mix) q2 (by omega)
     linarith only[lev,o1,o2,y8,o3,t1,o9,o8,y1,un,ez,ezr,erz,q2,q7,j0,q4]
  ·rcases h.noGPay with q1|⟨q1,q9⟩|q1
   ·exfalso;linarith only[lev,y6,y9,h.q.hv.2,t1,h.so,az,hz.hw,q2,q1]
   ·rcases h.cash67 with q0|⟨q0,q5⟩
    ·exfalso;linarith only[q1,q0]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x3 (mix) q2 (by omega)
     linarith only[lev,o1,o2,y6,y9,o4,o5,t1,o9,y4,av,ur,erz,q2,q7,q5,q4]
   ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩
    ·rcases h.cash67 with q3|⟨q3,q4⟩
     ·exfalso;linarith only[q0,q3]
     ·obtain ⟨q6,j4⟩:=compatibleZero67x3 (mix) q2 (by omega)
      linarith only[lev,o1,o2,y6,y9,o4,o5,t1,o9,av,ur,erz,q2,q7,q1,q4,j4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x3 (mix) q2 (by omega)
     linarith only[lev,o1,o2,y8,o3,t1,o9,o8,y1,un,ez,ezr,q2,q7,q1,q5,q4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x3 (mix) q2 (by omega)
     linarith only[lev,o1,o2,o3,y9,t1,o9,o8,ut,ezr,erz,hz.hw,q2,q7,q0,j0,q4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x3 (mix) q2 (by omega)
     linarith only[lev,o1,o2,y8,o3,y9,t1,o9,o8,y1,un,ezr,erz,q2,q7,j0,q4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x3 (mix) q2 (by omega)
     linarith only[lev,o1,o2,y9,o5,t1,o9,re,ut,ue,erz,q2,q7,q0,j1,j0,q4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x3 (mix) q2 (by omega)
     linarith only[lev,o1,o2,y8,o3,t1,o9,o8,y1,un,ez,ezr,q2,q7,q1,j0,q4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x3 (mix) q2 (by omega)
     linarith only[lev,o1,o2,y8,o3,t1,o9,o8,y1,un,ez,ezr,erz,q2,q7,j0,q4]
  ·rcases compatibleZero67x4 (mix) q2 (by omega) with ⟨q1,q9,j2⟩|⟨q1,q9,j2⟩|⟨q1,q9⟩
   ·linarith only[lev,o1,o2,o3,t1,o9,y5,ut,uv,uk,ez,kz,kwz,q2,q7,j2]
   ·linarith only[lev,o1,o2,o3,t1,y5,ut,uv,uk,ez,kz,kwz,q2,q7,q9,j2]
   ·linarith only[lev,o1,o2,o3,t1,o9,y5,ut,uv,uk,ez,kz,kwz,q7,q1,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  have up67:0≤0*(k+i)+500000*G:=by linarith only[hg,lev]
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o0:=h.q.hv.2;have o2:=h.q.hL;have o3:=h.q.hi;have o5:=h.q.ha;have o9:=h.cz;have t1:=h.b0;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,f2⟩|⟨q2,q7,f2⟩|⟨q2,q7⟩
  ·rcases hf with q1|q1
   ·rcases compatibleFar67x0 (costs53 mix hp) q2 (by omega) with ⟨q0,q5⟩|⟨q0,q5,j1⟩
    ·linarith only[lev,o2,y8,o3,o0,h.q.hK,t1,t2,o9,y5,y1,uv,cm,hg,q7,q1,q5]
    ·linarith only[lev,o2,y8,o3,o0,t1,t2,o9,y5,y1,uv,cm,hg,q7,q1,q0,j1]
   ·rcases compatibleFar67x0 (costs53 mix hp) q2 (by omega) with ⟨q0,q5⟩|⟨q0,q5,j1⟩
    ·linarith only[lev,o2,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,cm,hg,q2,q7,q1,q5]
    ·linarith only[lev,o2,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,cm,hg,q2,q7,q1,j1]
  ·rcases hf with q1|q1
   ·rcases h.far1 hg more q2 with q0|q0
    ·obtain ⟨q3,q4,j3⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by omega)
     linarith only[lev,o2,y8,o3,o0,t1,t2,o9,y5,y1,uv,cm,hg,q2,q7,q1,j3]
    ·rcases h.bucket hg with q3|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩
     ·exfalso;linarith only[lev,q0,q3]
     ·obtain ⟨q6,j4,j7⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by omega)
      linarith only[lev,o2,y8,o3,o0,t1,t2,o9,y5,y1,uv,q2,q7,q1,q0,q4,j7]
     ·obtain ⟨q6,j4,j7⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by omega)
      linarith only[lev,o2,y8,o3,o0,t1,t2,o9,y5,y1,uv,q2,q7,q1,q3,q4,j7]
     ·obtain ⟨q6,j4,j7⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by omega)
      linarith only[lev,o2,y8,o3,o0,t1,t2,o9,y5,y1,uv,q2,q7,q1,q3,q4,j7]
   ·rcases h.far1 hg more q2 with q0|q0
    ·obtain ⟨q3,q4,j3⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by omega)
     linarith only[lev,o2,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,cm,hg,q2,q7,q1,j3]
    ·rcases h.bucket hg with q3|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩
     ·exfalso;linarith only[lev,q0,q3]
     ·obtain ⟨q6,j4,j7⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by omega)
      linarith only[lev,o2,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,q2,q7,q1,q0,q4,j7]
     ·obtain ⟨q6,j4,j7⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by omega)
      linarith only[lev,o2,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,q2,q7,q1,q3,q4,j7]
     ·obtain ⟨q6,j4,j7⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by omega)
      linarith only[lev,o2,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,q2,q7,q1,q3,q4,j7]
  ·rcases id hp with q1|⟨q1,q9⟩|q1
   ·exfalso;linarith only[lev,q2,q1]
   ·rcases compatibleFar67x2 (costs53 mix hp) q2 (by omega) with ⟨q0,q5,j1⟩|⟨q0,q5⟩
    ·linarith only[lev,o3,t1,t2,o9,y5,ut,uv,cm,ie,ef,gr,her,q2,f2,q9,j1]
    ·exfalso;linarith only[lev,q1,q0]
   ·rcases compatibleFar67x2 (costs53 mix hp) q2 (by omega) with ⟨q0,q5,j1⟩|⟨q0,q5⟩
    ·exfalso;linarith only[lev,q1,q0]
    ·linarith only[lev,o2,y8,o3,o0,t1,o9,y1,y4,uv,av,cm,gr,her,hw,f2,q1,q5]
  ·obtain ⟨q1,q9⟩:=compatibleFar67x3 (costs53 mix hp) q2 (by omega)
   linarith only[lev,o2,y8,o3,o0,t1,o9,y1,y4,uv,av,cm,gr,her,hw,q2,f2,q9]
  ·obtain ⟨q1,q9⟩:=compatibleFar67x4 (costs53 mix hp) q2 (by omega)
   linarith only[lev,o2,y8,o3,o0,t1,o9,y1,y4,uv,av,cm,gr,her,hw,q2,q7,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  have up67:0≤0*(k+i)+500000*G:=by linarith only[hg,lev]
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y5:=h.pay.pos;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o0:=h.q.hv.2;have o1:=h.q.hc;have o3:=h.q.hi;have o5:=h.q.ha;have o9:=h.cz;have t1:=h.b0;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q8|q8
  ·specialize eqn2 q8
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn q8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by omega) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q3,q4⟩:=eqn2
      linarith only[lev,o1,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,hg,hs,hL,wax1,q1,q3,q4]
     ·obtain ⟨q3,q4⟩:=eqn2
      linarith only[lev,o1,y8,o3,o0,t1,t2,o9,y5,y1,uv,hg,hs,hL,wax0,wax1,q0,q4]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q6,j4⟩:=eqn2
       linarith only[lev,o1,y8,o3,o0,t1,t2,o9,y5,y1,uv,hg,hs,hL,wax1,q1,q6,j4]
      ·obtain ⟨q6,j4⟩:=eqn2
       linarith only[lev,o1,y8,o3,o0,t1,t2,o9,y5,y1,uv,hg,hs,hL,wax1,q1,q6,j4]
     ·rcases nu with q3|q3
      ·obtain ⟨q6,j4⟩:=eqn2
       exfalso;linarith only[lev,hg,q5,q6]
      ·obtain ⟨q6,j4⟩:=eqn2
       exfalso;linarith only[lev,hg,q5,q6]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q3,q4,j3,f1⟩:=eqn2
      linarith only[lev,o1,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,hg,hs,wax1,wax3,q1,q3,f1]
     ·obtain ⟨q3,q4,j3,f1⟩:=eqn2
      linarith only[lev,o1,y8,o3,o0,t1,t2,o9,y5,y1,uv,hg,hs,wax0,wax1,wax3,q0,f1]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q6,j4,j7,j8⟩:=eqn2
       linarith only[lev,o1,y8,o3,o0,t1,t2,o9,y5,y1,uv,hg,hs,wax1,wax3,q1,q6,j8]
      ·obtain ⟨q6,j4,j7,j8⟩:=eqn2
       linarith only[lev,o1,y8,o3,o0,t1,t2,o9,y5,y1,uv,hg,hs,wax1,wax3,q1,q6,j8]
     ·rcases nu with q3|q3
      ·obtain ⟨q6,j4,j7,j8⟩:=eqn2
       exfalso;linarith only[lev,hg,q5,q6]
      ·obtain ⟨q6,j4,j7,j8⟩:=eqn2
       exfalso;linarith only[lev,hg,q5,q6]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q3,q4,j3,f1⟩:=eqn2
      linarith only[lev,o1,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,hg,hs,wax1,wax3,q1,q3,f1]
     ·rcases nearDiv53 nuq2 with q3|⟨q3,q4⟩
      ·obtain ⟨q6,j4,j7,j8⟩:=eqn2
       linarith only[lev,o1,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,hg,hs,wax1,wax3,q1,q3,j8]
      ·obtain ⟨q6,j4,j7,j8⟩:=eqn2
       exfalso;linarith only[lev,hg,q4,q6]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q6,j4,j7,j8⟩:=eqn2
       linarith only[lev,o1,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,hg,hs,wax0,wax1,wax3,q3,j8]
      ·obtain ⟨q6,j4,j7,j8⟩:=eqn2
       linarith only[lev,o1,y8,o3,o0,t1,t2,o9,y5,y1,uv,hs,q8,wax1,wax3,q1,q0,j8]
     ·rcases nu with q3|q3
      ·obtain ⟨q6,j4,j7,j8⟩:=eqn2
       exfalso;linarith only[lev,hg,q5,q6]
      ·obtain ⟨q6,j4,j7,j8⟩:=eqn2
       exfalso;linarith only[lev,hg,q5,q6]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q3,q4,j3⟩:=eqn2
      linarith only[lev,o1,o3,h.q.hs,t1,t2,o9,y5,y1,un,av,ue,hs,rv,lmu2,q8,wax2,q1,j3]
     ·obtain ⟨q3,q4,j3⟩:=eqn2
      linarith only[lev,o1,o3,h.q.hs,t1,t2,o9,y5,y1,un,av,ue,hs,rv,lmu2,q8,wax2,q1,j3]
    ·rcases nu with q0|q0
     ·obtain ⟨q3,q4,j3⟩:=eqn2
      linarith only[lev,o1,o3,h.q.hs,t1,t2,o9,y5,y1,un,av,ue,hs,rv,lmu,q8,wax2,q0,j3]
     ·obtain ⟨q3,q4,j3⟩:=eqn2
      linarith only[lev,o1,o3,h.q.hs,t1,t2,o9,y5,y1,ur,ue,hs,rv,q8,wax0,wax2,j3]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith only[lev,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,cm,hs,hL,lmu2,q8,y2,y,q1,q0]
    ·linarith only[lev,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,cm,hs,lmu2,lmu,q8,y2,y,q1,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q5⟩
    ·rcases nu with q3|q3
     ·linarith only[lev,y8,o3,o0,t1,t2,o9,y5,y1,un,av,cm,hs,lmu,q8,y2,y,q1,q0,q3]
     ·linarith only[lev,y8,o3,o0,t1,t2,o9,y5,y1,uv,cm,hs,lmu2,q8,y2,y,q1,q0,q3]
    ·rcases nu with q3|q3
     ·linarith only[lev,o3,o5,t1,t2,o9,y5,y1,av,ue,cm,hs,rv,lmu,q8,y2,y,q1,q5,q3]
     ·linarith only[lev,o3,t1,t2,o9,y5,y1,ut,ur,ue,cm,hs,rv,q8,y2,y,q0,q5,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  have up67:0≤0*(k+i)+500000*G:=by linarith only[high.hi,lev]
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o0:=h.q.hv.2;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o5:=h.q.ha;have o9:=h.cz;have t1:=h.b0;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,f0⟩|⟨q8,f0⟩|⟨q8,f0⟩
  ·have extra:=mainY q8
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one q8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[lev,y9,o0,o5,t1,t2,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[lev,y9,o0,o5,t1,t2,hg,hw,high.eq,wax0]
   ·obtain ⟨q1,q9,j2⟩:=compatibleMain67x2 (extra) wax0 (by omega)
    linarith only[lev,o1,y9,t1,t2,o9,y5,y1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,j2]
   ·obtain ⟨q1,q9⟩:=compatibleMain67x3 (extra) wax0 (by omega)
    rcases splitGap53 h.q.hp (by decide) (921) with q0|q0
    ·rcases step53 k (1125) with q3|q3
     ·exfalso;linarith only[lev,y9,o0,o5,t1,t2,hg,high.eq,wax0,q3]
     ·rcases step53 i (0) with q6|q6
      ·exfalso;linarith only[lev,y8,y9,o5,t1,hg,la,high.eq,wax0,q0,q6]
      ·linarith only[o1,y9,t1,t2,high.eq,o2,y8,o5,o9,y5,ut,av,hg,wax0,wax1,q9,q3,q6]
    ·rcases h.vCases with q3|⟨q3,q4,j3,f1,f8,f9⟩
     ·rcases h.uCases with q6|⟨q6,j4,j7,j8,g3⟩
      ·linarith only[o3,y9,o5,t1,t2,o9,high.eq,o1,o2,y5,wax0,wax1,q9,q0,ut,av,hg,la]
      ·linarith only[o1,t1,t2,high.hw,high.eq,o2,y8,o3,o9,y5,um,hg,wax0,wax1,q9,q3,j4,j7]
     ·linarith only[y8,t2,high.hi,high.eq,o1,o2,o3,t1,o9,y5,y1,wax0,wax1,q9,q0,q3,q4,f9]
   ·obtain ⟨q1,q9,j2,j5⟩:=compatibleMain67x4 (extra) wax0 (by omega)
    linarith only[lev,o1,y6,o3,y9,t1,t2,o9,y5,y1,av,hg,la,high.eq,wax0,wax1,wax3,j5]
   ·obtain ⟨q1,q9,j2⟩:=compatibleMain67x5 (extra) wax0 (by omega)
    rcases step53 r (1433) with q0|q0
    ·linarith only[lev,o1,o2,y9,t1,t2,o9,y5,y1,un,av,hg,la,high.eq,wax0,wax2,j2,q0]
    ·rcases h.uCases with q3|⟨q3,q4,j3,f1,f8⟩
     ·rcases h.vCases with q6|⟨q6,j4,j7,j8,g3,g5⟩
      ·rcases splitGap53 h.q.hp (by decide) (716) with j6|j6
       ·exfalso;linarith only[y8,q0,j6]
       ·linarith only[o1,o2,y8,o5,o9,y1,high.eq,o3,t1,t2,y5,q8,wax0,wax2,j2,q3,q6,j6]
      ·linarith only[o1,y8,t2,y5,high.w2,o2,o3,t1,o9,y1,hg,high.eq,wax0,wax2,j2,q3,q6,j4]
     ·linarith only[o1,t1,t2,high.hw,high.eq,o2,y8,o3,o9,y5,um,uv,hg,wax0,wax2,j2,q4,j3]
   ·rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,j2,j5⟩|⟨q1,q9,j2,j5⟩|⟨q1,q9,j2,j5,f3⟩|⟨q1,q9,j2,j5,f3⟩
    ·rcases h.cash67 with q0|⟨q0,q5⟩
     ·exfalso;linarith only[q1,q0]
     ·obtain ⟨q3,q4,j3,_⟩:=compatibleMain67x6 (extra) wax0 (by omega)
      rcases h.vCases with q6|⟨q6,j4,j7,j8,g3,g5⟩
      ·rcases splitGap53 h.q.hp (by decide) (682) with j6|j6
       ·rcases splitGap53 h.modT (by decide) (686) with j9|j9
        ·linarith only[lev,o1,y8,y9,o5,t1,o9,av,hg,lm,high.w2,wax0,wax1,wax2,q5,j3,j6,j9]
        ·linarith only[y6,o3,o9,y4,high.eq,high.w2,t1,av,lm,q8,wax0,wax1,wax2,j3,q6,j9,cm,q5]
       ·rcases h.uCases with j9|⟨j9,g7,g4,g8,g9⟩
        ·linarith only[o1,y6,o3,o5,high.w2,t1,o9,y4,lm,high.eq,q8,wax0,wax1,wax2,q5,j3,j6,j9]
        ·rcases splitGap53 h.q.hp (by decide) (683) with f4|f4
         ·linarith only[lev,o1,t1,o9,y4,um,ie,lm,high.eq,q8,wax0,wax1,wax2,q5,j3,q6,g4,f4]
         ·linarith only[y6,o3,t1,o9,high.eq,y4,q8,wax0,wax2,q5,j3,q6,f4,av,cm,lm,q4,g4]
      ·exfalso;linarith only[q1,g3]
    ·obtain ⟨q0,q5,j1,_⟩:=compatibleMain67x6 (extra) wax0 (by omega)
     rcases h.vCases with q3|⟨q3,q4,j3,f1,f8,f9⟩
     ·rcases splitGap53 h.q.hp (by decide) (682) with q6|q6
      ·linarith only[lev,o1,y9,o5,t1,o9,ut,high.eq,high.w2,q8,wax0,wax1,wax2,q1,j2,j5,j1,q6]
      ·linarith only[o1,y8,o3,o5,high.w2,high.w5,t1,o9,ut,high.eq,q8,wax0,wax1,wax2,q1,j5,j1,q6]
     ·linarith only[lev,o1,y8,o3,t1,o9,y1,high.eq,high.w2,q8,wax0,wax1,wax2,j5,j1,q3,q4,f9]
    ·rcases h.vCases with q0|⟨q0,q5,j1,j0,f7,g1⟩
     ·obtain ⟨q3,q4,j3,_⟩:=compatibleMain67x6 (extra) wax0 (by omega)
      rcases step53 r (1365) with q6|q6
      ·exfalso;linarith only[lev,y8,o5,hg,lm,q9,q0,q6]
      ·linarith only[o1,y8,o3,o5,t1,o9,ut,lm,high.eq,q8,wax0,wax1,wax2,q1,j5,q0,j3,q6]
     ·exfalso;linarith only[y8,o3,high.w2,j2,q0,q5]
    ·obtain ⟨q0,q5,j1,_⟩:=compatibleMain67x6 (extra) wax0 (by omega)
     linarith only[lev,o1,y6,y9,t1,o9,ut,ie,lm,high.eq,q8,wax0,wax1,wax2,q1,q9,j5,j1]
    ·obtain ⟨q0,q5,j1,_⟩:=compatibleMain67x6 (extra) wax0 (by omega)
     linarith only[lev,o1,y6,y9,t1,o9,ut,ie,lm,high.eq,q8,wax0,wax1,wax2,q1,q9,j5,j1]
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,j2,j5⟩|⟨q1,q9,j2,j5⟩|⟨q1,q9,j2,j5,f3⟩|⟨q1,q9,j2,j5,f3⟩
     ·rcases h.cash67 with q0|⟨q0,q5⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q3,q4⟩:=compatibleMain67x7 (extra) wax0 (by omega)
       linarith only[lev,o1,o2,o3,t1,o9,y4,uv,av,ie,lm,high.eq,high.w2,q8,wax0,y7,q5,q4]
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[lev,o1,o2,o3,t1,o9,ut,av,lm,high.eq,high.w2,q8,wax0,y7,q1,j2,j5,q5]
     ·rcases h.vCases with q0|⟨q0,q5,j1,j0,f7,g1⟩
      ·obtain ⟨q3,q4⟩:=compatibleMain67x7 (extra) wax0 (by omega)
       linarith only[lev,o1,o2,y8,o3,o5,t1,o9,ut,lm,high.eq,q8,wax0,y7,q1,j5,q0,q4]
      ·exfalso;linarith only[y8,o3,high.w2,j2,q0,q5]
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[lev,o1,o2,y6,y9,t1,o9,ut,ie,lm,high.eq,q8,wax0,y7,q1,q9,j5,q5]
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[lev,o1,o2,y6,y9,t1,o9,ut,ie,lm,high.eq,q8,wax0,y7,q1,q9,j5,q5]
    ·rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,j2,j5⟩|⟨q1,q9,j2,j5⟩|⟨q1,q9,j2,j5,f3⟩|⟨q1,q9,j2,j5,f3⟩
     ·rcases h.cash67 with q0|⟨q0,q5⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q3,q4⟩:=compatibleMain67x7 (extra) wax0 (by omega)
       linarith only[lev,o1,o2,o3,t1,o9,y4,uv,av,ie,lm,high.eq,high.w2,q8,wax1,ge8,q5,q4]
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[lev,o1,o2,o3,t1,o9,ut,av,lm,high.eq,high.w2,q8,wax1,ge8,q1,j2,j5,q5]
     ·rcases h.vCases with q0|⟨q0,q5,j1,j0,f7,g1⟩
      ·obtain ⟨q3,q4⟩:=compatibleMain67x7 (extra) wax0 (by omega)
       linarith only[lev,o1,o2,y8,o3,o5,t1,o9,ut,lm,high.eq,q8,wax1,ge8,q1,j5,q0,q4]
      ·exfalso;linarith only[y8,o3,high.w2,j2,q0,q5]
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[lev,o1,o2,y6,y9,t1,o9,ut,ie,lm,high.eq,q8,wax1,ge8,q1,q9,j5,q5]
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[lev,o1,o2,y6,y9,t1,o9,ut,ie,lm,high.eq,q8,wax1,ge8,q1,q9,j5,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q8 with q1|⟨q1,q9⟩|q1
   ·linarith only[lev,o2,y6,o3,y9,t1,t2,o9,y5,y1,av,la,high.eq,q8,f0,y,y2,q1]
   ·linarith only[lev,y6,o3,y9,t1,t2,o9,y5,y1,av,la,high.eq,q8,f0,y,y2,q1,q9]
   ·rcases h.mains60 high with ⟨q0,q5⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0,f7⟩|⟨q0,q5,j1,j0,f7⟩
    ·rcases h.cash67 with q3|⟨q3,q4⟩
     ·exfalso;linarith only[q0,q3]
     ·linarith only[lev,o2,o3,t1,o9,y4,uv,av,ie,lm,high.eq,high.w2,q8,f0,y,y2,q1,q4]
    ·linarith only[lev,o2,o3,t1,o9,ut,av,lm,high.eq,high.w2,q8,f0,y,y2,q1,q0,j1,j0]
    ·linarith only[lev,o2,y8,o3,t1,o9,ut,uv,high.eq,high.w2,high.w5,q8,f0,y,y2,q1,q0,j0]
    ·linarith only[lev,o2,y6,y9,t1,o9,ut,ie,lm,high.eq,q8,f0,y,y2,q1,q0,q5,j0]
    ·linarith only[lev,o2,y6,y9,t1,o9,ut,ie,lm,high.eq,q8,f0,y,y2,q1,q0,q5,j0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q8 with q1|⟨q1,q9,j2⟩|q1
   ·linarith only[lev,o2,y6,o3,y9,t1,t2,o9,y5,y1,av,la,high.eq,q8,f0,y,y2,q1]
   ·linarith only[lev,o3,t1,t2,o9,y5,y1,av,lm,la,high.eq,high.w2,q8,f0,y,y2,q1,q9]
   ·linarith only[lev,o2,o0,t1,o9,y4,ut,uv,av,ie,lm,high.eq,high.w2,q8,f0,y,y2,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[lev,o2,y8,o3,t1,t2,o9,y5,ut,av,lm,la,high.eq,high.w2,q8,f0,y,y2]
theorem cLocalG256At2048x65_2:MixRules62 .skip 2048 ⟨1860595789,1825630537,-1715168114,354225594,1062742390,-1416951984,-442254398,0,132817855,1073355697,25779071,38636137,-398696460,2862076534,114586,55022373,25964111⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y4:=h.pay.floor;have y6:=h.q.he.1;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o6:=h.q.hX;have o8:=h.limit;have o9:=h.cz;have t0:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q7,f2,g2⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩
  ·linarith only[o1,o3,y9,h.q.hs,t0,o9,h.pay.pos,y1,un,ezr,erz,q2,q7,f2,g2]
  ·rcases h.noGPay with q1|⟨q1,q9⟩|q1
   ·exfalso;linarith only[lev,y6,y9,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q1]
   ·rcases h.cash67 with q0|⟨q0,q5⟩
    ·exfalso;linarith only[q1,q0]
    ·linarith only[lev,o1,o2,o6,o3,y9,t0,o9,y4,un,ezr,erz,az,hz.hw,q2,q7,q5]
   ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩
    ·rcases h.cash67 with q3|⟨q3,q4⟩
     ·exfalso;linarith only[q0,q3]
     ·linarith only[lev,o1,o2,o6,o3,y9,t0,o9,un,ezr,erz,az,hz.hw,q2,q7,q1,q4]
    ·linarith only[lev,o1,o2,o6,y8,o3,t0,o9,o8,y1,un,ez,ezr,q2,q7,q1,q5]
    ·linarith only[lev,o1,o2,o6,y6,o3,y9,h.q.hr,t0,o9,o8,ut,erz,q2,q7,q0,j0]
    ·linarith only[lev,o1,o2,o6,y8,o3,y9,t0,o9,o8,y1,un,ezr,erz,q2,q7,j0]
    ·linarith only[lev,o1,o2,o6,y9,h.q.ha,t0,o9,ut,ue,ezr,erz,q2,q7,q0,j1,j0]
    ·linarith only[lev,o1,o2,o6,y8,o3,t0,o9,o8,y1,un,ez,ezr,erz,q2,q7,j0]
    ·linarith only[lev,o1,o2,o6,y8,o3,t0,o9,o8,y1,un,ez,ezr,erz,q2,q7,j0]
  ·rcases h.noGPay with q1|⟨q1,q9⟩|q1
   ·exfalso;linarith only[lev,y6,y9,h.q.hv.2,h.b0,h.so,az,hz.hw,q2,q1]
   ·rcases h.cash67 with q0|⟨q0,q5⟩
    ·exfalso;linarith only[q1,q0]
    ·linarith only[lev,o1,o2,o6,o3,y9,t0,o9,y4,un,ezr,erz,az,hz.hw,q2,q7,q5]
   ·linarith only[lev,o1,o2,o6,y9,t0,o9,y1,un,ez,ezr,erz,az,hz.hw,q2,q7,q1]
  ·linarith only[lev,o1,o2,o6,y6,y9,h.q.hv.2,h.q.hr,t0,o9,y4,av,rb,ezr,erz,q2,q7]
  ·linarith only[lev,o1,o2,o6,y8,o3,t0,o9,h.pay.pos,ut,uk,ez,kz,kwz,q2,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  have up67:0≤0*(k+i)+500000*G:=by linarith only[hg,lev]
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y5:=h.pay.pos;have y8:=h.q.he.2;have o2:=h.q.hL;have o3:=h.q.hi;have o6:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,f2⟩|⟨q2,q7,f2⟩|⟨q2,q7⟩
  ·rcases hf with q1|q1
   ·linarith only[lev,o2,o6,y8,o3,h.q.hv.2,h.b0,h.so,h.cz,y5,y1,uv,uk,cm,hg,q7,q1]
   ·linarith only[lev,o2,o6,y8,o3,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,y5,y1,av,cm,hg,q2,q7,q1]
  ·linarith only[lev,o2,o6,o3,h.b0,h.so,h.cz,y5,ut,uv,cm,hg,ie,gr,her,q2,q7]
  ·linarith only[lev,o2,o6,o3,h.b0,h.cz,y5,ut,uv,cm,hg,ie,ef,gr,her,q2,f2]
  ·linarith only[lev,o2,o6,y8,o3,h.q.hv.2,h.bi,h.cz,y1,h.pay.floor,uv,av,cm,gr,her,hw,q2,f2]
  ·linarith only[lev,o2,o6,y8,o3,h.q.hv.2,h.bi,h.cz,y1,h.pay.floor,uv,av,cm,gr,her,hw,q2,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  have up67:0≤0*(k+i)+500000*G:=by linarith only[hg,lev]
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y5:=h.pay.pos;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o1:=h.q.hc;have o3:=h.q.hi;have o9:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q8|q8
  ·specialize eqn q8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·linarith only[lev,o1,y8,o3,y9,h.bi,o9,y5,y1,un,av,hg,hk,hs,hL,hX,wax0,wax1,q1]
    ·linarith only[lev,o1,y8,o3,h.bi,o9,y5,y1,un,uv,hg,hk,hs,hL,hX,wax0,wax1,q1]
   ·rcases nu with q1|q1
    ·linarith only[lev,o1,y8,o3,y9,h.bi,o9,y5,y1,un,av,hg,hk,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[lev,o1,y8,o3,h.bi,o9,y5,y1,un,uv,hg,hk,hs,wax0,wax1,wax2,wax3,q1]
   ·rcases nu with q1|q1
    ·linarith only[lev,o1,y8,o3,y9,h.bi,o9,y5,y1,un,av,hg,hk,hs,wax0,wax1,wax2,wax3,q1]
    ·linarith only[lev,o1,y8,o3,h.bi,o9,y5,y1,un,uv,hg,hk,hs,wax0,wax1,wax2,wax3,q1]
   ·linarith only[lev,o1,o3,h.bi,o9,y5,y1,ut,uk,ue,hk,hs,rv,q8,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·linarith only[lev,y8,o3,y9,h.q.ha,h.b0,h.so,o9,y5,y1,av,cm,hk,hL,hX,xmu,q8,y,q1]
   ·linarith only[lev,o3,h.b0,h.so,o9,y5,ut,uv,ur,ue,cm,hk,rv,lmu,xmu,q8,y,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  have up67:0≤0*(k+i)+500000*G:=by linarith only[high.hi,lev]
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o0:=h.q.hv.2;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o5:=h.q.ha;have o6:=h.q.hX;have o9:=h.cz;have t0:=h.bi;have t1:=h.b0;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,f0⟩|⟨q8,f0⟩|⟨q8,f0⟩
  ·have extra:=mainY q8
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one q8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[lev,y9,o0,o5,t1,t2,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[lev,y9,o0,o5,t1,t2,hg,hw,high.eq,wax0]
   ·linarith only[lev,o1,o6,y9,t1,t2,o9,y5,y1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (921) with q1|q1
    ·rcases h.uCases with q0|⟨q0,q5,j1,j0,f7⟩
     ·rcases step53 k (1125) with q3|q3
      ·exfalso;linarith only[lev,y9,o0,o5,t1,t2,hg,high.eq,wax0,q3]
      ·rcases step53 i (0) with q6|q6
       ·exfalso;linarith only[lev,y8,y9,o5,t1,hg,la,high.eq,wax0,q1,q6]
       ·linarith only[y9,t1,t2,o9,y5,y1,high.hi,o1,o2,o6,y8,o5,high.eq,wax0,wax1,q0,q3,q6]
     ·exfalso;linarith only[lev,y8,y9,o0,t1,t2,hg,high.eq,wax0,q1,j1]
    ·rcases h.uCases with q0|⟨q0,q5,j1,j0,f7⟩
     ·rcases h.vCases with q3|⟨q3,q4,j3,f1,f8,f9⟩
      ·linarith only[o1,y8,y9,o5,y5,y1,high.hi,high.eq,o2,o6,o3,t1,t2,o9,wax0,wax1,q1,q0]
      ·linarith only[o2,o6,y8,o3,t1,t2,high.eq,o1,o9,y5,y1,q8,wax0,wax1,q1,q0,q3,q4]
     ·linarith only[y8,o3,y9,t1,o9,y5,high.hi,o1,o2,o6,t2,um,high.eq,wax0,wax1,q1,q5,j1]
   ·rcases step53 r (1638) with q1|q1
    ·rcases splitGap53 h.q.hp (by decide) (818) with q0|q0
     ·exfalso;linarith only[lev,y8,y9,o0,o5,t1,t2,hg,high.eq,wax0,q0]
     ·exfalso;linarith only[lev,y9,o5,t1,t2,hg,ie,high.eq,wax0,q1,q0]
    ·rcases h.uCases with q0|⟨q0,q5,j1,j0,f7⟩
     ·rcases h.vCases with q3|⟨q3,q4,j3,f1,f8,f9⟩
      ·linarith only[o1,y8,y9,o5,t1,y5,high.hi,high.eq,o3,t2,o9,y1,wax0,wax1,wax2,wax3,q1,q0]
      ·linarith only[t2,y5,y1,high.hw,high.eq,o1,y8,o3,t1,o9,hg,wax0,wax1,wax2,wax3,q0,q3,q4]
     ·linarith only[o3,t1,o9,y5,high.hi,high.hw,o1,y8,y9,t2,um,high.eq,wax0,wax1,wax2,wax3,q5,j1]
   ·rcases step53 r (1433) with q1|q1
    ·linarith only[lev,o1,o2,y9,t1,o9,y5,y1,un,av,hg,ie,la,high.eq,wax0,wax1,wax2,q1]
    ·rcases h.uCases with q0|⟨q0,q5,j1,j0,f7⟩
     ·rcases h.vCases with q3|⟨q3,q4,j3,f1,f8,f9⟩
      ·rcases splitGap53 h.q.hp (by decide) (716) with q6|q6
       ·exfalso;linarith only[y8,q1,q6]
       ·linarith only[o1,y8,y9,o5,t1,y5,high.hi,high.eq,o2,o3,t2,o9,y1,wax0,wax1,wax2,q0,q6]
      ·linarith only[o3,t2,y1,high.eq,high.w2,o1,o2,y8,t1,o9,y5,hg,wax0,wax1,wax2,q0,q3,q4]
     ·linarith only[o3,o9,y5,high.hi,high.hw,o1,o2,y8,y9,t1,t2,um,high.eq,wax0,wax1,wax2,q5,j1]
   ·clear * - wax0 extra lev
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,j2,j5⟩|⟨q1,q9,j2,j5⟩|⟨q1,q9,j2,j5,f3⟩|⟨q1,q9,j2,j5,f3⟩
     ·rcases h.cash67 with q0|⟨q0,q5⟩
      ·exfalso;linarith only[q1,q0]
      ·rcases h.vCases with q3|⟨q3,q4,j3,f1,f8,f9⟩
       ·rcases splitGap53 h.q.hp (by decide) (682) with q6|q6
        ·rcases splitGap53 h.modT (by decide) (1710) with j6|j6
         ·linarith only[lev,o1,o2,o6,y8,y9,o5,t0,o9,av,hg,high.eq,high.w2,wax0,y7,q5,q6,j6]
         ·linarith only[lev,o1,o2,o6,y8,y9,o0,t0,o9,y4,av,high.eq,high.w2,q8,wax0,y7,q6,j6]
        ·rcases h.uCases with j6|⟨j6,f5,f6,g0,y0⟩
         ·rcases splitGap53 h.modT (by decide) (1706) with j9|j9
          ·linarith only[y6,o3,o5,o9,y4,high.eq,high.w2,o1,o2,o6,t0,lm,q8,wax0,y7,q5,q6,j6]
          ·rcases step53 k (2218) with f4|f4
           ·linarith only[lev,o1,o2,o6,y9,t0,o9,y4,ie,high.eq,high.w5,q8,wax0,y7,q5,q6,j6,f4]
           ·linarith only[o1,y6,y9,high.w2,high.w5,o2,o6,o3,t0,o9,y4,high.eq,q8,eq7,y7,q5,j6,f4]
         ·rcases splitGap53 h.q.hp (by decide) (683) with j9|j9
          ·linarith only[lev,o1,o2,o6,t0,o9,y4,um,ie,lm,high.eq,q8,wax0,y7,q5,q3,f6,j9]
          ·linarith only[y6,o3,t0,high.eq,o2,o6,o9,y4,q8,y7,q5,q3,j9,av,cm,lm,eq7,f6]
       ·exfalso;linarith only[q1,f8]
     ·rcases h.vCases with q0|⟨q0,q5,j1,j0,f7,g1⟩
      ·linarith only[lev,o1,o2,o6,o3,o5,t0,o9,ut,lm,high.eq,high.w2,q8,wax0,y7,q1,j5,q0]
      ·linarith only[lev,o1,o2,o6,y8,o3,t0,o9,y1,high.eq,high.w2,q8,wax0,y7,j5,q0,q5,g1]
     ·rcases h.vCases with q0|⟨q0,q5,j1,j0,f7,g1⟩
      ·rcases step53 r (1365) with q3|q3
       ·exfalso;linarith only[lev,y8,o5,hg,lm,q9,q0,q3]
       ·linarith only[o3,o5,o9,high.eq,o1,o2,o6,y8,t0,ut,lm,q8,wax0,y7,q1,j5,q0,q3]
      ·exfalso;linarith only[y8,o3,high.w2,j2,q0,q5]
     ·linarith only[lev,o1,o2,o6,y6,o3,t0,o9,ut,ie,lm,high.eq,q8,wax0,y7,q1,q9,j5]
     ·linarith only[lev,o1,o2,o6,y6,o3,t0,o9,ut,ie,lm,high.eq,q8,wax0,y7,q1,q9,j5]
    ·rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,j2,j5⟩|⟨q1,q9,j2,j5⟩|⟨q1,q9,j2,j5,f3⟩|⟨q1,q9,j2,j5,f3⟩
     ·rcases h.cash67 with q0|⟨q0,q5⟩
      ·exfalso;linarith only[q1,q0]
      ·linarith only[lev,o1,o2,o6,o3,t0,o9,y4,uv,av,ie,lm,high.eq,high.w2,q8,wax1,ge8,q5]
     ·linarith only[lev,o1,o2,o6,o3,t0,o9,ut,av,lm,high.eq,high.w2,q8,wax1,ge8,q1,j2,j5]
     ·linarith only[lev,o1,o2,o6,y8,o3,t0,o9,ut,uv,high.eq,high.w2,high.w5,q8,wax1,ge8,q1,j5]
     ·linarith only[lev,o1,o2,o6,y6,o3,t0,o9,ut,ie,lm,high.eq,q8,wax1,ge8,q1,q9,j5]
     ·linarith only[lev,o1,o2,o6,y6,o3,t0,o9,ut,ie,lm,high.eq,q8,wax1,ge8,q1,q9,j5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q8 with q1|⟨q1,q9⟩|q1
   ·linarith only[lev,o2,o6,o3,y9,t1,t2,o9,y5,y1,ut,av,la,high.eq,q8,f0,y,q1]
   ·linarith only[lev,o6,o3,y9,t1,t2,o9,y5,y1,ut,av,la,high.eq,q8,f0,y,q1,q9]
   ·linarith only[lev,o2,o6,y8,o0,t0,o9,y4,ut,uv,av,lm,high.eq,high.w2,q8,f0,y,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q8 with q1|⟨q1,q9,j2⟩|q1
   ·linarith only[lev,o2,o6,o3,y9,t1,t2,o9,y5,y1,ut,av,la,high.eq,q8,f0,y,q1]
   ·linarith only[lev,o3,t1,t2,o9,y5,y1,av,lm,la,high.eq,high.w2,q8,f0,y,q1,q9,j2]
   ·linarith only[lev,o2,o6,y8,o0,t0,o9,y4,ut,uv,av,lm,high.eq,high.w2,q8,f0,y,q1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,o2,o6,y8,o3,t1,t2,o9,y5,ut,av,cm,lm,la,high.eq,high.w2,f0,y]
theorem cLocalG256At2048x65_3:MixRules62 .aux 2048 ⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩ 25812724:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o4:=h.q.hr;have o5:=h.q.ha;have o6:=h.q.hX;have o8:=h.limit;have o9:=h.cz;have t1:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q7,f2,g2⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7⟩
  ·rcases compatibleZero67x0 (mix) q2 (by omega) with ⟨q1,q9,j2,j5⟩|⟨q1,q9,j2,j5,f3⟩
   ·linarith only[o1,o3,h.q.hs,t1,o9,y5,y1,un,ue,ezr,erz,q2,q7,f2,g2,j5]
   ·linarith only[lev,o1,o3,h.q.hs,t1,y5,y1,un,ue,ezr,erz,q2,q7,f2,g2,j5,f3]
  ·rcases h.noGPay with q1|⟨q1,q9⟩|q1
   ·exfalso;linarith only[lev,y6,y9,h.q.hv.2,t1,h.so,az,hz.hw,q2,q1]
   ·rcases h.cash67 with q0|⟨q0,q5⟩
    ·exfalso;linarith only[q1,q0]
    ·rcases compatibleZero67x1 (mix) q2 (by omega) with ⟨q3,q4⟩|⟨q3,q4,j3⟩
     ·linarith only[lev,o1,o2,o6,y9,t1,o9,y4,re,av,ur,ue,erz,hz.hw,q2,q7,q5,q4]
     ·linarith only[lev,o1,o2,o6,y9,t1,y4,re,av,ur,ue,erz,hz.hw,q2,q7,q5,q4,j3]
   ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩
    ·rcases h.cash67 with q3|⟨q3,q4⟩
     ·exfalso;linarith only[q0,q3]
     ·rcases compatibleZero67x1 (mix) q2 (by omega) with ⟨q6,j4⟩|⟨q6,j4,j7⟩
      ·linarith only[lev,o1,o2,o6,y6,y9,o4,o5,t1,o9,av,ur,erz,q2,q7,q1,q4,j4]
      ·linarith only[lev,o1,o2,o6,y6,y9,o4,o5,t1,av,ur,erz,q2,q7,q1,q4,j4,j7]
    ·rcases compatibleZero67x1 (mix) q2 (by omega) with ⟨q3,q4⟩|⟨q3,q4,j3⟩
     ·linarith only[lev,o1,o2,o6,y8,o3,t1,o9,o8,y1,un,ez,ezr,q2,q7,q1,q5,q4]
     ·linarith only[lev,o1,o2,o6,y8,o3,t1,o8,y1,un,ez,ezr,q2,q7,q1,q5,q4,j3]
    ·rcases compatibleZero67x1 (mix) q2 (by omega) with ⟨q3,q4⟩|⟨q3,q4,j3⟩
     ·linarith only[lev,o1,o2,o6,y6,o3,y9,o4,t1,o9,o8,ut,erz,q2,q7,q0,j0,q4]
     ·linarith only[lev,o1,o2,o6,y6,o3,y9,o4,t1,o8,ut,erz,q2,q7,q0,j0,q4,j3]
    ·rcases compatibleZero67x1 (mix) q2 (by omega) with ⟨q3,q4⟩|⟨q3,q4,j3⟩
     ·rcases h.zero66 with q6|q6|q6|q6
      ·exfalso;linarith only[q0,q6]
      ·exfalso;linarith only[q5,q6]
      ·rcases h.zero67 with j6|j6|j6|⟨j6,f5⟩|j6|j6|j6
       ·exfalso;linarith only[q0,j6]
       ·exfalso;linarith only[q5,j6]
       ·linarith only[lev,o1,o2,o6,y6,o3,o4,t1,o9,o8,ut,erz,hz.hw,q2,q7,q0,q4,j6]
       ·linarith only[lev,o1,o2,o6,o3,y9,o4,t1,o9,o8,ut,erz,q2,q7,q0,q4,q6,f5]
       ·linarith only[lev,o1,o2,o6,o3,y9,o4,t1,o9,ut,erz,q2,q7,q0,j0,q4,q6,j6]
       ·linarith only[lev,o1,o2,o6,o3,y9,o4,t1,o9,o8,ut,erz,q2,q7,q0,q4,q6,j6]
       ·linarith only[lev,o1,o2,o6,o3,y9,o4,t1,o9,o8,ut,erz,q2,q7,q0,q4,q6,j6]
      ·rcases h.zero67 with j6|j6|j6|⟨j6,f5⟩|j6|j6|j6
       ·exfalso;linarith only[q0,j6]
       ·exfalso;linarith only[q5,j6]
       ·linarith only[lev,o1,o2,o6,y6,o3,y9,o4,t1,o9,ut,erz,q2,q7,q0,q4,q6,j6]
       ·linarith only[lev,o1,o2,o6,o3,y9,o4,t1,o9,ut,ue,erz,q2,q7,q0,q4,q6,f5]
       ·linarith only[lev,o1,o2,o6,o3,y9,o4,o5,t1,o9,ut,erz,q2,q7,q0,j0,q4,j6]
       ·linarith only[lev,o1,o2,o6,o3,y9,o4,t1,o9,ut,ue,erz,q2,q7,q0,q4,q6,j6]
       ·linarith only[lev,o1,o2,o6,o3,y9,o4,t1,o9,ut,ue,erz,q2,q7,q0,q4,q6,j6]
     ·linarith only[lev,o1,o2,o6,y8,o3,y9,t1,o8,y1,un,ezr,erz,q2,q7,j0,q4,j3]
    ·rcases compatibleZero67x1 (mix) q2 (by omega) with ⟨q3,q4⟩|⟨q3,q4,j3⟩
     ·linarith only[lev,o1,o2,o6,y9,o5,t1,o9,re,ut,ue,erz,q2,q7,q0,j1,j0,q4]
     ·linarith only[lev,o1,o2,o6,y9,o5,t1,re,ut,ue,erz,q2,q7,q0,j1,j0,q4,j3]
    ·rcases compatibleZero67x1 (mix) q2 (by omega) with ⟨q3,q4⟩|⟨q3,q4,j3⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j4⟩|q6|q6|q6
      ·exfalso;linarith only[q0,q6]
      ·exfalso;linarith only[q5,q6]
      ·linarith only[lev,o1,o2,o6,y6,o3,y9,o4,t1,o9,o8,ut,erz,q2,q7,q0,q4,q6]
      ·linarith only[lev,o1,o2,o6,o3,y9,o4,t1,o9,o8,ut,ue,erz,q2,q7,q0,q4,j4]
      ·linarith only[lev,o1,o2,o6,y6,o3,y9,o4,t1,o9,ut,erz,q2,q7,q0,j0,q4,q6]
      ·linarith only[lev,o1,o2,o6,o3,y9,o4,t1,o9,o8,ut,ue,erz,q2,q7,q0,q4,q6]
      ·linarith only[lev,o1,o2,o6,o3,y9,o4,t1,o9,o8,ut,ue,erz,q2,q7,q0,q4,q6]
     ·linarith only[lev,o1,o2,o6,y8,o3,t1,o8,y1,un,ez,ezr,q2,q7,q1,j0,q4,j3]
    ·rcases compatibleZero67x1 (mix) q2 (by omega) with ⟨q3,q4⟩|⟨q3,q4,j3⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j4⟩|q6|q6|q6
      ·exfalso;linarith only[q0,q6]
      ·exfalso;linarith only[q5,q6]
      ·linarith only[lev,o1,o2,o6,y6,o3,y9,t1,o9,o8,ut,ezr,erz,q2,q7,q0,q4,q6]
      ·linarith only[lev,o1,o2,o6,o3,y9,o4,t1,o9,o8,ut,ue,erz,q2,q7,q0,q4,j4]
      ·linarith only[lev,o1,o2,o6,y6,o3,y9,o4,t1,o9,ut,erz,q2,q7,q0,j0,q4,q6]
      ·linarith only[lev,o1,o2,o6,o3,y9,o4,t1,o9,o8,ut,ue,erz,q2,q7,q0,q4,q6]
      ·linarith only[lev,o1,o2,o6,o3,y9,o4,t1,o9,o8,ut,ue,erz,q2,q7,q0,q4,q6]
     ·linarith only[lev,o1,o2,o6,y8,o3,t1,o8,y1,un,ez,ezr,erz,q2,q7,j0,q4,j3]
  ·rcases h.noGPay with q1|⟨q1,q9⟩|q1
   ·exfalso;linarith only[lev,y6,y9,h.q.hv.2,t1,h.so,az,hz.hw,q2,q1]
   ·rcases h.cash67 with q0|⟨q0,q5⟩
    ·exfalso;linarith only[q1,q0]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x2 (mix) q2 (by omega)
     linarith only[lev,o1,o2,o6,y9,t1,o9,y4,re,ue,ezr,erz,az,hz.hw,q2,q7,q5,q4]
   ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩
    ·rcases h.cash67 with q3|⟨q3,q4⟩
     ·exfalso;linarith only[q0,q3]
     ·obtain ⟨q6,j4⟩:=compatibleZero67x2 (mix) q2 (by omega)
      linarith only[lev,o1,o2,o6,y6,y9,o4,o5,t1,o9,av,ur,erz,q2,q7,q1,q4,j4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x2 (mix) q2 (by omega)
     linarith only[lev,o1,o2,o6,y8,o3,t1,o9,o8,y1,un,ez,ezr,q2,q7,q1,q5,q4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x2 (mix) q2 (by omega)
     linarith only[lev,o1,o2,o6,y6,o3,y9,o4,t1,o9,o8,ut,erz,q2,q7,q0,j0,q4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x2 (mix) q2 (by omega)
     linarith only[lev,o1,o2,o6,y8,o3,y9,t1,o9,o8,y1,un,ezr,erz,q2,q7,j0,q4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x2 (mix) q2 (by omega)
     linarith only[lev,o1,o2,o6,y9,o5,t1,o9,re,ut,ue,erz,q2,q7,q0,j1,j0,q4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x2 (mix) q2 (by omega)
     linarith only[lev,o1,o2,o6,y8,o3,t1,o9,o8,y1,un,ez,ezr,q2,q7,q1,j0,q4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x2 (mix) q2 (by omega)
     linarith only[lev,o1,o2,o6,y8,o3,t1,o9,o8,y1,un,ez,ezr,erz,q2,q7,j0,q4]
  ·rcases h.noGPay with q1|⟨q1,q9⟩|q1
   ·exfalso;linarith only[lev,y6,y9,h.q.hv.2,t1,h.so,az,hz.hw,q2,q1]
   ·rcases h.cash67 with q0|⟨q0,q5⟩
    ·exfalso;linarith only[q1,q0]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x3 (mix) q2 (by omega)
     linarith only[lev,o1,o2,o6,y9,t1,o9,y4,re,ue,ezr,erz,az,hz.hw,q2,q7,q5,q4]
   ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩|⟨q0,q5,j1,j0⟩
    ·rcases h.cash67 with q3|⟨q3,q4⟩
     ·exfalso;linarith only[q0,q3]
     ·obtain ⟨q6,j4⟩:=compatibleZero67x3 (mix) q2 (by omega)
      linarith only[lev,o1,o2,o6,y6,y9,o4,o5,t1,o9,av,ur,erz,q2,q7,q1,q4,j4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x3 (mix) q2 (by omega)
     linarith only[lev,o1,o2,o6,y8,o3,t1,o9,o8,y1,un,ez,ezr,q2,q7,q1,q5,q4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x3 (mix) q2 (by omega)
     linarith only[lev,o1,o2,o6,y6,o3,y9,o4,t1,o9,o8,ut,erz,q2,q7,q0,j0,q4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x3 (mix) q2 (by omega)
     linarith only[lev,o1,o2,o6,y8,o3,y9,t1,o9,o8,y1,un,ezr,erz,q2,q7,j0,q4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x3 (mix) q2 (by omega)
     linarith only[lev,o1,o2,o6,y9,o5,t1,o9,re,ut,ue,erz,q2,q7,q0,j1,j0,q4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x3 (mix) q2 (by omega)
     linarith only[lev,o1,o2,o6,y8,o3,t1,o9,o8,y1,un,ez,ezr,q2,q7,q1,j0,q4]
    ·obtain ⟨q3,q4⟩:=compatibleZero67x3 (mix) q2 (by omega)
     linarith only[lev,o1,o2,o6,y8,o3,t1,o9,o8,y1,un,ez,ezr,erz,q2,q7,j0,q4]
  ·rcases compatibleZero67x4 (mix) q2 (by omega) with ⟨q1,q9,j2⟩|⟨q1,q9,j2⟩|⟨q1,q9⟩
   ·rcases h.vCases with q0|⟨q0,q5,j1,j0,f7,g1⟩
    ·rcases h.fix with q3|⟨q3,q4,j3⟩
     ·have gap67:H≤4*(r-e):=by
       have even:=h.q.hp
       have div:=h.hd
       have non:=h.q.hv.1
       clear * - even div non ez kwz q2
       omega
      rcases splitGap53 h.q.hp (by decide) (255) with q6|q6
      ·exfalso;linarith only[lev,h.q.hv.1,ez,kwz,q2,q6]
      ·rcases h.zeros60 with ⟨j6,f5⟩|⟨j6,f5⟩|⟨j6,f5,f6,g0⟩|⟨j6,f5,f6,g0⟩|⟨j6,f5,f6,g0⟩|⟨j6,f5,f6,g0⟩|⟨j6,f5,f6,g0⟩
       ·exfalso;linarith only[q3,j6]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j9|j9
        ·linarith only[gap67,h.q.hc,h.cz,h.q.hL,h.q.hi,h.b0,h.so,h.pay.pos,ut,ay,q7,q1,q9,j2,q0,q3,q6,f5,j9]
        ·rcases step53 w (0) with f4|f4
         ·linarith only[gap67,h.q.hc,h.q.hL,h.q.hi,h.so,h.pay.pos,h.b0,h.cz,ut,q7,q1,q9,j2,q0,q3,q6,f4]
         ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,ez,q2,q7,q9,j2,q3,f4]
       ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.floor,ut,q2,q7,q9,j2,q0,q3,f5,f6]
       ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,q2,q7,q9,j2,q0,q3,f5,f6,g0]
       ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.floor,ut,q2,q7,q9,j2,q0,q3,f5,f6]
       ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,q2,q7,q9,j2,q0,q3,f5,f6,g0]
       ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,q2,q7,q9,j2,q0,q3,f5,f6,g0]
     ·rcases h.cash67 with q6|⟨q6,j4⟩
      ·exfalso;linarith only[q3,q6]
      ·rcases h.uCases with j6|⟨j6,f5,f6,g0,y0⟩
       ·have gap67:H≤4*(r-e):=by
         have even:=h.q.hp
         have div:=h.hd
         have non:=h.q.hv.1
         clear * - even div non ez kwz q2
         omega
        rcases splitGap53 h.q.hp (by decide) (255) with j9|j9
        ·exfalso;linarith only[lev,h.q.hv.1,ez,kwz,q2,j9]
        ·linarith only[gap67,h.q.hc,h.q.hL,h.q.he.2,h.b0,h.cz,h.pay.pos,h.q.hi,h.so,q7,q1,q9,j2,q0,q3,j6,j9]
       ·have gap67:H≤4*(r-e):=by
         have even:=h.q.hp
         have div:=h.hd
         have non:=h.q.hv.1
         clear * - even div non ez kwz q2
         omega
        rcases splitGap53 h.q.hp (by decide) (255) with j9|j9
        ·exfalso;linarith only[lev,h.q.hv.1,ez,kwz,q2,j9]
        ·rcases step53 T (10) with f4|f4
         ·linarith only[gap67,h.q.hc,h.q.hL,h.q.he.2,h.b0,h.q.hi,h.cz,uk,q2,q7,q9,j2,q0,j4,j6,f6,j9,f4]
         ·rcases splitGap53 h.modT (by decide) (2) with g6|g6
          ·exfalso;linarith only[um,f4,g6]
          ·linarith only[gap67,h.q.hc,h.q.hL,h.q.he.2,h.b0,h.pay.pos,h.q.hi,h.cz,um,uk,q7,q1,q9,j2,q0,j9,g6]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases h.neg hz with q3|⟨q3,q4⟩
     ·linarith only[lev,o1,o2,o3,t1,o9,y5,y1,q2,q7,q9,j2,q0,j0,g1,ve,q3]
     ·linarith only[lev,o1,o2,o3,t1,o9,y5,y1,kz,q2,q7,q9,j2,q0,g1,ve,q4]
   ·linarith only[lev,o1,o2,o6,o3,t1,y5,ut,uv,uk,ez,kz,kwz,q2,q7,q9,j2]
   ·linarith only[lev,o1,o2,o6,o3,t1,o9,y5,ut,uv,uk,ez,kz,kwz,q7,q1,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  have up67:0≤0*(k+i)+500000*G:=by linarith only[hg,lev]
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o0:=h.q.hv.2;have o2:=h.q.hL;have o3:=h.q.hi;have o5:=h.q.ha;have o6:=h.q.hX;have o9:=h.cz;have t1:=h.b0;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,f2⟩|⟨q2,q7,f2⟩|⟨q2,q7⟩
  ·rcases hf with q1|q1
   ·rcases compatibleFar67x0 (costs53 mix hp) q2 (by omega) with ⟨q0,q5⟩|⟨q0,q5,j1⟩
    ·linarith only[lev,o2,o6,y8,o3,o0,h.q.hK,t1,o9,y5,y1,y4,uv,av,cm,hg,q7,q1,q5]
    ·linarith only[lev,o2,o6,y8,o3,o0,t1,t2,o9,y5,y1,uv,cm,hg,q7,q1,q0,j1]
   ·rcases compatibleFar67x0 (costs53 mix hp) q2 (by omega) with ⟨q0,q5⟩|⟨q0,q5,j1⟩
    ·linarith only[lev,o2,o6,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,cm,hg,q2,q7,q1,q5]
    ·linarith only[lev,o2,o6,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,cm,hg,q2,q7,q1,j1]
  ·rcases hf with q1|q1
   ·rcases h.far1 hg more q2 with q0|q0
    ·obtain ⟨q3,q4,j3⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by omega)
     linarith only[lev,o2,y8,o3,o0,t1,t2,o9,y5,y1,uv,cm,hg,q2,q7,q1,q0,j3]
    ·rcases h.bucket hg with q3|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩
     ·exfalso;linarith only[lev,q0,q3]
     ·obtain ⟨q6,j4,j7⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by omega)
      linarith only[lev,o2,o6,y8,o3,o0,t1,t2,o9,y5,y1,uv,q2,q7,q1,q0,q4,j7]
     ·obtain ⟨q6,j4,j7⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by omega)
      linarith only[lev,o2,o6,y8,o3,o0,t1,t2,o9,y5,y1,uv,q2,q7,q1,q3,q4,j7]
     ·obtain ⟨q6,j4,j7⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by omega)
      linarith only[lev,o2,o6,y8,o3,o0,t1,t2,o9,y5,y1,uv,q2,q7,q1,q3,q4,j7]
   ·rcases h.far1 hg more q2 with q0|q0
    ·obtain ⟨q3,q4,j3⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by omega)
     linarith only[lev,o2,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,cm,hg,q2,q7,q1,q0,j3]
    ·rcases h.bucket hg with q3|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩
     ·exfalso;linarith only[lev,q0,q3]
     ·obtain ⟨q6,j4,j7⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by omega)
      linarith only[lev,o2,o6,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,q2,q7,q1,q0,q4,j7]
     ·obtain ⟨q6,j4,j7⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by omega)
      linarith only[lev,o2,o6,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,q2,q7,q1,q3,q4,j7]
     ·obtain ⟨q6,j4,j7⟩:=compatibleFar67x1 (costs53 mix hp) q2 (by omega)
      linarith only[lev,o2,o6,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,q2,q7,q1,q3,q4,j7]
  ·rcases id hp with q1|⟨q1,q9⟩|q1
   ·exfalso;linarith only[lev,q2,q1]
   ·rcases compatibleFar67x2 (costs53 mix hp) q2 (by omega) with ⟨q0,q5,j1⟩|⟨q0,q5⟩
    ·linarith only[lev,o6,o3,t1,t2,o9,y5,ut,uv,cm,ie,ef,gr,her,q2,f2,q9,j1]
    ·exfalso;linarith only[lev,q1,q0]
   ·rcases compatibleFar67x2 (costs53 mix hp) q2 (by omega) with ⟨q0,q5,j1⟩|⟨q0,q5⟩
    ·exfalso;linarith only[lev,q1,q0]
    ·linarith only[lev,o2,o6,y8,o3,o0,t1,o9,y1,y4,uv,av,cm,gr,her,hw,f2,q1,q5]
  ·obtain ⟨q1,q9⟩:=compatibleFar67x3 (costs53 mix hp) q2 (by omega)
   linarith only[lev,o2,o6,y8,o3,o0,t1,o9,y1,y4,uv,av,cm,gr,her,hw,q2,f2,q9]
  ·obtain ⟨q1,q9⟩:=compatibleFar67x4 (costs53 mix hp) q2 (by omega)
   linarith only[lev,o2,o6,y8,o3,o0,t1,o9,y1,y4,uv,av,cm,gr,her,hw,q2,q7,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  have up67:0≤0*(k+i)+500000*G:=by linarith only[hg,lev]
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y5:=h.pay.pos;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o1:=h.q.hc;have o3:=h.q.hi;have o5:=h.q.ha;have o9:=h.cz;have t1:=h.b0;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q8|q8
  ·specialize eqn2 q8
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn q8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by omega) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q3,q4⟩:=eqn2
      linarith only[lev,o1,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,hg,hk,hL,hX,wax1,q1,q3,q4]
     ·obtain ⟨q3,q4⟩:=eqn2
      linarith only[lev,o1,y8,o3,t1,t2,o9,y5,y1,un,uv,hg,hk,hL,hX,wax0,wax1,q0,q4]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q6,j4⟩:=eqn2
       linarith only[lev,o1,y8,o3,t1,t2,o9,y5,y1,un,uv,hg,hk,hL,hX,wax1,q1,q6,j4]
      ·obtain ⟨q6,j4⟩:=eqn2
       linarith only[lev,o1,y8,o3,h.q.hv.2,t1,t2,o9,y5,y1,uv,hg,hk,hL,hX,wax1,q1,q6,j4]
     ·rcases nu with q3|q3
      ·obtain ⟨q6,j4⟩:=eqn2
       exfalso;linarith only[lev,hg,q5,q6]
      ·obtain ⟨q6,j4⟩:=eqn2
       exfalso;linarith only[lev,hg,q5,q6]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q3,q4,j3,f1⟩:=eqn2
      linarith only[lev,o1,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,hg,hk,wax1,wax2,wax3,q1,q3,f1]
     ·obtain ⟨q3,q4,j3,f1⟩:=eqn2
      linarith only[lev,o1,y8,o3,t1,t2,o9,y5,y1,un,uv,hg,hk,wax0,wax1,wax2,wax3,q0,f1]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q6,j4,j7,j8⟩:=eqn2
       linarith only[lev,o1,y8,o3,t1,t2,o9,y5,y1,un,uv,hg,hk,wax1,wax2,wax3,q1,q6,j8]
      ·obtain ⟨q6,j4,j7,j8⟩:=eqn2
       linarith only[lev,o1,y8,o3,h.q.hv.2,t1,t2,o9,y5,y1,uv,hg,hk,wax1,wax2,wax3,q1,q6,j8]
     ·rcases nu with q3|q3
      ·obtain ⟨q6,j4,j7,j8⟩:=eqn2
       exfalso;linarith only[lev,hg,q5,q6]
      ·obtain ⟨q6,j4,j7,j8⟩:=eqn2
       exfalso;linarith only[lev,hg,q5,q6]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q3,q4,j3,f1⟩:=eqn2
      linarith only[lev,o1,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,hg,hk,wax1,wax2,wax3,q1,q3,f1]
     ·rcases nearDiv53 nuq2 with q3|⟨q3,q4⟩
      ·obtain ⟨q6,j4,j7,j8⟩:=eqn2
       linarith only[lev,o1,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,hk,q8,wax1,wax2,wax3,q1,q3,j8]
      ·obtain ⟨q6,j4,j7,j8⟩:=eqn2
       exfalso;linarith only[lev,hg,q4,q6]
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q6,j4,j7,j8⟩:=eqn2
       linarith only[lev,o1,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,hg,hk,wax0,wax1,wax2,wax3,q3,j8]
      ·obtain ⟨q6,j4,j7,j8⟩:=eqn2
       linarith only[lev,o1,y8,o3,h.q.hv.2,t1,t2,o9,y5,y1,uv,hk,q8,wax1,wax2,wax3,q1,q0,j8]
     ·rcases nu with q3|q3
      ·obtain ⟨q6,j4,j7,j8⟩:=eqn2
       exfalso;linarith only[lev,hg,q5,q6]
      ·obtain ⟨q6,j4,j7,j8⟩:=eqn2
       exfalso;linarith only[lev,hg,q5,q6]
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q3,q4,j3⟩:=eqn2
      linarith only[lev,o1,o3,o5,t1,t2,o9,y5,y1,un,av,ue,hg,hk,rv,lmu2,xmu2,wax2,q1,j3]
     ·obtain ⟨q3,q4,j3⟩:=eqn2
      linarith only[lev,o1,o3,o5,t1,t2,o9,y5,y1,un,av,ue,hg,hk,rv,lmu2,xmu2,wax2,q1,j3]
    ·rcases nu with q0|q0
     ·obtain ⟨q3,q4,j3⟩:=eqn2
      linarith only[lev,o1,o3,o5,t1,t2,o9,y5,y1,un,av,ue,hg,hk,rv,lmu,xmu,wax2,q0,j3]
     ·obtain ⟨q3,q4,j3⟩:=eqn2
      linarith only[lev,o1,o3,t1,t2,o9,y5,y1,un,ue,ie,hk,rv,q8,wax0,wax1,wax2,j3]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·linarith only[lev,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,cm,hs,hL,lmu2,xmu2,q8,y2,y,q1,q0]
    ·linarith only[lev,y8,o3,y9,o5,t1,t2,o9,y5,y1,av,cm,hk,lmu2,xmu2,xmu,q8,y2,y,q1,q0]
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q5⟩
    ·rcases nu with q3|q3
     ·linarith only[lev,y8,o3,o5,t1,t2,o9,y5,y1,un,av,cm,hk,lmu,xmu,q8,y2,y,q1,q0,q3]
     ·linarith only[lev,y8,o3,t1,t2,o9,y5,y1,un,uv,cm,hk,lmu2,xmu2,q8,y2,y,q1,q0,q3]
    ·rcases nu with q3|q3
     ·linarith only[lev,y8,o3,y9,t1,t2,o9,y5,y1,un,av,ue,cm,hk,lmu,xmu,q8,y2,y,q5,q3]
     ·rcases h.bucket hg with q6|⟨q6,j4⟩|⟨q6,j4⟩|⟨q6,j4⟩
      ·exfalso;linarith only[lev,q8,q6]
      ·linarith only[lev,o3,t1,t2,o9,y5,y1,ut,ue,ie,hk,rv,xmu2,q8,y2,y,q0,q5,q3,j4]
      ·linarith only[lev,o3,t1,t2,o9,y5,y1,ut,ue,ie,hk,rv,xmu2,y2,y,q0,q5,q3,q6,j4]
      ·linarith only[lev,o3,t1,t2,o9,y5,y1,ut,ue,cm,ie,hk,rv,xmu2,y2,y,q0,q5,q3,j4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  have up67:0≤0*(k+i)+500000*G:=by linarith only[high.hi,lev]
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y1:=h.pay.pole.1;have y4:=h.pay.floor;have y5:=h.pay.pos;have y6:=h.q.he.1;have y8:=h.q.he.2;have y9:=h.q.hv.1;have o1:=h.q.hc;have o2:=h.q.hL;have o3:=h.q.hi;have o5:=h.q.ha;have o6:=h.q.hX;have o9:=h.cz;have t1:=h.b0;have t2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,f0⟩|⟨q8,f0⟩|⟨q8,f0⟩
  ·have extra:=mainY q8
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one q8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[lev,y9,h.q.hv.2,o5,t1,t2,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[lev,y9,h.q.hv.2,o5,t1,t2,hg,hw,high.eq,wax0]
   ·obtain ⟨q1,q9,j2⟩:=compatibleMain67x2 (extra) wax0 (by omega)
    linarith only[lev,o1,o6,y9,t1,t2,o9,y5,y1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,j2]
   ·obtain ⟨q1,q9⟩:=compatibleMain67x3 (extra) wax0 (by omega)
    linarith only[lev,o1,o2,o6,y6,o3,y9,t1,t2,o9,y5,y1,av,hg,la,high.eq,wax0,wax1,q9]
   ·obtain ⟨q1,q9,j2,j5⟩:=compatibleMain67x4 (extra) wax0 (by omega)
    linarith only[lev,o1,y6,o3,y9,t1,t2,o9,y5,y1,av,hg,la,high.eq,wax0,wax1,wax2,wax3,j5]
   ·obtain ⟨q1,q9,j2⟩:=compatibleMain67x5 (extra) wax0 (by omega)
    rcases step53 r (1433) with q0|q0
    ·linarith only[lev,o1,o2,y9,t1,o9,y5,y1,un,av,hg,ie,la,high.eq,wax0,wax1,wax2,j2,q0]
    ·rcases h.uCases with q3|⟨q3,q4,j3,f1,f8⟩
     ·rcases h.vCases with q6|⟨q6,j4,j7,j8,g3,g5⟩
      ·linarith only[o1,o5,t2,high.hi,o2,o3,t1,o9,y5,y1,la,high.eq,wax0,wax1,wax2,j2,q0,q3,q6]
      ·linarith only[o3,t2,o9,y5,y1,high.hi,high.w2,o1,o2,y8,t1,high.eq,wax0,wax1,wax2,j2,q3,q6,j4]
     ·linarith only[o1,o2,y8,y5,high.hw,high.eq,o3,t1,t2,o9,um,uv,hg,wax0,wax1,wax2,j2,q4,j3]
   ·rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,j2,j5⟩|⟨q1,q9,j2,j5⟩|⟨q1,q9,j2,j5,f3⟩|⟨q1,q9,j2,j5,f3⟩
    ·rcases h.cash67 with q0|⟨q0,q5⟩
     ·exfalso;linarith only[q1,q0]
     ·obtain ⟨q3,q4,j3,_⟩:=compatibleMain67x6 (extra) wax0 (by omega)
      rcases h.vCases with q6|⟨q6,j4,j7,j8,g3,g5⟩
      ·rcases splitGap53 h.q.hp (by decide) (682) with j6|j6
       ·rcases splitGap53 h.modT (by decide) (686) with j9|j9
        ·linarith only[lev,o1,o6,y8,y9,o5,t1,o9,av,hg,lm,high.w2,wax0,wax1,wax2,q5,j3,j6,j9]
        ·linarith only[y6,o3,o9,y4,high.eq,high.w2,o6,t1,av,lm,q8,wax2,j3,q6,j9,cm,q5,q3,q4]
       ·rcases h.uCases with j9|⟨j9,g7,g4,g8,g9⟩
        ·linarith only[o1,o6,y6,o5,high.w2,o3,t1,o9,y4,lm,high.eq,q8,wax0,wax1,wax2,q5,j3,j6,j9]
        ·rcases splitGap53 h.q.hp (by decide) (683) with f4|f4
         ·linarith only[lev,o1,o6,t1,o9,y4,um,ie,lm,high.eq,q8,wax0,wax1,wax2,q5,j3,q6,g4,f4]
         ·linarith only[t1,o9,y4,o6,y6,o3,high.eq,q8,wax0,wax1,wax2,q5,j3,q6,f4,av,cm,lm,g4]
      ·exfalso;linarith only[q1,g3]
    ·obtain ⟨q0,q5,j1,_⟩:=compatibleMain67x6 (extra) wax0 (by omega)
     rcases h.vCases with q3|⟨q3,q4,j3,f1,f8,f9⟩
     ·rcases splitGap53 h.q.hp (by decide) (682) with q6|q6
      ·linarith only[lev,o1,o6,y9,o5,t1,o9,ut,high.eq,high.w2,q8,wax0,wax1,wax2,q1,j2,j5,j1,q6]
      ·linarith only[o1,o6,y9,o5,high.w2,high.w5,o3,t1,o9,ut,high.eq,q8,wax0,wax1,wax2,q1,j5,j1,q6]
     ·linarith only[lev,o1,o6,y8,o3,t1,o9,y1,high.eq,high.w2,q8,wax0,wax1,wax2,j5,j1,q3,q4,f9]
    ·obtain ⟨q0,q5,j1,_⟩:=compatibleMain67x6 (extra) wax0 (by omega)
     rcases h.vCases with q3|⟨q3,q4,j3,f1,f8,f9⟩
     ·rcases step53 r (1365) with q6|q6
      ·exfalso;linarith only[lev,y8,o5,hg,lm,q9,q3,q6]
      ·linarith only[o1,o6,y8,o5,o3,t1,o9,ut,lm,high.eq,q8,wax0,wax1,wax2,q1,j5,j1,q3,q6]
     ·exfalso;linarith only[y8,o3,high.w2,j2,q3,q4]
    ·obtain ⟨q0,q5,j1,_⟩:=compatibleMain67x6 (extra) wax0 (by omega)
     linarith only[lev,o1,o6,y6,y9,t1,o9,ut,ie,lm,high.eq,q8,wax0,wax1,wax2,q1,q9,j5,j1]
    ·obtain ⟨q0,q5,j1,_⟩:=compatibleMain67x6 (extra) wax0 (by omega)
     linarith only[lev,o1,o6,y6,y9,t1,o9,ut,ie,lm,high.eq,q8,wax0,wax1,wax2,q1,q9,j5,j1]
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,j2,j5⟩|⟨q1,q9,j2,j5⟩|⟨q1,q9,j2,j5,f3⟩|⟨q1,q9,j2,j5,f3⟩
     ·rcases h.cash67 with q0|⟨q0,q5⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q3,q4⟩:=compatibleMain67x7 (extra) wax0 (by omega)
       linarith only[lev,o1,o2,o6,o3,t1,o9,y4,uv,av,ie,lm,high.eq,high.w2,q8,wax0,y7,q5,q4]
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[lev,o1,o2,o6,o3,t1,o9,ut,av,lm,high.eq,high.w2,q8,wax0,y7,q1,j2,j5,q5]
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[lev,o1,o2,o6,y8,o3,t1,o9,ut,lm,high.eq,high.w2,high.w5,q8,wax0,y7,q1,j5,q5]
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[lev,o1,o2,o6,y6,y9,t1,o9,ut,ie,lm,high.eq,q8,wax0,y7,q1,q9,j5,q5]
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[lev,o1,o2,o6,y6,y9,t1,o9,ut,ie,lm,high.eq,q8,wax0,y7,q1,q9,j5,q5]
    ·rcases h.mains60 high with ⟨q1,q9⟩|⟨q1,q9,j2,j5⟩|⟨q1,q9,j2,j5⟩|⟨q1,q9,j2,j5,f3⟩|⟨q1,q9,j2,j5,f3⟩
     ·rcases h.cash67 with q0|⟨q0,q5⟩
      ·exfalso;linarith only[q1,q0]
      ·obtain ⟨q3,q4⟩:=compatibleMain67x7 (extra) wax0 (by omega)
       linarith only[lev,o1,o2,o6,o3,t1,o9,y4,uv,av,ie,lm,high.eq,high.w2,q8,wax1,ge8,q5,q4]
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[lev,o1,o2,o6,o3,t1,o9,ut,av,lm,high.eq,high.w2,q8,wax1,ge8,q1,j2,j5,q5]
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[lev,o1,o2,o6,y8,o3,t1,o9,ut,lm,high.eq,high.w2,high.w5,q8,wax1,ge8,q1,j5,q5]
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[lev,o1,o2,o6,y6,y9,t1,o9,ut,ie,lm,high.eq,q8,wax1,ge8,q1,q9,j5,q5]
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by omega)
      linarith only[lev,o1,o2,o6,y6,y9,t1,o9,ut,ie,lm,high.eq,q8,wax1,ge8,q1,q9,j5,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[lev,o2,o6,o3,t1,t2,o9,y5,y1,av,ie,lm,la,high.eq,high.w2,q8,f0,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[lev,o2,o6,o3,t1,t2,o9,y5,y1,av,ie,lm,la,high.eq,high.w2,q8,f0,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[lev,o2,o6,o3,t1,t2,o9,y5,y1,av,ie,lm,la,high.eq,high.w2,q8,f0,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem BillPJoin73h256z148 {P:ℤ} (hp0:256≤P):Rules53 .p P ⟨14803956828292252,2199737959605672,-35195807353690752,8675854391027740,8922049285817636,-17597903676845376,-5714229980198796,0,822823355635462,13190346467295608,0,1103909624972048,-4251138356733406,0,166465000477489,324481758394654,435305513273248⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t0:=h.pay.pole.1;have t4:=h.q.he.1;have t5:=h.q.he.2;have t6:=h.q.hv.1;have t7:=h.q.hv.2;have t8:=h.q.hc;have t9:=h.q.hL;have w0:=h.q.hi;have w4:=h.q.hX;have w7:=h.limit;have w9:=h.bi;have m1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q2,q3,q5,j4⟩|⟨q2,q3,q5,j4,j7⟩|⟨q2,q3⟩|⟨q2,q3,q5⟩|⟨q2,q3⟩|⟨q2,q3,q5⟩|⟨q2,q3,q5⟩|⟨q2,q3⟩
  ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·linarith only[t8,t5,h.q.hs,w9,m1,ez,ezr,q2,q3,q5,j4,q0,q1]
    ·rcases step53 k (-1) with q8|q8
     ·linarith only[t8,t4,t6,h.q.hr,m1,ez,ezr,q2,q3,q5,j4,q1,q8]
     ·rcases h.vCases with q6|⟨q6,g3,y1,g8,g4,y2⟩
      ·rcases step53 r (0) with j0|j0
       ·linarith only[t8,w9,m1,re,un,ezr,q2,q3,q5,j4,q1,q8,j0]
       ·rcases h.uCases with j1|⟨j1,y4,y5,y6,y8⟩
        ·rcases step53 e (0) with j2|j2
         ·linarith only[t8,w9,m1,w7,av,q2,q3,q5,j4,q1,q8,q6,j0,j2]
         ·linarith only[t8,h.q.hs,w9,ez,ezr,erz,q2,q3,q5,j4,q1,j0,j2]
        ·linarith only[t8,t5,h.q.hs,w9,m1,ez,ezr,q2,q3,q5,j4,q1,j1]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       linarith only[un,q1,g4]
   ·rcases step53 k (-1) with q1|q1
    ·linarith only[t8,t4,t6,h.q.hr,m1,ut,ez,q2,q3,q5,j4,q0,q1]
    ·rcases h.vCases with q8|⟨q8,j6,f0,g2,g9,y9⟩
     ·rcases step53 r (0) with q6|q6
      ·linarith only[t8,w9,t0,un,ezr,erz,q2,q3,q5,j4,q1,q6]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
       ·linarith only[t8,w9,ut,ay,ez,erz,q2,q3,q5,j4,q0,q4,q8,q6,j0]
       ·rcases step53 e (0) with j1|j1
        ·linarith only[t8,w9,m1,ut,q2,q3,q5,j4,q0,q1,q8,q6,j1]
        ·linarith only[t8,t6,w9,ut,ez,erz,q2,q3,q5,j4,q0,q6,j1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
      linarith only[t8,w0,t7,w9,t0,ezr,q2,q3,q5,j4,q4,j6,ve,vr]
   ·linarith only[t8,w9,m1,t0,ut,av,ez,erz,q2,q3,q5,j4,q4,q7]
   ·linarith only[t8,t4,w9,m1,ut,ez,ezr,erz,q2,q3,q5,j4,q4,q7]
   ·linarith only[t8,w0,w9,m1,ut,ez,ezr,erz,q2,q3,q5,j4,q4,q7]
   ·linarith only[t8,w0,w9,m1,ut,ez,ezr,erz,q2,q3,q5,j4,q4,q7]
   ·linarith only[t8,w0,w9,m1,ut,ez,ezr,erz,q2,q3,q5,j4,q4,q7]
  ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
    ·linarith only[t8,t5,h.q.hs,w9,m1,ez,ezr,q2,q3,q5,j7,q0,q1]
    ·rcases step53 k (-1) with q8|q8
     ·linarith only[t8,t4,t6,h.q.hr,m1,ez,ezr,q2,q3,q5,j7,q1,q8]
     ·rcases h.vCases with q6|⟨q6,g3,y1,g8,g4,y2⟩
      ·rcases step53 r (0) with j0|j0
       ·linarith only[t8,w9,m1,re,un,ezr,q2,q3,q5,j7,q1,q8,j0]
       ·rcases h.uCases with j1|⟨j1,y4,y5,y6,y8⟩
        ·rcases step53 e (0) with j2|j2
         ·linarith only[t8,w9,m1,w7,av,q2,q3,q5,j7,q1,q8,q6,j0,j2]
         ·linarith only[t8,h.q.hs,w9,ez,ezr,erz,q2,q3,q5,j7,q1,j0,j2]
        ·linarith only[t8,t5,h.q.hs,w9,m1,ez,ezr,q2,q3,q5,j7,q1,j1]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       linarith only[un,q1,g4]
   ·rcases step53 k (-1) with q1|q1
    ·linarith only[t8,t4,t6,h.q.hr,m1,ut,ez,q2,q3,q5,j7,q0,q1]
    ·rcases h.vCases with q8|⟨q8,j6,f0,g2,g9,y9⟩
     ·rcases step53 r (0) with q6|q6
      ·linarith only[t8,w9,t0,un,ezr,erz,q2,q3,q5,j7,q1,q6]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
       ·linarith only[t8,w9,ut,ay,ez,erz,q2,q3,q5,j7,q0,q4,q8,q6,j0]
       ·rcases step53 e (0) with j1|j1
        ·linarith only[t8,w9,m1,ut,q2,q3,q5,j7,q0,q1,q8,q6,j1]
        ·linarith only[t8,t6,w9,ut,ez,erz,q2,q3,q5,j7,q0,q6,j1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
      linarith only[t8,w0,t7,w9,t0,ezr,q2,q3,q5,j7,q4,j6,ve,vr]
   ·linarith only[t8,w9,m1,t0,ut,av,ez,erz,q2,q3,q5,j7,q4,q7]
   ·linarith only[t8,t4,w9,m1,ut,ez,ezr,erz,q2,q3,q5,j7,q4,q7]
   ·linarith only[t8,w0,w9,m1,ut,ez,ezr,erz,q2,q3,q5,j7,q4,q7]
   ·linarith only[t8,w0,w9,m1,ut,ez,ezr,erz,q2,q3,q5,j7,q4,q7]
   ·linarith only[t8,w0,w9,m1,ut,ez,ezr,erz,q2,q3,q5,j7,q4,q7]
  ·linarith only[t8,t9,w4,t6,t7,w9,t0,re,hmin,ezr,erz,q2,q3]
  ·linarith only[t8,t9,w4,t7,h.q.hs,w9,w7,re,ut,av,hmin,ez,erz,q2,q5]
  ·linarith only[t8,t9,w4,t7,w9,w7,re,ut,av,hmin,ez,erz,az,q2,q3]
  ·linarith only[t8,t9,t5,h.q.hs,w9,m1,t0,uv,hmin,ez,kwz,q2,q3,q5]
  ·linarith only[t8,t9,w4,t5,h.q.hs,w9,m1,t0,uv,hmin,ez,kwz,q2,q5]
  ·linarith only[t8,t9,w4,t5,h.q.hs,w9,m1,ut,uv,hmin,ez,kwz,q2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t0:=h.pay.pole.1;have t5:=h.q.he.2;have t7:=h.q.hv.2;have t8:=h.q.hc;have w0:=h.q.hi;have w4:=h.q.hX;have w9:=h.bi;have m1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q2,q3⟩|⟨q2,q3,q5⟩|⟨q2,q3,q5⟩|⟨q2,q3⟩
  ·rcases hf with q0|q0
   ·linarith only[t8,h.q.hL,w4,t5,w0,t7,h.q.hK,w9,m1,t0,uv,hmin,hg,q3,q0]
   ·linarith only[t8,h.q.hL,w4,t5,t7,h.q.ha,h.q.hs,w9,m1,t0,av,hmin,hg,q2,q3,q0]
  ·linarith only[h.q.hL,w4,t5,w0,w9,m1,t0,uv,cm,hmin,ie,gr,her,q3,q5]
  ·rcases hf with q0|q0
   ·linarith only[t8,w4,t5,t7,h.q.hs,w9,m1,t0,uv,hmin,hg,q2,q3,q5,q0]
   ·rcases h.vCases with q1|⟨q1,g1,g5,g6,g7,y3⟩
    ·linarith only[w4,t5,h.q.ha,w9,m1,ut,av,cm,hmin,ie,her,q2,q3,q5,q0,q1]
    ·rcases step53 r (257) with q8|q8
     ·linarith only[hmin,hg,q2,q0,g1,g6,q8]
     ·rcases splitGap53 h.q.hp (by decide) (128) with q6|q6
      ·linarith only[t5,q8,q6]
      ·rcases step53 k (130) with j0|j0
       ·linarith only[t8,w4,t5,h.q.ha,w9,m1,ut,av,ie,her,q3,q5,q0,q1,q6,j0]
       ·rcases splitGap53 h.q.hp (by decide) (129) with j1|j1
        ·linarith only[t8,w4,t5,w0,t7,w9,t0,un,av,hg,q2,q3,q5,q0,j0,j1]
        ·rcases step53 k (131) with j2|j2
         ·linarith only[t8,w4,t7,w9,m1,t0,un,av,hg,q2,q3,q5,q0,q1,j1,j2]
         ·rcases splitGap53 h.q.hp (by decide) (130) with j3|j3
          ·linarith only[t8,w4,t5,w0,t7,w9,t0,un,av,hg,q2,q3,q5,q0,j2,j3]
          ·rcases step53 k (132) with j8|j8
           ·linarith only[t8,w4,t7,w9,m1,t0,un,av,hg,q2,q3,q5,q0,q1,j3,j8]
           ·rcases splitGap53 h.q.hp (by decide) (131) with f1|f1
            ·linarith only[t8,w4,t5,w0,t7,w9,t0,un,av,hg,q2,q3,q5,q0,j8,f1]
            ·rcases step53 k (133) with f2|f2
             ·linarith only[t8,w4,t7,w9,m1,t0,un,av,hg,q2,q3,q5,q0,q1,f1,f2]
             ·rcases splitGap53 h.q.hp (by decide) (132) with f3|f3
              ·linarith only[t8,w4,t5,w0,t7,w9,t0,un,av,hg,q2,q3,q5,q0,f2,f3]
              ·rcases step53 k (134) with f4|f4
               ·linarith only[t8,w4,t7,w9,m1,t0,un,av,hg,q2,q3,q5,q0,q1,f3,f4]
               ·rcases splitGap53 h.q.hp (by decide) (133) with f5|f5
                ·linarith only[t8,w4,t5,w0,t7,w9,t0,un,av,hg,q2,q3,q5,q0,f4,f5]
                ·rcases step53 k (135) with f6|f6
                 ·linarith only[t8,w4,t7,w9,m1,t0,un,av,hg,q2,q3,q5,q0,q1,f5,f6]
                 ·rcases splitGap53 h.q.hp (by decide) (134) with f7|f7
                  ·linarith only[t8,w4,t5,w0,t7,w9,t0,un,av,hg,q2,q3,q5,q0,f6,f7]
                  ·rcases step53 k (136) with f8|f8
                   ·linarith only[t8,w4,t7,w9,m1,t0,un,av,hg,q2,q3,q5,q0,q1,f7,f8]
                   ·rcases splitGap53 h.q.hp (by decide) (135) with f9|f9
                    ·linarith only[t8,w4,t5,w0,t7,w9,t0,un,av,hg,q2,q3,q5,q0,f8,f9]
                    ·rcases step53 k (137) with g0|g0
                     ·linarith only[t8,w4,t7,w9,m1,t0,un,av,hg,q2,q3,q5,q0,q1,f9,g0]
                     ·linarith only[t8,w4,t5,w9,m1,t0,un,av,hg,ie,q2,q3,q5,q0,q1,g0]
  ·linarith only[t8,h.q.hL,w4,t5,w0,t7,w9,m1,t0,um,hmin,gr,hw,q2,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t0:=h.pay.pole.1;have t5:=h.q.he.2;have t6:=h.q.hv.1;have t7:=h.q.hv.2;have t8:=h.q.hc;have w3:=h.q.ha;have w9:=h.bi;have m1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q9|q9
  ·specialize eqn q9
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[t8,t5,t7,w3,h.q.hs,w9,m1,t0,av,hmin,hg,hs,lmu,xmu,wax0,wax1,q0]
    ·linarith only[t8,t5,t7,h.q.hs,w9,m1,t0,uv,hmin,hg,hs,lmu,xmu,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[t8,t5,t7,w3,h.q.hs,w9,m1,t0,av,hmin,hg,hs,xmu,wax0,wax1,wax3,q0]
    ·linarith only[t8,t5,t6,t7,w9,m1,t0,uv,hmin,hg,hs,xmu,wax0,wax1,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t8,t5,t7,w3,h.q.hs,w9,m1,t0,av,hmin,hg,hs,lmu,xmu,wax0,wax3,q0]
    ·linarith only[t8,t5,t6,t7,w9,m1,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[t8,t5,h.q.hi,t7,w3,h.q.hs,w9,t0,re,av,cm,hmin,hs,lmu,xmu,wax2,q0]
    ·rcases h.vCases with q1|⟨q1,g1,g5,g6,g7,y3⟩
     ·rcases h.uCases with q8|⟨q8,j6,f0,g2,g9⟩
      ·rcases nearDiv53 nuq with q6|⟨q6,g3⟩
       ·linarith only[t5,h.q.hi,t7,w9,m1,t0,um,cm,hmin,hs,q9,wax0,wax1,wax2,q0,q6]
       ·rcases step53 k (-1) with j0|j0
        ·linarith only[t5,t6,h.q.hs,re,ie,hk,j0]
        ·rcases step53 b (0) with j1|j1
         ·linarith only[w9,m1,re,ut,cm,hk,q9,wax1,wax2,q1,q8,q6,j0,j1]
         ·linarith only[t5,t7,w9,re,ut,cm,hk,q9,wax1,wax2,q8,q6,j0,j1]
      ·linarith only[t5,w9,re,ut,uk,cm,ie,hk,q9,wax0,wax1,wax2,q1,q8]
     ·have vr:=hv q1
      rcases nearDiv53 nuq with q8|⟨q8,j6⟩
      ·linarith only[t5,t7,h.q.hs,w9,m1,t0,av,cm,hmin,hs,q9,wax0,wax1,wax2,q0,g1,q8]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q6|q6
       ·linarith only[t5,vr,q6]
       ·linarith only[t5,h.q.hi,w9,m1,t0,av,cm,ie,hs,q9,wax1,wax2,g1,q8,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[h.q.hL,t5,t6,t7,h.q.hr,w3,w9,m1,t0,av,cm,hmin,hs,hX,q9,y,q0]
   ·linarith only[h.q.he.1,h.q.hi,t7,w9,m1,h.limit,re,ut,av,cm,hmin,hs,lmu,xmu,q9,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t0:=h.pay.pole.1;have t5:=h.q.he.2;have t6:=h.q.hv.1;have t7:=h.q.hv.2;have t8:=h.q.hc;have t9:=h.q.hL;have w3:=h.q.ha;have w4:=h.q.hX;have w9:=h.bi;have m1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q9|⟨q9,j9⟩|⟨q9,j9⟩|⟨q9,j9⟩
  ·specialize one q9
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[t6,t7,w3,h.q.hs,hmin,hg,hw,high.eq,wax0]
   ·linarith only[t8,t9,t5,t6,t7,w3,w9,m1,t0,um,hmin,hg,high.eq,wax0,wax1,wax2]
   ·rcases h.uCases with q0|⟨q0,q4,q7,j5,y0⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with q1|q1
     ·linarith only[t5,t6,t7,w3,h.b0,hmin,hg,la,high.eq,wax0,q1]
     ·rcases step53 k (127) with q8|q8
      ·linarith only[t8,w4,t5,t6,w3,w9,m1,ut,av,hg,ie,high.eq,wax1,wax2,q1,q8]
      ·rcases splitGap53 h.q.hp (by decide) (128) with q6|q6
       ·linarith only[t5,w3,hg,hw,high.eq,wax0,q8,q6]
       ·rcases step53 k (128) with j0|j0
        ·linarith only[t8,w4,t5,t6,w3,w9,m1,t0,av,hg,ie,high.eq,wax1,wax2,q6,j0]
        ·rcases splitGap53 h.q.hp (by decide) (129) with j1|j1
         ·linarith only[t8,w4,t5,t6,t7,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2,j0,j1]
         ·rcases step53 k (129) with j2|j2
          ·linarith only[t8,w4,t6,t7,w3,w9,m1,ut,hg,ie,high.eq,wax1,wax2,q0,j1,j2]
          ·rcases splitGap53 h.q.hp (by decide) (130) with j3|j3
           ·linarith only[t8,w4,t5,t6,t7,ut,hg,la,hw,high.eq,wax0,wax1,wax2,q0,j2,j3]
           ·rcases step53 k (130) with j8|j8
            ·linarith only[t8,w4,t6,t7,w3,w9,m1,ut,hg,ie,high.eq,wax1,wax2,q0,j3,j8]
            ·rcases splitGap53 h.q.hp (by decide) (131) with f1|f1
             ·linarith only[t8,w4,t5,t6,t7,ut,hg,la,hw,high.eq,wax0,wax1,wax2,q0,j8,f1]
             ·rcases step53 k (131) with f2|f2
              ·linarith only[t8,w4,t6,t7,w3,w9,m1,ut,hg,ie,high.eq,wax1,wax2,q0,f1,f2]
              ·rcases splitGap53 h.q.hp (by decide) (132) with f3|f3
               ·linarith only[t8,w4,t5,t6,t7,ut,hg,la,hw,high.eq,wax0,wax1,wax2,q0,f2,f3]
               ·rcases step53 k (132) with f4|f4
                ·linarith only[t8,w4,t6,t7,w3,w9,m1,ut,hg,ie,high.eq,wax1,wax2,q0,f3,f4]
                ·rcases splitGap53 h.q.hp (by decide) (133) with f5|f5
                 ·linarith only[t8,w4,t5,t6,t7,ut,hg,la,hw,high.eq,wax0,wax1,wax2,q0,f4,f5]
                 ·rcases step53 k (133) with f6|f6
                  ·linarith only[t8,w4,t6,t7,w3,w9,m1,ut,hg,ie,high.eq,wax1,wax2,q0,f5,f6]
                  ·rcases splitGap53 h.q.hp (by decide) (134) with f7|f7
                   ·linarith only[t8,w4,t5,t6,t7,ut,hg,la,hw,high.eq,wax0,wax1,wax2,q0,f6,f7]
                   ·rcases step53 k (134) with f8|f8
                    ·linarith only[t8,w4,t6,t7,w3,w9,m1,ut,hg,ie,high.eq,wax1,wax2,q0,f7,f8]
                    ·rcases splitGap53 h.q.hp (by decide) (135) with f9|f9
                     ·linarith only[t8,w4,t5,t6,t7,ut,hg,la,hw,high.eq,wax0,wax1,wax2,q0,f8,f9]
                     ·rcases step53 k (135) with g0|g0
                      ·linarith only[t8,w4,t6,t7,w3,w9,m1,ut,hg,ie,high.eq,wax1,wax2,q0,f9,g0]
                      ·linarith only[t8,w4,t6,t7,m1,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2,q0,g0]
    ·linarith only[t8,w4,t5,t6,w9,m1,av,hmin,hg,ie,high.eq,wax0,wax1,wax2,q4,q7]
   ·linarith only[t8,t9,w4,t5,t6,t7,w9,m1,t0,av,hmin,hg,la,high.eq,wax0,wax1]
   ·rcases h.uCases with q0|⟨q0,q4,q7,j5,y0⟩
    ·linarith only[t8,t6,t7,w9,m1,ut,hmin,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,q0]
    ·linarith only[t8,t5,t6,t7,w9,m1,um,hmin,hg,high.eq,wax0,wax1,wax2,wax3,q4,q7]
   ·rcases h.uCases with q0|⟨q0,q4,q7,j5,y0⟩
    ·rcases step53 r (179) with q1|q1
     ·linarith only[t8,t9,t5,t6,m1,ut,hmin,hg,ie,la,high.eq,wax0,wax1,wax2,q0,q1]
     ·rcases splitGap53 h.q.hp (by decide) (89) with q8|q8
      ·linarith only[t5,q1,q8]
      ·rcases step53 w (336) with q6|q6
       ·rcases h.vCases with j0|⟨j0,o0,o3,o1,o4,o5⟩
        ·linarith only[t8,t9,t5,w9,m1,ut,hg,ie,la,high.eq,wax1,wax2,q0,q8,q6,j0]
        ·linarith only[t8,t9,t5,h.q.hi,t7,w9,ut,av,hmin,hg,high.eq,wax0,wax1,wax2,o0,o1]
       ·rcases step53 k (167) with j0|j0
        ·linarith only[t8,t9,t5,t6,m1,ut,hg,ie,la,high.eq,wax0,wax1,wax2,q0,q6,j0]
        ·rcases splitGap53 h.q.hp (by decide) (90) with j1|j1
         ·linarith only[t8,t9,t5,t6,ut,hg,ie,la,high.eq,wax0,wax1,wax2,q0,q6,j0,j1]
         ·rcases step53 w (340) with j2|j2
          ·rcases h.vCases with j3|⟨j3,o2,o6,o7,o8,o9⟩
           ·linarith only[t8,t9,t5,w9,m1,ut,ie,la,high.eq,wax0,wax1,wax2,q0,j1,j2,j3]
           ·linarith only[t8,t9,t5,t7,w9,m1,ut,hg,high.eq,wax0,wax1,wax2,q0,j1,j3,o2]
          ·rcases step53 k (169) with j3|j3
           ·linarith only[t8,t9,t6,t7,m1,ut,hg,ie,la,high.eq,wax0,wax1,wax2,q0,j2,j3]
           ·rcases splitGap53 h.q.hp (by decide) (91) with j8|j8
            ·linarith only[t8,t9,t7,w9,m1,ut,hg,ie,la,high.eq,wax0,wax1,wax2,q0,j3,j8]
            ·linarith only[t8,t9,t6,t7,w9,m1,ut,hg,ie,la,high.eq,wax0,wax1,wax2,q0,j8]
    ·linarith only[t8,t9,t5,t6,t7,w9,m1,av,hmin,hg,high.eq,wax0,wax1,wax2,q4,q7]
   ·linarith only[w4,t5,t7,w9,m1,ut,uv,cm,hmin,high.w2,high.w5,q9,wax0,wax1,wax2]
   ·rcases se q9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5⟩|⟨q0,q4,q7,j5,y0⟩|⟨q0,q4,q7,j5,y0⟩
     ·rcases h.vCases with q1|⟨q1,g1,g5,g6,g7,y3⟩
      ·linarith only[t9,w4,t7,w3,w9,av,cm,hmin,ie,lm,high.eq,q9,wax0,wax1,q0,q1]
      ·linarith only[q0,g7]
     ·rcases splitGap53 h.q.hp (by decide) (84) with q1|q1
      ·linarith only[t9,w4,t5,t7,w3,w9,t0,av,cm,hmin,high.eq,high.w2,wax0,wax1,q4,q1]
      ·rcases step53 p (2088) with q8|q8
       ·linarith only[t9,w4,t5,w9,ut,cm,ie,high.eq,q9,wax0,wax1,q0,q4,q7,j5,q1,q8]
       ·rcases step53 k (277) with q6|q6
        ·linarith only[t9,w4,t7,w9,ut,cm,high.eq,high.w2,q9,wax0,wax1,q0,q4,q7,q1,q6]
        ·rcases step53 p (2090) with j0|j0
         ·linarith only[t9,w4,t6,t7,w9,ut,av,cm,ie,high.eq,q9,wax0,wax1,q7,j5,q6,j0]
         ·rcases step53 w (343) with j1|j1
          ·linarith only[t9,w4,t5,t7,w9,ut,cm,high.eq,high.w2,q9,wax0,wax1,q0,q7,q6,j1]
          ·rcases step53 r (171) with j2|j2
           ·linarith only[t6,w3,ie,q7,j1,j2]
           ·rcases splitGap53 h.q.hp (by decide) (85) with j3|j3
            ·linarith only[t5,j2,j3]
            ·linarith only[t9,w4,t5,w9,ut,cm,ie,high.eq,high.w2,q9,wax0,wax1,q0,q4,q7,j3]
     ·rcases h.vCases with q1|⟨q1,g1,g5,g6,g7,y3⟩
      ·linarith only[t9,w4,t5,w3,w9,ut,cm,hmin,lm,high.eq,q9,wax0,wax1,q0,q4,q1]
      ·linarith only[t9,w4,t5,w9,t0,av,cm,hmin,high.eq,high.w2,q9,wax0,wax1,q7,q1,g1]
     ·linarith only[t9,w4,t5,w9,ut,cm,hmin,ie,lm,high.eq,q9,wax0,wax1,q0,q4,q7]
     ·linarith only[t9,w4,t5,w9,ut,cm,hmin,ie,lm,high.eq,q9,wax0,wax1,q0,q4,q7]
    ·linarith only[t9,w4,t5,t7,w9,m1,ut,uv,cm,hmin,high.w2,high.w5,q9,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q9 with q0|⟨q0,q4⟩|q0
   ·linarith only[t9,w4,t5,t6,t7,w9,m1,t0,av,hmin,la,high.eq,q9,j9,y,q0]
   ·linarith only[w4,t5,t6,t7,w9,m1,t0,av,hmin,la,high.eq,q9,j9,y,q0,q4]
   ·linarith only[t9,w4,t5,h.q.hi,t7,w9,ut,av,hmin,lm,high.w2,high.w5,q9,j9,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q9 with q0|⟨q0,q4,q7⟩|q0
   ·linarith only[t9,w4,t5,t6,t7,w9,m1,t0,av,hmin,la,high.eq,q9,j9,y,q0]
   ·rcases h.uCases with q1|⟨q1,g1,g5,g6,g7⟩
    ·rcases h.mains60 high with ⟨q8,j6⟩|⟨q8,j6,f0,g2⟩|⟨q8,j6,f0,g2⟩|⟨q8,j6,f0,g2,g9⟩|⟨q8,j6,f0,g2,g9⟩
     ·linarith only[t5,t6,t7,w9,m1,av,hmin,la,high.eq,q9,j9,y,q0,q4,q7,q8]
     ·rcases h.vCases with q6|⟨q6,g3,y1,g8,g4,y2⟩
      ·rcases splitGap53 h.q.hp (by decide) (255) with j0|j0
       ·linarith only[t5,h.q.hi,t7,w9,t0,av,hmin,lm,la,q9,j9,y,q0,q4,q7,j0]
       ·rcases step53 k (512) with j1|j1
        ·linarith only[t5,t7,w9,ut,cm,la,high.eq,y,q0,q4,q7,q1,j6,q6,j0,j1]
        ·rcases step53 r (513) with j2|j2
         ·linarith only[t7,w9,t0,cm,ie,la,high.eq,q9,y,q0,q4,q7,q1,q6,j1,j2]
         ·rcases splitGap53 h.q.hp (by decide) (256) with j3|j3
          ·linarith only[t5,j2,j3]
          ·rcases step53 k (514) with j8|j8
           ·linarith only[t5,w9,ut,cm,ie,la,high.eq,y,q0,q4,q7,q1,j6,f0,j3,j8]
           ·rcases step53 r (515) with f1|f1
            ·linarith only[t7,w3,w9,t0,cm,la,high.eq,q9,y,q0,q4,q7,q1,q6,j8,f1]
            ·rcases splitGap53 h.q.hp (by decide) (257) with f2|f2
             ·linarith only[t5,f1,f2]
             ·rcases step53 k (516) with f3|f3
              ·linarith only[t5,w9,ut,cm,ie,la,high.eq,y,q0,q4,q7,q1,j6,f0,f2,f3]
              ·rcases step53 r (517) with f4|f4
               ·linarith only[t7,w3,w9,t0,cm,la,high.eq,q9,y,q0,q4,q7,q1,q6,f3,f4]
               ·rcases splitGap53 h.q.hp (by decide) (258) with f5|f5
                ·linarith only[t5,f4,f5]
                ·rcases step53 k (518) with f6|f6
                 ·linarith only[t5,w9,ut,cm,ie,la,high.eq,y,q0,q4,q7,q1,j6,f0,f5,f6]
                 ·rcases step53 r (519) with f7|f7
                  ·linarith only[t7,w3,w9,t0,cm,la,high.eq,q9,y,q0,q4,q7,q1,q6,f6,f7]
                  ·rcases splitGap53 h.q.hp (by decide) (259) with f8|f8
                   ·linarith only[t5,f7,f8]
                   ·rcases step53 k (520) with f9|f9
                    ·linarith only[t5,w9,ut,cm,ie,la,high.eq,y,q0,q4,q7,q1,j6,f0,f8,f9]
                    ·rcases step53 r (521) with g0|g0
                     ·linarith only[t7,w3,w9,t0,cm,la,high.eq,q9,y,q0,q4,q7,q1,q6,f9,g0]
                     ·linarith only[t7,w9,ut,cm,ie,la,high.eq,q9,y,q0,q4,q7,q1,f0,q6,g0]
      ·linarith only[t5,w9,t0,cm,hmin,ie,high.eq,high.w2,q9,y,q0,q4,q7,q1,f0,q6]
     ·rcases h.vCases with q6|⟨q6,g3,y1,g8,g4,y2⟩
      ·linarith only[t5,w9,m1,t0,hmin,lm,la,high.eq,q9,j9,y,q4,q7,q1,j6,q6]
      ·linarith only[t5,w9,m1,ut,av,hmin,high.eq,high.w2,j9,y,q0,q4,q7,f0,g3,g8]
     ·linarith only[t5,t6,w9,m1,ut,cm,hmin,ie,lm,high.eq,y,q0,q4,q7,q1,j6]
     ·linarith only[t6,t7,w9,m1,ut,av,hmin,ie,lm,high.eq,j9,y,q0,q4,q7,j6]
    ·linarith only[t5,t7,w9,m1,av,hmin,high.eq,high.w2,high.w5,j9,y,q0,q4,q7,g1,g5]
   ·linarith only[t9,w4,h.q.he.1,h.q.hi,t7,w9,t0,av,hmin,lm,high.w2,high.w5,q9,j9,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t9,w4,t5,t6,t7,w9,m1,t0,av,cm,hmin,la,high.eq,high.w2,j9,y]

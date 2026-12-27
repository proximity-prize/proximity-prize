import ProximityPrize.SubmissionBinaryLower.WidePrice73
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
theorem G1024Psi73psizx1207a0n0R:JRulesB72 .z .psi 1024 ⟨152765399040000,140356638760960,-145234332876800,29716005781816,88208161898184,-117924167680000,-18393760243400,0,90599800631443,0,2153724116992,10399800414208,-52847256446202,0,4219240506964,375910196338,131839727744⟩ 4202920877618 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o4:=h.pay.pos;have o5:=h.q.he.1;have o7:=h.q.hv.1;have o9:=h.q.hc;have t0:=h.q.hL;have t1:=h.q.hi;have t2:=h.q.hr;have t4:=h.q.hX;have t6:=h.limit;have t8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q4,j8,f7⟩|⟨q2,q4⟩|⟨q2,q4⟩|⟨q2,q4⟩|⟨q2,q4⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,q1,q7,j4⟩|⟨q3,q1,q7,j4,g0⟩
   ·linarith only[q2,re,erz,ezr,o9,t8,t1,o4,o1,o7,q4,j8,f7,j4,bzero]
   ·linarith only[q2,re,erz,ezr,o9,t8,t1,o4,o1,o7,q4,j8,f7,g0,bzero]
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,q1⟩|⟨q3,q1,q7⟩
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j1,q9⟩|⟨q0,q8,j1,q9⟩|⟨q0,q8,j1,q9⟩|⟨q0,q8,j1,q9⟩|⟨q0,q8,j1,q9⟩
    ·linarith only[q8,hz.hw,ez,az,t2,o9,t8,erz,o7,bone,ezr,t0,t4,q4,q1,q0,q2]
    ·linarith only[rb,t6,ez,ezr,h.q.hv.2,o9,t8,q8,q0,ut,t0,t4,q4,q1,t1,bzero,q2]
    ·linarith only[q9,erz,o7,t1,o9,t8,hz.hw,t2,q0,ut,t0,t4,q4,q1,t6,bzero,q2]
    ·rcases h.zero66 with q6|q6|q6|q6
     ·exfalso;linarith only[q6,q0]
     ·exfalso;linarith only[q8,q6]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j9⟩|q5|q5|q5
      ·exfalso;linarith only[q5,q0]
      ·exfalso;linarith only[q8,q5]
      ·linarith only[t6,erz,o5,t2,q0,o9,t8,t1,q5,o7,ut,t0,t4,q4,q1,bzero,q2]
      ·linarith only[t6,j9,re,erz,t1,o9,t8,q0,ezr,ut,t0,t4,q4,q1,t2,bzero,q2]
      ·linarith only[q9,q5,erz,t1,o9,t8,q0,h.q.ha,o7,ut,t0,t4,q4,q1,t2,bzero,q2]
      ·linarith only[q5,erz,re,t1,o9,t8,q0,t6,ezr,ut,t0,t4,q4,q1,t2,bzero,q2]
      ·linarith only[q5,erz,t1,t6,re,o9,t8,q0,o7,ut,t0,t4,q4,q1,t2,bzero,q2]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j9⟩|q5|q5|q5
      ·exfalso;linarith only[q5,q0]
      ·exfalso;linarith only[q8,q5]
      ·linarith only[q6,q0,o5,o7,o9,t8,t2,q5,t1,ut,t0,t4,q4,q1,erz,bzero,q2]
      ·linarith only[q6,j9,o7,t1,t2,o9,t8,o5,ezr,ut,t0,t4,q4,q1,erz,bzero,q2]
      ·linarith only[q9,q5,t2,o7,t1,o9,t8,o5,ezr,ut,t0,t4,q4,q1,erz,bzero,q2]
      ·linarith only[q5,t1,o7,t2,o9,t8,o5,q6,ezr,ut,t0,t4,q4,q1,erz,bzero,q2]
      ·linarith only[q5,q6,t1,o7,re,o9,t8,q0,t2,ut,t0,t4,q4,q1,erz,bzero,q2]
    ·linarith only[q9,q0,o7,re,j1,o9,t8,erz,t1,ut,t0,t4,q4,q1,bzero,q2]
    ·rcases h.noGPay with q6|⟨q6,j5⟩|q6
     ·exfalso;linarith only[h.so,hz.hw,o5,q6,h.q.hv.2,h.b0,az,o7,q2]
     ·exfalso;linarith only[q6,q0]
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j9⟩|q5|q5|q5
      ·exfalso;linarith only[q5,q0]
      ·exfalso;linarith only[q5,q8]
      ·linarith only[t6,t1,o7,t2,o9,t8,q5,erz,q0,ut,t0,t4,q4,q1,o5,bzero,q2]
      ·linarith only[t6,j9,erz,t1,o5,o9,t8,ut,ezr,t2,o7,t0,t4,q4,q1,bzero,q2]
      ·linarith only[q9,q5,o7,t2,o9,t8,erz,t1,hz.hw,q0,ut,t0,t4,q4,q1,bzero,q2]
      ·linarith only[q5,ezr,t1,t2,o9,t8,erz,t6,re,q0,ut,t0,t4,q4,q1,bzero,q2]
      ·linarith only[q5,t6,t2,o7,o9,t8,erz,t1,re,q0,ut,t0,t4,q4,q1,bzero,q2]
    ·rcases h.zero67 with q6|q6|q6|⟨q6,j5⟩|q6|q6|q6
     ·exfalso;linarith only[q0,q6]
     ·exfalso;linarith only[q6,q8]
     ·linarith only[t6,q6,o5,t1,o9,t8,q0,t2,o7,ut,t0,t4,q4,q1,erz,bzero,q2]
     ·linarith only[t6,j5,o5,ut,o9,t8,ezr,erz,t1,t2,o7,t0,t4,q4,q1,bzero,q2]
     ·linarith only[q9,q6,hz.hw,t2,o9,t8,erz,t1,q0,ut,t0,t4,q4,q1,o7,bzero,q2]
     ·linarith only[q6,t1,re,t2,o9,t8,erz,t6,q0,ut,t0,t4,q4,q1,ezr,bzero,q2]
     ·linarith only[q6,re,t6,t2,o9,t8,erz,t1,q0,ut,t0,t4,q4,q1,o7,bzero,q2]
   ·linarith only[hz.hw,ezr,o9,t8,o7,erz,um,bone,rb,t0,t4,q4,q7,ez,bzero,q2]
  ·have mixZ:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,q1⟩
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j1,q9⟩|⟨q0,q8,j1,q9⟩|⟨q0,q8,j1,q9⟩|⟨q0,q8,j1,q9⟩|⟨q0,q8,j1,q9⟩
    ·linarith only[q8,hz.hw,ez,az,t2,o9,t8,erz,o7,bone,ezr,t0,t4,q4,q1,q0,q2]
    ·linarith only[rb,t6,ez,ezr,h.q.hv.2,o9,t8,q8,q0,ut,t0,t4,q4,q1,t1,bzero,q2]
    ·linarith only[q9,erz,o7,t1,o9,t8,hz.hw,t2,q0,ut,t0,t4,q4,q1,t6,bzero,q2]
    ·linarith only[q9,ezr,ez,erz,o9,t8,t1,o1,un,re,t0,t4,q4,q1,t6,bzero,q2]
    ·linarith only[q9,q0,o7,re,j1,o9,t8,erz,t1,ut,t0,t4,q4,q1,bzero,q2]
    ·linarith only[q9,rb,ez,ezr,o1,o9,t8,t6,un,re,t0,t4,q4,q1,t1,bzero,q2]
    ·linarith only[q9,erz,ez,ezr,un,o9,t8,t6,o1,re,t0,t4,q4,q1,t1,bzero,q2]
  ·have mixZ:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,q1⟩
   ·linarith only[rb,hz.hw,ezr,o9,t8,o7,erz,um,bone,t0,t4,q4,q1,ez,bzero,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q3,q1,q7⟩|⟨q3,q1,q7⟩|⟨q3,q1⟩
   ·linarith only[ez,kwz,o9,t8,t1,uk,o4,uv,ut,t0,q1,q4,q7,kz,bzero,q2]
   ·linarith only[ez,kwz,o9,t8,t1,uk,o4,uv,ut,t0,t4,q4,q7,kz,bzero,q2]
   ·linarith only[ez,kwz,o9,t8,t1,uk,o4,uv,ut,t0,t4,q4,q1,kz,bzero,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o3:=h.pay.floor;have o4:=h.pay.pos;have o6:=h.q.he.2;have o9:=h.q.hc;have t0:=h.q.hL;have t1:=h.q.hi;have t4:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q4⟩|⟨q2,q4⟩|⟨q2,q4,j8⟩|⟨q2,q4,j8⟩|⟨q2,q4⟩
  ·rcases costs53 mix hp with ⟨q3,q1⟩|⟨q3,q1,q7⟩|⟨q3,q1,q7⟩|⟨q3,q1⟩
   ·rcases hf with q0|q0
    ·linarith only[t1,q0,o6,h.q.hK,o9,h.bi,h.q.hv.2,o4,uv,ut,t0,t4,q4,q1,bzero,hg]
    ·linarith only[q2,q0,o6,h.so,h.q.hv.1,o9,h.b0,t1,av,o4,h.pay.pole.1,un,t0,t4,q4,q1,bzero,hg]
   ·linarith only[h.so,q2,h.q.hv.2,t1,her,o9,h.b0,o6,o4,uv,ut,t0,t4,q4,q7,bzero,cm]
   ·exfalso;linarith only[q2,q3]
   ·exfalso;linarith only[q2,q3]
  ·rcases costs53 mix hp with ⟨q3,q1⟩|⟨q3,q1,q7⟩|⟨q3,q1,q7⟩|⟨q3,q1⟩
   ·exfalso;linarith only[q2,q3]
   ·linarith only[h.so,q2,h.q.hv.2,t1,her,o9,h.b0,o6,o4,uv,ut,t0,t4,q4,q7,bzero,cm]
   ·exfalso;linarith only[q2,q3]
   ·exfalso;linarith only[q2,q3]
  ·rcases costs53 mix hp with ⟨q3,q1⟩|⟨q3,q1,q7⟩|⟨q3,q1,q7⟩|⟨q3,q1⟩
   ·exfalso;linarith only[q3,q2]
   ·exfalso;linarith only[q1,q2]
   ·linarith only[o4,h.so,ie,o6,her,o9,h.b0,cm,t1,uv,ut,q1,t4,j8,q7,bzero,q3]
   ·linarith only[hw,o3,ie,o6,her,o9,h.bi,av,cm,t1,uv,ut,t0,t4,j8,q1,bzero,q3]
  ·rcases costs53 mix hp with ⟨q3,q1⟩|⟨q3,q1,q7⟩|⟨q3,q1,q7⟩|⟨q3,q1⟩
   ·exfalso;linarith only[q3,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q3,q2]
   ·linarith only[hw,o3,ie,av,o6,her,o9,h.bi,ut,cm,uv,t1,t0,t4,j8,q1,bzero,q2]
  ·rcases costs53 mix hp with ⟨q3,q1⟩|⟨q3,q1,q7⟩|⟨q3,q1,q7⟩|⟨q3,q1⟩
   ·exfalso;linarith only[q3,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q3,q2]
   ·linarith only[hw,o3,ie,av,o6,her,o9,h.bi,uv,cm,t1,ut,t0,t4,q4,q1,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.pole.1;have o4:=h.pay.pos;have o6:=h.q.he.2;have o7:=h.q.hv.1;have o8:=h.q.hv.2;have o9:=h.q.hc;have t1:=h.q.hi;have t9:=h.b0;have w0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j0 cost mix jetCost (by decide) (by decide) (by decide)
   have jlz : L<0 ∨ (2*1024≤L ∧ L<4*1024) ∨ 6*1024≤L:=by
     have hh:=jlog rfl j0
     clear * - hh
     omega
   simp only[TSpec62,psiSpec,JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q3,q1⟩:=mixCell
    rcases nu with q0|q0
    ·have q6:=q0
     linarith only[hk,t1,w0,o7,q0,o9,t9,o6,av,o4,o1,un,q3,hX,wax1,q1,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with q6|⟨q6,j5⟩
     ·have q5:=q0
      linarith only[w0,hk,o8,t1,q0,o9,t9,o6,o4,uv,ut,q3,hX,wax1,q1,lmu,bzero,hg]
     ·have q5:=q0
      exfalso;linarith only[j5,q3,hg]
   ·obtain ⟨q3,q1,q7,j4⟩:=mixCell
    rcases nu with q0|q0
    ·have q6:=q0
     linarith only[hk,t1,w0,o7,q0,o9,t9,o6,av,o4,o1,un,wax3,q3,hg,j4,xmu,bzero,wax1]
    ·rcases nearDiv53 nuq with q6|⟨q6,j5⟩
     ·have q5:=q0
      linarith only[w0,hk,o8,t1,q0,o9,t9,o6,o4,uv,ut,wax3,q3,hg,j4,xmu,bzero,wax1]
     ·have q5:=q0
      exfalso;linarith only[j5,q3,hg]
   ·obtain ⟨q3,q1,q7,j4⟩:=mixCell
    rcases nu with q0|q0
    ·have q6:=q0
     linarith only[hk,t1,w0,o7,q3,o9,t9,o6,av,o4,o1,un,hg,q0,xmu,j4,lmu,bzero,wax3]
    ·rcases nearDiv53 nuq with q6|⟨q6,j5⟩
     ·have q5:=q0
      have f0:=q0
      rcases splitGap53 h.q.hp (by decide) (255) with j2|j2
      ·rcases step53 k (169) with j3|j3
       ·exfalso;linarith only[hk,j3,t9,o8,q6,q0,w0,o7]
       ·rcases h.cash67 with j6|⟨j6,f3⟩
        ·linarith only[j3,hk,o6,lmu,wax0,o9,h.bi,j2,o4,j6,ut,hg,q0,xmu,j4,o8,bzero,wax3]
        ·linarith only[f3,hk,o6,j2,lmu,wax0,o9,h.bi,o8,av,j3,hg,q0,xmu,j4,ut,um,bzero,wax3]
      ·rcases step53 k (172) with j3|j3
       ·rcases h.vCases with j6|⟨j6,f3,g5,g1,g6,g7⟩
        ·linarith only[hk,j2,ut,wax2,o9,t9,w0,o4,o6,cm,j6,wax1,j4,t1,uv,bzero,wax3]
        ·have vr:=hv j6
         exfalso;linarith only[g1,hk,j6,t1,ie,j3,j2]
       ·linarith only[j3,hk,o8,t1,wax2,o9,h.bi,o6,o4,uv,ut,cm,wax1,j4,j2,bzero,wax3]
     ·have q5:=q0
      exfalso;linarith only[j5,q3,hg]
   ·obtain ⟨q3,q1,q7⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,t1,w0,rv,q0,o9,t9,o6,av,o4,o1,ut,re,cm,q7,xmu,lmu,bzero,wax2]
    ·have q6:=q0
     have q5:=q0
     rcases h.vCases with f0|⟨f0,g8,g9,y0,y1,y4⟩
     ·rcases jlz with j2|⟨j2,f4⟩|j2
      ·exfalso;linarith only[j2,wax0]
      ·exfalso;linarith only[f4,wax0]
      ·rcases nearDiv53 nuq with j3|⟨j3,f5⟩
       ·linarith only[w0,hk,t1,f0,q0,o9,t9,o6,o4,ut,wax1,cm,q7,j2,j3,um,bzero,wax2]
       ·have j6:=j3
        have f3:=f5
        have f1:=j3
        have f8:=f5
        rcases step53 k (0) with j7|j7
        ·rcases h.uCases with f9|⟨f9,g2,y5,g3,g4⟩
         ·linarith only[re,f9,o7,t1,o9,hk,w0,o4,ut,wax1,cm,q7,j2,j7,t9,bzero,wax2]
         ·linarith only[um,g4,g2,o9,h.bi,o6,ie,o4,g3,j7,wax1,cm,q7,j2,hk,bzero,wax2]
        ·linarith only[hk,re,f0,o9,h.bi,t1,o4,ut,wax1,cm,q7,j2,j7,o6,ue,bzero,wax2]
     ·have vr:=hv f0
      rcases nearDiv53 nuq with j2|⟨j2,f4⟩
      ·linarith only[w0,hk,o8,q0,o9,t9,t1,o6,o4,uv,ut,wax1,cm,q7,wax0,j2,bzero,wax2]
      ·have j3:=j2
       have f5:=f4
       have j6:=j2
       have f3:=f4
       rcases jlz with f1|⟨f1,f8⟩|f1
       ·exfalso;linarith only[f1,wax0]
       ·exfalso;linarith only[f8,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (0) with j7|j7
        ·exfalso;linarith only[vr,o6,j7]
        ·linarith only[j7,ie,t1,o9,t9,w0,o4,uv,ut,wax1,cm,q7,f1,hk,o6,bzero,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q3|q3
   ·rcases nu with q0|q0
    ·linarith only[hk,t1,w0,o7,q3,av,t9,o6,cm,o4,o1,un,y2,hX,y,hL,lmu2,q0,bzero,j0]
    ·linarith only[cm,hk,q0,o7,q3,w0,t9,o1,o6,t1,un,y,o4,xmu,lmu2,xmu2,y2,av,bzero,j0]
   ·rcases nu with q0|q0
    ·linarith only[cm,hk,q3,rv,q0,w0,t9,o1,o6,t1,ut,y2,o4,lmu,re,y,xmu,av,bzero,j0]
    ·linarith only[w0,hk,t1,q3,o6,t9,cm,o4,uv,ut,y2,rv,xmu2,y,lmu2,q0,ue,bzero,j0]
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
  rcases h.bucket hg with j0|⟨j0,f2⟩|⟨j0,f2⟩|⟨j0,f2⟩
  ·have jlz : L<0 ∨ (2*1024≤L ∧ L<4*1024) ∨ 6*1024≤L:=by
     have hh:=jlog rfl j0
     clear * - hh
     omega
   have oneAll:=mainBands73 (by decide) (one j0) (mainY j0) (mainJ j0)
   simp only[JSpec72,zSpec72,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨q3,q1,q7⟩:=mixCell
    linarith only[hw,h.q.hv.1,ut,av,la,h.q.he.2,h.q.hc,h.b0,h.so,hg,high.eq,h.pay.pos,wax1,h.q.hX,wax2,q7,bzero,wax0]
   ·obtain ⟨q3,q1⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (460) with q0|q0
    ·linarith only[q0,high.eq,h.q.he.2,h.q.hv.1,h.q.ha,h.q.hc,h.b0,h.pay.pos,hg,la,av,ut,h.q.hL,h.q.hX,wax1,q1,bzero,wax0]
    ·linarith only[h.pay.pos,q0,high.eq,h.q.hi,h.q.he.2,la,h.q.hc,h.b0,wax0,av,hg,ut,h.q.hL,h.q.hX,wax1,q1,bzero]
   ·obtain ⟨q3,q1,q7,j4⟩:=mixCell
    linarith only[h.b0,high.eq,h.q.hv.1,la,h.q.hi,h.q.hc,h.q.he.2,h.pay.pos,hg,av,h.pay.pole.1,ut,wax1,wax2,wax3,j4,bzero,wax0]
   ·obtain ⟨q3,q1,q7⟩:=mixCell
    linarith only[h.q.hv.1,h.q.hi,av,la,high.eq,h.q.hc,h.b0,h.pay.pos,hg,h.q.he.2,h.pay.pole.1,ut,h.q.hL,wax1,wax2,q7,bzero,wax0]
   ·obtain ⟨q3,q1,q7,_⟩:=mixCell
    rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j1,q9⟩|⟨q0,q8,j1,q9⟩|⟨q0,q8,j1,q9,f6⟩|⟨q0,q8,j1,q9,f6⟩
    ·linarith only[q8,av,h.q.hv.2,high.w2,lm,j0,h.bi,h.q.he.2,cm,high.eq,bone,wax1,h.q.hX,wax2,q7,uv,q0,wax0]
    ·rcases jlz with q6|⟨q6,j5⟩|q6
     ·exfalso;linarith only[q6,wax1]
     ·linarith only[q9,j1,h.q.hv.1,h.q.he.2,av,high.eq,j0,h.bi,cm,q6,h.pay.pole.1,h.q.hv.2,h.q.hX,wax2,q7,high.w2,bzero,wax0]
     ·linarith only[q6,j1,h.q.hv.1,h.q.he.2,av,high.eq,j0,h.bi,cm,h.pay.pole.1,h.q.hv.2,q9,h.q.hX,wax2,q7,high.w2,bzero,wax0]
    ·rcases h.vCases with q6|⟨q6,j5,y6,y8,y9,o0⟩
     ·rcases jlz with q5|⟨q5,j9⟩|q5
      ·exfalso;linarith only[q5,wax1]
      ·linarith only[q9,cm,h.q.ha,lm,j0,h.bi,h.q.he.2,q5,q6,q0,ut,h.q.hi,h.q.hX,wax2,q7,high.eq,bzero,wax0]
      ·linarith only[q5,cm,h.q.ha,lm,j0,h.bi,h.q.he.2,h.q.hi,q6,q0,ut,q9,h.q.hX,wax2,q7,high.eq,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,j1,high.w2,h.q.he.2,q6,j5]
    ·linarith only[q9,h.q.hv.1,h.q.he.2,high.eq,lm,j0,h.bi,q8,cm,q0,ut,wax1,h.q.hX,wax2,q7,ie,bzero,wax0]
    ·linarith only[q9,h.q.he.2,cm,q8,high.eq,j0,h.bi,h.q.hv.1,lm,q0,ut,wax1,h.q.hX,wax2,q7,ie,bzero,wax0]
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q3,q1⟩:=mixCell
     rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j1,q9⟩|⟨q0,q8,j1,q9⟩|⟨q0,q8,j1,q9,f6⟩|⟨q0,q8,j1,q9,f6⟩
     ·linarith only[q8,av,h.q.hv.2,high.w2,h.q.he.2,j0,h.bi,lm,cm,high.eq,bone,h.q.hL,h.q.hX,y7,q1,uv,q0,wax0]
     ·linarith only[q9,high.eq,h.q.hv.1,h.q.he.2,av,j1,j0,h.bi,cm,h.pay.pole.1,h.q.hv.2,h.q.hL,h.q.hX,y7,q1,high.w2,bzero,wax0]
     ·linarith only[q9,q0,cm,high.w5,high.w2,j0,h.bi,h.q.he.2,h.q.hi,lm,ut,h.q.hL,h.q.hX,y7,q1,high.eq,bzero,wax0]
     ·linarith only[q9,h.q.hv.1,h.q.he.2,high.eq,lm,j0,h.bi,q8,cm,q0,ut,h.q.hL,h.q.hX,y7,q1,ie,bzero,wax0]
     ·linarith only[q9,h.q.hv.1,cm,q8,h.q.he.2,j0,h.bi,high.eq,lm,q0,ut,h.q.hL,h.q.hX,y7,q1,ie,bzero,wax0]
    ·obtain ⟨q3,q1⟩:=mixCell
     linarith only[ge8,h.pay.floor,lm,ut,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,h.q.he.2,cm,high.w2,av,high.eq,h.q.hL,h.q.hX,wax1,q1,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,f2,high.w2,lm,h.b0,h.q.he.2,h.pay.pole.1,h.pay.pos,h.q.hi,ut,h.q.hL,h.q.hX,y,y2,bzero,j0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,f2,la,high.w2,lm,high.eq,h.b0,h.q.he.2,h.pay.pole.1,h.pay.pos,h.q.hi,ut,h.q.hL,h.q.hX,y,y2,bzero,j0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,high.w2,f2,lm,h.b0,h.q.he.2,h.pay.pole.1,h.pay.pos,h.q.hi,ut,h.q.hL,h.q.hX,y,y2,bzero,j0]

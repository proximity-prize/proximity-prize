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
theorem G256Psi73psizx279a0n0R:JRulesB72 .z .psi 256 ⟨5188416346860350953430260224,5188416346860350953430260224,-9983338502364457212598272000,1023711768730439846116105912,3967957482451788760183030088,-4991669251182228606299136000,-811368259546577235269629768,0,4490201623773362118638771646,9983338502364457212598272000,117929369612766598552576000,-757180834429611058689923840,-2245100811886681059319385823,0,157268648231659611733537577,35642321542116097426289982,2498936827721195140572693⟩ 195345254403480723395689363 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pos;have o3:=h.q.he.1;have o5:=h.q.hv.1;have o6:=h.q.hv.2;have o7:=h.q.hc;have o8:=h.q.hL;have o9:=h.q.hi;have t0:=h.q.hr;have t2:=h.q.hX;have t4:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q5,j9,f6⟩|⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q9,q1,j1,j7⟩|⟨q9,q1,j1,j7,g3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[q2,erz,ezr,o7,o9,o2,q0,un,q5,j9,f6,j7,bzero]
    ·linarith only[q2,erz,ezr,o7,o9,o2,bone,un,q5,j9,f6,j7,q0]
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[q2,erz,ezr,o7,o9,o2,q0,un,q5,j9,f6,g3,bzero]
    ·linarith only[q2,erz,ezr,o7,o9,o2,bone,un,q0,q5,j9,f6,g3]
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q9,q1⟩|⟨q9,q1,j1⟩
   ·rcases h.zeros60 with ⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0,j3,q8⟩|⟨q0,j0,j3,q8⟩|⟨q0,j0,j3,q8⟩|⟨q0,j0,j3,q8⟩|⟨q0,j0,j3,q8⟩
    ·linarith only[j0,hz.hw,o5,az,t0,o7,erz,o6,bone,ezr,o8,t2,q5,q1,q0,q2]
    ·linarith only[rb,t4,ez,ezr,o6,o7,j0,q0,ut,o8,t2,q5,q1,o9,bzero,q2]
    ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,j5⟩|q3|q3|q3
     ·exfalso;linarith only[q3,q0]
     ·exfalso;linarith only[j0,q3]
     ·linarith only[q8,ezr,o3,erz,o7,hz.hw,j3,q0,un,o8,t2,q5,q1,q3,bzero,q2]
     ·linarith only[q3,erz,o6,o7,hz.hw,t0,o3,q0,ut,o8,t2,q5,q1,t4,bzero,q2]
     ·linarith only[q3,erz,o6,o7,un,t4,j5,ezr,q0,o8,t2,q5,q1,o3,bzero,q2]
     ·linarith only[q3,ut,o5,ezr,j3,o7,erz,o3,q0,o8,t2,q5,q1,o6,bzero,q2]
     ·linarith only[q3,o6,erz,un,o7,o3,o5,ezr,q0,o8,t2,q5,q1,t4,bzero,q2]
     ·linarith only[q3,o6,t4,erz,o7,o3,o5,un,q0,o8,t2,q5,q1,ezr,bzero,q2]
    ·rcases h.vCases with q3|⟨q3,j5,f7,f8,f9,g0⟩
     ·rcases h.zero66 with q6|q6|q6|q6
      ·exfalso;linarith only[q6,q0]
      ·exfalso;linarith only[j0,q6]
      ·rcases h.alignedZero73 q0 j0 with ⟨q4,alignedPay⟩|⟨⟨q4,j4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[q8,t0,o3,erz,o7,ezr,q4,q0,o5,o8,t2,q5,q1,q7,bzero,q2]
        ·linarith only[q7,erz,o3,t0,o7,t4,o5,q0,ut,o8,t2,q5,q1,o6,bzero,q2]
       ·rcases alignedPay with q7|⟨q7,f3⟩
        ·linarith only[q8,j4,o3,t0,o7,ezr,erz,q0,un,o8,t2,q5,q1,q7,bzero,q2]
        ·linarith only[t4,f3,erz,o7,ezr,o6,o3,q0,ut,o8,t2,q5,q1,t0,bzero,q2]
       ·linarith only[q8,q4,o3,o7,ezr,t0,erz,q0,un,o8,t2,q5,q1,o6,bzero,q2]
       ·rcases alignedPay with q7|q7
        ·linarith only[q4,t0,o3,erz,o7,ezr,q8,q0,un,o8,t2,q5,q1,q7,bzero,q2]
        ·linarith only[q7,erz,o3,o6,o7,ezr,t4,q0,ut,o8,t2,q5,q1,t0,bzero,q2]
       ·rcases alignedPay with q7|q7
        ·linarith only[q4,t0,q8,o3,o7,ezr,erz,q0,un,o8,t2,q5,q1,q7,bzero,q2]
        ·linarith only[q7,erz,t4,o3,o7,ezr,o6,q0,ut,o8,t2,q5,q1,t0,bzero,q2]
      ·linarith only[q8,q6,erz,re,o7,q3,h.q.he.2,q0,ut,o8,t2,q5,q1,o9,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      linarith only[q8,vr,ez,erz,o7,o9,o6,q0,ut,o8,t2,q5,q1,j5,bzero,q2]
    ·linarith only[q8,ut,ez,ezr,j3,o7,erz,o3,q0,o8,t2,q5,q1,o5,bzero,q2]
    ·rcases h.vCases with q3|⟨q3,j5,f7,f8,f9,g0⟩
     ·rcases h.noGPay with q6|⟨q6,j8⟩|q6
      ·exfalso;linarith only[h.so,hz.hw,o3,q6,o6,h.b0,az,o5,q2]
      ·exfalso;linarith only[q6,q0]
      ·rcases h.alignedZero73 q0 j0 with ⟨q4,alignedPay⟩|⟨⟨q4,j4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[q8,q0,o3,ezr,o7,hz.hw,q4,erz,t0,o8,t2,q5,q1,q7,bzero,q2]
        ·linarith only[t4,q7,t0,o5,o7,o3,o6,q0,ut,o8,t2,q5,q1,erz,bzero,q2]
       ·rcases alignedPay with q7|⟨q7,f3⟩
        ·linarith only[j4,erz,q4,o3,o7,t0,ezr,q0,un,o8,t2,q5,q1,q7,bzero,q2]
        ·linarith only[f3,erz,t0,o3,o7,t4,ezr,q0,o5,o8,t2,q5,q1,o6,bzero,q2]
       ·linarith only[q8,q4,o3,o6,o7,erz,t0,q3,q0,ut,o8,t2,q5,q1,bzero,q2]
       ·rcases alignedPay with q7|q7
        ·linarith only[q4,t0,o3,erz,o7,ezr,q8,q0,un,o8,t2,q5,q1,q7,bzero,q2]
        ·linarith only[q7,o6,re,t0,o7,erz,t4,q3,q0,ut,o8,t2,q5,q1,bzero,q2]
       ·rcases alignedPay with q7|q7
        ·linarith only[q4,t0,o3,ezr,o7,q8,erz,q0,un,o8,t2,q5,q1,q7,bzero,q2]
        ·linarith only[q7,o6,t4,o3,o7,erz,t0,q3,q0,ut,o8,t2,q5,q1,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      rcases h.noGPay with q6|⟨q6,j8⟩|q6
      ·exfalso;linarith only[vw,o3,vr,o6,j3,q3,q6,q2]
      ·exfalso;linarith only[q6,q0]
      ·rcases h.zero67 with q4|q4|q4|⟨q4,j4⟩|q4|q4|q4
       ·exfalso;linarith only[q4,q0]
       ·exfalso;linarith only[q4,j0]
       ·linarith only[q8,o9,q3,ezr,o7,vr,q4,un,q0,o8,t2,q5,q1,j5,bzero,q2]
       ·linarith only[q8,j4,vr,ez,o7,o9,o3,uv,q0,o8,t2,q5,q1,j5,bzero,q2]
       ·linarith only[q8,q4,ez,vr,o7,o9,o6,uv,q0,o8,t2,q5,q1,j5,bzero,q2]
       ·linarith only[q4,vr,ez,o6,o7,o9,q8,uv,q0,o8,t2,q5,q1,j5,bzero,q2]
       ·linarith only[q4,vr,ez,o9,o7,q8,o6,uv,q0,o8,t2,q5,q1,j5,bzero,q2]
    ·rcases h.vCases with q3|⟨q3,j5,f7,f8,f9,g0⟩
     ·rcases h.noGPay with q6|⟨q6,j8⟩|q6
      ·exfalso;linarith only[h.so,hz.hw,o3,q6,o6,h.b0,az,o5,q2]
      ·exfalso;linarith only[q6,q0]
      ·rcases h.alignedZero73 q0 j0 with ⟨q4,alignedPay⟩|⟨⟨q4,j4⟩,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩|⟨q4,alignedPay⟩
       ·rcases alignedPay with q7|q7
        ·linarith only[q8,q0,o3,ezr,o7,erz,q4,t0,hz.hw,o8,t2,q5,q1,q7,bzero,q2]
        ·linarith only[t4,q7,ez,o5,o7,o3,t0,q0,ut,o8,t2,q5,q1,erz,bzero,q2]
       ·rcases alignedPay with q7|⟨q7,f3⟩
        ·linarith only[q8,j4,o3,t0,o7,ezr,erz,q0,un,o8,t2,q5,q1,q7,bzero,q2]
        ·linarith only[f3,o3,t0,t4,o7,ezr,erz,q0,o5,o8,t2,q5,q1,o6,bzero,q2]
       ·linarith only[q8,q4,q3,o6,o7,erz,t0,q0,ut,o8,t2,q5,q1,o3,bzero,q2]
       ·rcases alignedPay with q7|q7
        ·linarith only[q4,erz,o3,t0,o7,ezr,q8,q0,un,o8,t2,q5,q1,q7,bzero,q2]
        ·linarith only[q7,t0,q3,o6,o7,erz,t4,q0,ut,o8,t2,q5,q1,re,bzero,q2]
       ·rcases alignedPay with q7|q7
        ·linarith only[q4,ezr,o3,t0,o7,q8,erz,q0,un,o8,t2,q5,q1,q7,bzero,q2]
        ·linarith only[q7,erz,o3,o6,o7,t4,t0,q0,ut,o8,t2,q5,q1,q3,bzero,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      linarith only[q8,rb,ez,vr,o6,o7,o9,ut,q0,o8,t2,q5,q1,j5,bzero,q2]
   ·linarith only[hz.hw,ez,ezr,o7,uv,o6,erz,bone,rb,o8,t2,q5,j1,bzero,q2]
  ·have mixZ:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q9,q1⟩
   ·rcases h.zeros60 with ⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0,j3,q8⟩|⟨q0,j0,j3,q8⟩|⟨q0,j0,j3,q8⟩|⟨q0,j0,j3,q8⟩|⟨q0,j0,j3,q8⟩
    ·linarith only[j0,hz.hw,o5,az,t0,o7,erz,o6,bone,ezr,o8,t2,q5,q1,q0,q2]
    ·linarith only[rb,t4,ez,ezr,o6,o7,j0,q0,ut,o8,t2,q5,q1,o9,bzero,q2]
    ·linarith only[q8,erz,o3,o6,o7,hz.hw,t0,q0,ut,o8,t2,q5,q1,t4,bzero,q2]
    ·linarith only[q8,ezr,ez,erz,o7,o9,q0,un,o3,o8,t2,q5,q1,t4,bzero,q2]
    ·linarith only[q8,ut,ez,ezr,j3,o7,erz,o3,q0,o8,t2,q5,q1,o5,bzero,q2]
    ·linarith only[q8,rb,ez,ezr,q0,o7,t4,uv,o3,o8,t2,q5,q1,o9,bzero,q2]
    ·linarith only[q8,rb,ez,ezr,o6,o7,t4,un,q0,o8,t2,q5,q1,o9,bzero,q2]
  ·have mixZ:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q9,q1⟩
   ·linarith only[rb,hz.hw,ezr,o7,uv,o6,erz,bone,o8,t2,q5,q1,ez,bzero,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q9,q1,j1⟩|⟨q9,q1,j1⟩|⟨q9,q1⟩
   ·linarith only[ez,kwz,o7,o9,kz,o2,uv,bone,o8,q1,q5,j1,uk,bzero,q2]
   ·linarith only[ez,kwz,o7,o9,kz,o2,uv,bone,o8,t2,q5,j1,uk,bzero,q2]
   ·linarith only[ez,kwz,o7,o9,kz,o2,uv,bone,o8,t2,q5,q1,uk,bzero,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o1:=h.pay.floor;have o2:=h.pay.pos;have o3:=h.q.he.1;have o7:=h.q.hc;have o8:=h.q.hL;have o9:=h.q.hi;have t2:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5,j9⟩|⟨q2,q5,j9⟩|⟨q2,q5⟩
  ·rcases costs53 mix hp with ⟨q9,q1⟩|⟨q9,q1,j1⟩|⟨q9,q1,j1⟩|⟨q9,q1⟩
   ·rcases hf with q0|q0
    ·linarith only[o9,q0,ie,h.q.he.2,o7,uk,o2,bone,o8,t2,q5,q1,uv,bzero,hg]
    ·linarith only[q2,q0,ie,h.so,o9,o7,h.b0,o3,av,o2,bone,un,o8,t2,q5,q1,bzero,hg]
   ·linarith only[h.so,q2,o9,her,o7,h.b0,ie,o2,uv,bone,o8,t2,q5,j1,o3,bzero,cm]
   ·exfalso;linarith only[q2,q9]
   ·exfalso;linarith only[q2,q9]
  ·rcases costs53 mix hp with ⟨q9,q1⟩|⟨q9,q1,j1⟩|⟨q9,q1,j1⟩|⟨q9,q1⟩
   ·exfalso;linarith only[q2,q9]
   ·linarith only[h.so,q2,o9,her,o7,h.b0,ie,o2,uv,bone,o8,t2,q5,j1,o3,bzero,cm]
   ·exfalso;linarith only[q2,q9]
   ·exfalso;linarith only[q2,q9]
  ·rcases costs53 mix hp with ⟨q9,q1⟩|⟨q9,q1,j1⟩|⟨q9,q1,j1⟩|⟨q9,q1⟩
   ·exfalso;linarith only[q9,q2]
   ·exfalso;linarith only[q1,q2]
   ·linarith only[o2,h.so,ie,her,o7,h.b0,o3,cm,o9,bone,q1,t2,j9,j1,um,bzero,ef]
   ·linarith only[hw,o1,ie,her,o7,uv,cm,o9,av,bone,o8,t2,j9,q1,um,bzero,q9]
  ·rcases costs53 mix hp with ⟨q9,q1⟩|⟨q9,q1,j1⟩|⟨q9,q1,j1⟩|⟨q9,q1⟩
   ·exfalso;linarith only[q9,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q9,q2]
   ·linarith only[hw,o1,ie,uv,her,o7,bone,cm,av,o9,o8,t2,j9,q1,um,bzero,q2]
  ·rcases costs53 mix hp with ⟨q9,q1⟩|⟨q9,q1,j1⟩|⟨q9,q1,j1⟩|⟨q9,q1⟩
   ·exfalso;linarith only[q9,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q9,q2]
   ·linarith only[hw,o1,ie,uv,her,o7,av,cm,o9,bone,o8,t2,q5,q1,um,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pos;have o3:=h.q.he.1;have o7:=h.q.hc;have o9:=h.q.hi;have t1:=h.q.ha;have t7:=h.b0;have t8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j2|j2
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j2 cost mix jetCost (by decide) (by decide) (by decide)
   have jlz : L<0 ∨ (2*256≤L ∧ L<4*256) ∨ 6*256≤L:=by
     have hh:=jlog rfl j2
     clear * - hh
     omega
   simp only[TSpec62,psiSpec,JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q9,q1⟩:=mixCell
    rcases nu with q0|q0
    ·have q3:=q0
     linarith only[hk,o3,t8,t1,q0,o7,t7,ie,o9,o2,av,bone,q9,hX,wax1,q1,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with q3|⟨q3,j5⟩
     ·have q6:=q0
      linarith only[t8,hk,o9,q0,o7,t7,ie,o2,uv,bone,q9,hX,wax1,q1,lmu,o3,bzero,hg]
     ·have q6:=q0
      exfalso;linarith only[j5,q9,hg]
   ·obtain ⟨q9,q1,j1,j7⟩:=mixCell
    rcases nu with q0|q0
    ·have q3:=q0
     linarith only[hk,o3,t8,t1,q0,o7,t7,ie,o9,o2,av,bone,wax3,q9,hg,j7,xmu,bzero,wax1]
    ·rcases nearDiv53 nuq with q3|⟨q3,j5⟩
     ·have q6:=q0
      linarith only[t8,hk,o9,q0,o7,t7,ie,o2,uv,bone,wax3,q9,hg,j7,xmu,o3,bzero,wax1]
     ·have q6:=q0
      exfalso;linarith only[j5,q9,hg]
   ·obtain ⟨q9,q1,j1,j7⟩:=mixCell
    rcases nu with q0|q0
    ·have q3:=q0
     linarith only[hk,o3,t8,t1,q9,o7,t7,ie,o9,o2,av,bone,hg,q0,xmu,j7,lmu,bzero,wax3]
    ·rcases nearDiv53 nuq with q3|⟨q3,j5⟩
     ·have q6:=q0
      have q4:=q0
      rcases step53 k (42) with q7|q7
      ·linarith only[hk,ie,t8,wax2,o7,t7,q3,q7,o2,uv,bone,cm,q0,wax1,j7,h.q.hv.1,bzero,wax3]
      ·rcases h.vCases with j6|⟨j6,y1,y4,y5,g5,y6⟩
       ·rcases h.fix with g4|⟨g4,y8,g6⟩
        ·linarith only[q7,hk,o3,j6,wax0,o7,o9,o2,g4,ut,hg,q0,xmu,j7,lmu,bzero,wax3]
        ·linarith only[g6,hk,j6,bone,ie,wax0,o7,av,o9,ut,cm,q0,xmu,j7,lmu,q7,um,wax3]
       ·have vr:=hv j6
        linarith only[t8,hk,ut,wax0,o7,t7,o9,ie,o2,uv,g5,hg,q0,xmu,j7,lmu,bzero,wax3]
     ·have q6:=q0
      exfalso;linarith only[j5,q9,hg]
   ·obtain ⟨q9,q1,j1⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,re,t8,uk,q0,o7,t7,ie,o9,o2,av,bone,h.q.hr,cm,j1,xmu,lmu,bzero,wax2]
    ·have q3:=q0
     have q6:=q0
     rcases jlz with q4|⟨q4,j4⟩|q4
     ·exfalso;linarith only[q4,wax0]
     ·exfalso;linarith only[j4,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
      ·linarith only[t8,hk,o9,o7,t7,o3,ie,o2,ur,q7,wax1,cm,j1,q4,rv,bzero,wax2]
      ·linarith only[h.q.hK,hk,o3,q7,o9,o7,ie,o2,bone,un,wax1,cm,j1,q4,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q9|q9
   ·rcases nu with q0|q0
    ·linarith only[hk,o3,t8,t1,q9,o9,t7,ie,cm,o2,av,bone,y2,hX,y,xmu2,lmu2,q0,bzero,j2]
    ·linarith only[cm,hk,q0,t1,q9,t8,t7,o3,ie,o9,bone,y,o2,xmu,lmu2,xmu2,y2,av,bzero,j2]
   ·rcases nu with q0|q0
    ·linarith only[cm,hk,q9,uk,q0,t8,t7,re,ie,o9,bone,y2,o2,lmu,ur,y,xmu,av,bzero,j2]
    ·linarith only[t8,hk,o9,q9,ie,t7,cm,o2,uv,bone,y2,rv,xmu2,y,lmu2,q0,ur,bzero,j2]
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
  rcases h.bucket hg with j2|⟨j2,f4⟩|⟨j2,f4⟩|⟨j2,f4⟩
  ·have jlz : L<0 ∨ (2*256≤L ∧ L<4*256) ∨ 6*256≤L:=by
     have hh:=jlog rfl j2
     clear * - hh
     omega
   have oneAll:=mainBands73 (by decide) (one j2) (mainY j2) (mainJ j2)
   simp only[JSpec72,zSpec72,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨q9,q1,j1⟩:=mixCell
    linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,h.q.hX,wax2,j1,bzero,wax0]
   ·obtain ⟨q9,q1⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (230) with q3|q3
     ·rcases splitGap53 h.q.hp (by decide) (114) with q6|q6
      ·exfalso;linarith only[q6,high.eq,h.q.he.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,h.q.hv.2,wax0]
      ·exfalso;linarith only[q6,high.eq,h.so,h.q.ha,q3,h.b0,wax0,hg,h.q.hv.1,ie]
     ·rcases h.uCases with q6|⟨q6,j8,f1,g2,g1⟩
      ·rcases h.vCases with q4|⟨q4,j4,f2,f0,g7,g8⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with q7|q7
        ·linarith only[q7,h.pay.pos,h.so,q3,wax0,h.q.hc,h.b0,q4,q6,cm,q0,h.q.hL,h.q.hX,wax1,q1,bzero,h.q.hi]
        ·rcases step53 k (141) with j6|j6
         ·linarith only[q7,cm,h.pay.pos,q6,j6,ie,h.q.hc,h.b0,h.so,q0,h.q.hL,h.q.hX,wax1,q1,h.q.hv.1,bzero,wax0]
         ·linarith only[h.q.he.1,q7,wax0,h.pay.pos,h.q.hi,h.q.hc,q4,q6,cm,q0,h.q.hL,h.q.hX,wax1,q1,j6,bzero]
       ·rcases splitGap53 h.q.hp (by decide) (115) with q7|q7
        ·exfalso;linarith only[q7,wax0,h.q.he.2,f0,j4,hg,high.eq]
        ·linarith only[q7,h.pay.floor,wax0,uv,q4,h.q.hi,j2,cm,high.eq,q0,h.q.hL,h.q.hX,wax1,q1,j4,bzero,ie]
      ·rcases step53 k (141) with q4|q4
       ·rcases step53 e (0) with q7|q7
        ·exfalso;linarith only[h.so,h.q.hv.1,ie,q4,h.b0,hg,f1,high.eq,q7,wax0]
        ·linarith only[hg,uv,h.q.hv.1,q4,h.so,h.q.hc,h.b0,q7,f1,high.eq,q0,h.q.hL,h.q.hX,wax1,q1,h.pay.pos,bzero,wax0]
       ·rcases h.fix with q7|⟨q7,f3,g9⟩
        ·exfalso;linarith only[j8,q7]
        ·rcases step53 r (232) with j6|j6
         ·exfalso;linarith only[f1,j6,high.eq,q4,hg,wax0]
         ·linarith only[g9,h.q.hi,q4,high.eq,ie,cm,h.q.hc,j6,q6,uv,h.q.hL,h.q.hX,wax1,q1,bone,ut,wax0]
    ·rcases step53 r (230) with q3|q3
     ·rcases splitGap53 h.q.hp (by decide) (114) with q6|q6
      ·exfalso;linarith only[high.eq,h.q.he.2,h.q.ha,h.so,h.b0,hg,h.q.hv.2,q6,h.q.hv.1,wax0]
      ·exfalso;linarith only[q6,high.eq,h.so,h.q.ha,h.b0,wax0,hg,h.q.hv.1,q3,ie]
     ·rcases h.vCases with q6|⟨q6,j8,f1,g2,g1,y0⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with q4|q4
       ·linarith only[q0,h.pay.pos,un,q3,wax0,h.q.hc,h.b0,q6,h.so,cm,q4,h.q.hL,h.q.hX,wax1,q1,h.q.hi,bone]
       ·linarith only[q0,q4,wax0,un,bone,h.q.hi,h.q.hc,h.b0,q6,cm,h.q.he.1,h.q.hL,h.q.hX,wax1,q1,h.so,h.pay.pos]
      ·exfalso;linarith only[q0,un,g1]
   ·obtain ⟨q9,q1,j1,j7⟩:=mixCell
    linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,ie,h.pay.pos,hg,av,bone,un,wax1,wax2,wax3,j7,bzero,wax0]
   ·obtain ⟨q9,q1,j1⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (89) with q3|q3
     ·linarith only[ie,h.b0,av,h.so,high.eq,h.q.hc,h.q.ha,h.pay.pos,hg,q3,h.q.hv.1,q0,h.q.hL,wax1,wax2,j1,bzero,wax0]
     ·rcases h.uCases with q6|⟨q6,j8,f1,g2,g1⟩
      ·rcases h.highCash64 high with ⟨q4,j4⟩|q4|⟨q4,j4,f2,f0⟩|⟨q4,j4,f2,f0⟩
       ·exfalso;linarith only[q4,q6,q0]
       ·linarith only[ie,high.eq,q3,h.pay.pos,q4,cm,j2,q0,h.q.hi,h.q.he.1,h.q.hL,wax1,wax2,j1,q6,bzero,wax0]
       ·linarith only[q0,high.eq,q6,h.so,ie,h.q.hc,h.b0,hg,h.pay.pos,h.q.hi,j4,h.q.hL,wax1,wax2,j1,h.q.he.1,bzero,wax0]
       ·linarith only[h.pay.floor,h.q.he.2,high.eq,h.so,h.q.hv.2,h.q.hc,h.b0,f2,hg,q6,q0,h.q.hL,wax1,wax2,j1,h.q.hv.1,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (90) with q4|q4
       ·linarith only[h.b0,high.eq,h.pay.pos,f1,ie,h.q.hc,h.so,q4,hg,h.q.hv.1,q0,h.q.hL,wax1,wax2,j1,uv,bzero,wax0]
       ·linarith only[h.q.hi,q4,h.so,h.b0,h.q.hc,h.q.he.1,uv,j8,cm,q0,h.q.hL,wax1,wax2,j1,h.pay.pos,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (89) with q3|q3
     ·linarith only[ie,h.b0,bone,h.so,high.eq,h.q.hc,h.q.ha,h.pay.pos,hg,q0,un,q3,h.q.hL,wax1,wax2,j1,av,wax0]
     ·linarith only[ie,q3,h.pay.pos,un,cm,h.q.hc,h.b0,h.q.he.1,q0,bone,h.q.hL,wax1,wax2,j1,h.so,h.q.hi,wax0]
   ·obtain ⟨q9,q1,j1,_⟩:=mixCell
    rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j3,q8⟩|⟨q0,j0,j3,q8⟩|⟨q0,j0,j3,q8,f5⟩|⟨q0,j0,j3,q8,f5⟩
    ·linarith only[j0,av,h.q.he.1,high.w2,lm,j2,ie,cm,high.eq,bone,h.q.hi,wax1,h.q.hX,wax2,j1,q0,wax0]
    ·rcases jlz with q3|⟨q3,j5⟩|q3
     ·exfalso;linarith only[q3,wax1]
     ·linarith only[q8,h.q.hi,j0,h.q.he.1,high.eq,j2,cm,q3,q0,ut,h.q.hv.1,h.q.hX,wax2,j1,high.w2,bzero,wax0]
     ·linarith only[q3,h.q.hi,j0,h.q.he.1,high.eq,j2,cm,h.q.hv.1,q0,ut,q8,h.q.hX,wax2,j1,high.w2,bzero,wax0]
    ·rcases h.vCases with q3|⟨q3,j5,f7,f8,f9,g0⟩
     ·rcases jlz with q6|⟨q6,j8⟩|q6
      ·exfalso;linarith only[q6,wax1]
      ·linarith only[q8,cm,h.q.ha,lm,j2,h.q.hi,q6,q3,q0,ut,j0,h.q.hX,wax2,j1,high.eq,bzero,wax0]
      ·linarith only[q6,cm,h.q.ha,lm,j2,h.q.hi,j0,q3,q0,ut,q8,h.q.hX,wax2,j1,high.eq,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,j3,high.w2,h.q.he.2,q3,j5]
    ·linarith only[q8,h.q.hi,h.q.he.1,high.eq,lm,j2,j0,cm,q0,ut,wax1,h.q.hX,wax2,j1,ie,bzero,wax0]
    ·linarith only[q8,h.q.he.1,cm,j0,high.eq,j2,h.q.hi,lm,q0,ut,wax1,h.q.hX,wax2,j1,ie,bzero,wax0]
   ·rcases se j2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q9,q1⟩:=mixCell
     rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j3,q8⟩|⟨q0,j0,j3,q8⟩|⟨q0,j0,j3,q8,f5⟩|⟨q0,j0,j3,q8,f5⟩
     ·linarith only[j0,av,h.q.he.1,high.w2,ie,j2,lm,cm,high.eq,bone,h.q.hi,h.q.hL,h.q.hX,y7,q1,q0,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (85) with q3|q3
      ·rcases step53 r (170) with q6|q6
       ·exfalso;linarith only[lm,h.q.hv.2,j0,q6,h.q.hv.1,hg,high.eq,h.q.ha]
       ·rcases h.vCases with q4|⟨q4,j4,f2,f0,g7,g8⟩
        ·linarith only[q8,q4,q6,high.eq,ie,j3,j2,cm,q0,ut,h.q.hL,h.q.hX,y7,q1,q3,bzero,wax0]
        ·exfalso;linarith only[h.q.hv.2,high.eq,j4,q4,hg,high.w2,q3,h.q.he.2]
      ·rcases h.vCases with q6|⟨q6,j8,f1,g2,g1,y0⟩
       ·rcases h.highCash64 high with ⟨q4,j4⟩|q4|⟨q4,j4,f2,f0⟩|⟨q4,j4,f2,f0⟩
        ·exfalso;linarith only[q0,q4]
        ·linarith only[q8,h.q.he.1,cm,h.q.hi,j2,ie,high.eq,q3,q0,ut,h.q.hL,h.q.hX,y7,q1,q4,bzero,wax0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
         ·exfalso;linarith only[j4,ay,q7]
         ·rcases step53 p (2109) with j6|j6
          ·linarith only[f0,j0,q6,cm,q3,j6,j2,ie,high.eq,q0,ut,h.q.hL,h.q.hX,y7,q1,bzero,wax0]
          ·linarith only[j0,high.eq,q6,h.q.he.1,h.q.hc,j4,h.q.hi,wax0,q0,ut,h.q.hL,h.q.hX,y7,q1,cm,bzero,j6]
        ·linarith only[f0,q6,j0,high.eq,cm,j2,h.q.hi,f2,q0,ut,h.q.hL,h.q.hX,y7,q1,q3,bzero,wax0]
       ·linarith only[q8,h.q.hi,cm,q6,j2,ie,high.eq,q3,uv,q0,h.q.hL,h.q.hX,y7,q1,j8,bzero,wax0]
     ·rcases h.vCases with q3|⟨q3,j5,f7,f8,f9,g0⟩
      ·rcases step53 k (277) with q6|q6
       ·exfalso;linarith only[lm,q3,j2,h.q.he.2,j0,q6,high.eq,wax0]
       ·linarith only[q8,high.eq,j3,hg,h.q.hc,q6,j0,q3,q0,ut,h.q.hL,h.q.hX,y7,q1,h.q.hi,bzero,eq7]
      ·exfalso;linarith only[h.q.hi,j3,high.w2,h.q.he.2,q3,j5]
     ·linarith only[q8,h.q.hi,h.q.he.1,high.eq,lm,j2,j0,cm,q0,ut,h.q.hL,h.q.hX,y7,q1,ie,bzero,wax0]
     ·linarith only[q8,h.q.hi,cm,j0,h.q.he.1,j2,high.eq,lm,q0,ut,h.q.hL,h.q.hX,y7,q1,ie,bzero,wax0]
    ·obtain ⟨q9,q1⟩:=mixCell
     rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j3,q8⟩|⟨q0,j0,j3,q8⟩|⟨q0,j0,j3,q8,f5⟩|⟨q0,j0,j3,q8,f5⟩
     ·linarith only[j0,av,h.q.he.1,high.w2,ie,j2,cm,high.eq,lm,bone,h.q.hi,h.q.hL,h.q.hX,wax1,q1,q0,ge8]
     ·linarith only[q8,high.eq,h.q.hv.1,j0,h.q.he.1,j2,cm,h.q.hi,high.w2,q0,ut,h.q.hL,h.q.hX,wax1,q1,bzero,ge8]
     ·linarith only[q8,ie,cm,high.w5,h.q.hi,j2,high.w2,ut,uv,q0,h.q.hL,h.q.hX,wax1,q1,high.eq,bzero,ge8]
     ·linarith only[q8,lm,h.q.he.1,high.eq,j0,j2,h.q.hi,cm,q0,ut,h.q.hL,h.q.hX,wax1,q1,ie,bzero,ge8]
     ·linarith only[q8,h.q.hi,cm,j0,h.q.he.1,j2,high.eq,lm,q0,ut,h.q.hL,h.q.hX,wax1,q1,ie,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,f4,high.w2,h.q.ha,h.b0,h.q.hi,h.so,h.pay.pos,bone,ie,h.q.hL,h.q.hX,y,y2,bzero,j2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,f4,h.q.he.1,high.w2,h.q.ha,high.eq,h.b0,h.q.hi,h.so,h.pay.pos,bone,ie,h.q.hL,h.q.hX,y,y2,bzero,j2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,high.w2,f4,h.q.ha,h.b0,h.q.hi,h.so,h.pay.pos,bone,ie,h.q.hL,h.q.hX,y,y2,bzero,j2]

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
theorem G32Psi73psidx169a0n0sb:JRulesB72 .d .psi 32 ⟨10059602124565731026416457458083137425920,10059602124565731026416457458083137425920,-11322166441774401380689303555619179242112,2852180811877182909449173553287423857300,6359680826011663928374220614444492242060,-9211861637888846837823394167731916099360,-1600603921613521145665363486807986458220,0,216100283717214117332191348620355873875,7839574774898016078355634740991842843680,228594637455752172108779331393843466080,-2379538452199071391354428563818252891920,-3896919644992172218189463419017197078535,0,402167994911902549736370733438544111145,0,87370985962918553201076243130255353015⟩ 250318131946382506739049049515120409470 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pos;have o9:=h.q.he.1;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have t6:=h.q.hr;have w0:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 32≤z ∨ 4*(k-r+w)≤ -3*32 ∨ (4*(k-r+w)= -2*32 ∧ 4*32≤yJ ∧ -4*32≤yW) ∨ (4*(k-r+w)= -32 ∧ 2*32≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q6,f9,g2⟩|⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1,j0,f5⟩|⟨q7,q1,j0,f5,g6⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[q2,t1,erz,t5,t3,ezr,o8,q0,q6,g2,f5,bzero]
    ·linarith only[q2,re,erz,ezr,t3,t5,o8,bone,un,q6,g2,f5,q0]
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[q2,t1,erz,t5,t3,ezr,o8,q0,q6,g2,g6,bzero]
    ·linarith only[q2,re,erz,ezr,t3,t5,o8,bone,un,q0,q6,g2,g6]
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩|⟨q7,q1,j0⟩
   ·rcases h.fix with q0|⟨q0,j3,f3⟩
    ·rcases h.noGPay with q4|⟨q4,j6⟩|q4
     ·rcases h.zeros60 with ⟨q8,j2⟩|⟨q8,j2⟩|⟨q8,j2,j4,j1⟩|⟨q8,j2,j4,j1⟩|⟨q8,j2,j4,j1⟩|⟨q8,j2,j4,j1⟩|⟨q8,j2,j4,j1⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[t1,h.so,w0,t2,t3,h.b0,j2,o8,q0,ut,t4,q6,q1,q4,bzero,q2]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,f1⟩|q3|q3|q3
       ·exfalso;linarith only[q3,q0]
       ·exfalso;linarith only[q3,j2]
       ·linarith only[j1,ezr,t1,erz,t3,hz.hw,j4,q0,un,t4,q6,q1,q3,bzero,q2]
       ·linarith only[q3,erz,t2,t3,hz.hw,o9,t6,q0,ut,t4,q6,q1,w0,bzero,q2]
       ·linarith only[w0,t2,t1,t3,ezr,erz,f1,q0,t6,t4,q6,q1,o9,bzero,q2]
       ·linarith only[q3,t2,t1,ezr,erz,t3,o9,j4,q0,ut,t4,q6,q1,bzero,q2]
       ·linarith only[q3,t1,ezr,w0,t3,o9,erz,q0,un,t4,q6,q1,t2,bzero,q2]
       ·linarith only[q3,t1,ezr,w0,t3,o9,erz,q0,un,t4,q6,q1,t2,bzero,q2]
      ·rcases h.zero66 with q3|q3|q3|q3
       ·exfalso;linarith only[q3,q0]
       ·exfalso;linarith only[j2,q3]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f6⟩|q5|q5|q5
        ·exfalso;linarith only[q5,q0]
        ·exfalso;linarith only[j2,q5]
        ·linarith only[j1,t6,q0,t3,ezr,erz,un,q4,t1,t4,q6,q1,q5,bzero,q2]
        ·linarith only[q5,hz.hw,w0,t6,ut,t3,t2,erz,q0,t4,q6,q1,o9,bzero,q2]
        ·linarith only[w0,f6,t2,o9,t3,erz,t1,q0,ut,t4,q6,q1,t6,bzero,q2]
        ·linarith only[q5,o9,j1,t6,t3,erz,t1,q0,ut,t4,q6,q1,t2,bzero,q2]
        ·linarith only[q5,o9,t1,t6,t3,erz,w0,q0,ut,t4,q6,q1,t2,bzero,q2]
        ·linarith only[q5,o9,w0,t6,t3,erz,t1,q0,ut,t4,q6,q1,t2,bzero,q2]
       ·linarith only[j1,q3,ez,q4,t3,t2,j4,q0,ut,t4,q6,q1,erz,bzero,q2]
      ·linarith only[j1,t2,ez,t1,t3,erz,j4,q0,ut,t4,q6,q1,t6,bzero,q2]
      ·rcases h.alignedZero73 q8 j2 with ⟨q3,alignedPay⟩|⟨⟨q3,f1⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
       ·rcases alignedPay with q5|q5
        ·linarith only[j1,q3,t1,q5,t3,q0,ezr,q4,un,t4,q6,q1,t6,bzero,q2]
        ·linarith only[t6,q5,o9,w0,t3,q0,t1,ut,erz,t4,q6,q1,t2,bzero,q2]
       ·rcases alignedPay with q5|⟨q5,f6⟩
        ·linarith only[j1,q5,q4,q3,t1,t3,ezr,q0,un,t4,q6,q1,t6,bzero,q2]
        ·linarith only[erz,t2,w0,o9,t3,ezr,f6,q0,t1,t4,q6,q1,t6,bzero,q2]
       ·linarith only[j1,q3,t1,hz.hw,t3,erz,t2,t6,q0,ut,t4,q6,q1,bzero,q2]
       ·rcases alignedPay with q5|q5
        ·linarith only[j1,q3,t1,t6,t3,ezr,q4,q0,un,t4,q6,q1,q5,bzero,q2]
        ·linarith only[q5,hz.hw,ez,t2,t3,ezr,w0,erz,q0,un,t4,q6,q1,bzero,q2]
       ·rcases alignedPay with q5|q5
        ·linarith only[j1,q3,q0,un,t3,t1,q4,ezr,t6,t4,q6,q1,q5,bzero,q2]
        ·linarith only[q5,hz.hw,t2,t3,ezr,w0,erz,q0,un,t4,q6,q1,ez,bzero,q2]
      ·rcases h.zero66 with q3|q3|q3|q3
       ·exfalso;linarith only[q3,q0]
       ·exfalso;linarith only[j2,q3]
       ·rcases h.vCases with q5|⟨q5,f6,y1,y4,y5,y6⟩
        ·rcases h.alignedZero73 q8 j2 with ⟨j5,alignedPay⟩|⟨⟨j5,g3⟩,alignedPay⟩|⟨j5,alignedPay⟩|⟨j5,alignedPay⟩|⟨j5,alignedPay⟩
         ·rcases alignedPay with j7|j7
          ·linarith only[j1,erz,j7,q5,t3,q0,re,q4,ezr,t4,q6,q1,t6,bzero,q2]
          ·linarith only[t6,j7,ut,w0,t3,q0,erz,t1,o9,t4,q6,q1,t2,bzero,q2]
         ·rcases alignedPay with j7|⟨j7,g4⟩
          ·linarith only[j1,erz,t6,re,t3,ezr,q4,q0,un,t4,q6,q1,j7,bzero,q2]
          ·linarith only[g4,t6,w0,o9,t3,ezr,t2,q0,t1,t4,q6,q1,erz,bzero,q2]
         ·linarith only[j1,j5,ez,t3,ezr,t2,erz,q0,un,t4,q6,q1,hz.hw,bzero,q2]
         ·rcases alignedPay with j7|j7
          ·linarith only[j1,erz,t1,t6,t3,ezr,q4,q0,un,t4,q6,q1,j7,bzero,q2]
          ·linarith only[w0,j7,ez,t3,ezr,t2,erz,q0,un,t4,q6,q1,hz.hw,bzero,q2]
         ·rcases alignedPay with j7|j7
          ·linarith only[j1,erz,t1,t6,t3,ezr,q4,q0,un,t4,q6,q1,j7,bzero,q2]
          ·linarith only[w0,j7,ez,t3,ezr,t2,erz,q0,un,t4,q6,q1,hz.hw,bzero,q2]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
         exfalso;linarith only[o9,q4,q5,vr,vw,j4,t2,q2]
       ·linarith only[j1,ez,t2,q4,t3,erz,q3,j4,q0,ut,t4,q6,q1,bzero,q2]
     ·exfalso;linarith only[q0,q4]
     ·rcases h.zeros60 with ⟨q8,j2⟩|⟨q8,j2⟩|⟨q8,j2,j4,j1⟩|⟨q8,j2,j4,j1⟩|⟨q8,j2,j4,j1⟩|⟨q8,j2,j4,j1⟩|⟨q8,j2,j4,j1⟩
      ·exfalso;linarith only[q0,q8]
      ·linarith only[q4,w0,ez,ezr,q0,t3,j2,un,o9,t4,q6,q1,t5,bzero,q2]
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,f1⟩|q3|q3|q3
       ·exfalso;linarith only[q3,q0]
       ·exfalso;linarith only[j2,q3]
       ·linarith only[j1,ezr,t1,erz,t3,hz.hw,j4,q0,un,t4,q6,q1,q3,bzero,q2]
       ·linarith only[q3,erz,t2,t3,hz.hw,o9,t6,q0,ut,t4,q6,q1,w0,bzero,q2]
       ·linarith only[q3,t6,erz,t3,ezr,w0,t2,q0,un,t4,q6,q1,t1,bzero,q2]
       ·linarith only[q3,t2,t1,ezr,erz,t3,o9,j4,q0,ut,t4,q6,q1,bzero,q2]
       ·linarith only[q3,q0,t6,t3,o9,erz,t1,ezr,t2,t4,q6,q1,w0,bzero,q2]
       ·linarith only[q3,q0,w0,erz,t2,t3,o9,t1,t6,t4,q6,q1,ezr,bzero,q2]
      ·rcases h.zero66 with q3|q3|q3|q3
       ·exfalso;linarith only[q3,q0]
       ·exfalso;linarith only[j2,q3]
       ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,f6⟩|q5|q5|q5
        ·exfalso;linarith only[q5,q0]
        ·exfalso;linarith only[j2,q5]
        ·rcases h.zero67 with j5|j5|j5|⟨j5,g3⟩|j5|j5|j5
         ·exfalso;linarith only[j5,q0]
         ·exfalso;linarith only[j5,j2]
         ·linarith only[j1,t6,o9,erz,t3,ezr,j5,q0,t1,t4,q6,q1,q5,bzero,q2]
         ·linarith only[j1,g3,o9,t6,t3,ezr,erz,q0,t1,t4,q6,q1,q5,bzero,q2]
         ·linarith only[j1,j5,o9,t6,t3,ezr,erz,q0,t1,t4,q6,q1,q5,bzero,q2]
         ·linarith only[j5,t6,o9,erz,t3,ezr,j1,q0,t1,t4,q6,q1,q5,bzero,q2]
         ·linarith only[j5,o9,j1,t6,t3,ezr,erz,q0,t1,t4,q6,q1,q5,bzero,q2]
        ·linarith only[q5,erz,t6,ez,t3,o9,t1,q0,ut,t4,q6,q1,w0,bzero,q2]
        ·linarith only[w0,f6,erz,ez,t3,o9,t6,t1,q0,t4,q6,q1,ut,bzero,q2]
        ·linarith only[q5,erz,o9,j1,t3,t1,t2,ezr,q0,t4,q6,q1,t6,bzero,q2]
        ·linarith only[q5,erz,o9,t2,t3,ut,w0,t1,q0,t4,q6,q1,t6,bzero,q2]
        ·linarith only[q5,o9,w0,erz,t3,ut,t2,t1,q0,t4,q6,q1,t6,bzero,q2]
       ·linarith only[j1,q3,ez,erz,t3,t5,q0,un,re,t4,q6,q1,ezr,bzero,q2]
      ·linarith only[j1,t2,ez,t1,t3,erz,j4,q0,ut,t4,q6,q1,t6,bzero,q2]
      ·rcases h.alignedZero73 q8 j2 with ⟨q3,alignedPay⟩|⟨⟨q3,f1⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
       ·rcases alignedPay with q5|q5
        ·linarith only[j1,hz.hw,ut,o9,t3,q3,t6,q0,erz,t4,q6,q1,q5,bzero,q2]
        ·linarith only[t6,q5,w0,t1,o9,t3,t2,erz,q0,ut,t4,q6,q1,bzero,q2]
       ·rcases alignedPay with q5|⟨q5,f6⟩
        ·linarith only[q5,f1,t6,q3,erz,t3,ezr,q0,t1,t4,q6,q1,o9,bzero,q2]
        ·linarith only[t2,f6,w0,t6,erz,t3,ezr,q0,t1,t4,q6,q1,o9,bzero,q2]
       ·linarith only[j1,q3,t1,hz.hw,t3,erz,t2,t6,q0,ut,t4,q6,q1,bzero,q2]
       ·rcases alignedPay with q5|q5
        ·linarith only[j1,q3,o9,t6,t3,ezr,erz,q0,t1,t4,q6,q1,q5,bzero,q2]
        ·linarith only[q5,hz.hw,ez,t2,t3,ezr,w0,erz,q0,un,t4,q6,q1,bzero,q2]
       ·rcases alignedPay with q5|q5
        ·linarith only[j1,q3,q0,t1,t3,o9,erz,ezr,t6,t4,q6,q1,q5,bzero,q2]
        ·linarith only[q5,hz.hw,t2,t3,ezr,w0,erz,q0,un,t4,q6,q1,ez,bzero,q2]
      ·rcases h.alignedZero73 q8 j2 with ⟨q3,alignedPay⟩|⟨⟨q3,f1⟩,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩|⟨q3,alignedPay⟩
       ·rcases alignedPay with q5|q5
        ·linarith only[j1,hz.hw,ut,o9,t3,q3,t6,q0,erz,t4,q6,q1,q5,bzero,q2]
        ·linarith only[t6,q5,w0,t1,o9,t3,t2,erz,q0,ut,t4,q6,q1,bzero,q2]
       ·rcases alignedPay with q5|⟨q5,f6⟩
        ·linarith only[j1,f1,t6,o9,t3,ezr,erz,q0,t1,t4,q6,q1,q5,bzero,q2]
        ·linarith only[f6,w0,t6,o9,t3,ezr,erz,q0,t1,t4,q6,q1,t2,bzero,q2]
       ·linarith only[j1,q3,ez,t3,ezr,t2,erz,q0,un,t4,q6,q1,hz.hw,bzero,q2]
       ·rcases alignedPay with q5|q5
        ·linarith only[j1,q3,o9,t6,t3,ezr,erz,q0,t1,t4,q6,q1,q5,bzero,q2]
        ·linarith only[w0,q5,ez,t3,ezr,t2,erz,q0,un,t4,q6,q1,hz.hw,bzero,q2]
       ·rcases alignedPay with q5|q5
        ·linarith only[j1,q3,o9,t6,t3,ezr,erz,q0,t1,t4,q6,q1,q5,bzero,q2]
        ·linarith only[w0,q5,ez,t3,ezr,t2,erz,q0,un,t4,q6,q1,hz.hw,bzero,q2]
    ·linarith only[f3,hz.hw,o9,az,ez,t3,bone,ezr,o8,av,un,t4,q6,q1,q2]
   ·rcases h.fix with q0|⟨q0,j3,f3⟩
    ·linarith only[t6,ut,erz,h.pay.floor,t3,av,re,q0,t1,o8,t4,q6,j0,bzero,q2]
    ·linarith only[hz.hw,o9,az,ez,t3,bone,ezr,o8,av,un,f3,t4,q6,j0,q2]
  ·have mixZ:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩
   ·rcases h.noGPay with q0|⟨q0,j3⟩|q0
    ·linarith only[t1,ez,az,hz.hw,t3,q0,t2,o8,um,bone,t4,q6,q1,bzero,q2]
    ·linarith only[j3,hz.hw,ez,az,t6,t3,erz,t2,bone,ezr,t4,q6,q1,h.pay.floor,q2]
    ·rcases h.fix with q4|⟨q4,j6,j8⟩
     ·rcases h.zeros60 with ⟨q8,j2⟩|⟨q8,j2⟩|⟨q8,j2,j4,j1⟩|⟨q8,j2,j4,j1⟩|⟨q8,j2,j4,j1⟩|⟨q8,j2,j4,j1⟩|⟨q8,j2,j4,j1⟩
      ·exfalso;linarith only[q8,q4]
      ·linarith only[q0,w0,ez,ezr,q4,t3,j2,un,o9,t4,q6,q1,t5,bzero,q2]
      ·linarith only[j1,erz,t1,t2,t3,hz.hw,w0,q4,ut,t4,q6,q1,t6,bzero,q2]
      ·linarith only[j1,ezr,ez,erz,t3,t5,q4,un,re,t4,q6,q1,w0,bzero,q2]
      ·linarith only[j1,t2,t1,erz,t3,j4,ez,q4,ut,t4,q6,q1,t6,bzero,q2]
      ·linarith only[j1,q0,ez,erz,t3,ezr,t5,q4,un,t4,q6,q1,w0,bzero,q2]
      ·linarith only[j1,q0,ez,t5,t3,ezr,q4,un,o9,t4,q6,q1,w0,bzero,q2]
     ·linarith only[j8,hz.hw,ez,az,t6,t3,erz,t2,bone,t4,q6,q1,ezr,q0,q2]
  ·have mixZ:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1⟩
   ·linarith only[rb,hz.hw,ez,ezr,t3,uv,t2,um,bone,t4,q6,q1,bzero,q2]
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q1,j0⟩|⟨q7,q1,j0⟩|⟨q7,q1⟩
   ·rcases cashZ with q0|q0|⟨q0,j3,f3⟩|⟨q0,j3⟩|q0
    ·rcases h.vCases with q4|⟨q4,j6,j8,j9,f4,g5⟩
     ·rcases h.fix with q8|⟨q8,j2,j4⟩
      ·linarith only[q4,q8,kwz,t5,t3,ez,uk,o8,ut,t4,q6,j0,bzero,q2]
      ·rcases h.uCases with q3|⟨q3,f1,f7,g0,g1⟩
       ·rcases splitGap53 h.q.hp (by decide) (3) with q5|q5
        ·exfalso;linarith only[t1,kwz,ez,q5,q2]
        ·linarith only[q3,q5,q4,t3,h.b0,bone,t5,o8,h.so,t4,q6,j0,t0,bzero,q7]
       ·linarith only[t0,kwz,uk,t3,bone,f7,o8,ez,j4,t4,q6,j0,q3,q4,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[kz,ez,t5,t3,kwz,o8,uv,f4,t4,q6,j0,q4,bzero,q2]
    ·exfalso;linarith only[q7,q0]
    ·exfalso;linarith only[q7,q0]
    ·rcases h.vCases with q4|⟨q4,j6,j8,j9,f4,g5⟩
     ·rcases h.fix with q8|⟨q8,j2,j4⟩
      ·linarith only[q4,q8,kwz,t5,t3,ez,uk,o8,ut,t4,q6,j0,q2,bzero]
      ·rcases h.uCases with q3|⟨q3,f1,f7,g0,g1⟩
       ·rcases splitGap53 h.q.hp (by decide) (3) with q5|q5
        ·exfalso;linarith only[q5,t1,kwz,ez,q2]
        ·linarith only[q3,q5,q4,t3,h.b0,bone,t5,o8,h.so,t4,q6,j0,t0,q7,bzero]
       ·linarith only[j4,t0,kwz,uk,t3,bone,f7,o8,ez,t4,q6,j0,q3,q2,q4]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[kz,ez,t5,t3,kwz,o8,uv,f4,t4,q6,j0,q4,q2,bzero]
    ·exfalso;linarith only[q0,q2]
   ·linarith only[kz,kwz,t5,t3,ez,uk,o8,bone,t4,q6,j0,uv,bzero,q2]
   ·rcases cashZ with q0|q0|⟨q0,j3,f3⟩|⟨q0,j3⟩|q0
    ·rcases h.vCases with q4|⟨q4,j6,j8,j9,f4,g5⟩
     ·rcases h.fix with q8|⟨q8,j2,j4⟩
      ·rcases splitGap53 h.q.hp (by decide) (7) with q3|q3
       ·exfalso;linarith only[kwz,q3,t1,ez,q7]
       ·linarith only[q8,h.q.hK,q4,t3,kwz,t5,o8,ut,q3,t4,q6,q1,t0,bzero]
      ·rcases h.uCases with q3|⟨q3,f1,f7,g0,g1⟩
       ·rcases splitGap53 h.q.hp (by decide) (7) with q5|q5
        ·exfalso;linarith only[kwz,t1,q5,ez,q7]
        ·rcases splitGap53 h.modT (by decide) (0) with j5|j5
         ·exfalso;linarith only[q8,q3,j5]
         ·linarith only[bone,un,h.q.hK,q4,t3,j5,t5,o8,kwz,q5,t4,q6,q1,t0]
       ·linarith only[f7,t0,j4,t3,bone,uk,o8,ez,kwz,t4,q6,q1,q3,q4,q7]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      linarith only[ut,ez,t5,t3,kz,o8,f4,q4,kwz,t4,q6,q1,bzero,q7]
    ·linarith only[ez,kwz,t3,t5,uk,o8,uv,bone,t4,q6,q1,kz,bzero,q0]
    ·linarith only[ez,kwz,t3,t5,uk,o8,uv,bone,t4,q6,f3,kz,q7,bzero]
    ·exfalso;linarith only[q0,q7]
    ·exfalso;linarith only[q0,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o7:=h.pay.floor;have o8:=h.pay.pos;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t2:=h.q.hv.2;have t3:=h.q.hc;have t4:=h.q.hL;have t5:=h.q.hi;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6,f9⟩|⟨q2,q6,f9⟩|⟨q2,q6⟩
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j0⟩|⟨q7,q1,j0⟩|⟨q7,q1⟩
   ·rcases hf with q0|q0
    ·linarith only[h.q.hK,q0,t0,t5,o7,t3,av,t2,o8,bone,t4,q6,q1,uv,bzero,hg]
    ·linarith only[q2,q0,t0,w6,h.q.ha,t3,w4,t5,t1,o8,av,bone,t4,q6,q1,bzero,hg]
   ·rcases hf with q0|q0
    ·linarith only[w6,q7,t0,t2,t3,w4,q0,o8,uv,bone,t4,q6,j0,t1,bzero,hg]
    ·linarith only[w6,q2,t0,t1,t5,t3,w4,av,q0,o8,bone,un,t4,q6,j0,bzero,hg]
   ·exfalso;linarith only[q2,q7]
   ·exfalso;linarith only[q2,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j0⟩|⟨q7,q1,j0⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q2,q7]
   ·rcases hf with q0|q0
    ·linarith only[w6,q2,t2,t3,w4,t0,q0,o8,uv,bone,t4,q6,j0,t1,bzero,hg]
    ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
     ·rcases step53 k (14) with q8|q8
      ·rcases step53 i (0) with q3|q3
       ·exfalso;linarith only[w6,q2,q8,h.q.ha,q3,w4,t1,q0,hg]
       ·linarith only[q2,w6,t0,h.q.ha,q3,t3,w4,t1,q0,o8,av,q4,t4,q6,j0,bzero,hg]
      ·rcases h.vCases with q3|⟨q3,f1,f7,g0,g1,g8⟩
       ·linarith only[q8,q2,t0,t5,t3,w4,av,q0,o8,q4,q3,t4,q6,j0,w6,bzero,hg]
       ·linarith only[w6,q2,t0,t5,av,t3,w4,f1,q0,o8,q3,q4,t4,q6,j0,bzero,hg]
     ·linarith only[w6,q2,t0,q4,t1,un,t3,w4,bone,q0,o8,t5,t4,q6,j0,av,hg]
   ·exfalso;linarith only[q2,q7]
   ·exfalso;linarith only[q2,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j0⟩|⟨q7,q1,j0⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q2]
   ·exfalso;linarith only[q1,q2]
   ·rcases hf with q0|q0
    ·linarith only[o8,w6,q0,t0,t3,w4,hg,t2,uv,bone,q1,f9,j0,t1,bzero,q2]
    ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
     ·linarith only[o8,w6,q0,ef,h.q.ha,t5,t3,w4,av,hg,h.q.he.1,q4,q1,f9,j0,bzero,q7]
     ·linarith only[q4,w6,q0,h.q.he.1,her,t5,t3,w4,bone,hg,o8,un,q1,f9,j0,av,q7]
   ·linarith only[hw,o7,ie,t0,her,gr,av,cm,t5,uv,bone,t4,f9,q1,bzero,q7]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j0⟩|⟨q7,q1,j0⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q7,q2]
   ·linarith only[hw,o7,ie,av,t0,her,gr,bone,cm,uv,t5,t4,f9,q1,bzero,q2]
  ·rcases costs53 mix hp with ⟨q7,q1⟩|⟨q7,q1,j0⟩|⟨q7,q1,j0⟩|⟨q7,q1⟩
   ·exfalso;linarith only[q7,q2]
   ·exfalso;linarith only[q1,q2]
   ·exfalso;linarith only[q7,q2]
   ·linarith only[hw,o7,ie,av,t0,her,gr,uv,cm,t5,bone,t4,q6,q1,bzero,q2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pos;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t3:=h.q.hc;have t5:=h.q.hi;have w4:=h.b0;have w6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with q9|q9
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) q9 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q7,q1⟩:=mixCell
    rcases nu with q0|q0
    ·have q4:=q0
     linarith only[hk,t5,w6,h.q.ha,q0,t3,w4,t0,t1,o8,av,bone,q7,wax1,q1,lmu,bzero,hg]
    ·have q4:=q0
     linarith only[w6,hk,h.q.hv.2,q0,t3,w4,t0,o8,uv,bone,q7,wax1,q1,lmu,t1,bzero,hg]
   ·obtain ⟨q7,q1,j0,f5⟩:=mixCell
    rcases nu with q0|q0
    ·have q4:=q0
     linarith only[hk,t5,w6,h.q.ha,t3,w4,t0,t1,o8,av,bone,wax3,q7,hg,f5,q4,bzero,wax1]
    ·have q4:=q0
     linarith only[w6,hk,h.q.hv.2,t3,w4,t0,o8,uv,bone,wax3,q7,hg,f5,t1,q4,bzero,wax1]
   ·obtain ⟨q7,q1,j0,f5⟩:=mixCell
    rcases nu with q0|q0
    ·have q4:=q0
     linarith only[hk,t5,w6,h.q.ha,q7,t3,w4,t0,t1,o8,av,bone,hg,q0,f5,lmu,bzero,wax3]
    ·have q4:=q0
     linarith only[w6,hk,h.q.hv.2,q7,t3,w4,t0,o8,uv,bone,hg,q0,f5,lmu,t1,bzero,wax3]
   ·obtain ⟨q7,q1,j0⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,t5,w6,ie,q0,q9,w4,h.q.he.1,un,o8,av,bone,re,cm,j0,lmu,bzero,wax2]
    ·have q4:=q0
     have q8:=q0
     obtain ⟨q3,f1,f7⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with q5|q5
     ·rcases h.vCases with j5|⟨j5,g3,y8,y9,o0,o1⟩
      ·linarith only[hk,h.q.hs,ue,j5,q9,h.q.he.1,t5,o8,q5,j0,wax0,ur,cm,bzero,wax2]
      ·have vr:=hv j5
       linarith only[w6,hk,q9,w4,t5,t0,o8,uv,q5,j0,wax0,rv,j5,cm,bzero,wax2]
     ·linarith only[w6,hk,re,q5,t5,q9,w4,h.q.hs,o8,bone,un,j0,wax0,rv,cm,wax2]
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
   ·rcases nu2 with q0|q0
    ·rcases nu with q4|q4
     ·linarith only[hk,t5,w6,h.q.ha,q7,t1,w4,t0,cm,o8,av,bone,y2,y,hL,lmu3,q4,q0,bzero,q9]
     ·linarith only[cm,hk,q4,t1,q7,w6,w4,un,t0,lmu,bone,y,t5,lmu3,o8,y2,av,q0,bzero,q9]
    ·rcases nu with q4|q4
     ·linarith only[cm,hk,q0,t1,q7,w6,w4,un,t0,bone,y2,t5,lmu3,re,y,o8,av,q4,bzero,q9]
     ·linarith only[cm,hk,q0,rv,q7,w6,w4,un,t0,bone,y2,t5,re,y,o8,q4,av,lmu3,bzero,q9]
   ·rcases nu2 with q0|q0
    ·rcases nu with q4|q4
     ·linarith only[cm,hk,q7,t1,q0,w6,w4,un,t0,lmu3,bone,t5,lmu2,y,y2,q4,av,o8,bzero,q9]
     ·linarith only[cm,hk,q7,t1,q0,w6,w4,un,t0,lmu3,bone,y,t5,lmu2,o8,y2,av,q4,bzero,q9]
    ·rcases nu with q4|q4
     ·linarith only[cm,hk,t1,q4,w6,w4,un,t0,bone,y2,t5,lmu,re,y,o8,av,q0,bzero,q9]
     ·linarith only[w6,hk,t5,q7,ur,w4,cm,o8,uv,bone,y2,rv,y,lmu3,q4,ue,q0,bzero,q9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pos;have o9:=h.q.he.1;have t0:=h.q.he.2;have t1:=h.q.hv.1;have t4:=h.q.hL;have t5:=h.q.hi;have t7:=h.q.ha;have w4:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q9|⟨q9,f0⟩|⟨q9,f0⟩|⟨q9,f0⟩
  ·have fresh73:4*(k-r+w)≤2*32 ∨ 4*(k-r+w)=3*32 ∧ -3*32≤yW ∨ 4*32≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl q9
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one q9) (mainY q9) (mainJ q9)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·obtain ⟨q7,q1,j0⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·linarith only[hw,high.eq,q0,h.q.hv.1,h.so,h.q.he.2,h.q.hc,h.b0,av,hg,la,h.pay.pos,wax1,wax2,j0,bzero,wax0]
    ·linarith only[q0,high.eq,h.pay.pos,h.q.hv.1,h.q.ha,h.so,h.q.hc,h.b0,un,hg,bone,la,hw,wax1,wax2,j0,wax0]
   ·obtain ⟨q7,q1⟩:=mixCell
    rcases fresh73 with q0|⟨q0,j3⟩|q0
    ·exfalso;linarith only[q0,wax0]
    ·obtain ⟨q4,j6⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with q8|q8
     ·rcases h.uCases with q3|⟨q3,f1,f7,g0,g1⟩
      ·rcases splitGap53 h.q.hp (by decide) (14) with q5|q5
       ·rcases step53 r (28) with j5|j5
        ·exfalso;linarith only[h.so,high.eq,h.q.hv.1,h.q.ha,j5,h.b0,h.q.hv.2,hg,wax0]
        ·rcases h.vCases with j7|⟨j7,g4,o2,g9,o3,o4⟩
         ·linarith only[hg,j5,av,h.pay.pos,la,h.q.hc,h.b0,j7,q3,wax0,high.eq,q8,h.q.hL,wax1,j3,q5,bzero]
         ·exfalso;linarith only[hg,q5,g9,wax0,g4,high.eq,h.q.he.2]
       ·linarith only[q5,q3,h.so,h.q.hi,cm,q9,h.b0,wax0,h.pay.pos,uv,q8,h.q.hL,wax1,j3,ie,bzero]
      ·rcases step53 r (30) with q5|q5
       ·linarith only[h.q.hv.1,high.eq,h.q.he.2,h.so,f7,h.pay.pos,h.q.hc,q5,wax0,hg,h.b0,um,q8,h.q.hL,wax1,j3,bzero]
       ·linarith only[h.q.he.2,q5,q8,cm,uv,q9,h.b0,wax0,h.so,h.q.hi,h.q.hv.1,h.q.hL,wax1,j3,h.pay.pos,bzero]
     ·linarith only[q8,high.eq,bone,h.so,la,h.q.hv.1,h.q.hc,h.b0,un,hg,h.pay.pos,h.q.he.1,h.q.hL,wax1,j3,wax0,av]
    ·exfalso;linarith only[wax0,q0]
   ·obtain ⟨q7,q1,j0,f5⟩:=mixCell
    linarith only[av,high.eq,h.b0,h.so,la,h.q.ha,h.q.hc,h.q.he.1,h.pay.pos,hg,bone,h.q.hv.1,wax1,wax3,f5,bzero,wax0]
   ·obtain ⟨q7,q1,j0⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases h.uCases with q4|⟨q4,j6,j8,j9,f4⟩
     ·rcases step53 r (22) with q8|q8
      ·rcases splitGap53 h.q.hp (by decide) (10) with q3|q3
       ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,q3,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
       ·exfalso;linarith only[ie,high.eq,h.q.hv.1,q8,h.q.ha,h.so,h.b0,hg,q3,wax0]
      ·rcases h.vCases with q3|⟨q3,f1,f7,g0,g1,g8⟩
       ·linarith only[h.q.he.2,h.q.hi,q8,q4,q9,h.b0,q3,cm,h.pay.pos,h.so,q0,h.q.hL,wax2,j0,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with q5|q5
        ·exfalso;linarith only[high.eq,f1,h.q.he.2,g0,hg,q5,wax0]
        ·linarith only[high.eq,h.pay.floor,q3,uv,cm,h.q.hi,q9,q5,ie,q0,h.q.hL,wax2,j0,f1,bzero,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
      ·exfalso;linarith only[h.so,h.b0,h.q.hv.1,j8,high.eq,q8,h.q.he.2,hg,h.q.hv.2,wax0]
      ·rcases step53 k (21) with q3|q3
       ·linarith only[h.q.hv.1,h.pay.pos,h.so,q9,h.b0,q3,ie,q8,um,q0,h.q.hL,wax2,j0,cm,bzero,wax0]
       ·linarith only[q3,q8,high.eq,j8,q9,uv,cm,h.q.hi,j6,q0,h.q.hL,wax2,j0,h.pay.pos,bzero,wax0]
    ·rcases step53 r (22) with q4|q4
     ·rcases splitGap53 h.q.hp (by decide) (10) with q8|q8
      ·exfalso;linarith only[q8,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,h.q.hv.2,h.q.hv.1,wax0]
      ·exfalso;linarith only[high.eq,h.q.hv.1,h.q.ha,h.so,h.b0,hg,q8,ie,q4,wax0]
     ·linarith only[q0,high.eq,bone,h.so,h.pay.pos,la,h.q.hc,h.b0,hg,h.q.hi,un,q4,h.q.hL,wax2,j0,av,wax0]
   ·obtain ⟨q7,q1,j0,_⟩:=mixCell
    rcases h.vCases with q0|⟨q0,j3,f3,f2,f8,y0⟩
    ·rcases h.mains60 high with ⟨q4,j6⟩|⟨q4,j6,j8,j9⟩|⟨q4,j6,j8,j9⟩|⟨q4,j6,j8,j9,f4⟩|⟨q4,j6,j8,j9,f4⟩
     ·linarith only[j6,high.w2,h.q.hv.2,q0,lm,q9,ie,bone,h.pay.pos,cm,av,wax1,wax2,j0,high.eq,wax0]
     ·rcases step53 p (53) with q8|q8
      ·linarith only[j9,h.q.hv.1,h.q.hv.2,j6,h.q.he.2,high.eq,q9,cm,q4,ut,wax1,wax2,j0,q8,bzero,wax0]
      ·rcases step53 e (0) with q3|q3
       ·linarith only[j9,h.q.hi,j6,q3,h.q.ha,high.eq,q9,cm,ie,q4,ut,wax1,wax2,j0,bzero,wax0]
       ·rcases step53 k (26) with q5|q5
        ·linarith only[q5,lm,high.w2,high.eq,q3,q9,av,q8,cm,q4,h.q.hv.2,wax1,wax2,j0,bzero,wax0]
        ·linarith only[j9,q0,j8,q5,h.q.ha,high.eq,q9,cm,q3,q4,ut,wax1,wax2,j0,bzero,wax0]
     ·linarith only[j9,high.eq,cm,h.q.ha,q9,h.q.he.2,j6,lm,q4,ut,wax1,wax2,j0,q0,bzero,wax0]
     ·linarith only[j9,h.q.hv.1,j6,high.eq,ie,q9,lm,cm,h.q.he.1,q4,ut,wax1,wax2,j0,bzero,wax0]
     ·linarith only[j9,h.q.hv.1,cm,h.q.he.1,high.eq,q9,ie,j6,lm,q4,ut,wax1,wax2,j0,bzero,wax0]
    ·rcases h.mains60 high with ⟨q4,j6⟩|⟨q4,j6,j8,j9⟩|⟨q4,j6,j8,j9⟩|⟨q4,j6,j8,j9,f4⟩|⟨q4,j6,j8,j9,f4⟩
     ·exfalso;linarith only[q4,f8]
     ·linarith only[j9,q0,high.w2,h.q.hv.2,high.eq,q9,cm,h.q.he.2,uv,f8,wax1,wax2,j0,j3,bzero,wax0]
     ·exfalso;linarith only[high.w2,h.q.hi,q0,h.q.he.2,j8,j3]
     ·exfalso;linarith only[q0,ie,j6,high.w2,j3]
     ·exfalso;linarith only[q0,j6,ie,high.w2,j3]
   ·rcases se q9 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q7,q1⟩:=mixCell
     rcases h.mains60 high with ⟨q0,j3⟩|⟨q0,j3,f3,f2⟩|⟨q0,j3,f3,f2⟩|⟨q0,j3,f3,f2,f8⟩|⟨q0,j3,f3,f2,f8⟩
     ·linarith only[j3,high.w2,h.q.hv.2,h.pay.floor,ie,q9,lm,cm,h.q.hv.1,bone,av,h.q.hL,y7,q1,high.eq,wax0]
     ·linarith only[f2,h.q.hv.1,h.q.he.2,high.eq,lm,j3,q9,cm,q0,ut,h.q.hL,y7,q1,high.w2,bzero,wax0]
     ·linarith only[f2,h.q.hv.2,cm,high.w5,high.w2,q9,h.q.he.2,h.q.hi,q0,ut,h.q.hL,y7,q1,high.eq,bzero,wax0]
     ·linarith only[f2,h.q.hv.1,cm,high.eq,ie,j3,q9,h.q.he.1,lm,q0,ut,h.q.hL,y7,q1,bzero,wax0]
     ·linarith only[f2,cm,h.q.he.1,j3,high.eq,q9,h.q.hv.1,lm,q0,ut,h.q.hL,y7,q1,ie,bzero,wax0]
    ·obtain ⟨q7,q1⟩:=mixCell
     rcases h.mains60 high with ⟨q0,j3⟩|⟨q0,j3,f3,f2⟩|⟨q0,j3,f3,f2⟩|⟨q0,j3,f3,f2,f8⟩|⟨q0,j3,f3,f2,f8⟩
     ·linarith only[j3,av,h.q.hv.2,high.w2,ie,q9,cm,high.eq,lm,bone,un,h.q.hL,wax1,q1,h.pay.floor,ge8]
     ·linarith only[f2,high.eq,high.w2,j3,lm,h.q.hv.1,q9,cm,h.q.he.2,q0,ut,h.q.hL,wax1,q1,bzero,ge8]
     ·linarith only[f2,h.q.he.2,cm,high.w5,h.q.hv.2,q9,high.w2,h.q.hi,q0,ut,h.q.hL,wax1,q1,high.eq,bzero,ge8]
     ·linarith only[f2,lm,h.q.he.1,high.eq,ie,j3,q9,h.q.hv.1,cm,q0,ut,h.q.hL,wax1,q1,bzero,ge8]
     ·linarith only[f2,h.q.hv.1,cm,j3,h.q.he.1,q9,high.eq,lm,q0,ut,h.q.hL,wax1,q1,ie,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 q9 with q7|⟨q7,q1⟩|q7
   ·linarith only[t1,high.eq,la,f0,t7,q7,w4,o9,h.so,o8,av,bone,t4,y,y2,bzero,q9]
   ·linarith only[h.so,t7,av,f0,high.eq,la,w4,o8,q9,o9,bone,t1,q1,y,y2,bzero,q7]
   ·rcases h.vCases with q0|⟨q0,j3,f3,f2,f8,y0⟩
    ·rcases h.fix with q4|⟨q4,j6,j8⟩
     ·rcases h.mains60 high with ⟨q8,j2⟩|⟨q8,j2,j4,j1⟩|⟨q8,j2,j4,j1⟩|⟨q8,j2,j4,j1,g7⟩|⟨q8,j2,j4,j1,g7⟩
      ·exfalso;linarith only[q8,q4]
      ·rcases splitGap53 h.q.hp (by decide) (20) with q3|q3
       ·exfalso;linarith only[t0,h.q.hv.2,t7,q3,q9,lm,t1]
       ·rcases step53 r (42) with q5|q5
        ·exfalso;linarith only[high.eq,j2,t7,q3,q5,q9]
        ·rcases step53 e (0) with j5|j5
         ·rcases splitGap53 h.q.hp (by decide) (21) with j7|j7
          ·exfalso;linarith only[q5,j7,j5]
          ·linarith only[j1,high.eq,q9,f0,j7,t5,j5,ie,q4,ut,t4,y,y2,j2,bzero,q7]
         ·rcases step53 k (45) with j7|j7
          ·linarith only[high.eq,q5,f0,h.q.hv.2,j5,j7,q9,j4,o8,q4,ut,t4,y,y2,bzero,q7]
          ·linarith only[j1,high.eq,t7,f0,t5,q9,q0,j7,q5,q4,ut,t4,y,y2,bzero,j4]
      ·rcases step53 i (0) with q3|q3
       ·rcases step53 k (45) with q5|q5
        ·exfalso;linarith only[high.eq,q9,lm,q3,q0,j2,q5,q7]
        ·linarith only[j1,f0,q9,t7,q5,q0,t0,lm,q4,ut,t4,y,y2,t5,bzero,high.eq]
       ·exfalso;linarith only[q3,q0,t0,j2]
      ·linarith only[j1,t1,q9,o9,ie,lm,f0,high.eq,q4,ut,t4,y,y2,j2,bzero,q7]
      ·linarith only[j1,f0,high.eq,q9,lm,t1,ie,j2,o9,q4,ut,t4,y,y2,bzero,q7]
     ·rcases h.cash67 with q8|⟨q8,j2⟩
      ·exfalso;linarith only[q4,q8]
      ·linarith only[j8,f0,bone,ie,high.eq,q0,q9,j2,lm,high.w2,av,t4,y,y2,t5,q7]
    ·rcases h.mains60 high with ⟨q4,j6⟩|⟨q4,j6,j8,j9⟩|⟨q4,j6,j8,j9⟩|⟨q4,j6,j8,j9,f4⟩|⟨q4,j6,j8,j9,f4⟩
     ·exfalso;linarith only[q4,f8]
     ·linarith only[j9,q0,f0,high.w2,high.eq,h.q.hv.2,q9,t0,uv,f8,t4,y,y2,j3,bzero,q7]
     ·exfalso;linarith only[j8,high.w2,q0,t0,t5,j3]
     ·exfalso;linarith only[q0,j6,ie,high.w2,j3]
     ·exfalso;linarith only[ie,j6,q0,high.w2,j3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q9 with q7|⟨q7,q1,j0⟩|q7
   ·linarith only[t1,f0,la,q7,t7,high.eq,w4,o9,h.so,o8,av,bone,t4,y,y2,bzero,q9]
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases h.vCases with q4|⟨q4,j6,j8,j9,f4,g5⟩
     ·rcases h.uCases with q8|⟨q8,j2,j4,j1,g7⟩
      ·linarith only[o8,f0,h.so,t1,q8,high.eq,la,w4,o9,q9,av,q0,q1,y,y2,bzero,q7]
      ·linarith only[f0,t5,j4,high.eq,h.so,o8,q4,q9,w4,um,q0,q1,y,y2,t0,bzero,q7]
     ·linarith only[av,q9,t5,o8,uv,high.eq,high.w2,t0,cm,q4,q0,q1,y,y2,bzero,q7]
    ·linarith only[q0,f0,t1,av,la,high.eq,high.w2,w4,bone,q9,un,o8,q1,y,y2,o9,q7]
   ·linarith only[q7,q9,o8,lm,high.eq,ie,h.pay.floor,cm,high.w2,av,bone,t4,y,y2,t0,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases splitGap53 h.modT (by decide) (0) with q7|q7
   ·linarith only[av,high.eq,t5,high.w2,f0,lm,w4,t0,h.so,o8,q7,t4,y,y2,uv,bzero,q9]
   ·linarith only[av,high.eq,la,q7,high.w2,f0,lm,w4,t5,h.so,o8,bone,un,t4,y,y2,q9]

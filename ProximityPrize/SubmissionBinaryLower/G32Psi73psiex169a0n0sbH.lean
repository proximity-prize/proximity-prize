import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AlignPay73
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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G32Psi73psiex169a0n0sbH:JRulesB72 .e .psi 32 ⟨22144501766269537397369552586941740895875200,22144501766269537397369552586941740895875200,-24986153801525464709729412400998488601631624,6282269413955765984759051393625600983627700,14126559784112055009546490231306035901161900,-20408829198067820994305541624931636884789600,-4081332756991467213841479834970516732893900,0,582041641802247641167673021729470661731800,16836614429353457534870045416131865926470400,380029019203945296734484559946633005785600,-4750362740049316209181056999332912572320000,-7980032770623794334896075335141787739552600,0,827790422041592054439290455752430155542475,0,404355016633877251267050382214373081846600⟩ 11590676375011770776597234729688993112050 240032968625615057768969165956143855522750:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pos;have t7:=h.q.he.1;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w0:=h.q.hv.2;have w1:=h.q.hc;have w3:=h.q.hL;have w4:=h.q.hi;have w6:=h.q.hr;have m0:=h.limit;have m3:=h.b0;have m4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q2,g1,g6⟩|⟨q1,q2⟩|⟨q1,q2⟩|⟨q1,q2⟩|⟨q1,q2⟩
  ·have jetCostZ:=pickZero73_0 (by decide) q1 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨q7,q3,j8,f2⟩|⟨q7,q3,j8,f2,g4⟩
   ·have mixZ:=pickZero73_0 (by decide) q1 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0,g5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q1,ue,t9,erz,w4,w1,ezr,t6,q0,q2,g6,f0,f2,bzero]
     ·linarith only[q1,re,erz,ezr,w1,w4,t6,bone,un,q2,g6,f0,f2,q0]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q1,ue,t9,erz,w4,w1,ezr,t6,q0,q2,g6,g5,f2,bzero]
     ·linarith only[q1,re,erz,ezr,w1,w4,t6,bone,un,q0,q2,g6,g5,f2]
   ·have mixZ:=pickZero73_0 (by decide) q1 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0,g5⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q1,ue,t9,erz,w4,w1,ezr,t6,q0,q2,g6,f0,g4,bzero]
     ·linarith only[q1,re,erz,ezr,w1,w4,t6,bone,un,q0,q2,g6,f0,g4]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·linarith only[q1,ue,t9,erz,w4,w1,ezr,t6,q0,q2,g6,g5,g4,bzero]
     ·linarith only[q1,re,erz,ezr,w1,w4,t6,bone,un,q0,q2,g6,g5,g4]
  ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨q7,q3⟩|⟨q7,q3,j8⟩
   ·have mixZ:=pickZero73_1 (by decide) q1 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q5,q4⟩|⟨q5,q4,j1⟩
    ·rcases h.fix with q0|⟨q0,j6,f3⟩
     ·rcases h.noGPay with q6|⟨q6,j9⟩|q6
      ·rcases h.zeros60 with ⟨j0,j3⟩|⟨j0,j3⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩
       ·exfalso;linarith only[q0,j0]
       ·linarith only[t9,m4,m0,w0,w1,m3,j3,t6,q0,ut,w3,q2,q4,q6,q3,bzero,q1]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f7⟩|q9|q9|q9
        ·exfalso;linarith only[q9,q0]
        ·exfalso;linarith only[q9,j3]
        ·linarith only[j5,ezr,t9,erz,w1,hz.hw,q0,un,w3,q2,q4,q9,q3,bzero,q1]
        ·linarith only[q9,erz,w0,w1,hz.hw,t7,w6,q0,ut,w3,q2,q4,m0,q3,bzero,q1]
        ·linarith only[m0,w0,t9,w1,ezr,erz,f7,q0,w6,w3,q2,q4,t7,q3,bzero,q1]
        ·linarith only[q9,w0,t9,ezr,erz,w1,t7,f1,q0,ut,w3,q2,q4,q3,bzero,q1]
        ·linarith only[q9,t9,ezr,m0,w1,t7,erz,q0,un,w3,q2,q4,w0,q3,bzero,q1]
        ·linarith only[q9,t9,ezr,m0,w1,t7,erz,q0,un,w3,q2,q4,w0,q3,bzero,q1]
       ·rcases h.zero66 with q9|q9|q9|q9
        ·exfalso;linarith only[q9,q0]
        ·exfalso;linarith only[j3,q9]
        ·rcases h.zero67 with q8|q8|q8|⟨q8,f5⟩|q8|q8|q8
         ·exfalso;linarith only[q8,q0]
         ·exfalso;linarith only[j3,q8]
         ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f9⟩|j2|j2|j2
          ·exfalso;linarith only[j2,q0]
          ·exfalso;linarith only[j2,j3]
          ·linarith only[j5,w6,t9,q6,w1,ezr,erz,q0,un,w3,q2,q4,j2,q3,bzero,q1]
          ·linarith only[j2,hz.hw,m0,w6,ut,w1,w0,erz,q0,w3,q2,q4,t7,q3,bzero,q1]
          ·linarith only[m0,f9,w0,t7,w1,ezr,erz,q0,w6,w3,q2,q4,t9,q3,bzero,q1]
          ·linarith only[j2,t7,t9,j5,ezr,w1,erz,q0,un,w3,q2,q4,q3,bzero,q1]
          ·linarith only[j2,ezr,w0,m0,t7,w1,t9,erz,q0,un,w3,q2,q4,q3,bzero,q1]
          ·linarith only[j2,w0,erz,m0,t7,w1,ezr,t9,q0,un,w3,q2,q4,q3,bzero,q1]
         ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f9⟩|j2|j2|j2
          ·exfalso;linarith only[q0,j2]
          ·exfalso;linarith only[j3,j2]
          ·linarith only[j5,erz,t9,w6,w1,ezr,q6,q0,un,w3,q2,q4,j2,q3,bzero,q1]
          ·linarith only[j2,erz,t7,w6,m0,w1,w0,q0,t9,w3,q2,q4,ut,q3,bzero,q1]
          ·linarith only[m0,f9,w0,re,w1,erz,t9,q0,ut,w3,q2,q4,w6,q3,bzero,q1]
          ·linarith only[j2,re,j5,w6,w1,erz,t9,q0,ut,w3,q2,q4,q3,bzero,q1]
          ·linarith only[j2,t9,t7,w0,w6,w1,erz,m0,q0,ut,w3,q2,q4,q3,bzero,q1]
          ·linarith only[j2,t7,m0,w6,w1,erz,t9,q0,ut,w3,q2,q4,w0,q3,bzero,q1]
         ·linarith only[j5,q8,re,w6,w1,erz,t9,q0,ut,w3,q2,q4,q3,bzero,q1]
         ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f9⟩|j2|j2|j2
          ·exfalso;linarith only[j2,q0]
          ·exfalso;linarith only[j2,j3]
          ·linarith only[erz,w6,t9,q6,w1,ezr,j5,q0,un,w3,q2,q4,j2,q3,bzero,q1]
          ·linarith only[w0,t7,m0,t9,w1,erz,j2,q0,ut,w3,q2,q4,w6,q3,bzero,q1]
          ·linarith only[w0,re,t9,f9,erz,w1,m0,q0,ut,w3,q2,q4,w6,q3,bzero,q1]
          ·linarith only[t9,erz,t7,j5,ezr,w1,j2,q0,un,w3,q2,q4,q3,bzero,q1]
          ·linarith only[j2,t7,t9,w6,w1,erz,m0,q0,ut,w3,q2,q4,w0,q3,bzero,q1]
          ·linarith only[j2,t7,m0,w6,w1,erz,t9,q0,ut,w3,q2,q4,w0,q3,bzero,q1]
         ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f9⟩|j2|j2|j2
          ·exfalso;linarith only[j2,q0]
          ·exfalso;linarith only[j3,j2]
          ·linarith only[erz,t9,j5,w6,w1,ezr,q6,q0,un,w3,q2,q4,j2,q3,bzero,q1]
          ·linarith only[w6,t7,m0,t9,w1,w0,j2,q0,ut,w3,q2,q4,erz,q3,bzero,q1]
          ·linarith only[t9,f9,w0,erz,w1,t7,ezr,q0,un,w3,q2,q4,m0,q3,bzero,q1]
          ·linarith only[t7,t9,erz,ezr,w1,j5,j2,q0,un,w3,q2,q4,q3,bzero,q1]
          ·linarith only[j2,t9,m0,w6,w1,erz,t7,q0,ut,w3,q2,q4,w0,q3,bzero,q1]
          ·linarith only[j2,t7,m0,w6,w1,erz,t9,q0,ut,w3,q2,q4,w0,q3,bzero,q1]
        ·linarith only[j5,q9,ez,q6,w1,w0,f1,q0,ut,w3,q2,q4,erz,q3,bzero,q1]
       ·linarith only[j5,re,ez,t9,w1,erz,f1,q0,ut,w3,q2,q4,w6,q3,bzero,q1]
       ·rcases h.zero66 with q9|q9|q9|q9
        ·exfalso;linarith only[q9,q0]
        ·exfalso;linarith only[j3,q9]
        ·rcases h.vCases with q8|⟨q8,f5,y1,y6,o2,o3⟩
         ·rcases h.zero67 with j2|j2|j2|⟨j2,f9⟩|j2|j2|j2
          ·exfalso;linarith only[j2,q0]
          ·exfalso;linarith only[j3,j2]
          ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,g3⟩|j4|j4|j4
           ·exfalso;linarith only[q0,j4]
           ·exfalso;linarith only[j4,j3]
           ·linarith only[j5,erz,re,j4,w1,ezr,q8,q6,q0,w3,q2,q4,w6,q3,bzero,q1]
           ·linarith only[m0,j4,t7,t9,w1,q0,w6,erz,ut,w3,q2,q4,w0,q3,bzero,q1]
           ·linarith only[ezr,w0,m0,t9,w1,erz,g3,q0,t7,w3,q2,q4,w6,q3,bzero,q1]
           ·linarith only[j5,j4,t7,w0,t9,w1,w6,erz,q0,ut,w3,q2,q4,q3,bzero,q1]
           ·linarith only[j4,w0,t7,erz,w1,w6,m0,q0,ut,w3,q2,q4,t9,q3,bzero,q1]
           ·linarith only[j4,w0,t7,m0,erz,w1,w6,q0,ut,w3,q2,q4,t9,q3,bzero,q1]
          ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,g3⟩|j4|j4|j4
           ·exfalso;linarith only[j4,q0]
           ·exfalso;linarith only[j4,j3]
           ·linarith only[j5,j4,q6,erz,t9,w1,ezr,q0,un,w3,q2,q4,w6,q3,bzero,q1]
           ·linarith only[w0,m0,erz,w6,t7,w1,j4,q0,t9,w3,q2,q4,ut,q3,bzero,q1]
           ·linarith only[erz,w0,m0,t7,w1,ezr,g3,q0,t9,w3,q2,q4,w6,q3,bzero,q1]
           ·linarith only[j5,j4,t9,w6,w1,erz,w0,q0,ut,w3,q2,q4,hz.hw,q3,bzero,q1]
           ·linarith only[j4,erz,t7,w6,w1,ezr,w0,q0,t9,w3,q2,q4,m0,q3,bzero,q1]
           ·linarith only[j4,t9,w0,w6,w1,erz,m0,q0,ut,w3,q2,q4,hz.hw,q3,bzero,q1]
          ·linarith only[j5,j2,t9,hz.hw,w1,erz,w0,w6,q0,ut,w3,q2,q4,q3,bzero,q1]
          ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,g3⟩|j4|j4|j4
           ·exfalso;linarith only[j4,q0]
           ·exfalso;linarith only[j3,j4]
           ·linarith only[j5,erz,t9,w6,w1,ezr,q6,q0,un,w3,q2,q4,j4,q3,bzero,q1]
           ·linarith only[m0,w6,t9,w0,erz,w1,j4,q0,ut,w3,q2,q4,t7,q3,bzero,q1]
           ·linarith only[t7,w6,m0,w0,w1,ezr,erz,q0,t9,w3,q2,q4,g3,q3,bzero,q1]
           ·linarith only[j5,t9,hz.hw,w1,ezr,j4,erz,w0,un,w3,q2,q4,q0,q3,bzero,q1]
           ·linarith only[j4,hz.hw,ez,t9,w1,ezr,m0,erz,q0,un,w3,q2,q4,q3,bzero,q1]
           ·linarith only[j4,hz.hw,t9,w1,ezr,m0,erz,q0,un,w3,q2,q4,ez,q3,bzero,q1]
          ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,g3⟩|j4|j4|j4
           ·exfalso;linarith only[q0,j4]
           ·exfalso;linarith only[j4,j3]
           ·linarith only[j5,erz,q0,un,w1,t9,q6,ezr,w6,w3,q2,q4,j4,q3,bzero,q1]
           ·linarith only[m0,w6,q0,t7,w1,t9,erz,j4,w0,w3,q2,q4,ut,q3,bzero,q1]
           ·linarith only[g3,erz,w6,w0,w1,q9,m0,q0,ut,w3,q2,q4,t9,q3,bzero,q1]
           ·linarith only[j5,erz,j4,w6,w1,t9,t7,w0,q0,ut,w3,q2,q4,q3,bzero,q1]
           ·linarith only[j4,w0,erz,t7,w1,t9,m0,w6,q0,ut,w3,q2,q4,q3,bzero,q1]
           ·linarith only[j4,hz.hw,t9,w1,ezr,m0,erz,q0,un,w3,q2,q4,ez,q3,bzero,q1]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
          exfalso;linarith only[vw,t7,q6,q8,vr,f1,w0,q1]
        ·linarith only[j5,ez,w0,q6,w1,f1,q9,erz,q0,ut,w3,q2,q4,q3,bzero,q1]
       ·rcases h.zero66 with q9|q9|q9|q9
        ·exfalso;linarith only[q9,q0]
        ·exfalso;linarith only[j3,q9]
        ·rcases h.vCases with q8|⟨q8,f5,y1,y6,o2,o3⟩
         ·rcases h.zero67 with j2|j2|j2|⟨j2,f9⟩|j2|j2|j2
          ·exfalso;linarith only[j2,q0]
          ·exfalso;linarith only[j3,j2]
          ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,g3⟩|j4|j4|j4
           ·exfalso;linarith only[q0,j4]
           ·exfalso;linarith only[j4,j3]
           ·linarith only[j5,erz,j4,q8,w1,q0,re,q6,ezr,w3,q2,q4,w6,q3,bzero,q1]
           ·linarith only[m0,j4,ut,w1,q0,w6,erz,t9,t7,w3,q2,q4,w0,q3,bzero,q1]
           ·linarith only[g3,t7,m0,w0,w1,w6,erz,ezr,q0,t9,w3,q2,q4,q3,bzero,q1]
           ·linarith only[j5,j4,t7,erz,t9,w1,w6,q0,ut,w3,q2,q4,w0,q3,bzero,q1]
           ·linarith only[m0,j4,re,t7,w1,w0,erz,ezr,q0,w3,q2,q4,t9,q3,bzero,q1]
           ·linarith only[m0,j4,t7,erz,w6,w1,w0,q0,ut,w3,q2,q4,t9,q3,bzero,q1]
          ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,g3⟩|j4|j4|j4
           ·exfalso;linarith only[j4,q0]
           ·exfalso;linarith only[j4,j3]
           ·linarith only[j5,erz,w6,re,w1,ezr,q6,q0,un,w3,q2,q4,j4,q3,bzero,q1]
           ·linarith only[m0,ut,w0,w6,w1,t7,j4,q0,erz,w3,q2,q4,hz.hw,q3,bzero,q1]
           ·linarith only[g3,w6,m0,t7,w1,ezr,w0,q0,t9,w3,q2,q4,erz,q3,bzero,q1]
           ·linarith only[j5,j4,t9,w6,w1,erz,w0,q0,ut,w3,q2,q4,hz.hw,q3,bzero,q1]
           ·linarith only[m0,j4,t9,erz,w1,w0,hz.hw,q0,ut,w3,q2,q4,w6,q3,bzero,q1]
           ·linarith only[m0,j4,w6,t9,w1,erz,w0,q0,ut,w3,q2,q4,hz.hw,q3,bzero,q1]
          ·linarith only[j5,j2,ez,w1,ezr,t9,erz,q0,un,w3,q2,q4,hz.hw,q3,bzero,q1]
          ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,g3⟩|j4|j4|j4
           ·exfalso;linarith only[q0,j4]
           ·exfalso;linarith only[j4,j3]
           ·linarith only[j5,erz,t9,w6,w1,ezr,q6,q0,un,w3,q2,q4,j4,q3,bzero,q1]
           ·linarith only[m0,w6,t9,w0,erz,w1,j4,q0,ut,w3,q2,q4,t7,q3,bzero,q1]
           ·linarith only[g3,t7,w0,m0,w6,w1,ezr,q0,t9,w3,q2,q4,erz,q3,bzero,q1]
           ·linarith only[j5,j4,ez,w1,ezr,t9,erz,q0,un,w3,q2,q4,hz.hw,q3,bzero,q1]
           ·linarith only[m0,j4,ez,w1,ezr,t9,erz,q0,un,w3,q2,q4,hz.hw,q3,bzero,q1]
           ·linarith only[m0,j4,ez,w1,ezr,t9,erz,q0,un,w3,q2,q4,hz.hw,q3,bzero,q1]
          ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,g3⟩|j4|j4|j4
           ·exfalso;linarith only[q0,j4]
           ·exfalso;linarith only[j3,j4]
           ·linarith only[j5,erz,t9,w6,w1,ezr,q6,q0,un,w3,q2,q4,j4,q3,bzero,q1]
           ·linarith only[m0,w6,t9,w0,erz,w1,j4,q0,ut,w3,q2,q4,t7,q3,bzero,q1]
           ·linarith only[erz,w0,t9,g3,w1,w6,m0,q0,ut,w3,q2,q4,q9,q3,bzero,q1]
           ·linarith only[j5,hz.hw,w0,t9,w1,ezr,j4,erz,un,w3,q2,q4,q0,q3,bzero,q1]
           ·linarith only[m0,j4,w6,t7,w1,t9,erz,w0,q0,ut,w3,q2,q4,q3,bzero,q1]
           ·linarith only[m0,j4,ez,w1,ezr,t9,erz,q0,un,w3,q2,q4,hz.hw,q3,bzero,q1]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
          exfalso;linarith only[t7,q6,q8,vr,vw,f1,w0,q1]
        ·linarith only[j5,ez,w0,q6,w1,erz,q9,f1,q0,ut,w3,q2,q4,q3,bzero,q1]
      ·exfalso;linarith only[q0,q6]
      ·rcases h.zeros60 with ⟨j0,j3⟩|⟨j0,j3⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩
       ·exfalso;linarith only[q0,j0]
       ·linarith only[q6,m0,ez,ezr,q0,w1,j3,un,re,w3,q2,q4,w4,q3,bzero,q1]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f7⟩|q9|q9|q9
        ·exfalso;linarith only[q9,q0]
        ·exfalso;linarith only[j3,q9]
        ·linarith only[j5,ezr,t9,erz,w1,hz.hw,q0,un,w3,q2,q4,q9,q3,bzero,q1]
        ·linarith only[q9,erz,w0,w1,hz.hw,t7,w6,q0,ut,w3,q2,q4,m0,q3,bzero,q1]
        ·linarith only[q9,t9,erz,w1,ezr,m0,f7,q0,w6,w3,q2,q4,t7,q3,bzero,q1]
        ·linarith only[q9,w0,t9,ezr,erz,w1,t7,f1,q0,ut,w3,q2,q4,q3,bzero,q1]
        ·linarith only[q9,w0,w6,w1,t7,erz,t9,ezr,q0,w3,q2,q4,m0,q3,bzero,q1]
        ·linarith only[q9,q0,m0,erz,w0,w1,t7,t9,w6,w3,q2,q4,ezr,q3,bzero,q1]
       ·rcases h.zero66 with q9|q9|q9|q9
        ·exfalso;linarith only[q9,q0]
        ·exfalso;linarith only[j3,q9]
        ·rcases h.zero67 with q8|q8|q8|⟨q8,f5⟩|q8|q8|q8
         ·exfalso;linarith only[q8,q0]
         ·exfalso;linarith only[j3,q8]
         ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f9⟩|j2|j2|j2
          ·exfalso;linarith only[j2,q0]
          ·exfalso;linarith only[j2,j3]
          ·linarith only[w6,t7,erz,w1,ezr,q8,q0,t9,w3,q2,q4,j2,q3,bzero,q1]
          ·linarith only[j2,erz,w6,ez,w1,t7,t9,q0,ut,w3,q2,q4,m0,q3,bzero,q1]
          ·linarith only[j2,f9,t7,w1,ezr,m0,erz,q0,w6,w3,q2,q4,t9,q3,bzero,q1]
          ·linarith only[j2,re,t9,j5,w6,w1,erz,q0,ut,w3,q2,q4,q3,bzero,q1]
          ·linarith only[j2,w6,ez,m0,q0,w1,erz,ezr,t7,w3,q2,q4,t9,q3,bzero,q1]
          ·linarith only[j2,ezr,t7,m0,q0,w1,t9,w0,w6,w3,q2,q4,erz,q3,bzero,q1]
         ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f9⟩|j2|j2|j2
          ·exfalso;linarith only[q0,j2]
          ·exfalso;linarith only[j3,j2]
          ·linarith only[f5,t7,w6,w1,ezr,erz,q0,t9,w3,q2,q4,j2,q3,bzero,q1]
          ·linarith only[j2,w0,t9,m0,w6,w1,erz,q0,t7,w3,q2,q4,ut,q3,bzero,q1]
          ·linarith only[m0,f9,erz,ez,w1,t7,w6,t9,q0,w3,q2,q4,ut,q3,bzero,q1]
          ·linarith only[j2,erz,t7,j5,w1,t9,ezr,q0,w3,q2,q4,w6,q3,bzero,q1]
          ·linarith only[j2,w0,t7,w6,w1,ut,m0,t9,q0,w3,q2,q4,erz,q3,bzero,q1]
          ·linarith only[j2,t7,m0,erz,w1,ut,w0,t9,q0,w3,q2,q4,w6,q3,bzero,q1]
         ·linarith only[j5,q8,t7,erz,w1,t9,ezr,q0,w3,q2,q4,w6,q3,bzero,q1]
         ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f9⟩|j2|j2|j2
          ·exfalso;linarith only[j2,q0]
          ·exfalso;linarith only[j2,j3]
          ·linarith only[q8,w6,t7,erz,w1,ezr,j5,q0,t9,w3,q2,q4,j2,q3,bzero,q1]
          ·linarith only[w0,t9,m0,t7,w1,erz,j2,q0,ut,w3,q2,q4,w6,q3,bzero,q1]
          ·linarith only[w6,erz,t7,f9,w1,m0,ez,t9,q0,w3,q2,q4,ut,q3,bzero,q1]
          ·linarith only[t9,j5,erz,w1,w6,j2,re,q0,ut,w3,q2,q4,q3,bzero,q1]
          ·linarith only[j2,erz,t7,w0,w1,ut,m0,t9,q0,w3,q2,q4,w6,q3,bzero,q1]
          ·linarith only[j2,t7,m0,erz,w1,ut,w0,t9,q0,w3,q2,q4,w6,q3,bzero,q1]
         ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f9⟩|j2|j2|j2
          ·exfalso;linarith only[j2,q0]
          ·exfalso;linarith only[j3,j2]
          ·linarith only[q8,t7,j5,w6,w1,ezr,erz,q0,t9,w3,q2,q4,j2,q3,bzero,q1]
          ·linarith only[w6,t7,m0,q0,w1,erz,j2,w0,ut,w3,q2,q4,t9,q3,bzero,q1]
          ·linarith only[t9,t7,erz,un,w1,ez,ezr,f9,q0,w3,q2,q4,m0,q3,bzero,q1]
          ·linarith only[erz,t9,w6,re,w1,j5,j2,q0,ut,w3,q2,q4,q3,bzero,q1]
          ·linarith only[j2,t7,ezr,w1,erz,t9,ez,q0,un,w3,q2,q4,m0,q3,bzero,q1]
          ·linarith only[j2,t7,m0,erz,w1,ut,w0,t9,q0,w3,q2,q4,w6,q3,bzero,q1]
        ·rcases h.zero67 with q8|q8|q8|⟨q8,f5⟩|q8|q8|q8
         ·exfalso;linarith only[q8,q0]
         ·exfalso;linarith only[q8,j3]
         ·linarith only[j5,erz,t7,f1,w4,w1,q9,q8,q0,ut,w3,q2,q4,q3,bzero,q1]
         ·linarith only[f5,q9,t9,w6,w1,t7,ezr,q0,w3,q2,q4,erz,q3,bzero,q1]
         ·linarith only[j5,q8,t9,w6,w1,ezr,erz,q0,t7,w3,q2,q4,q3,bzero,q1]
         ·linarith only[q8,q9,ezr,t9,w1,j5,t7,q0,re,w3,q2,q4,erz,q3,bzero,q1]
         ·linarith only[q8,q9,w4,t9,f1,w1,ut,w6,q0,w3,q2,q4,erz,q3,bzero,q1]
       ·linarith only[j5,re,ez,t9,w1,erz,f1,q0,ut,w3,q2,q4,w6,q3,bzero,q1]
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f7⟩|q9|q9|q9
        ·exfalso;linarith only[q9,q0]
        ·exfalso;linarith only[j3,q9]
        ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f5⟩|q8|q8|q8
         ·exfalso;linarith only[q8,q0]
         ·exfalso;linarith only[j3,q8]
         ·linarith only[hz.hw,ut,t7,w1,q9,w6,q0,erz,w3,q2,q4,q8,q3,bzero,q1]
         ·linarith only[m0,q8,w6,t9,t7,w1,w0,erz,q0,ut,w3,q2,q4,q3,bzero,q1]
         ·linarith only[w0,ezr,erz,w6,w1,t7,f5,q0,m0,w3,q2,q4,t9,q3,bzero,q1]
         ·linarith only[j5,q8,t7,w0,re,w1,t9,ezr,q0,w3,q2,q4,erz,q3,bzero,q1]
         ·linarith only[q8,erz,ez,t7,t9,w1,m0,ezr,q0,w3,q2,q4,re,q3,bzero,q1]
         ·linarith only[q8,erz,ez,m0,q0,w1,t7,ezr,re,w3,q2,q4,t9,q3,bzero,q1]
        ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f5⟩|q8|q8|q8
         ·exfalso;linarith only[q8,q0]
         ·exfalso;linarith only[j3,q8]
         ·linarith only[q8,f7,w6,erz,w1,ezr,q0,t9,w3,q2,q4,t7,q3,bzero,q1]
         ·linarith only[w0,m0,ut,w6,w1,q8,erz,q0,t9,w3,q2,q4,t7,q3,bzero,q1]
         ·linarith only[w0,f5,m0,w6,erz,w1,ezr,q0,t9,w3,q2,q4,t7,q3,bzero,q1]
         ·linarith only[j5,q8,t9,w6,w1,erz,w0,q0,ut,w3,q2,q4,hz.hw,q3,bzero,q1]
         ·linarith only[q8,erz,t7,w6,w1,ezr,w0,q0,t9,w3,q2,q4,m0,q3,bzero,q1]
         ·linarith only[q8,t9,w0,w6,w1,erz,m0,q0,ut,w3,q2,q4,hz.hw,q3,bzero,q1]
        ·linarith only[j5,q9,t9,hz.hw,w1,erz,w0,w6,q0,ut,w3,q2,q4,q3,bzero,q1]
        ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f5⟩|q8|q8|q8
         ·exfalso;linarith only[q8,q0]
         ·exfalso;linarith only[q8,j3]
         ·linarith only[j5,q9,t7,w6,w1,ezr,erz,q0,t9,w3,q2,q4,q8,q3,bzero,q1]
         ·linarith only[m0,w6,ut,erz,w0,w1,q8,t9,q0,w3,q2,q4,t7,q3,bzero,q1]
         ·linarith only[t7,m0,w6,erz,w1,ezr,f5,q0,t9,w3,q2,q4,w0,q3,bzero,q1]
         ·linarith only[j5,hz.hw,t9,w0,w1,erz,q8,w6,q0,ut,w3,q2,q4,q3,bzero,q1]
         ·linarith only[q8,hz.hw,ez,t9,w1,ezr,m0,erz,q0,un,w3,q2,q4,q3,bzero,q1]
         ·linarith only[q8,hz.hw,t9,w1,ezr,m0,erz,q0,un,w3,q2,q4,ez,q3,bzero,q1]
        ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f5⟩|q8|q8|q8
         ·exfalso;linarith only[q0,q8]
         ·exfalso;linarith only[j3,q8]
         ·linarith only[j5,q9,q0,t9,w1,t7,erz,ezr,w6,w3,q2,q4,q8,q3,bzero,q1]
         ·linarith only[m0,w6,q0,t7,w1,t9,w0,q8,erz,w3,q2,q4,ut,q3,bzero,q1]
         ·linarith only[ez,t7,t9,re,m0,w1,ut,f5,q0,w3,q2,q4,erz,q3,bzero,q1]
         ·linarith only[j5,t9,w0,q8,w1,w6,t7,ut,q0,w3,q2,q4,erz,q3,bzero,q1]
         ·linarith only[q8,w0,erz,t7,w1,t9,m0,w6,q0,ut,w3,q2,q4,q3,bzero,q1]
         ·linarith only[q8,hz.hw,t9,w1,ezr,m0,erz,q0,un,w3,q2,q4,ez,q3,bzero,q1]
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f7⟩|q9|q9|q9
        ·exfalso;linarith only[q9,q0]
        ·exfalso;linarith only[j3,q9]
        ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f5⟩|q8|q8|q8
         ·exfalso;linarith only[q8,q0]
         ·exfalso;linarith only[q8,j3]
         ·linarith only[hz.hw,ut,t7,w1,q9,w6,q0,erz,w3,q2,q4,q8,q3,bzero,q1]
         ·linarith only[m0,q8,w6,t9,t7,w1,w0,erz,q0,ut,w3,q2,q4,q3,bzero,q1]
         ·linarith only[w0,f5,w6,w1,t9,t7,ezr,q0,m0,w3,q2,q4,erz,q3,bzero,q1]
         ·linarith only[j5,q8,erz,q0,t9,w1,t7,ez,re,w3,q2,q4,ezr,q3,bzero,q1]
         ·linarith only[m0,q8,ez,t9,w1,erz,t7,ezr,q0,w3,q2,q4,re,q3,bzero,q1]
         ·linarith only[m0,q8,ez,q0,w1,erz,t7,ezr,re,w3,q2,q4,t9,q3,bzero,q1]
        ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f5⟩|q8|q8|q8
         ·exfalso;linarith only[q8,q0]
         ·exfalso;linarith only[j3,q8]
         ·linarith only[f7,w6,t7,w1,ezr,erz,q0,t9,w3,q2,q4,q8,q3,bzero,q1]
         ·linarith only[m0,w0,ut,w6,w1,t7,q8,q0,erz,w3,q2,q4,hz.hw,q3,bzero,q1]
         ·linarith only[f5,m0,w6,t7,w1,ezr,erz,q0,t9,w3,q2,q4,w0,q3,bzero,q1]
         ·linarith only[j5,q8,t9,w6,w1,erz,w0,q0,ut,w3,q2,q4,hz.hw,q3,bzero,q1]
         ·linarith only[m0,q8,t9,erz,w1,w0,hz.hw,q0,ut,w3,q2,q4,w6,q3,bzero,q1]
         ·linarith only[m0,q8,w6,t9,w1,erz,w0,q0,ut,w3,q2,q4,hz.hw,q3,bzero,q1]
        ·linarith only[j5,q9,ez,w1,ezr,t9,erz,q0,un,w3,q2,q4,hz.hw,q3,bzero,q1]
        ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f5⟩|q8|q8|q8
         ·exfalso;linarith only[q0,q8]
         ·exfalso;linarith only[q8,j3]
         ·linarith only[j5,q9,t7,w6,w1,ezr,erz,q0,t9,w3,q2,q4,q8,q3,bzero,q1]
         ·linarith only[m0,w6,ut,erz,w0,w1,q8,t9,q0,w3,q2,q4,t7,q3,bzero,q1]
         ·linarith only[t7,erz,w6,m0,w1,ezr,f5,q0,t9,w3,q2,q4,w0,q3,bzero,q1]
         ·linarith only[j5,q8,ez,w1,ezr,t9,erz,q0,un,w3,q2,q4,hz.hw,q3,bzero,q1]
         ·linarith only[m0,q8,ez,w1,ezr,t9,erz,q0,un,w3,q2,q4,hz.hw,q3,bzero,q1]
         ·linarith only[m0,q8,ez,w1,ezr,t9,erz,q0,un,w3,q2,q4,hz.hw,q3,bzero,q1]
        ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f5⟩|q8|q8|q8
         ·exfalso;linarith only[q0,q8]
         ·exfalso;linarith only[q8,j3]
         ·linarith only[j5,q9,t7,w6,w1,ezr,erz,q0,t9,w3,q2,q4,q8,q3,bzero,q1]
         ·linarith only[m0,w6,w0,erz,q0,w1,q8,t9,ut,w3,q2,q4,t7,q3,bzero,q1]
         ·linarith only[t7,erz,ut,t9,w1,re,m0,f5,q0,w3,q2,q4,ez,q3,bzero,q1]
         ·linarith only[j5,erz,w1,q0,t9,q8,w6,hz.hw,w0,w3,q2,q4,ut,q3,bzero,q1]
         ·linarith only[m0,q8,w0,t7,w1,ezr,t9,erz,q0,un,w3,q2,q4,q3,bzero,q1]
         ·linarith only[m0,q8,ez,w1,ezr,t9,erz,q0,un,w3,q2,q4,hz.hw,q3,bzero,q1]
     ·linarith only[f3,hz.hw,re,az,ez,w1,bone,ezr,t6,erz,t9,w3,q2,q4,q3,q1]
    ·rcases h.fix with q0|⟨q0,j6,f3⟩
     ·rcases h.noGPay with q6|⟨q6,j9⟩|q6
      ·rcases h.zeros60 with ⟨j0,j3⟩|⟨j0,j3⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩
       ·exfalso;linarith only[q0,j0]
       ·linarith only[t9,m4,m0,w0,w1,m3,j3,t6,q0,ut,w3,q2,j1,q6,q3,bzero,q1]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f7⟩|q9|q9|q9
        ·exfalso;linarith only[q9,q0]
        ·exfalso;linarith only[q9,j3]
        ·linarith only[ezr,t9,erz,w1,hz.hw,q0,un,j5,w3,q2,j1,q9,q3,bzero,q1]
        ·linarith only[erz,w0,w1,hz.hw,t7,w6,q0,ut,q9,w3,q2,j1,m0,q3,bzero,q1]
        ·linarith only[w0,t9,w1,ezr,erz,f7,q0,w6,m0,w3,q2,j1,t7,q3,bzero,q1]
        ·linarith only[w0,t9,ezr,erz,w1,t7,f1,q0,ut,q9,w3,q2,j1,q3,bzero,q1]
        ·linarith only[t9,ezr,m0,w1,t7,erz,q0,un,q9,w3,q2,j1,w0,q3,bzero,q1]
        ·linarith only[t9,ezr,m0,w1,t7,erz,q0,un,q9,w3,q2,j1,w0,q3,bzero,q1]
       ·rcases h.zero66 with q9|q9|q9|q9
        ·exfalso;linarith only[q9,q0]
        ·exfalso;linarith only[j3,q9]
        ·rcases h.zero67 with q8|q8|q8|⟨q8,f5⟩|q8|q8|q8
         ·exfalso;linarith only[q8,q0]
         ·exfalso;linarith only[j3,q8]
         ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f9⟩|j2|j2|j2
          ·exfalso;linarith only[j2,q0]
          ·exfalso;linarith only[j2,j3]
          ·linarith only[w6,t9,q6,w1,ezr,erz,q0,un,j5,w3,q2,j1,j2,q3,bzero,q1]
          ·linarith only[hz.hw,m0,w6,ut,w1,w0,erz,q0,j2,w3,q2,j1,t7,q3,bzero,q1]
          ·linarith only[f9,w0,t7,w1,ezr,erz,q0,w6,m0,w3,q2,j1,t9,q3,bzero,q1]
          ·linarith only[t7,t9,j5,ezr,w1,erz,q0,un,j2,w3,q2,j1,q3,bzero,q1]
          ·linarith only[ezr,w0,m0,t7,w1,t9,erz,q0,un,j2,w3,q2,j1,q3,bzero,q1]
          ·linarith only[w0,erz,m0,t7,w1,ezr,t9,q0,un,j2,w3,q2,j1,q3,bzero,q1]
         ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f9⟩|j2|j2|j2
          ·exfalso;linarith only[q0,j2]
          ·exfalso;linarith only[j3,j2]
          ·linarith only[erz,t9,w6,w1,ezr,q6,q0,un,j5,w3,q2,j1,j2,q3,bzero,q1]
          ·linarith only[erz,t7,w6,m0,w1,w0,q0,t9,j2,w3,q2,j1,ut,q3,bzero,q1]
          ·linarith only[f9,w0,re,w1,erz,t9,q0,ut,m0,w3,q2,j1,w6,q3,bzero,q1]
          ·linarith only[re,j5,w6,w1,erz,t9,q0,ut,j2,w3,q2,j1,q3,bzero,q1]
          ·linarith only[t9,t7,w0,w6,w1,erz,m0,q0,ut,j2,w3,q2,j1,q3,bzero,q1]
          ·linarith only[t7,m0,w6,w1,erz,t9,q0,ut,j2,w3,q2,j1,w0,q3,bzero,q1]
         ·linarith only[q8,re,w6,w1,erz,t9,q0,ut,j5,w3,q2,j1,q3,bzero,q1]
         ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f9⟩|j2|j2|j2
          ·exfalso;linarith only[j2,q0]
          ·exfalso;linarith only[j2,j3]
          ·linarith only[w6,t9,q6,w1,ezr,j5,q0,un,erz,w3,q2,j1,j2,q3,bzero,q1]
          ·linarith only[t7,m0,t9,w1,erz,j2,q0,ut,w0,w3,q2,j1,w6,q3,bzero,q1]
          ·linarith only[re,t9,f9,erz,w1,m0,q0,ut,w0,w3,q2,j1,w6,q3,bzero,q1]
          ·linarith only[erz,t7,j5,ezr,w1,j2,q0,un,t9,w3,q2,j1,q3,bzero,q1]
          ·linarith only[t7,t9,w6,w1,erz,m0,q0,ut,j2,w3,q2,j1,w0,q3,bzero,q1]
          ·linarith only[t7,m0,w6,w1,erz,t9,q0,ut,j2,w3,q2,j1,w0,q3,bzero,q1]
         ·linarith only[t7,m0,w0,w1,erz,t9,q0,ut,q8,w3,q2,j1,w6,q3,bzero,q1]
        ·linarith only[q9,ez,q6,w1,w0,f1,q0,ut,j5,w3,q2,j1,erz,q3,bzero,q1]
       ·linarith only[re,ez,t9,w1,erz,f1,q0,ut,j5,w3,q2,j1,w6,q3,bzero,q1]
       ·rcases h.zero66 with q9|q9|q9|q9
        ·exfalso;linarith only[q9,q0]
        ·exfalso;linarith only[j3,q9]
        ·rcases h.vCases with q8|⟨q8,f5,y1,y6,o2,o3⟩
         ·rcases h.zero67 with j2|j2|j2|⟨j2,f9⟩|j2|j2|j2
          ·exfalso;linarith only[j2,q0]
          ·exfalso;linarith only[j3,j2]
          ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,g3⟩|j4|j4|j4
           ·exfalso;linarith only[q0,j4]
           ·exfalso;linarith only[j4,j3]
           ·linarith only[erz,re,j4,w1,ezr,q8,q6,q0,j5,w3,q2,j1,w6,q3,bzero,q1]
           ·linarith only[j4,t7,t9,w1,q0,w6,erz,ut,m0,w3,q2,j1,w0,q3,bzero,q1]
           ·linarith only[ezr,w0,m0,t9,w1,erz,g3,q0,t7,w3,q2,j1,w6,q3,bzero,q1]
           ·linarith only[j4,t7,w0,t9,w1,w6,erz,q0,ut,j5,w3,q2,j1,q3,bzero,q1]
           ·linarith only[w0,t7,erz,w1,w6,m0,q0,ut,j4,w3,q2,j1,t9,q3,bzero,q1]
           ·linarith only[w0,t7,m0,erz,w1,w6,q0,ut,j4,w3,q2,j1,t9,q3,bzero,q1]
          ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,g3⟩|j4|j4|j4
           ·exfalso;linarith only[j4,q0]
           ·exfalso;linarith only[j4,j3]
           ·linarith only[j4,q6,erz,t9,w1,ezr,q0,un,j5,w3,q2,j1,w6,q3,bzero,q1]
           ·linarith only[m0,erz,w6,t7,w1,j4,q0,t9,w0,w3,q2,j1,ut,q3,bzero,q1]
           ·linarith only[erz,w0,m0,t7,w1,ezr,g3,q0,t9,w3,q2,j1,w6,q3,bzero,q1]
           ·linarith only[j4,t9,w6,w1,erz,w0,q0,ut,j5,w3,q2,j1,hz.hw,q3,bzero,q1]
           ·linarith only[erz,t7,w6,w1,ezr,w0,q0,t9,j4,w3,q2,j1,m0,q3,bzero,q1]
           ·linarith only[t9,w0,w6,w1,erz,m0,q0,ut,j4,w3,q2,j1,hz.hw,q3,bzero,q1]
          ·linarith only[j2,t9,hz.hw,w1,erz,w0,w6,q0,ut,j5,w3,q2,j1,q3,bzero,q1]
          ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,g3⟩|j4|j4|j4
           ·exfalso;linarith only[j4,q0]
           ·exfalso;linarith only[j3,j4]
           ·linarith only[erz,t9,w6,w1,ezr,q6,q0,un,j5,w3,q2,j1,j4,q3,bzero,q1]
           ·linarith only[w6,t9,w0,erz,w1,j4,q0,ut,m0,w3,q2,j1,t7,q3,bzero,q1]
           ·linarith only[t7,w6,m0,w0,w1,ezr,erz,q0,t9,w3,q2,j1,g3,q3,bzero,q1]
           ·linarith only[t9,hz.hw,w1,ezr,j4,erz,w0,un,j5,w3,q2,j1,q0,q3,bzero,q1]
           ·linarith only[hz.hw,ez,t9,w1,ezr,m0,erz,q0,un,j4,w3,q2,j1,q3,bzero,q1]
           ·linarith only[hz.hw,t9,w1,ezr,m0,erz,q0,un,j4,w3,q2,j1,ez,q3,bzero,q1]
          ·linarith only[j2,q0,ez,w1,t9,erz,ezr,hz.hw,m0,w3,q2,j1,un,q3,bzero,q1]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
          exfalso;linarith only[vw,t7,q6,q8,vr,f1,w0,q1]
        ·linarith only[ez,w0,q6,w1,f1,q9,erz,q0,ut,j5,w3,q2,j1,q3,bzero,q1]
       ·rcases h.zero66 with q9|q9|q9|q9
        ·exfalso;linarith only[q9,q0]
        ·exfalso;linarith only[j3,q9]
        ·rcases h.vCases with q8|⟨q8,f5,y1,y6,o2,o3⟩
         ·rcases h.zero67 with j2|j2|j2|⟨j2,f9⟩|j2|j2|j2
          ·exfalso;linarith only[j2,q0]
          ·exfalso;linarith only[j3,j2]
          ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,g3⟩|j4|j4|j4
           ·exfalso;linarith only[q0,j4]
           ·exfalso;linarith only[j4,j3]
           ·linarith only[erz,j4,q8,w1,q0,re,q6,ezr,j5,w3,q2,j1,w6,q3,bzero,q1]
           ·linarith only[j4,ut,w1,q0,w6,erz,t9,t7,m0,w3,q2,j1,w0,q3,bzero,q1]
           ·linarith only[t7,m0,w0,w1,w6,erz,ezr,q0,t9,g3,w3,q2,j1,q3,bzero,q1]
           ·linarith only[j4,t7,erz,t9,w1,w6,q0,ut,j5,w3,q2,j1,w0,q3,bzero,q1]
           ·linarith only[j4,re,t7,w1,w0,erz,ezr,q0,m0,w3,q2,j1,t9,q3,bzero,q1]
           ·linarith only[j4,t7,erz,w6,w1,w0,q0,ut,m0,w3,q2,j1,t9,q3,bzero,q1]
          ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,g3⟩|j4|j4|j4
           ·exfalso;linarith only[j4,q0]
           ·exfalso;linarith only[j4,j3]
           ·linarith only[erz,w6,re,w1,ezr,q6,q0,un,j5,w3,q2,j1,j4,q3,bzero,q1]
           ·linarith only[ut,w0,w6,w1,t7,j4,q0,erz,m0,w3,q2,j1,hz.hw,q3,bzero,q1]
           ·linarith only[w6,m0,t7,w1,ezr,w0,q0,t9,g3,w3,q2,j1,erz,q3,bzero,q1]
           ·linarith only[j4,t9,w6,w1,erz,w0,q0,ut,j5,w3,q2,j1,hz.hw,q3,bzero,q1]
           ·linarith only[j4,t9,erz,w1,w0,hz.hw,q0,ut,m0,w3,q2,j1,w6,q3,bzero,q1]
           ·linarith only[j4,w6,t9,w1,erz,w0,q0,ut,m0,w3,q2,j1,hz.hw,q3,bzero,q1]
          ·linarith only[j2,ez,w1,ezr,t9,erz,q0,un,j5,w3,q2,j1,hz.hw,q3,bzero,q1]
          ·rcases h.zero67plus with j4|j4|j4|j4|⟨j4,g3⟩|j4|j4|j4
           ·exfalso;linarith only[q0,j4]
           ·exfalso;linarith only[j4,j3]
           ·linarith only[erz,t9,w6,w1,ezr,q6,q0,un,j5,w3,q2,j1,j4,q3,bzero,q1]
           ·linarith only[w6,t9,w0,erz,w1,j4,q0,ut,m0,w3,q2,j1,t7,q3,bzero,q1]
           ·linarith only[t7,w0,m0,w6,w1,ezr,q0,t9,g3,w3,q2,j1,erz,q3,bzero,q1]
           ·linarith only[j4,ez,w1,ezr,t9,erz,q0,un,j5,w3,q2,j1,hz.hw,q3,bzero,q1]
           ·linarith only[j4,ez,w1,ezr,t9,erz,q0,un,m0,w3,q2,j1,hz.hw,q3,bzero,q1]
           ·linarith only[j4,ez,w1,ezr,t9,erz,q0,un,m0,w3,q2,j1,hz.hw,q3,bzero,q1]
          ·linarith only[j2,ez,w1,ezr,t9,erz,q0,un,m0,w3,q2,j1,hz.hw,q3,bzero,q1]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
          exfalso;linarith only[t7,q6,q8,vr,vw,f1,w0,q1]
        ·linarith only[ez,w0,q6,w1,erz,q9,f1,q0,ut,j5,w3,q2,j1,q3,bzero,q1]
      ·exfalso;linarith only[q0,q6]
      ·rcases h.zeros60 with ⟨j0,j3⟩|⟨j0,j3⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩
       ·exfalso;linarith only[q0,j0]
       ·linarith only[m0,ez,ezr,q0,w1,j3,un,re,q6,w3,q2,j1,w4,q3,bzero,q1]
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f7⟩|q9|q9|q9
        ·exfalso;linarith only[q9,q0]
        ·exfalso;linarith only[j3,q9]
        ·linarith only[ezr,t9,erz,w1,hz.hw,q0,un,j5,w3,q2,j1,q9,q3,bzero,q1]
        ·linarith only[erz,w0,w1,hz.hw,t7,w6,q0,ut,q9,w3,q2,j1,m0,q3,bzero,q1]
        ·linarith only[t9,erz,w1,ezr,m0,f7,q0,w6,q9,w3,q2,j1,t7,q3,bzero,q1]
        ·linarith only[w0,t9,ezr,erz,w1,t7,f1,q0,ut,q9,w3,q2,j1,q3,bzero,q1]
        ·linarith only[w0,w6,w1,t7,erz,t9,ezr,q0,q9,w3,q2,j1,m0,q3,bzero,q1]
        ·linarith only[q0,m0,erz,w0,w1,t7,t9,w6,q9,w3,q2,j1,ezr,q3,bzero,q1]
       ·rcases h.zero66 with q9|q9|q9|q9
        ·exfalso;linarith only[q9,q0]
        ·exfalso;linarith only[q9,j3]
        ·rcases h.zero67 with q8|q8|q8|⟨q8,f5⟩|q8|q8|q8
         ·exfalso;linarith only[q8,q0]
         ·exfalso;linarith only[j3,q8]
         ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f9⟩|j2|j2|j2
          ·exfalso;linarith only[j2,q0]
          ·exfalso;linarith only[j2,j3]
          ·linarith only[w6,t7,erz,w1,ezr,q8,q0,t9,w3,q2,j1,j2,q3,bzero,q1]
          ·linarith only[erz,w6,ez,w1,t7,t9,q0,ut,j2,w3,q2,j1,m0,q3,bzero,q1]
          ·linarith only[f9,t7,w1,ezr,m0,erz,q0,w6,j2,w3,q2,j1,t9,q3,bzero,q1]
          ·linarith only[re,t9,j5,w6,w1,erz,q0,ut,j2,w3,q2,j1,q3,bzero,q1]
          ·linarith only[w6,ez,m0,q0,w1,erz,ezr,t7,j2,w3,q2,j1,t9,q3,bzero,q1]
          ·linarith only[ezr,t7,m0,q0,w1,t9,w0,w6,j2,w3,q2,j1,erz,q3,bzero,q1]
         ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f9⟩|j2|j2|j2
          ·exfalso;linarith only[q0,j2]
          ·exfalso;linarith only[j3,j2]
          ·linarith only[f5,t7,w6,w1,ezr,erz,q0,t9,w3,q2,j1,j2,q3,bzero,q1]
          ·linarith only[w0,t9,m0,w6,w1,erz,q0,t7,j2,w3,q2,j1,ut,q3,bzero,q1]
          ·linarith only[f9,erz,ez,w1,t7,w6,t9,q0,m0,w3,q2,j1,ut,q3,bzero,q1]
          ·linarith only[erz,t7,j5,w1,t9,ezr,q0,j2,w3,q2,j1,w6,q3,bzero,q1]
          ·linarith only[w0,t7,w6,w1,ut,m0,t9,q0,j2,w3,q2,j1,erz,q3,bzero,q1]
          ·linarith only[t7,m0,erz,w1,ut,w0,t9,q0,j2,w3,q2,j1,w6,q3,bzero,q1]
         ·linarith only[q8,t7,erz,w1,t9,ezr,q0,j5,w3,q2,j1,w6,q3,bzero,q1]
         ·rcases h.zero67plus with j2|j2|j2|j2|⟨j2,f9⟩|j2|j2|j2
          ·exfalso;linarith only[j2,q0]
          ·exfalso;linarith only[j2,j3]
          ·linarith only[w6,t7,erz,w1,ezr,j5,q0,t9,q8,w3,q2,j1,j2,q3,bzero,q1]
          ·linarith only[t9,m0,t7,w1,erz,j2,q0,ut,w0,w3,q2,j1,w6,q3,bzero,q1]
          ·linarith only[erz,t7,f9,w1,m0,ez,t9,q0,w6,w3,q2,j1,ut,q3,bzero,q1]
          ·linarith only[t9,j5,erz,w1,w6,j2,re,q0,ut,w3,q2,j1,q3,bzero,q1]
          ·linarith only[erz,t7,w0,w1,ut,m0,t9,q0,j2,w3,q2,j1,w6,q3,bzero,q1]
          ·linarith only[t7,m0,erz,w1,ut,w0,t9,q0,j2,w3,q2,j1,w6,q3,bzero,q1]
         ·linarith only[t7,m0,erz,w1,ut,w0,t9,q0,q8,w3,q2,j1,w6,q3,bzero,q1]
        ·linarith only[q9,ez,erz,w1,w4,q0,t8,re,j5,w3,q2,j1,ezr,q3,bzero,q1]
       ·linarith only[re,ez,t9,w1,erz,f1,q0,ut,j5,w3,q2,j1,w6,q3,bzero,q1]
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f7⟩|q9|q9|q9
        ·exfalso;linarith only[q9,q0]
        ·exfalso;linarith only[j3,q9]
        ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f5⟩|q8|q8|q8
         ·exfalso;linarith only[q8,q0]
         ·exfalso;linarith only[j3,q8]
         ·linarith only[hz.hw,ut,t7,w1,q9,w6,q0,erz,w3,q2,j1,q8,q3,bzero,q1]
         ·linarith only[q8,w6,t9,t7,w1,w0,erz,q0,ut,m0,w3,q2,j1,q3,bzero,q1]
         ·linarith only[ezr,erz,w6,w1,t7,f5,q0,m0,w0,w3,q2,j1,t9,q3,bzero,q1]
         ·linarith only[q8,t7,w0,re,w1,t9,ezr,q0,j5,w3,q2,j1,erz,q3,bzero,q1]
         ·linarith only[erz,ez,t7,t9,w1,m0,ezr,q0,q8,w3,q2,j1,re,q3,bzero,q1]
         ·linarith only[erz,ez,m0,q0,w1,t7,ezr,re,q8,w3,q2,j1,t9,q3,bzero,q1]
        ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f5⟩|q8|q8|q8
         ·exfalso;linarith only[q8,q0]
         ·exfalso;linarith only[j3,q8]
         ·linarith only[f7,w6,erz,w1,ezr,q0,t9,q8,w3,q2,j1,t7,q3,bzero,q1]
         ·linarith only[m0,ut,w6,w1,q8,erz,q0,t9,w0,w3,q2,j1,t7,q3,bzero,q1]
         ·linarith only[f5,m0,w6,erz,w1,ezr,q0,t9,w0,w3,q2,j1,t7,q3,bzero,q1]
         ·linarith only[q8,t9,w6,w1,erz,w0,q0,ut,j5,w3,q2,j1,hz.hw,q3,bzero,q1]
         ·linarith only[erz,t7,w6,w1,ezr,w0,q0,t9,q8,w3,q2,j1,m0,q3,bzero,q1]
         ·linarith only[t9,w0,w6,w1,erz,m0,q0,ut,q8,w3,q2,j1,hz.hw,q3,bzero,q1]
        ·linarith only[q9,t9,hz.hw,w1,erz,w0,w6,q0,ut,j5,w3,q2,j1,q3,bzero,q1]
        ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f5⟩|q8|q8|q8
         ·exfalso;linarith only[q8,q0]
         ·exfalso;linarith only[q8,j3]
         ·linarith only[q9,t7,w6,w1,ezr,erz,q0,t9,j5,w3,q2,j1,q8,q3,bzero,q1]
         ·linarith only[w6,ut,erz,w0,w1,q8,t9,q0,m0,w3,q2,j1,t7,q3,bzero,q1]
         ·linarith only[t7,m0,w6,erz,w1,ezr,f5,q0,t9,w3,q2,j1,w0,q3,bzero,q1]
         ·linarith only[hz.hw,t9,w0,w1,erz,q8,w6,q0,ut,j5,w3,q2,j1,q3,bzero,q1]
         ·linarith only[hz.hw,ez,t9,w1,ezr,m0,erz,q0,un,q8,w3,q2,j1,q3,bzero,q1]
         ·linarith only[hz.hw,t9,w1,ezr,m0,erz,q0,un,q8,w3,q2,j1,ez,q3,bzero,q1]
        ·linarith only[q9,q0,ez,w1,t9,erz,ezr,hz.hw,m0,w3,q2,j1,un,q3,bzero,q1]
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f7⟩|q9|q9|q9
        ·exfalso;linarith only[q9,q0]
        ·exfalso;linarith only[q9,j3]
        ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f5⟩|q8|q8|q8
         ·exfalso;linarith only[q8,q0]
         ·exfalso;linarith only[q8,j3]
         ·linarith only[hz.hw,ut,t7,w1,q9,w6,q0,erz,w3,q2,j1,q8,q3,bzero,q1]
         ·linarith only[q8,w6,t9,t7,w1,w0,erz,q0,ut,m0,w3,q2,j1,q3,bzero,q1]
         ·linarith only[f5,w6,w1,t9,t7,ezr,q0,m0,w0,w3,q2,j1,erz,q3,bzero,q1]
         ·linarith only[q8,erz,q0,t9,w1,t7,ez,re,j5,w3,q2,j1,ezr,q3,bzero,q1]
         ·linarith only[q8,ez,t9,w1,erz,t7,ezr,q0,m0,w3,q2,j1,re,q3,bzero,q1]
         ·linarith only[q8,ez,q0,w1,erz,t7,ezr,re,m0,w3,q2,j1,t9,q3,bzero,q1]
        ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f5⟩|q8|q8|q8
         ·exfalso;linarith only[q8,q0]
         ·exfalso;linarith only[j3,q8]
         ·linarith only[f7,w6,t7,w1,ezr,erz,q0,t9,w3,q2,j1,q8,q3,bzero,q1]
         ·linarith only[w0,ut,w6,w1,t7,q8,q0,erz,m0,w3,q2,j1,hz.hw,q3,bzero,q1]
         ·linarith only[f5,m0,w6,t7,w1,ezr,erz,q0,t9,w3,q2,j1,w0,q3,bzero,q1]
         ·linarith only[q8,t9,w6,w1,erz,w0,q0,ut,j5,w3,q2,j1,hz.hw,q3,bzero,q1]
         ·linarith only[q8,t9,erz,w1,w0,hz.hw,q0,ut,m0,w3,q2,j1,w6,q3,bzero,q1]
         ·linarith only[q8,w6,t9,w1,erz,w0,q0,ut,m0,w3,q2,j1,hz.hw,q3,bzero,q1]
        ·linarith only[q9,ez,w1,ezr,t9,erz,q0,un,j5,w3,q2,j1,hz.hw,q3,bzero,q1]
        ·rcases h.zero67plus with q8|q8|q8|q8|⟨q8,f5⟩|q8|q8|q8
         ·exfalso;linarith only[q0,q8]
         ·exfalso;linarith only[q8,j3]
         ·linarith only[q9,t7,w6,w1,ezr,erz,q0,t9,j5,w3,q2,j1,q8,q3,bzero,q1]
         ·linarith only[w6,ut,erz,w0,w1,q8,t9,q0,m0,w3,q2,j1,t7,q3,bzero,q1]
         ·linarith only[t7,erz,w6,m0,w1,ezr,f5,q0,t9,w3,q2,j1,w0,q3,bzero,q1]
         ·linarith only[q8,ez,w1,ezr,t9,erz,q0,un,j5,w3,q2,j1,hz.hw,q3,bzero,q1]
         ·linarith only[q8,ez,w1,ezr,t9,erz,q0,un,m0,w3,q2,j1,hz.hw,q3,bzero,q1]
         ·linarith only[q8,ez,w1,ezr,t9,erz,q0,un,m0,w3,q2,j1,hz.hw,q3,bzero,q1]
        ·linarith only[q9,ez,w1,ezr,t9,erz,q0,un,m0,w3,q2,j1,hz.hw,q3,bzero,q1]
     ·linarith only[hz.hw,re,az,ez,w1,bone,ezr,t6,erz,t9,f3,w3,q2,j1,q3,q1]
   ·have mixZ:=pickZero73_1 (by decide) q1 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q5,q4⟩|⟨q5,q4,j1⟩
    ·rcases h.fix with q0|⟨q0,j6,f3⟩
     ·rcases h.noGPay with q6|⟨q6,j9⟩|q6
      ·rcases h.zeros60 with ⟨j0,j3⟩|⟨j0,j3⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩
       ·exfalso;linarith only[q0,j0]
       ·linarith only[t9,m4,m0,w0,w1,m3,j3,t6,q0,ut,w3,q2,q4,q6,j8,bzero,q1]
       ·linarith only[erz,t9,w0,w1,hz.hw,w6,q0,ut,j5,w3,q2,q4,m0,j8,bzero,q1]
       ·linarith only[q6,t9,w1,ezr,erz,ez,q0,un,j5,w3,q2,q4,m0,j8,bzero,q1]
       ·linarith only[re,ez,t9,w1,erz,f1,q0,ut,j5,w3,q2,q4,w6,j8,bzero,q1]
       ·linarith only[m0,ez,q6,w1,ezr,q0,erz,t9,un,j5,w3,q2,q4,j8,bzero,q1]
       ·linarith only[ez,m0,t9,w1,ezr,q6,erz,q0,j5,w3,q2,q4,un,j8,bzero,q1]
      ·exfalso;linarith only[q0,q6]
      ·rcases h.zeros60 with ⟨j0,j3⟩|⟨j0,j3⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩
       ·exfalso;linarith only[q0,j0]
       ·linarith only[m0,ez,ezr,q0,w1,j3,un,re,q6,w3,q2,q4,w4,j8,bzero,q1]
       ·linarith only[erz,t9,w0,w1,hz.hw,w6,q0,ut,j5,w3,q2,q4,m0,j8,bzero,q1]
       ·linarith only[t8,t9,erz,w1,w4,q0,ezr,un,j5,w3,q2,q4,m0,j8,bzero,q1]
       ·linarith only[re,ez,t9,w1,erz,f1,q0,ut,j5,w3,q2,q4,w6,j8,bzero,q1]
       ·rcases h.zero67 with q9|q9|q9|⟨q9,f7⟩|q9|q9|q9
        ·exfalso;linarith only[q9,q0]
        ·exfalso;linarith only[j3,q9]
        ·linarith only[t9,w0,t7,w1,w6,q9,erz,q0,ut,m0,w3,q2,q4,j8,bzero,q1]
        ·linarith only[f7,m0,w6,erz,w1,ezr,q0,t9,w0,w3,q2,q4,t7,j8,bzero,q1]
        ·linarith only[q9,t9,hz.hw,w1,erz,w0,w6,q0,ut,j5,w3,q2,q4,j8,bzero,q1]
        ·linarith only[q9,ez,hz.hw,w1,ezr,t9,erz,q0,un,m0,w3,q2,q4,j8,bzero,q1]
        ·linarith only[q9,q0,ez,w1,t9,erz,ezr,hz.hw,m0,w3,q2,q4,un,j8,bzero,q1]
       ·linarith only[q6,ez,t9,w1,ezr,erz,q0,un,j5,w3,q2,q4,m0,j8,bzero,q1]
     ·linarith only[hz.hw,re,az,ez,w1,bone,ezr,t6,erz,t9,f3,w3,q2,q4,j8,q1]
    ·rcases h.fix with q0|⟨q0,j6,f3⟩
     ·rcases h.noGPay with q6|⟨q6,j9⟩|q6
      ·rcases h.zeros60 with ⟨j0,j3⟩|⟨j0,j3⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩
       ·exfalso;linarith only[q0,j0]
       ·linarith only[t9,m4,m0,w0,w1,m3,j3,t6,q0,ut,w3,q2,j1,q6,j8,bzero,q1]
       ·linarith only[erz,t9,w0,w1,hz.hw,w6,q0,ut,j5,w3,q2,j1,m0,j8,bzero,q1]
       ·linarith only[q6,t9,w1,ezr,erz,ez,q0,un,j5,w3,q2,j1,m0,j8,bzero,q1]
       ·linarith only[re,ez,t9,w1,erz,f1,q0,ut,j5,w3,q2,j1,w6,j8,bzero,q1]
       ·linarith only[m0,ez,q6,w1,ezr,q0,erz,t9,un,j5,w3,q2,j1,j8,bzero,q1]
       ·linarith only[ez,m0,t9,w1,ezr,q6,erz,q0,j5,w3,q2,j1,un,j8,bzero,q1]
      ·exfalso;linarith only[q0,q6]
      ·rcases h.zeros60 with ⟨j0,j3⟩|⟨j0,j3⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩
       ·exfalso;linarith only[q0,j0]
       ·linarith only[m0,ez,ezr,q0,w1,j3,un,re,q6,w3,q2,j1,w4,j8,bzero,q1]
       ·linarith only[erz,t9,w0,w1,hz.hw,w6,q0,ut,j5,w3,q2,j1,m0,j8,bzero,q1]
       ·linarith only[t8,t9,erz,w1,w4,q0,ezr,un,j5,w3,q2,j1,m0,j8,bzero,q1]
       ·linarith only[re,ez,t9,w1,erz,f1,q0,ut,j5,w3,q2,j1,w6,j8,bzero,q1]
       ·linarith only[q6,ez,t9,w1,ezr,erz,q0,un,j5,w3,q2,j1,m0,j8,bzero,q1]
       ·linarith only[q6,ez,t9,w1,ezr,erz,q0,un,j5,w3,q2,j1,m0,j8,bzero,q1]
     ·linarith only[hz.hw,re,az,ez,w1,bone,ezr,t6,erz,t9,f3,w3,q2,j1,j8,q1]
  ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨q7,q3⟩
   ·have mixZ:=pickZero73_2 (by decide) q1 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q5,q4⟩
    ·rcases h.noGPay with q0|⟨q0,j6⟩|q0
     ·linarith only[t9,ez,az,hz.hw,w1,q0,w0,t6,um,bone,w3,q2,q4,q3,bzero,q1]
     ·linarith only[j6,hz.hw,ez,az,w6,w1,erz,t9,bone,ezr,w3,q2,q4,q3,h.pay.floor,q1]
     ·rcases h.fix with q6|⟨q6,j9,f4⟩
      ·rcases h.zeros60 with ⟨j0,j3⟩|⟨j0,j3⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩
       ·exfalso;linarith only[j0,q6]
       ·linarith only[q0,m0,ez,ezr,q6,w1,j3,un,re,w3,q2,q4,w4,q3,bzero,q1]
       ·linarith only[j5,erz,t9,w0,w1,hz.hw,m0,q6,ut,w3,q2,q4,w6,q3,bzero,q1]
       ·linarith only[j5,ezr,ez,erz,w1,w4,q6,t8,re,w3,q2,q4,m0,q3,bzero,q1]
       ·linarith only[j5,re,ez,w6,erz,w1,f1,t9,q6,ut,w3,q2,q4,q3,bzero,q1]
       ·linarith only[j5,q0,ez,t8,w1,ezr,w4,q6,un,w3,q2,q4,m0,q3,bzero,q1]
       ·linarith only[j5,erz,ez,w4,w1,ezr,q6,un,t8,w3,q2,q4,m0,q3,bzero,q1]
      ·linarith only[f4,hz.hw,ez,az,w6,w1,erz,t9,bone,w3,q2,q4,ezr,q3,q0,q1]
  ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨q7,q3⟩
   ·have mixZ:=pickZero73_3 (by decide) q1 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q5,q4⟩
    ·rcases h.noGPay with q0|⟨q0,j6⟩|q0
     ·exfalso;linarith only[az,t7,q0,hz.hw,m3,t9,w0,m4,q1]
     ·linarith only[j6,hz.hw,ez,az,w6,w1,erz,t9,bone,ezr,w3,q2,q4,q3,h.pay.floor,q1]
     ·linarith only[q0,w6,ez,az,hz.hw,w1,erz,t9,bone,w3,q2,q4,ezr,q3,bzero,q1]
  ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨q7,q3,j8⟩|⟨q7,q3,j8⟩|⟨q7,q3⟩
   ·have mixZ:=pickZero73_4 (by decide) q1 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q5,q4,j1⟩|⟨q5,q4,j1⟩|⟨q5,q4⟩
    ·rcases h.vCases with q0|⟨q0,j6,f3,g0,g2,g8⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with q6|q6
      ·exfalso;linarith only[q6,t9,kwz,ez,q1]
      ·rcases h.uCases with j0|⟨j0,j3,f1,j5,g9⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q9|q9
        ·linarith only[j0,q6,q0,w1,m3,m4,w4,t6,q9,w3,q2,j1,t8,j8,bzero,q7]
        ·linarith only[j0,q6,q0,w1,m3,q9,w4,t6,bone,m4,w3,q2,j1,t8,j8,q7]
       ·rcases h.fix with q9|⟨q9,f7,y5⟩
        ·exfalso;linarith only[j3,q9]
        ·linarith only[bone,f1,q6,w1,g9,y5,t6,q0,ez,w3,q2,j1,um,j8,t8,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[kz,ez,w4,w1,kwz,t6,uv,g2,w3,q2,j1,q0,j8,bzero,q1]
    ·rcases h.vCases with q0|⟨q0,j6,f3,g0,g2,g8⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with q6|q6
      ·exfalso;linarith only[t9,kwz,ez,q6,q1]
      ·rcases h.uCases with j0|⟨j0,j3,f1,j5,g9⟩
       ·linarith only[j0,q6,q0,w1,m3,m4,w4,t6,bone,w3,q2,j1,t8,j8,bzero,q7]
       ·rcases h.fix with q9|⟨q9,f7,y5⟩
        ·exfalso;linarith only[q9,j3]
        ·linarith only[f1,q6,w1,g9,y5,t6,q0,ez,bone,w3,q2,j1,um,j8,t8,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[kz,ez,w4,w1,kwz,t6,uv,g2,w3,q2,j1,q0,j8,bzero,q1]
    ·exfalso;linarith only[q7,q5]
   ·have mixZ:=pickZero73_4 (by decide) q1 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q5,q4,j1⟩|⟨q5,q4,j1⟩|⟨q5,q4⟩
    ·linarith only[kz,kwz,w4,w1,ez,uk,t6,bone,w3,q2,j1,uv,j8,bzero,q1]
    ·linarith only[kz,kwz,w4,w1,ez,uk,t6,bone,w3,q2,j1,uv,j8,bzero,q1]
    ·exfalso;linarith only[q7,q5]
   ·have mixZ:=pickZero73_4 (by decide) q1 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q5,q4,j1⟩|⟨q5,q4,j1⟩|⟨q5,q4⟩
    ·exfalso;linarith only[q5,q7]
    ·exfalso;linarith only[q5,q7]
    ·linarith only[ez,kwz,w1,w4,uk,t6,uv,bone,w3,q2,q4,kz,q3,bzero,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.floor;have t6:=h.pay.pos;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w0:=h.q.hv.2;have w1:=h.q.hc;have w3:=h.q.hL;have w4:=h.q.hi;have w7:=h.q.ha;have m3:=h.b0;have m4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q2⟩|⟨q1,q2⟩|⟨q1,q2,g1⟩|⟨q1,q2,g1⟩|⟨q1,q2⟩
  ·rcases costs53 mix hp with ⟨q7,q3⟩|⟨q7,q3,j8⟩|⟨q7,q3,j8⟩|⟨q7,q3⟩
   ·rcases hf with q5|q5
    ·linarith only[uk,q5,t8,w4,t5,w1,av,w0,t6,bone,w3,q2,q3,h.q.hK,jetCost,bzero,hg]
    ·linarith only[q1,q5,t8,m4,w7,w1,m3,w4,t9,t6,av,bone,w3,q2,q3,jetCost,bzero,hg]
   ·rcases hf with q5|q5
    ·linarith only[m4,q7,t8,w0,w1,m3,q5,t6,uv,bone,w3,q2,j8,t9,jetCost,bzero,hg]
    ·linarith only[m4,q1,t8,t9,w4,w1,m3,av,q5,t6,bone,un,w3,q2,j8,jetCost,bzero,hg]
   ·exfalso;linarith only[q1,q7]
   ·exfalso;linarith only[q1,q7]
  ·rcases costs53 mix hp with ⟨q7,q3⟩|⟨q7,q3,j8⟩|⟨q7,q3,j8⟩|⟨q7,q3⟩
   ·exfalso;linarith only[q1,q7]
   ·rcases hf with q5|q5
    ·linarith only[m4,q1,w0,w1,m3,t8,q5,t6,uv,bone,w3,q2,j8,t9,jetCost,bzero,hg]
    ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
     ·rcases step53 k (14) with q6|q6
      ·rcases step53 i (0) with j0|j0
       ·exfalso;linarith only[m4,q1,q6,w7,j0,m3,t9,q5,hg]
       ·linarith only[q1,m4,t8,w7,j0,w1,m3,t9,q5,t6,av,q0,w3,q2,j8,jetCost,bzero,hg]
      ·rcases h.vCases with j0|⟨j0,j3,f1,j5,g9,o0⟩
       ·linarith only[q6,q1,t8,w4,w1,m3,av,q5,t6,q0,j0,w3,q2,j8,m4,jetCost,bzero,hg]
       ·linarith only[m4,q1,t8,w4,av,w1,m3,j3,q5,t6,j0,q0,w3,q2,j8,jetCost,bzero,hg]
     ·rcases step53 k (14) with q6|q6
      ·rcases step53 i (0) with j0|j0
       ·exfalso;linarith only[q1,q6,w7,m3,t9,q5,j0,m4,hg]
       ·linarith only[av,q1,m4,q0,w7,j0,w1,m3,w0,q5,t6,bone,t8,w3,q2,j8,jetCost,hg]
      ·rcases h.vCases with j0|⟨j0,j3,f1,j5,g9,o0⟩
       ·linarith only[q6,q1,t8,q0,w7,av,w1,j0,q5,t6,w4,bone,w3,q2,j8,jetCost,hg]
       ·exfalso;linarith only[q0,g9,un]
   ·exfalso;linarith only[q1,q7]
   ·exfalso;linarith only[q1,q7]
  ·rcases costs53 mix hp with ⟨q7,q3⟩|⟨q7,q3,j8⟩|⟨q7,q3,j8⟩|⟨q7,q3⟩
   ·exfalso;linarith only[q7,q1]
   ·exfalso;linarith only[q3,q1]
   ·rcases hf with q5|q5
    ·linarith only[t6,m4,q5,t8,w1,m3,hg,w0,uv,bone,q3,g1,j8,t9,jetCost,bzero,q1]
    ·linarith only[t6,m4,q5,q1,her,w4,w1,m3,av,hg,un,bone,q3,g1,j8,jetCost,bzero,t9]
   ·linarith only[hw,t5,ie,t8,her,gr,av,cm,w4,uv,bone,w3,g1,q3,jetCost,bzero,q7]
  ·rcases costs53 mix hp with ⟨q7,q3⟩|⟨q7,q3,j8⟩|⟨q7,q3,j8⟩|⟨q7,q3⟩
   ·exfalso;linarith only[q7,q1]
   ·exfalso;linarith only[q3,q1]
   ·exfalso;linarith only[q7,q1]
   ·linarith only[hw,t5,ie,av,t8,her,gr,bone,cm,uv,w4,w3,g1,q3,jetCost,bzero,q1]
  ·rcases costs53 mix hp with ⟨q7,q3⟩|⟨q7,q3,j8⟩|⟨q7,q3,j8⟩|⟨q7,q3⟩
   ·exfalso;linarith only[q7,q1]
   ·exfalso;linarith only[q3,q1]
   ·exfalso;linarith only[q7,q1]
   ·linarith only[hw,t5,ie,av,t8,her,gr,uv,cm,w4,bone,w3,q2,q3,jetCost,bzero,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pos;have t7:=h.q.he.1;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w0:=h.q.hv.2;have w1:=h.q.hc;have w4:=h.q.hi;have m3:=h.b0;have m4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j7|j7
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j7 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q7,q3⟩:=jetCell
    obtain ⟨q5,q4⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,w4,m4,h.q.ha,q0,w1,m3,t8,t9,t6,av,bone,q7,wax1,q4,q3,lmu,bzero,hg]
    ·linarith only[m4,hk,w0,q0,w1,m3,t8,t6,uv,bone,q7,wax1,q4,t9,q3,lmu,bzero,hg]
   ·obtain ⟨q7,q3,j8,f2⟩:=jetCell
    obtain ⟨q5,q4,j1,f0⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,w4,m4,h.q.ha,q0,w1,m3,t8,t9,t6,av,bone,wax3,q7,hg,f0,f2,bzero,wax1]
    ·linarith only[m4,hk,w0,q0,w1,m3,t8,t6,uv,bone,wax3,q7,hg,f0,t9,f2,bzero,wax1]
   ·obtain ⟨q7,q3,j8,f2⟩:=jetCell
    obtain ⟨q5,q4,j1,f0⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,w4,m4,h.q.ha,q7,w1,m3,t8,t9,t6,av,bone,hg,q0,f0,f2,lmu,bzero,wax3]
    ·linarith only[m4,hk,w0,q7,w1,m3,t8,t6,uv,bone,hg,q0,f0,t9,f2,lmu,bzero,wax3]
   ·obtain ⟨q7,q3,j8⟩:=jetCell
    obtain ⟨q5,q4,j1⟩:=mixCell
    rcases nu with q0|q0
    ·linarith only[hk,w4,m4,ie,q0,j7,m3,t7,uk,t6,av,bone,j8,cm,j1,re,lmu,bzero,wax2]
    ·have q6:=q0
     have j0:=q0
     rcases splitGap53 h.modT (by decide) (0) with q9|q9
     ·rcases h.vCases with q8|⟨q8,f5,y1,y6,o2,o3⟩
      ·linarith only[hk,h.q.hs,ue,q8,j7,t7,w4,t6,q9,j8,cm,j1,wax0,ur,bzero,wax2]
      ·have vr:=hv q8
       linarith only[m4,hk,j7,m3,w4,t8,t6,uv,q9,j8,cm,j1,wax0,rv,q8,bzero,wax2]
     ·linarith only[m4,hk,q9,w4,j7,m3,re,t9,t6,bone,ue,j8,cm,j1,wax0,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q7|q7
   ·rcases nu2 with q5|q5
    ·rcases nu with q0|q0
     ·linarith only[hk,w4,m4,h.q.ha,q7,t9,m3,t8,cm,t6,av,bone,y2,hL,y,lmu3,q0,y3,q5,bzero,j7]
     ·linarith only[cm,hk,q0,rv,q7,m4,m3,un,t7,bone,y,w4,re,lmu3,t6,y2,av,y3,q5,bzero,j7]
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,q5,t9,q7,m4,m3,un,t8,lmu2,bone,y2,w4,lmu3,y,t6,av,y3,q0,bzero,j7]
     ·linarith only[cm,hk,q5,rv,q7,m4,m3,uk,t7,bone,y2,w4,re,y,t6,q0,av,y3,lmu3,bzero,j7]
   ·rcases nu2 with q5|q5
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,q7,t9,q5,m4,m3,un,t8,lmu3,bone,w4,lmu2,y,y2,q0,av,y3,t6,bzero,j7]
     ·linarith only[cm,hk,rv,q5,m4,m3,un,t7,bone,y,w4,re,lmu2,t6,y2,av,y3,q0,bzero,j7]
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,q7,t9,q0,m4,m3,un,t8,lmu3,bone,y2,w4,lmu,y,t6,av,y3,q5,bzero,j7]
     ·rcases h.bucket hg with q6|⟨q6,j9⟩|⟨q6,j9⟩|⟨q6,j9⟩
      ·exfalso;linarith only[q6,j7]
      ·rcases nearDiv53 nuq3 with j0|⟨j0,j3⟩
       ·linarith only[m4,hk,w0,q7,t8,m3,j9,t6,uv,bone,y2,j0,y,lmu3,q0,t9,y3,q5,bzero,j7]
       ·rcases h.vCases with q9|⟨q9,f7,y5,y8,y9,o4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
         ·linarith only[uk,j0,q9,hk,t7,w4,t6,q8,j9,y2,ur,y,q0,ue,y3,q5,bzero,j7]
         ·linarith only[hk,j0,h.q.hr,q8,q9,h.q.hs,re,w4,t6,bone,j9,y2,ue,y,q0,y3,q5,j7]
        ·have vr:=hv q9
         linarith only[m4,j0,ut,hk,m3,w4,t8,t6,q9,y9,j9,y2,rv,y,q0,y3,q5,bzero,j7]
      ·rcases nearDiv53 nuq3 with j0|⟨j0,j3⟩
       ·linarith only[m4,j9,w0,q7,hk,m3,t8,t6,uv,bone,y2,j0,y,lmu3,q0,t9,y3,q5,bzero,q6]
       ·rcases h.vCases with q9|⟨q9,f7,y5,y8,y9,o4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
         ·linarith only[uk,j0,q9,j9,t7,w4,t6,q8,hk,y2,ur,y,q0,ue,y3,q5,bzero,q6]
         ·linarith only[hk,j0,h.q.hr,q8,q9,j9,re,w4,t6,bone,h.q.hs,y2,ue,y,q0,y3,q5,q6]
        ·have vr:=hv q9
         linarith only[m4,j0,ut,j9,m3,w4,t8,t6,q9,y9,hk,y2,rv,y,q0,y3,q5,bzero,q6]
      ·linarith only[m4,hk,w4,j9,q7,m3,ur,t6,uv,bone,y2,rv,y,lmu3,q0,ue,y3,q5,bzero,q6]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.floor;have t6:=h.pay.pos;have t7:=h.q.he.1;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w0:=h.q.hv.2;have w1:=h.q.hc;have w3:=h.q.hL;have w4:=h.q.hi;have w7:=h.q.ha;have m3:=h.b0;have m4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j7|⟨j7,f8⟩|⟨j7,f8⟩|⟨j7,f8⟩
  ·have oneAll:=mainBands73 (by decide) (one j7) (mainY j7) (mainJ j7)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,m3,w0,t9,m4,w7,wax0,hg]
   ·exfalso;linarith only[t9,hw,w0,w7,m4,m3,wax0,high.eq,hg]
   ·obtain ⟨q7,q3,j8⟩:=jetCell
    obtain ⟨q5,q4,j1⟩:=mixCell
    linarith only[hw,high.eq,bone,t9,w7,m4,w1,m3,av,hg,la,t6,wax1,wax2,j1,j8,bzero,wax0]
   ·obtain ⟨q7,q3⟩:=jetCell
    obtain ⟨q5,q4⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases h.uCases with q6|⟨q6,j9,f4,f6,y0⟩
     ·rcases splitGap53 h.q.hp (by decide) (14) with j0|j0
      ·rcases step53 r (28) with q9|q9
       ·exfalso;linarith only[m4,high.eq,t9,w7,q9,m3,w0,hg,wax0]
       ·rcases h.vCases with q8|⟨q8,f5,y1,y6,o2,o3⟩
        ·linarith only[hg,q9,av,t6,la,w1,m3,q8,q6,wax0,high.eq,q0,w3,wax1,q4,q3,bzero,j0]
        ·exfalso;linarith only[hg,j0,y6,wax0,f5,high.eq,t8]
      ·linarith only[j0,q6,m4,w4,cm,j7,m3,wax0,t6,uv,q0,w3,wax1,q4,q3,bzero,ie]
     ·rcases step53 r (30) with j0|j0
      ·linarith only[t9,high.eq,t8,m4,f4,t6,w1,j0,wax0,hg,m3,um,q0,w3,wax1,q4,q3,bzero]
      ·linarith only[t8,j0,q0,cm,uv,j7,m3,wax0,m4,w4,t9,w3,wax1,q4,t6,q3,bzero]
    ·rcases splitGap53 h.q.hp (by decide) (14) with q6|q6
     ·rcases step53 r (28) with j0|j0
      ·exfalso;linarith only[high.eq,w0,w7,j0,m3,hg,m4,t9,wax0]
      ·rcases h.vCases with q9|⟨q9,f7,y5,y8,y9,o4⟩
       ·linarith only[hg,q0,av,t6,la,w1,m3,q9,w7,wax0,high.eq,bone,w3,wax1,q4,q3,j0,q6]
       ·exfalso;linarith only[y9,un,q0]
     ·linarith only[q0,t8,w4,bone,j7,m3,wax0,t6,uv,q6,w3,wax1,q4,m4,q3,cm,ie]
   ·obtain ⟨q7,q3,j8,f2⟩:=jetCell
    obtain ⟨q5,q4,j1,f0⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases h.uCases with q6|⟨q6,j9,f4,f6,y0⟩
     ·rcases step53 r (25) with j0|j0
      ·linarith only[j0,high.eq,m3,t9,w0,w1,m4,t6,hg,la,av,q0,wax1,wax3,f0,f2,bzero,wax0]
      ·linarith only[j0,m4,la,q0,w4,av,w1,m3,hg,t6,high.eq,q6,wax1,wax3,f0,f2,bzero,wax0]
     ·linarith only[uv,high.eq,m4,f4,w4,w1,t8,hg,t6,t9,q0,wax1,wax3,f0,m3,f2,bzero,wax0]
    ·rcases step53 r (25) with q6|q6
     ·linarith only[bone,high.eq,m3,un,w7,q0,w1,m4,t6,hg,la,av,wax1,wax3,f0,f2,q6,wax0]
     ·linarith only[q6,m4,la,un,bone,av,w1,m3,hg,q0,high.eq,t6,wax1,wax3,f0,f2,w4,wax0]
   ·obtain ⟨q7,q3,j8⟩:=jetCell
    obtain ⟨q5,q4,j1⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases h.uCases with q6|⟨q6,j9,f4,f6,y0⟩
     ·rcases step53 r (22) with j0|j0
      ·rcases splitGap53 h.q.hp (by decide) (10) with q9|q9
       ·exfalso;linarith only[w0,t9,q9,w7,high.eq,t8,m3,hg,m4,wax0]
       ·exfalso;linarith only[ie,high.eq,t9,j0,w7,m4,m3,hg,q9,wax0]
      ·rcases h.vCases with q9|⟨q9,f7,y5,y8,y9,o4⟩
       ·linarith only[t8,w4,j0,q6,j7,m3,q9,cm,t6,m4,q0,w3,wax2,j1,j8,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
        ·exfalso;linarith only[high.eq,f7,t8,y8,hg,q8,wax0]
        ·linarith only[high.eq,t5,q9,uv,cm,w4,j7,q8,ie,q0,w3,wax2,j1,f7,j8,bzero,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (11) with j0|j0
      ·exfalso;linarith only[m4,m3,t9,f4,high.eq,j0,t8,hg,w0,wax0]
      ·rcases step53 k (21) with q9|q9
       ·linarith only[t9,t6,m4,j7,m3,q9,ie,j0,um,q0,w3,wax2,j1,cm,j8,bzero,wax0]
       ·linarith only[q9,j0,high.eq,f4,j7,uv,cm,w4,j9,q0,w3,wax2,j1,t6,j8,bzero,wax0]
    ·rcases step53 r (22) with q6|q6
     ·rcases splitGap53 h.q.hp (by decide) (10) with j0|j0
      ·exfalso;linarith only[j0,w7,high.eq,t8,m3,hg,m4,w0,t9,wax0]
      ·exfalso;linarith only[high.eq,t9,w7,m4,m3,hg,j0,ie,q6,wax0]
     ·rcases h.vCases with j0|⟨j0,j3,f1,j5,g9,o0⟩
      ·rcases h.uCases with q9|⟨q9,f7,y5,y8,y9⟩
       ·linarith only[q0,w4,q6,m4,j7,m3,j0,cm,t6,q9,bone,w3,wax2,j1,j8,t8,wax0]
       ·linarith only[q0,high.eq,w4,m4,y5,j0,w1,m3,t6,hg,um,w3,wax2,j1,bone,j8,t8,wax0]
      ·exfalso;linarith only[q0,g9,un]
   ·obtain ⟨q7,q3,j8,_⟩:=jetCell
    obtain ⟨q5,q4,j1,_⟩:=mixCell
    rcases h.vCases with q0|⟨q0,j6,f3,g0,g2,g8⟩
    ·rcases h.mains60 high with ⟨q6,j9⟩|⟨q6,j9,f4,f6⟩|⟨q6,j9,f4,f6⟩|⟨q6,j9,f4,f6,y0⟩|⟨q6,j9,f4,f6,y0⟩
     ·linarith only[j9,high.w2,t5,q0,lm,j7,ie,bone,t6,cm,av,wax1,wax2,j1,j8,high.eq,wax0]
     ·rcases step53 p (53) with j0|j0
      ·linarith only[f6,t9,w0,j9,t8,high.eq,j7,cm,q6,ut,wax1,wax2,j1,j0,j8,bzero,wax0]
      ·rcases step53 e (0) with q9|q9
       ·linarith only[f6,w4,j9,q9,w7,high.eq,j7,cm,ie,q6,ut,wax1,wax2,j1,j8,bzero,wax0]
       ·rcases step53 k (26) with q8|q8
        ·linarith only[q8,lm,high.w2,high.eq,q9,j7,av,j0,cm,q6,w0,wax1,wax2,j1,j8,bzero,wax0]
        ·linarith only[f6,q0,f4,q8,w7,high.eq,j7,cm,q9,q6,ut,wax1,wax2,j1,j8,bzero,wax0]
     ·linarith only[f6,high.eq,cm,w7,j7,t8,j9,lm,q6,ut,wax1,wax2,j1,q0,j8,bzero,wax0]
     ·linarith only[f6,t9,j9,high.eq,ie,j7,lm,cm,t7,q6,ut,wax1,wax2,j1,j8,bzero,wax0]
     ·linarith only[f6,t9,cm,t7,high.eq,j7,ie,j9,lm,q6,ut,wax1,wax2,j1,j8,bzero,wax0]
    ·rcases h.mains60 high with ⟨q6,j9⟩|⟨q6,j9,f4,f6⟩|⟨q6,j9,f4,f6⟩|⟨q6,j9,f4,f6,y0⟩|⟨q6,j9,f4,f6,y0⟩
     ·exfalso;linarith only[q6,g2]
     ·linarith only[f6,q0,high.w2,w4,high.eq,j7,cm,t8,uv,g2,wax1,wax2,j1,j6,j8,bzero,wax0]
     ·exfalso;linarith only[high.w2,w4,q0,t8,f4,j6]
     ·exfalso;linarith only[q0,ie,j9,high.w2,j6]
     ·exfalso;linarith only[q0,j9,ie,high.w2,j6]
   ·rcases se j7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q7,q3⟩:=jetCell
     obtain ⟨q5,q4⟩:=mixCell
     rcases h.mains60 high with ⟨q0,j6⟩|⟨q0,j6,f3,g0⟩|⟨q0,j6,f3,g0⟩|⟨q0,j6,f3,g0,g2⟩|⟨q0,j6,f3,g0,g2⟩
     ·linarith only[j6,high.w2,w0,t5,ie,j7,lm,cm,bone,av,w3,y7,q4,uv,q3,high.eq,wax0]
     ·linarith only[g0,t9,t8,high.eq,lm,j6,j7,cm,q0,ut,w3,y7,q4,high.w2,q3,bzero,wax0]
     ·linarith only[g0,w0,cm,high.w5,high.w2,j7,t8,ut,uv,q0,w3,y7,q4,high.eq,q3,bzero,wax0]
     ·linarith only[g0,t9,cm,high.eq,ie,j6,j7,t7,lm,q0,ut,w3,y7,q4,q3,bzero,wax0]
     ·linarith only[g0,cm,t7,j6,high.eq,j7,t9,lm,q0,ut,w3,y7,q4,ie,q3,bzero,wax0]
    ·obtain ⟨q7,q3⟩:=jetCell
     obtain ⟨q5,q4⟩:=mixCell
     rcases h.mains60 high with ⟨q0,j6⟩|⟨q0,j6,f3,g0⟩|⟨q0,j6,f3,g0⟩|⟨q0,j6,f3,g0,g2⟩|⟨q0,j6,f3,g0,g2⟩
     ·linarith only[j6,av,w0,high.w2,ie,j7,cm,high.eq,lm,bone,w3,wax1,q4,uv,q3,t5,ge8]
     ·linarith only[g0,high.eq,high.w2,j6,lm,t9,j7,cm,t8,q0,ut,w3,wax1,q4,q3,bzero,ge8]
     ·linarith only[g0,t8,cm,high.w5,w0,j7,high.w2,ut,uv,q0,w3,wax1,q4,high.eq,q3,bzero,ge8]
     ·linarith only[g0,lm,t7,high.eq,ie,j6,j7,t9,cm,q0,ut,w3,wax1,q4,q3,bzero,ge8]
     ·linarith only[g0,t9,cm,j6,t7,j7,high.eq,lm,q0,ut,w3,wax1,q4,ie,q3,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with q7|⟨q7,q3,j8,f2,g4,o9⟩
   ·rcases hb2 j7 with q5|⟨q5,q4⟩|q5
    ·linarith only[t9,high.eq,la,f8,w7,q5,m3,t7,m4,t6,av,bone,w3,y,y2,y3,bzero,j7]
    ·linarith only[la,m4,t9,f8,high.eq,w7,m3,t6,j7,t7,av,bone,q4,y,y2,y3,bzero,q5]
    ·rcases h.fix with q0|⟨q0,j6,f3⟩
     ·rcases h.mains60 high with ⟨q6,j9⟩|⟨q6,j9,f4,f6⟩|⟨q6,j9,f4,f6⟩|⟨q6,j9,f4,f6,y0⟩|⟨q6,j9,f4,f6,y0⟩
      ·exfalso;linarith only[q6,q0]
      ·rcases splitGap53 h.q.hp (by decide) (20) with j0|j0
       ·exfalso;linarith only[t8,w0,w7,j0,j7,lm,t9]
       ·rcases step53 r (42) with q9|q9
        ·exfalso;linarith only[high.eq,j9,w7,j0,q9,j7]
        ·rcases step53 p (25) with q8|q8
         ·rcases splitGap53 h.q.hp (by decide) (21) with j2|j2
          ·linarith only[f6,high.eq,q9,f8,j2,q7,j7,f4,t6,q0,ut,w3,y,y2,y3,bzero,q5]
          ·linarith only[f6,high.eq,j9,f8,j2,q7,j7,t7,w4,q0,ut,w3,y,y2,y3,bzero,q5]
         ·rcases step53 k (45) with j2|j2
          ·linarith only[j7,w0,q9,f8,j9,high.eq,q8,f4,j2,q0,ut,w3,y,y2,y3,bzero,q5]
          ·linarith only[f6,high.eq,f8,ut,q9,w4,j7,w7,j2,q0,q7,w3,y,y2,y3,bzero,f4]
      ·rcases step53 i (0) with j0|j0
       ·rcases step53 k (45) with q9|q9
        ·exfalso;linarith only[high.eq,j7,lm,j0,q7,j9,q9,q5]
        ·linarith only[f6,f8,j7,w7,q9,q7,t8,lm,q0,ut,w3,y,y2,w4,y3,bzero,high.eq]
       ·exfalso;linarith only[j0,q7,t8,j9]
      ·linarith only[f6,t9,j7,t7,ie,lm,f8,high.eq,q0,ut,w3,y,y2,j9,y3,bzero,q5]
      ·linarith only[f6,f8,high.eq,j7,lm,t9,ie,j9,t7,q0,ut,w3,y,y2,y3,bzero,q5]
     ·rcases h.cash67 with q6|⟨q6,j9⟩
      ·exfalso;linarith only[q0,q6]
      ·linarith only[f3,f8,bone,ie,high.eq,q7,j7,j9,lm,high.w2,av,w3,y,y2,y3,w4,q5]
   ·rcases hb2 j7 with q5|⟨q5,q4⟩|q5
    ·linarith only[high.eq,av,f8,w4,q3,q5,m3,m4,ut,t6,g4,t8,w3,y,y2,y3,bzero,j7]
    ·linarith only[m4,t8,t6,f8,high.eq,q3,ut,m3,j7,w4,uv,g4,q4,y,y2,y3,bzero,q5]
    ·linarith only[q5,t5,w0,f8,high.eq,t8,j7,high.w2,uv,g4,w3,y,y2,q3,y3,bzero,q7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j7 with q7|⟨q7,q3,j8⟩|q7
   ·linarith only[t9,f8,la,q7,w7,high.eq,m3,t7,m4,t6,av,bone,w3,y,y2,y3,bzero,j7]
   ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
    ·rcases h.vCases with q0|⟨q0,j6,f3,g0,g2,g8⟩
     ·rcases h.uCases with q6|⟨q6,j9,f4,f6,y0⟩
      ·linarith only[t6,f8,m4,t9,q6,high.eq,la,m3,t7,j7,av,q5,q3,y,y2,y3,bzero,q7]
      ·linarith only[f8,w4,f4,high.eq,m4,t6,q0,j7,m3,um,q5,q3,y,y2,t8,y3,bzero,q7]
     ·linarith only[j7,w4,t6,uv,high.eq,high.w2,t8,cm,q0,q5,q3,y,y2,j6,y3,bzero,q7]
    ·linarith only[q5,f8,lm,av,la,high.eq,high.w2,m3,bone,j7,un,t6,q3,y,y2,y3,t7,q7]
   ·linarith only[q7,j7,uv,lm,high.eq,ie,t5,cm,high.w2,av,bone,w3,y,y2,t8,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,high.w2,f8,lm,m3,w4,m4,t6,bone,t8,w3,y,y2,y3,bzero,j7]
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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G128Jet73psiex149a0n0L:JRules72 .e .psi 128 ⟨584837178112,584837178112,-1121950720000,159541841888,401433518112,-560975360000,-107686386720,0,450865516222,1121950720000,10245449984,15193536624,-225432758111,2582584192430,21868735273,0,6353528489⟩ 7861011213 8402498335:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t5:=h.pay.floor;have t6:=h.pay.pos;have t7:=h.q.he.1;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w0:=h.q.hv.2;have w1:=h.q.hc;have w3:=h.q.hL;have w4:=h.q.hi;have w6:=h.q.hr;have m0:=h.limit;have m1:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q2,g1,g6⟩|⟨q1,q2⟩|⟨q1,q2⟩|⟨q1,q2⟩|⟨q1,q2⟩
  ·have jetCostZ:=pickZero73_0 (by decide) q1 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨q7,q3,j8,f2⟩|⟨q7,q3,j8,f2,g4⟩
   ·have mixZ:=pickZero73_0 (by decide) q1 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0,g5⟩
    ·linarith only[q1,erz,ezr,w1,w4,t6,t3,un,m1,q2,g6,f0,f2]
    ·linarith only[q1,erz,ezr,w1,w4,t6,t3,un,q2,g6,g5,f2,f0]
   ·have mixZ:=pickZero73_0 (by decide) q1 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0,g5⟩
    ·linarith only[q1,erz,ezr,w1,w4,t6,t3,un,q2,g6,f0,g4,f2]
    ·linarith only[q1,erz,ezr,w1,w4,t6,t3,un,q2,g6,g5,g4,f2]
  ·rcases h.fix with q7|⟨q7,q3,j8⟩
   ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨q5,q4⟩|⟨q5,q4,j1⟩
    ·have mixZ:=pickZero73_1 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,j6⟩|⟨q0,j6,f3⟩
     ·rcases h.zeros60 with ⟨q6,j9⟩|⟨q6,j9⟩|⟨q6,j9,f4,f6⟩|⟨q6,j9,f4,f6⟩|⟨q6,j9,f4,f6⟩|⟨q6,j9,f4,f6⟩|⟨q6,j9,f4,f6⟩
      ·exfalso;linarith only[q6,q7]
      ·linarith only[rb,m0,ez,ezr,w0,w1,j9,uv,q7,m1,w3,q2,j6,w4,q4,q1]
      ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,j3⟩|j0|j0|j0
       ·exfalso;linarith only[j0,q7]
       ·exfalso;linarith only[j9,j0]
       ·linarith only[f6,ezr,t7,erz,w1,hz.hw,t3,un,m1,w3,q2,j6,j0,q4,q1]
       ·linarith only[j0,erz,w0,w1,ezr,w6,t7,q7,ut,m1,w3,q2,j6,m0,q4,q1]
       ·linarith only[w6,erz,w0,w1,t3,un,j3,ezr,m0,m1,w3,q2,j6,t7,q4,q1]
       ·linarith only[j0,q7,ezr,f4,w1,erz,t7,ut,m1,w3,q2,j6,w0,q4,q1]
       ·linarith only[j0,w0,t3,w1,t7,t9,m0,ezr,un,m1,w3,q2,j6,erz,q4,q1]
       ·linarith only[j0,w0,erz,m0,w1,t7,t9,t3,un,m1,w3,q2,j6,ezr,q4,q1]
      ·rcases h.vCases with j0|⟨j0,j3,f1,j5,g9,o0⟩
       ·rcases h.zero66 with q9|q9|q9|q9
        ·exfalso;linarith only[q9,q7]
        ·exfalso;linarith only[j9,q9]
        ·rcases h.alignedZero73 q6 j9 with ⟨q8,alignedPay⟩|⟨⟨q8,f5⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
         ·rcases alignedPay with j2|j2
          ·linarith only[w6,t7,erz,w1,ezr,q8,t3,t9,m1,w3,q2,j6,j2,q4,q1]
          ·linarith only[j2,erz,t7,w6,w1,m0,ezr,q7,ut,m1,w3,q2,j6,w0,q4,q1]
         ·rcases alignedPay with j2|⟨j2,f9⟩
          ·linarith only[f5,t7,w6,w1,ezr,erz,t3,un,m1,w3,q2,j6,j2,q4,q1]
          ·linarith only[m0,f9,erz,w1,ezr,w0,t7,t3,un,m1,w3,q2,j6,w6,q4,q1]
         ·linarith only[f6,q8,t7,w1,ezr,w6,erz,t3,un,m1,w3,q2,j6,q4,q1]
         ·rcases alignedPay with j2|j2
          ·linarith only[q8,w6,t7,erz,w1,ezr,f6,t3,un,m1,w3,q2,j6,j2,q4,q1]
          ·linarith only[j2,erz,t7,w0,w1,ezr,m0,t3,un,m1,w3,q2,j6,w6,q4,q1]
         ·rcases alignedPay with j2|j2
          ·linarith only[q8,w6,f6,t7,w1,ezr,erz,t3,un,m1,w3,q2,j6,j2,q4,q1]
          ·linarith only[j2,t7,m0,erz,w1,ezr,w0,q7,ut,m1,w3,q2,j6,w6,q4,q1]
        ·rcases h.zero67 with q8|q8|q8|⟨q8,f5⟩|q8|q8|q8
         ·exfalso;linarith only[q7,q8]
         ·exfalso;linarith only[j9,q8]
         ·linarith only[av,t7,ezr,w1,q9,q8,q7,ut,m1,w3,q2,j6,erz,q4,q1]
         ·linarith only[re,t7,q8,q9,erz,w1,j0,w4,q7,ut,m1,w3,q2,j6,q4,q1]
         ·linarith only[f6,q8,t7,w1,t3,ezr,erz,w6,un,m1,w3,q2,j6,q4,q1]
         ·linarith only[q8,q9,erz,w6,re,w1,j0,f6,q7,ut,m1,w3,q2,j6,q4,q1]
         ·linarith only[q8,q9,re,erz,w6,w1,j0,f4,q7,ut,m1,w3,q2,j6,q4,q1]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j0
        linarith only[f6,t7,erz,w1,j0,w4,un,t3,ezr,m1,w3,q2,j6,j3,q4,q1]
      ·linarith only[f6,q7,ez,ezr,erz,w1,f4,t7,ut,m1,w3,q2,j6,q4,q1]
      ·rcases h.vCases with j0|⟨j0,j3,f1,j5,g9,o0⟩
       ·rcases h.noGPay with q9|⟨q9,f7⟩|q9
        ·exfalso;linarith only[h.so,hz.hw,t7,q9,w0,h.b0,az,t9,q1]
        ·exfalso;linarith only[q9,q7]
        ·rcases h.alignedZero73 q6 j9 with ⟨q8,alignedPay⟩|⟨⟨q8,f5⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
         ·rcases alignedPay with j2|j2
          ·linarith only[w6,ezr,t7,w1,hz.hw,q8,ut,erz,m1,w3,q2,j6,j2,q4,q1]
          ·linarith only[m0,j2,w6,ezr,t7,w1,w0,q7,ut,m1,w3,q2,j6,erz,q4,q1]
         ·rcases alignedPay with j2|⟨j2,f9⟩
          ·linarith only[f5,erz,t7,w1,w6,ezr,t3,un,m1,w3,q2,j6,j2,q4,q1]
          ·linarith only[f9,erz,w6,t7,w1,m0,ezr,t3,un,m1,w3,q2,j6,w0,q4,q1]
         ·linarith only[f6,q8,t7,j0,w1,erz,w6,q7,ut,m1,w3,q2,j6,w0,q4,q1]
         ·rcases alignedPay with j2|j2
          ·linarith only[q8,w6,t7,erz,w1,ezr,f6,t3,un,m1,w3,q2,j6,j2,q4,q1]
          ·linarith only[j2,w0,j0,w6,w1,erz,m0,q7,ut,m1,w3,q2,j6,re,q4,q1]
         ·rcases alignedPay with j2|j2
          ·linarith only[q8,w6,t7,erz,w1,ezr,f6,t3,un,m1,w3,q2,j6,j2,q4,q1]
          ·linarith only[j2,w0,j0,erz,w1,m0,w6,q7,ut,m1,w3,q2,j6,t7,q4,q1]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j0
        linarith only[f6,rb,t7,w4,w1,j0,t3,ezr,un,m1,w3,q2,j6,j3,q4,q1]
      ·rcases h.vCases with j0|⟨j0,j3,f1,j5,g9,o0⟩
       ·rcases h.alignedZero73 q6 j9 with ⟨q9,alignedPay⟩|⟨⟨q9,f7⟩,alignedPay⟩|⟨q9,alignedPay⟩|⟨q9,alignedPay⟩|⟨q9,alignedPay⟩
        ·rcases alignedPay with q8|q8
         ·linarith only[q9,w6,hz.hw,ezr,w1,q8,t7,ut,m1,w3,q2,j6,erz,q4,q1]
         ·linarith only[m0,q8,t7,w1,w6,w0,ezr,q7,ut,m1,w3,q2,j6,erz,q4,q1]
        ·rcases alignedPay with q8|⟨q8,f5⟩
         ·linarith only[f7,w6,t7,w1,ezr,erz,t3,un,m1,w3,q2,j6,q8,q4,q1]
         ·linarith only[f5,t7,w6,m0,w1,ezr,erz,t3,un,m1,w3,q2,j6,w0,q4,q1]
        ·linarith only[f6,q9,t7,j0,w1,erz,w6,q7,ut,m1,w3,q2,j6,w0,q4,q1]
        ·rcases alignedPay with q8|q8
         ·linarith only[q9,erz,t7,w6,w1,ezr,f6,t3,un,m1,w3,q2,j6,q8,q4,q1]
         ·linarith only[q8,w6,re,j0,w1,erz,m0,q7,ut,m1,w3,q2,j6,w0,q4,q1]
        ·rcases alignedPay with q8|q8
         ·linarith only[q9,erz,t7,w6,w1,ezr,f6,t3,un,m1,w3,q2,j6,q8,q4,q1]
         ·linarith only[q8,w6,w0,j0,w1,erz,m0,q7,ut,m1,w3,q2,j6,t7,q4,q1]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j0
        linarith only[f6,erz,q7,vr,w0,w1,w4,ut,ez,m1,w3,q2,j6,j3,q4,q1]
     ·linarith only[j6,hz.hw,ez,w1,erz,w0,w6,q7,ut,rb,w3,q2,f3,q4,q1]
    ·have mixZ:=pickZero73_1 (by decide) q1 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q0,j6⟩|⟨q0,j6,f3⟩
     ·linarith only[q4,hz.hw,ez,w1,erz,w0,w6,q7,ut,rb,w3,q2,j6,j1,q1]
     ·linarith only[q4,hz.hw,ez,w1,erz,w0,w6,q7,ut,rb,w3,q2,f3,j1,q1]
   ·rcases h.cash67 with q5|⟨q5,q4⟩
    ·exfalso;linarith only[q7,q5]
    ·have jetCostZ:=pickZero73_1 (by decide) q1 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨q0,j6⟩|⟨q0,j6,f3⟩
     ·have mixZ:=pickZero73_1 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,j9⟩|⟨q6,j9,f4⟩
      ·linarith only[t5,hz.hw,w6,w0,ezr,w1,erz,q4,t7,av,m1,w3,q2,j9,j6,q1]
      ·linarith only[j9,hz.hw,w6,w0,ezr,w1,erz,q4,t7,av,t5,w3,q2,f4,j6,q1]
     ·have mixZ:=pickZero73_1 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,j9⟩|⟨q6,j9,f4⟩
      ·linarith only[j6,hz.hw,w6,w0,ezr,w1,erz,q4,t7,av,t5,w3,q2,j9,f3,q1]
      ·linarith only[j6,hz.hw,w6,w0,ezr,w1,erz,q4,t7,av,t5,w3,q2,f4,f3,q1]
  ·rcases h.noGPay with q7|⟨q7,q3⟩|q7
   ·exfalso;linarith only[h.so,hz.hw,t7,az,q7,h.b0,t9,w0,q1]
   ·rcases h.cash67 with q5|⟨q5,q4⟩
    ·exfalso;linarith only[q7,q5]
    ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨q0,j6⟩
     ·have mixZ:=pickZero73_2 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,j9⟩
      ·linarith only[t5,hz.hw,w6,w0,ezr,w1,erz,q4,t7,av,m1,w3,q2,j9,j6,q1]
   ·rcases h.zeros60 with ⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩
    ·rcases h.cash67 with q0|⟨q0,j6⟩
     ·exfalso;linarith only[q5,q0]
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j9⟩
      ·have mixZ:=pickZero73_2 (by decide) q1 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨j0,j3⟩
       ·linarith only[q7,hz.hw,w0,av,w1,j6,erz,ezr,w6,m1,w3,q2,j3,t9,j9,q1]
    ·rcases h.vCases with q0|⟨q0,j6,f3,g0,g2,g8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j9⟩
      ·have mixZ:=pickZero73_2 (by decide) q1 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨j0,j3⟩
       ·linarith only[q7,m0,ez,re,t8,w1,q4,q5,ut,m1,w3,q2,j3,q0,j9,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j9⟩
      ·have mixZ:=pickZero73_2 (by decide) q1 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨j0,j3⟩
       ·linarith only[q7,w4,ez,vr,w0,w1,q4,uv,ut,m1,w3,q2,j3,j6,j9,q1]
    ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨q0,j6⟩
     ·have mixZ:=pickZero73_2 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,j9⟩
      ·linarith only[f0,erz,t7,w0,w1,ezr,m0,q5,ut,m1,w3,q2,j9,w6,j6,q1]
    ·rcases h.vCases with q0|⟨q0,j6,f3,g0,g2,g8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j9⟩
      ·have mixZ:=pickZero73_2 (by decide) q1 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨j0,j3⟩
       ·linarith only[f0,re,w4,erz,w1,q0,t8,q5,ut,m1,w3,q2,j3,m0,j9,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j9⟩
      ·have mixZ:=pickZero73_2 (by decide) q1 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨j0,j3⟩
       ·linarith only[f0,vr,ez,erz,w1,w4,w0,uv,ut,m1,w3,q2,j3,j6,j9,q1]
    ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨q0,j6⟩
     ·have mixZ:=pickZero73_2 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,j9⟩
      ·linarith only[f0,q5,ez,ezr,erz,w1,j1,t7,ut,m1,w3,q2,j9,j6,q1]
    ·rcases h.vCases with q0|⟨q0,j6,f3,g0,g2,g8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j9⟩
      ·have mixZ:=pickZero73_2 (by decide) q1 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨j0,j3⟩
       ·linarith only[f0,q7,ez,q0,w1,re,t8,q5,ut,m1,w3,q2,j3,m0,j9,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j9⟩
      ·have mixZ:=pickZero73_2 (by decide) q1 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨j0,j3⟩
       ·linarith only[f0,q7,ez,w4,w1,vr,w0,uv,ut,m1,w3,q2,j3,j6,j9,q1]
    ·rcases h.vCases with q0|⟨q0,j6,f3,g0,g2,g8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j9⟩
      ·have mixZ:=pickZero73_2 (by decide) q1 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨j0,j3⟩
       ·linarith only[f0,erz,ez,q0,w1,re,t8,q5,ut,m1,w3,q2,j3,m0,j9,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have jetCostZ:=pickZero73_2 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j9⟩
      ·have mixZ:=pickZero73_2 (by decide) q1 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨j0,j3⟩
       ·linarith only[f0,erz,ez,w4,w1,vr,w0,uv,ut,m1,w3,q2,j3,j6,j9,q1]
  ·rcases h.noGPay with q7|⟨q7,q3⟩|q7
   ·exfalso;linarith only[h.so,hz.hw,t7,az,q7,h.b0,t9,w0,q1]
   ·rcases h.cash67 with q5|⟨q5,q4⟩
    ·exfalso;linarith only[q7,q5]
    ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨q0,j6⟩
     ·have mixZ:=pickZero73_3 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,j9⟩
      ·linarith only[t5,hz.hw,w6,w0,ezr,w1,erz,q4,t7,av,m1,w3,q2,j9,j6,q1]
   ·rcases h.zeros60 with ⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩
    ·rcases h.cash67 with q0|⟨q0,j6⟩
     ·exfalso;linarith only[q5,q0]
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j9⟩
      ·have mixZ:=pickZero73_3 (by decide) q1 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨j0,j3⟩
       ·linarith only[q7,hz.hw,ezr,w0,t9,w1,j6,erz,w6,av,m1,w3,q2,j3,j9,q1]
    ·rcases h.vCases with q0|⟨q0,j6,f3,g0,g2,g8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j9⟩
      ·have mixZ:=pickZero73_3 (by decide) q1 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨j0,j3⟩
       ·linarith only[q7,m0,ez,re,t8,w1,q4,q5,ut,m1,w3,q2,j3,q0,j9,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j9⟩
      ·have mixZ:=pickZero73_3 (by decide) q1 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨j0,j3⟩
       ·linarith only[q7,w4,ez,vr,w0,w1,q4,uv,ut,m1,w3,q2,j3,j6,j9,q1]
    ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨q0,j6⟩
     ·have mixZ:=pickZero73_3 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,j9⟩
      ·linarith only[f0,erz,t7,w0,w1,ezr,m0,q5,ut,m1,w3,q2,j9,w6,j6,q1]
    ·rcases h.vCases with q0|⟨q0,j6,f3,g0,g2,g8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j9⟩
      ·have mixZ:=pickZero73_3 (by decide) q1 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨j0,j3⟩
       ·linarith only[f0,re,w4,erz,w1,q0,t8,q5,ut,m1,w3,q2,j3,m0,j9,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j9⟩
      ·have mixZ:=pickZero73_3 (by decide) q1 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨j0,j3⟩
       ·linarith only[f0,vr,ez,erz,w1,w4,w0,uv,ut,m1,w3,q2,j3,j6,j9,q1]
    ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨q0,j6⟩
     ·have mixZ:=pickZero73_3 (by decide) q1 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q6,j9⟩
      ·linarith only[f0,q5,ez,ezr,erz,w1,j1,t7,ut,m1,w3,q2,j9,j6,q1]
    ·rcases h.vCases with q0|⟨q0,j6,f3,g0,g2,g8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j9⟩
      ·have mixZ:=pickZero73_3 (by decide) q1 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨j0,j3⟩
       ·linarith only[f0,q7,ez,q0,w1,re,t8,q5,ut,m1,w3,q2,j3,m0,j9,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j9⟩
      ·have mixZ:=pickZero73_3 (by decide) q1 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨j0,j3⟩
       ·linarith only[f0,q7,ez,w4,w1,vr,w0,uv,ut,m1,w3,q2,j3,j6,j9,q1]
    ·rcases h.vCases with q0|⟨q0,j6,f3,g0,g2,g8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j9⟩
      ·have mixZ:=pickZero73_3 (by decide) q1 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨j0,j3⟩
       ·linarith only[f0,erz,ez,q0,w1,re,t8,q5,ut,m1,w3,q2,j3,m0,j9,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      have jetCostZ:=pickZero73_3 (by decide) q1 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨q6,j9⟩
      ·have mixZ:=pickZero73_3 (by decide) q1 mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨j0,j3⟩
       ·linarith only[f0,erz,ez,w4,w1,vr,w0,uv,ut,m1,w3,q2,j3,j6,j9,q1]
  ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨q7,q3,j8⟩|⟨q7,q3,j8⟩|⟨q7,q3⟩
   ·have mixZ:=pickZero73_4 (by decide) q1 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q5,q4,j1⟩|⟨q5,q4,j1⟩|⟨q5,q4⟩
    ·linarith only[ez,kwz,w1,w4,kz,t6,uv,ut,m1,w3,q2,j1,uk,j8,q1]
    ·linarith only[q4,ez,kwz,w1,w4,kz,t6,uv,ut,w3,q2,j1,uk,j8,q1]
    ·exfalso;linarith only[q7,q5]
   ·have mixZ:=pickZero73_4 (by decide) q1 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q5,q4,j1⟩|⟨q5,q4,j1⟩|⟨q5,q4⟩
    ·linarith only[q3,ez,kwz,w1,w4,kz,t6,uv,ut,w3,q2,j1,uk,j8,q1]
    ·linarith only[q3,ez,kwz,w1,w4,kz,t6,uv,ut,w3,q2,j1,uk,j8,q1]
    ·exfalso;linarith only[q7,q5]
   ·have mixZ:=pickZero73_4 (by decide) q1 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q5,q4,j1⟩|⟨q5,q4,j1⟩|⟨q5,q4⟩
    ·exfalso;linarith only[q5,q7]
    ·exfalso;linarith only[q5,q7]
    ·linarith only[ez,kwz,w1,w4,kz,t6,uv,ut,m1,w3,q2,q4,uk,q3,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.floor;have t6:=h.pay.pos;have t7:=h.q.he.1;have t8:=h.q.he.2;have w1:=h.q.hc;have w3:=h.q.hL;have w4:=h.q.hi;have m1:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q2⟩|⟨q1,q2⟩|⟨q1,q2,g1⟩|⟨q1,q2,g1⟩|⟨q1,q2⟩
  ·rcases hf with q7|q7
   ·rcases costs53 mix hp with ⟨q5,q4⟩|⟨q5,q4,j1⟩|⟨q5,q4,j1⟩|⟨q5,q4⟩
    ·linarith only[w4,q7,ie,uk,w1,t6,h.q.hK,ut,m1,w3,q2,q4,t8,jetCost,hg]
    ·linarith only[h.so,q5,ie,w4,w1,h.b0,q7,t6,uv,ut,m1,w3,q2,j1,t7,jetCost,hg]
    ·exfalso;linarith only[q1,q5]
    ·exfalso;linarith only[q1,q5]
   ·rcases costs53 mix hp with ⟨q5,q4⟩|⟨q5,q4,j1⟩|⟨q5,q4,j1⟩|⟨q5,q4⟩
    ·linarith only[q1,q7,ie,h.so,h.q.ha,w1,h.b0,t7,w4,t6,av,ut,m1,w3,q2,q4,jetCost,hg]
    ·linarith only[h.so,q1,ie,t7,w4,w1,h.b0,av,q7,t6,h.pay.pole.1,un,m1,w3,q2,j1,jetCost,hg]
    ·exfalso;linarith only[q1,q5]
    ·exfalso;linarith only[q1,q5]
  ·rcases hf with q7|q7
   ·rcases costs53 mix hp with ⟨q5,q4⟩|⟨q5,q4,j1⟩|⟨q5,q4,j1⟩|⟨q5,q4⟩
    ·exfalso;linarith only[q1,q5]
    ·linarith only[h.so,q1,w4,w1,h.b0,ie,q7,t6,uv,ut,m1,w3,q2,j1,t7,jetCost,hg]
    ·exfalso;linarith only[q1,q5]
    ·exfalso;linarith only[q1,q5]
   ·rcases costs53 mix hp with ⟨q5,q4⟩|⟨q5,q4,j1⟩|⟨q5,q4,j1⟩|⟨q5,q4⟩
    ·exfalso;linarith only[q1,q5]
    ·linarith only[h.so,q1,ie,t7,w4,w1,h.b0,av,q7,t6,h.pay.pole.1,un,m1,w3,q2,j1,jetCost,hg]
    ·exfalso;linarith only[q1,q5]
    ·exfalso;linarith only[q1,q5]
  ·rcases id hp with q7|⟨q7,q3⟩|q7
   ·exfalso;linarith only[q7,q1]
   ·rcases costs53 mix hp with ⟨q5,q4⟩|⟨q5,q4,j1⟩|⟨q5,q4,j1⟩|⟨q5,q4⟩
    ·exfalso;linarith only[q5,q1]
    ·exfalso;linarith only[q4,q1]
    ·linarith only[t6,h.so,ie,her,w1,h.b0,cm,w4,uv,ut,m1,q3,g1,j1,t7,jetCost,q1]
    ·exfalso;linarith only[q7,q5]
   ·rcases costs53 mix hp with ⟨q5,q4⟩|⟨q5,q4,j1⟩|⟨q5,q4,j1⟩|⟨q5,q4⟩
    ·exfalso;linarith only[q5,q7]
    ·exfalso;linarith only[q4,q7]
    ·exfalso;linarith only[q5,q7]
    ·linarith only[hw,t5,ie,t8,her,w1,av,cm,w4,uv,ut,m1,w3,g1,q4,jetCost,q7]
  ·rcases costs53 mix hp with ⟨q7,q3⟩|⟨q7,q3,j8⟩|⟨q7,q3,j8⟩|⟨q7,q3⟩
   ·exfalso;linarith only[q7,q1]
   ·exfalso;linarith only[q3,q1]
   ·exfalso;linarith only[q7,q1]
   ·linarith only[hw,t5,ie,av,t8,her,w1,ut,cm,uv,w4,m1,w3,g1,q3,jetCost,q1]
  ·rcases costs53 mix hp with ⟨q7,q3⟩|⟨q7,q3,j8⟩|⟨q7,q3,j8⟩|⟨q7,q3⟩
   ·exfalso;linarith only[q7,q1]
   ·exfalso;linarith only[q3,q1]
   ·exfalso;linarith only[q7,q1]
   ·linarith only[hw,t5,ie,av,t8,her,w1,uv,cm,w4,ut,m1,w3,q2,q3,jetCost,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t6:=h.pay.pos;have t7:=h.q.he.1;have w1:=h.q.hc;have w4:=h.q.hi;have w6:=h.q.hr;have w7:=h.q.ha;have m1:=h.cz;have m3:=h.b0;have m4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=w6;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j7|j7
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j7 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q7|q7
    ·have q5:=q7
     have q0:=q7
     obtain ⟨q6,j9⟩:=jetCell
     obtain ⟨j0,j3⟩:=mixCell
     linarith only[hk,t7,m4,w7,q7,w1,m3,ie,w4,t6,av,ut,m1,wax0,wax1,j3,lmu,j9,hg]
    ·rcases nearDiv53 nuq with q5|⟨q5,q4⟩
     ·have q0:=q7
      have q6:=q7
      obtain ⟨j0,j3⟩:=jetCell
      obtain ⟨q9,f7⟩:=mixCell
      linarith only[m4,hk,w4,q7,w1,m3,ie,t6,uv,ut,m1,wax0,wax1,f7,lmu,t7,j3,hg]
     ·have q0:=q7
      have q6:=q7
      obtain ⟨j0,j3⟩:=jetCell
      exfalso;linarith only[j0,q4,hg]
   ·rcases nu with q7|q7
    ·have q5:=q7
     have q0:=q7
     obtain ⟨q6,j9,f4,f6⟩:=jetCell
     obtain ⟨j0,j3,f1,j5⟩:=mixCell
     linarith only[hk,t7,m4,w7,w1,m3,ie,w4,t6,av,ut,m1,wax3,wax0,hg,j5,q0,f6,wax1]
    ·rcases nearDiv53 nuq with q5|⟨q5,q4⟩
     ·have q0:=q7
      have q6:=q7
      obtain ⟨j0,j3,f1,j5⟩:=jetCell
      obtain ⟨q9,f7,y5,y8⟩:=mixCell
      linarith only[m4,hk,w4,w1,m3,ie,t6,uv,ut,m1,wax3,wax0,hg,y8,q6,t7,j5,wax1]
     ·have q0:=q7
      have q6:=q7
      obtain ⟨j0,j3,f1,j5⟩:=jetCell
      exfalso;linarith only[q4,j0,hg]
   ·rcases nu with q7|q7
    ·have q5:=q7
     have q0:=q7
     obtain ⟨q6,j9,f4,f6⟩:=jetCell
     obtain ⟨j0,j3,f1,j5⟩:=mixCell
     linarith only[hk,t7,m4,w7,wax0,w1,m3,ie,w4,t6,av,ut,m1,hg,q7,j5,lmu,f6,wax3]
    ·rcases nearDiv53 nuq with q5|⟨q5,q4⟩
     ·have q0:=q7
      have q6:=q7
      obtain ⟨j0,j3,f1,j5⟩:=jetCell
      obtain ⟨q9,f7,y5,y8⟩:=mixCell
      linarith only[m4,hk,w4,wax0,w1,m3,ie,t6,uv,ut,m1,hg,q7,y8,lmu,t7,j5,wax3]
     ·have q0:=q7
      have q6:=q7
      obtain ⟨j0,j3,f1,j5⟩:=jetCell
      exfalso;linarith only[q4,hg,j0]
   ·rcases nu with q7|q7
    ·have q5:=q7
     have q0:=q7
     obtain ⟨q6,j9,f4⟩:=mixCell
     obtain ⟨j0,j3,f1⟩:=jetCell
     linarith only[hk,re,m4,uk,q7,w1,m3,ie,w4,t6,av,ut,m1,f1,cm,f4,lmu,w6,wax2]
    ·have q5:=q7
     have q0:=q7
     obtain ⟨q6,j9,f4⟩:=mixCell
     obtain ⟨j0,j3,f1⟩:=jetCell
     linarith only[m4,hk,w4,w1,m3,t7,ie,t6,ur,ut,m1,f1,cm,f4,wax0,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q7|q7
   ·rcases nu2 with q5|q5
    ·rcases nu with q0|q0
     ·linarith only[hk,t7,m4,w7,q7,w4,m3,ie,cm,t6,av,ut,m1,y2,w6,y,lmu3,q0,y3,q5,j7]
     ·linarith only[cm,hk,q0,t7,q7,m4,m3,t3,ie,w4,w7,m1,y,t6,w6,lmu3,y2,av,y3,q5,j7]
    ·rcases nu with q0|q0
     ·linarith only[cm,hk,q5,t7,q7,m4,m3,t3,ie,w4,w7,m1,y2,t6,lmu3,w6,y,av,y3,q0,j7]
     ·linarith only[cm,hk,q5,re,q7,m4,m3,uk,ie,w4,ut,m1,y2,t6,w6,y,q0,av,y3,lmu3,j7]
   ·rcases nearDiv53 nuq3 with q5|⟨q5,q4⟩
    ·rcases nu2 with q0|q0
     ·rcases nu with q6|q6
      ·linarith only[cm,hk,q7,t7,q0,m4,m3,w4,ie,t3,w7,m1,q5,t6,lmu2,y,y2,q6,av,y3,j7]
      ·linarith only[cm,hk,q7,t7,q0,m4,m3,t3,ie,w4,w7,m1,y,t6,q5,lmu2,y2,av,y3,q6,j7]
     ·rcases nu with q6|q6
      ·linarith only[cm,hk,q7,t7,q6,m4,m3,t3,ie,w4,w7,m1,y2,t6,lmu,q5,y,av,y3,q0,j7]
      ·linarith only[m4,hk,w4,q7,ie,m3,cm,t6,uv,ut,m1,y2,q5,y,lmu3,q6,t7,y3,q0,j7]
    ·rcases nu2 with q0|q0
     ·rcases nu with q6|q6
      ·linarith only[w6,t7,lmu2,w7,q0,w4,m3,ie,cm,t6,av,ut,m1,m4,y,y2,q6,y3,hk,j7]
      ·linarith only[cm,w6,q6,t7,q0,m4,m3,t3,lmu2,w4,w7,m1,ie,t6,y,y2,av,y3,hk,j7]
     ·rcases nu with q6|q6
      ·linarith only[cm,w6,q0,t7,q6,m4,m3,t3,lmu,w4,w7,m1,ie,t6,y,y2,av,y3,hk,j7]
      ·linarith only[m4,q5,w4,ie,m3,t7,cm,t6,ur,ut,m1,hk,y2,rv,y,q6,y3,q0,j7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t5:=h.pay.floor;have t6:=h.pay.pos;have t7:=h.q.he.1;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w0:=h.q.hv.2;have w1:=h.q.hc;have w3:=h.q.hL;have w4:=h.q.hi;have w7:=h.q.ha;have m1:=h.cz;have m3:=h.b0;have m4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j7|⟨j7,f8⟩|⟨j7,f8⟩|⟨j7,f8⟩
  ·have oneAll:=mainBands73 (by decide) (one j7) (mainY j7) (mainJ j7)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,m3,w0,t9,m4,w7,wax0,hg]
   ·exfalso;linarith only[t9,w7,w0,wax0,m3,hw,m4,high.eq,hg]
   ·obtain ⟨q7,q3,j8⟩:=jetCell
    obtain ⟨q5,q4,j1⟩:=mixCell
    linarith only[hw,t9,ut,av,ie,m4,w1,m3,w7,hg,high.eq,t6,m1,wax1,wax2,j1,j8,wax0]
   ·obtain ⟨q7,q3⟩:=jetCell
    obtain ⟨q5,q4⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (57) with q0|q0
    ·linarith only[q0,high.eq,ie,m3,m4,w1,w7,av,hg,t6,t9,ut,m1,w3,wax1,q4,q3,wax0]
    ·rcases h.uCases with q6|⟨q6,j9,f4,f6,y0⟩
     ·rcases h.highCash64 high with ⟨j0,j3⟩|j0|⟨j0,j3,f1,j5⟩|⟨j0,j3,f1,j5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q9|q9
       ·exfalso;linarith only[j0,q6,q9]
       ·rcases step53 k (70) with q8|q8
        ·linarith only[q6,q9,q8,q0,w1,cm,m4,t9,t6,m3,m1,w3,wax1,q4,ie,q3,wax0]
        ·linarith only[q8,q0,m4,m3,w4,q6,w1,q9,t6,cm,m1,w3,wax1,q4,ie,q3,wax0]
      ·linarith only[q0,high.eq,w4,j0,j7,wax0,t6,ie,t7,ut,m1,w3,wax1,q4,q6,q3,cm]
      ·linarith only[wax0,j3,m4,ie,w1,m3,high.eq,hg,t6,w4,ut,m1,w3,wax1,q4,t7,q3,q6]
      ·exfalso;linarith only[w0,high.eq,m4,t8,hw,m3,f1,hg,t9,wax0]
     ·linarith only[hg,m4,high.eq,f4,uv,w1,m3,wax0,t7,w4,j9,q6,m1,w3,wax1,q4,t6,q3]
   ·obtain ⟨q7,q3,j8,f2⟩:=jetCell
    obtain ⟨q5,q4,j1,f0⟩:=mixCell
    rcases step53 r (102) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (50) with q6|q6
     ·exfalso;linarith only[m3,high.eq,w0,t9,w7,m4,q6,hg,t8,wax0]
     ·exfalso;linarith only[q0,q6,high.eq,m3,w7,t9,m4,hg,ie,wax0]
    ·rcases h.uCases with q6|⟨q6,j9,f4,f6,y0⟩
     ·rcases h.vCases with j0|⟨j0,j3,f1,j5,g9,o0⟩
      ·rcases splitGap53 h.q.hp (by decide) (51) with q9|q9
       ·linarith only[w4,t6,q6,m4,cm,w1,m3,j0,q9,q0,ut,m1,wax1,wax3,f0,f2,wax0]
       ·rcases step53 k (77) with q8|q8
        ·linarith only[m3,t6,q6,q8,w1,m4,ie,cm,q9,ut,m1,wax1,wax3,f0,t9,f2,wax0]
        ·linarith only[cm,q9,t6,q6,w4,w1,j0,t7,ut,m1,wax1,wax3,f0,q8,f2,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (51) with q9|q9
       ·exfalso;linarith only[t8,j3,q9,j5,hg,high.eq,wax0]
       ·linarith only[high.eq,t5,q9,uv,w4,j7,j0,ie,cm,ut,m1,wax1,wax3,f0,j3,f2,wax0]
     ·rcases step53 k (77) with j0|j0
      ·rcases step53 e (0) with q9|q9
       ·exfalso;linarith only[m4,t9,hg,j0,q9,m3,f4,high.eq,ie,wax0]
       ·linarith only[m4,uv,t6,j9,j0,q9,w1,hg,m3,f4,high.eq,q6,m1,wax1,wax3,f0,f2,wax0]
      ·rcases h.fix with q9|⟨q9,f7,y5⟩
       ·exfalso;linarith only[j9,q9]
       ·rcases h.cash67 with q8|⟨q8,f5⟩
        ·exfalso;linarith only[q8,j9]
        ·rcases step53 r (104) with j2|j2
         ·exfalso;linarith only[high.eq,j0,hg,f4,j2,wax0]
         ·linarith only[t6,high.eq,j0,j2,w4,w1,t7,f5,q6,cm,m1,wax1,wax3,f0,uv,f2,wax0]
   ·obtain ⟨q7,q3,j8⟩:=jetCell
    obtain ⟨q5,q4,j1⟩:=mixCell
    rcases step53 r (89) with q0|q0
    ·linarith only[t9,m4,q0,w7,high.eq,w1,m3,t6,hg,ie,av,ut,m1,w3,wax2,j1,j8,wax0]
    ·rcases h.uCases with q6|⟨q6,j9,f4,f6,y0⟩
     ·rcases h.vCases with j0|⟨j0,j3,f1,j5,g9,o0⟩
      ·rcases step53 k (83) with q9|q9
       ·linarith only[ie,t6,t9,q9,w1,m3,cm,q0,m4,q6,ut,m1,w3,wax2,j1,j8,wax0]
       ·linarith only[t7,w4,q0,q6,w1,j0,cm,t6,q9,ut,m1,w3,wax2,j1,j8,wax0]
      ·linarith only[ie,high.eq,w4,m4,j3,t6,w1,j0,m3,hg,q6,ut,m1,w3,wax2,j1,j8,wax0]
     ·linarith only[w4,high.eq,m4,f4,uv,w1,t7,hg,m3,j9,q6,m1,w3,wax2,j1,t6,j8,wax0]
   ·rcases h.mains60 high with ⟨q7,q3⟩|⟨q7,q3,j8,f2⟩|⟨q7,q3,j8,f2⟩|⟨q7,q3,j8,f2,g4⟩|⟨q7,q3,j8,f2,g4⟩
    ·rcases h.cash67 with q5|⟨q5,q4⟩
     ·exfalso;linarith only[q7,q5]
     ·obtain ⟨q0,j6,f3,_⟩:=jetCell
      obtain ⟨q6,j9,f4,_⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (42) with j0|j0
      ·linarith only[t9,w7,t8,high.w2,lm,w1,t5,q4,w0,j0,av,m1,wax1,wax2,f4,f3,wax0]
      ·rcases h.vCases with q9|⟨q9,f7,y5,y8,y9,o4⟩
       ·rcases h.uCases with q8|⟨q8,f5,y1,y6,o2⟩
        ·rcases splitGap53 h.modT (by decide) (42) with j2|j2
         ·rcases step53 k (106) with j4|j4
          ·linarith only[t9,cm,high.eq,j4,ie,j0,j7,lm,q4,j2,q8,m1,wax1,wax2,f4,f3,wax0]
          ·linarith only[j2,w4,t7,wax0,cm,high.eq,w1,q9,q4,j4,q8,m1,wax1,wax2,f4,j0,f3]
         ·rcases step53 k (106) with j4|j4
          ·linarith only[t9,j0,j4,cm,lm,j7,ie,q4,q8,t5,m1,wax1,wax2,f4,high.eq,f3,wax0]
          ·rcases step53 T (174) with g7|g7
           ·rcases splitGap53 h.modT (by decide) (43) with y4|y4
            ·linarith only[j4,y4,cm,t7,j0,q9,w1,high.eq,q4,q8,m1,wax1,wax2,f4,w4,f3,wax0]
            ·exfalso;linarith only[g7,y4,un]
           ·rcases splitGap53 h.modT (by decide) (43) with y4|y4
            ·exfalso;linarith only[q8,y4,g7]
            ·linarith only[j4,q8,cm,j0,t7,w4,w1,q9,t5,y4,m1,wax1,wax2,f4,high.eq,f3,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (43) with j2|j2
         ·linarith only[high.eq,cm,y1,ie,j2,w1,t5,q4,lm,um,m1,wax1,wax2,f4,q9,f3,wax0]
         ·linarith only[t5,cm,high.eq,high.w5,w4,j7,ie,q4,t7,um,m1,wax1,wax2,f4,j2,f3,wax0]
       ·exfalso;linarith only[y9,q7]
    ·obtain ⟨q5,q4,j1,_⟩:=jetCell
     obtain ⟨q0,j6,f3,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (42) with q6|q6
     ·linarith only[f2,av,w0,q3,lm,w1,hg,t8,t3,un,m1,wax1,wax2,f3,q6,j1,wax0]
     ·rcases h.vCases with j0|⟨j0,j3,f1,j5,g9,o0⟩
      ·rcases step53 p (399) with q9|q9
       ·linarith only[f2,high.eq,j0,q9,ie,j7,q3,cm,q7,ut,m1,wax1,wax2,f3,q6,j1,wax0]
       ·linarith only[high.eq,t7,j0,q6,j7,cm,q9,w4,q7,ut,m1,wax1,wax2,f3,q3,j1,wax0]
      ·linarith only[f2,high.eq,high.w2,j0,w4,j7,ie,cm,uv,ut,m1,wax1,wax2,f3,j3,j1,wax0]
    ·obtain ⟨q5,q4,j1,_⟩:=jetCell
     obtain ⟨q0,j6,f3,_⟩:=mixCell
     rcases h.vCases with q6|⟨q6,j9,f4,f6,y0,o5⟩
     ·linarith only[f2,cm,w7,lm,j7,w4,q3,q6,q7,ut,m1,wax1,wax2,f3,high.eq,j1,wax0]
     ·exfalso;linarith only[w4,j8,high.w2,t8,q6,j9]
    ·obtain ⟨q5,q4,j1,_⟩:=jetCell
     obtain ⟨q0,j6,f3,_⟩:=mixCell
     linarith only[f2,w4,cm,high.eq,lm,q3,j7,t7,q7,ut,m1,wax1,wax2,f3,ie,j1,wax0]
    ·obtain ⟨q5,q4,j1,_⟩:=jetCell
     obtain ⟨q0,j6,f3,_⟩:=mixCell
     linarith only[f2,t7,w4,q3,high.eq,j7,cm,lm,q7,ut,m1,wax1,wax2,f3,ie,j1,wax0]
   ·rcases se j7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q7,q3⟩|⟨q7,q3,j8,f2⟩|⟨q7,q3,j8,f2⟩|⟨q7,q3,j8,f2,g4⟩|⟨q7,q3,j8,f2,g4⟩
     ·rcases h.cash67 with q5|⟨q5,q4⟩
      ·exfalso;linarith only[q7,q5]
      ·obtain ⟨q0,j6⟩:=jetCell
       obtain ⟨q6,j9⟩:=mixCell
       linarith only[t5,cm,high.eq,ie,w4,j7,lm,q4,high.w2,t7,av,m1,w3,y7,j9,j6,wax0]
     ·obtain ⟨q5,q4⟩:=jetCell
      obtain ⟨q0,j6⟩:=mixCell
      linarith only[f2,high.eq,w4,q3,t7,j7,cm,ie,q7,ut,m1,w3,y7,j6,high.w2,q4,wax0]
     ·obtain ⟨q5,q4⟩:=jetCell
      obtain ⟨q0,j6⟩:=mixCell
      linarith only[f2,w4,cm,high.w5,high.w2,j7,ie,q7,lm,ut,m1,w3,y7,j6,high.eq,q4,wax0]
     ·obtain ⟨q5,q4⟩:=jetCell
      obtain ⟨q0,j6⟩:=mixCell
      linarith only[f2,w4,t7,high.eq,lm,j7,q3,cm,q7,ut,m1,w3,y7,j6,ie,q4,wax0]
     ·obtain ⟨q5,q4⟩:=jetCell
      obtain ⟨q0,j6⟩:=mixCell
      linarith only[f2,w4,cm,q3,t7,j7,high.eq,lm,q7,ut,m1,w3,y7,j6,ie,q4,wax0]
    ·rcases h.mains60 high with ⟨q7,q3⟩|⟨q7,q3,j8,f2⟩|⟨q7,q3,j8,f2⟩|⟨q7,q3,j8,f2,g4⟩|⟨q7,q3,j8,f2,g4⟩
     ·rcases h.cash67 with q5|⟨q5,q4⟩
      ·exfalso;linarith only[q7,q5]
      ·obtain ⟨q0,j6⟩:=jetCell
       obtain ⟨q6,j9⟩:=mixCell
       linarith only[t5,cm,t7,ie,high.eq,j7,w4,q4,high.w2,lm,av,m1,w3,wax1,j9,j6,ge8]
     ·obtain ⟨q5,q4⟩:=jetCell
      obtain ⟨q0,j6⟩:=mixCell
      linarith only[f2,high.eq,ie,q3,t7,j7,cm,w4,high.w2,q7,ut,m1,w3,wax1,j6,q4,ge8]
     ·obtain ⟨q5,q4⟩:=jetCell
      obtain ⟨q0,j6⟩:=mixCell
      linarith only[f2,ie,cm,high.w5,w4,j7,high.w2,q7,lm,ut,m1,w3,wax1,j6,high.eq,q4,ge8]
     ·obtain ⟨q5,q4⟩:=jetCell
      obtain ⟨q0,j6⟩:=mixCell
      linarith only[f2,lm,t7,high.eq,q3,j7,w4,cm,q7,ut,m1,w3,wax1,j6,ie,q4,ge8]
     ·obtain ⟨q5,q4⟩:=jetCell
      obtain ⟨q0,j6⟩:=mixCell
      linarith only[f2,w4,cm,q3,t7,j7,high.eq,lm,q7,ut,m1,w3,wax1,j6,ie,q4,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,t7,f8,w4,lm,m3,ie,m4,t6,t3,un,m1,w3,y,y2,y3,j7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,f8,t7,w4,lm,high.eq,m3,ie,m4,t6,t3,un,m1,w3,y,y2,y3,j7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,t7,w4,f8,lm,m3,ie,m4,t6,t3,un,m1,w3,y,y2,y3,j7]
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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G1024Psi73psidx1207a0n0R:JRulesB72 .d .psi 1024 ⟨1830247494656,1830247494656,-3210240000000,490760214780,1114359785220,-1605120000000,-284135471876,0,1385830248753,0,29315328000,-83248419328,-664978885213,43524043979,63588337423,0,1730852477⟩ 65841310538 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pos;have t7:=h.q.he.1;have t8:=h.q.he.2;have t9:=h.q.hv.1;have w0:=h.q.hv.2;have w1:=h.q.hc;have w3:=h.q.hL;have w4:=h.q.hi;have w6:=h.q.hr;have m0:=h.limit;have m1:=h.cz;have m3:=h.b0;have m4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 1024≤z ∨ 4*(k-r+w)≤ -3*1024 ∨ (4*(k-r+w)= -2*1024 ∧ 4*1024≤yJ ∧ -4*1024≤yW) ∨ (4*(k-r+w)= -1024 ∧ 2*1024≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q2,g1,g6⟩|⟨q1,q2⟩|⟨q1,q2⟩|⟨q1,q2⟩|⟨q1,q2⟩
  ·have mixZ:=pickZero73_0 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q3,j8,f2⟩|⟨q7,q3,j8,f2,g4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
    ·linarith only[q1,erz,ezr,w1,w4,t6,q5,un,m1,q2,g6,f2,bzero]
    ·linarith only[q1,erz,ezr,w1,w4,t6,bone,un,m1,q2,g6,f2,q5]
   ·linarith only[q1,erz,ezr,w1,w4,t6,bone,un,q2,g6,g4,bzero,f2]
  ·have mixZ:=pickZero73_1 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q3⟩|⟨q7,q3,j8⟩
   ·rcases h.zeros60 with ⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩
    ·linarith only[q4,hz.hw,t9,az,w6,w1,erz,w0,bone,ezr,m1,w3,q2,q3,q5,q1]
    ·linarith only[rb,m0,ez,ezr,w0,w1,q4,uv,q5,m1,w3,q2,q3,w4,bzero,q1]
    ·linarith only[f0,erz,t7,w1,ezr,w6,q5,ut,m1,w3,q2,q3,m0,bzero,q1]
    ·rcases h.vCases with q0|⟨q0,j6,f3,g0,g2,g8⟩
     ·rcases h.zero66 with q6|q6|q6|q6
      ·exfalso;linarith only[q6,q5]
      ·exfalso;linarith only[q4,q6]
      ·rcases h.zero67 with j0|j0|j0|⟨j0,j3⟩|j0|j0|j0
       ·exfalso;linarith only[j0,q5]
       ·exfalso;linarith only[q4,j0]
       ·linarith only[w6,erz,t7,w1,ezr,j0,q5,ut,m1,w3,q2,q3,m0,bzero,q1]
       ·linarith only[m0,j3,t7,erz,w1,ezr,q5,un,m1,w3,q2,q3,bzero,q1]
       ·linarith only[f0,j0,erz,w6,w1,ezr,av,t7,q5,un,m1,w3,q2,q3,bzero,q1]
       ·linarith only[j0,erz,t7,w1,ezr,m0,q5,un,m1,w3,q2,q3,bzero,q1]
       ·linarith only[j0,erz,m0,t7,w1,ezr,w6,q5,un,m1,w3,q2,q3,bzero,q1]
      ·rcases h.zero67 with j0|j0|j0|⟨j0,j3⟩|j0|j0|j0
       ·exfalso;linarith only[j0,q5]
       ·exfalso;linarith only[q4,j0]
       ·linarith only[w4,av,t7,ezr,w1,q6,j0,q5,ut,m1,w3,q2,q3,erz,bzero,q1]
       ·linarith only[re,t7,j0,q6,erz,w1,q0,w4,q5,ut,m1,w3,q2,q3,bzero,q1]
       ·linarith only[f0,j0,h.q.ha,erz,t7,w1,av,ezr,q5,w6,m1,w3,q2,q3,bzero,q1]
       ·linarith only[j0,q6,erz,ezr,t7,w1,un,w4,q5,m1,w3,q2,q3,bzero,q1]
       ·linarith only[j0,q6,w4,erz,w6,w1,q0,j1,q5,ut,m1,w3,q2,q3,bzero,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[f0,vr,ez,erz,w1,w4,w0,q5,ut,m1,w3,q2,q3,j6,bzero,q1]
    ·linarith only[f0,ut,ez,ezr,erz,w1,j1,t7,q5,m1,w3,q2,q3,av,bzero,q1]
    ·rcases h.vCases with q0|⟨q0,j6,f3,g0,g2,g8⟩
     ·rcases h.noGPay with q6|⟨q6,j9⟩|q6
      ·exfalso;linarith only[m4,hz.hw,t7,q6,w0,m3,az,t9,q1]
      ·exfalso;linarith only[q6,q5]
      ·rcases h.zero67 with j0|j0|j0|⟨j0,j3⟩|j0|j0|j0
       ·exfalso;linarith only[j0,q5]
       ·exfalso;linarith only[j0,q4]
       ·linarith only[m0,ezr,w6,w1,j0,t7,q5,ut,m1,w3,q2,q3,erz,bzero,q1]
       ·linarith only[j3,erz,t7,w1,m0,ezr,q5,un,m1,w3,q2,q3,bzero,q1]
       ·linarith only[f0,j0,t7,w6,w1,erz,w4,q0,q5,ut,m1,w3,q2,q3,bzero,q1]
       ·linarith only[j0,re,w6,w1,erz,m0,q0,q5,ut,m1,w3,q2,q3,bzero,q1]
       ·linarith only[j0,m0,t7,w1,erz,w6,q0,q5,ut,m1,w3,q2,q3,bzero,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      rcases h.noGPay with q6|⟨q6,j9⟩|q6
      ·exfalso;linarith only[vw,t7,vr,w0,j1,q0,q6,q1]
      ·exfalso;linarith only[q6,q5]
      ·rcases h.zero67 with j0|j0|j0|⟨j0,j3⟩|j0|j0|j0
       ·exfalso;linarith only[j0,q5]
       ·exfalso;linarith only[j0,q4]
       ·linarith only[f0,w4,ezr,q0,w1,vr,j0,un,q5,m1,w3,q2,q3,j6,bzero,q1]
       ·linarith only[f0,j3,t7,ez,w1,vr,w4,uv,q5,m1,w3,q2,q3,j6,bzero,q1]
       ·linarith only[f0,j0,ez,vr,w1,w4,w0,uv,q5,m1,w3,q2,q3,j6,bzero,q1]
       ·linarith only[j0,vr,ez,w0,w1,w4,f0,uv,q5,m1,w3,q2,q3,j6,bzero,q1]
       ·linarith only[j0,f0,ez,w1,w4,w0,j6,uv,q5,m1,w3,q2,q3,vr,bzero,q1]
    ·rcases h.vCases with q0|⟨q0,j6,f3,g0,g2,g8⟩
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j9⟩|q6|q6|q6
      ·exfalso;linarith only[q5,q6]
      ·exfalso;linarith only[q6,q4]
      ·linarith only[q6,t7,w1,w6,m0,ezr,q5,ut,m1,w3,q2,q3,erz,bzero,q1]
      ·linarith only[j9,t7,m0,w1,ezr,erz,q5,un,m1,w3,q2,q3,bzero,q1]
      ·linarith only[f0,q6,q0,w1,erz,w6,q5,ut,m1,w3,q2,q3,t7,bzero,q1]
      ·linarith only[q6,w6,q0,m0,w1,erz,q5,ut,m1,w3,q2,q3,re,bzero,q1]
      ·linarith only[q6,q0,m0,w1,erz,w6,q5,ut,m1,w3,q2,q3,t7,bzero,q1]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      linarith only[f0,erz,ez,vr,w0,w1,w4,q5,ut,m1,w3,q2,q3,j6,bzero,q1]
   ·linarith only[q3,ezr,w1,erz,w0,um,bone,rb,w3,q2,j8,t9,bzero,q1]
  ·have mixZ:=pickZero73_2 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q3⟩
   ·rcases h.zeros60 with ⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩
    ·linarith only[q4,hz.hw,t9,az,w6,w1,erz,w0,bone,ezr,m1,w3,q2,q3,q5,q1]
    ·linarith only[rb,m0,ez,ezr,w0,w1,q4,uv,q5,m1,w3,q2,q3,w4,bzero,q1]
    ·linarith only[f0,erz,t7,w1,ezr,w6,q5,ut,m1,w3,q2,q3,m0,bzero,q1]
    ·linarith only[f0,ezr,ez,erz,w1,w4,w0,un,q5,m1,w3,q2,q3,m0,bzero,q1]
    ·linarith only[f0,ut,ez,ezr,erz,w1,j1,t7,q5,m1,w3,q2,q3,av,bzero,q1]
    ·linarith only[f0,rb,ez,ezr,w0,w1,m0,un,q5,m1,w3,q2,q3,w4,bzero,q1]
    ·linarith only[f0,erz,ez,ezr,w0,w1,m0,un,q5,m1,w3,q2,q3,w4,bzero,q1]
  ·have mixZ:=pickZero73_3 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q3⟩
   ·linarith only[rb,ezr,w1,erz,w0,um,bone,m1,w3,q2,q3,t9,bzero,q1]
  ·have mixZ:=pickZero73_4 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q7,q3,j8⟩|⟨q7,q3,j8⟩|⟨q7,q3⟩
   ·linarith only[ez,kwz,w1,w4,kz,t6,uv,bone,m1,w3,q2,j8,uk,bzero,q1]
   ·linarith only[q3,ez,kwz,w1,w4,kz,t6,uv,bone,w3,q2,j8,uk,bzero,q1]
   ·rcases cashZ with q5|q5|⟨q5,q4,j1⟩|⟨q5,q4⟩|q5
    ·rcases h.vCases with q0|⟨q0,j6,f3,g0,g2,g8⟩
     ·rcases h.fix with q6|⟨q6,j9,f4⟩
      ·rcases splitGap53 h.q.hp (by decide) (255) with j0|j0
       ·exfalso;linarith only[kwz,j0,t9,ez,q7]
       ·rcases splitMultiple53 hb0 (by decide) (-3) with q9|q9
        ·linarith only[t8,q5,ut,w1,w4,h.q.hK,t6,q6,q0,kwz,w3,q2,q3,bzero,q9]
        ·rcases h.zeros60 with ⟨q8,f5⟩|⟨q8,f5⟩|⟨q8,f5,y1,y6⟩|⟨q8,f5,y1,y6⟩|⟨q8,f5,y1,y6⟩|⟨q8,f5,y1,y6⟩|⟨q8,f5,y1,y6⟩
         ·exfalso;linarith only[q8,q6]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j2|j2
          ·rcases step53 r (512) with j4|j4
           ·linarith only[q6,j4,q5,q0,w1,h.q.hK,w4,t6,ut,j0,w3,q2,q3,bzero]
           ·linarith only[q0,t8,q5,ay,w1,f5,w4,t6,q6,ut,j4,w3,q2,q3,j2,bzero,q9]
          ·rcases step53 k (0) with j4|j4
           ·rcases step53 r (512) with g7|g7
            ·linarith only[q0,q5,g7,w1,q6,w4,t6,uk,ut,j0,w3,q2,q3,bzero]
            ·linarith only[j4,m4,ez,q5,t9,w1,m3,t6,q6,ut,g7,w3,q2,q3,bzero,q9]
           ·linarith only[q0,ez,q5,w4,w1,j4,t6,q6,ut,j0,w3,q2,q3,bzero]
         ·linarith only[ez,q0,m4,q5,w1,m3,y1,h.pay.floor,q6,ut,f5,w3,q2,q3,t8,bzero,q7]
         ·linarith only[y6,w4,m4,q5,w1,m3,y1,q0,q6,ut,f5,w3,q2,q3,t8,bzero,q7]
         ·linarith only[ez,q0,m4,q5,w1,m3,y1,h.pay.floor,q6,ut,f5,w3,q2,q3,t8,bzero,q7]
         ·linarith only[t8,q0,m4,q5,w1,m3,y6,y1,q6,ut,f5,w3,q2,q3,w4,bzero,q7]
         ·linarith only[t8,q0,m4,q5,w1,m3,y6,y1,q6,ut,f5,w3,q2,q3,bzero,q7]
      ·rcases h.uCases with j0|⟨j0,j3,f1,j5,g9⟩
       ·rcases splitGap53 h.q.hp (by decide) (255) with q9|q9
        ·exfalso;linarith only[kwz,t9,q9,ez,q7]
        ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
         ·exfalso;linarith only[q6,j0,q8]
         ·linarith only[q8,un,h.q.hK,q5,q0,w1,w4,t6,bone,q9,w3,q2,q3,t8]
       ·rcases splitGap53 h.q.hp (by decide) (255) with q9|q9
        ·exfalso;linarith only[kwz,ez,q9,t9,q7]
        ·linarith only[f1,q9,q5,bone,w1,g9,f4,ut,q0,ez,w3,q2,q3,um,t8,q7]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
      rcases h.neg hz with q6|⟨q6,j9⟩
      ·linarith only[q6,ez,q5,w4,w1,m3,m4,t6,q0,g2,w3,q2,q3,uv,bzero,q7]
      ·rcases splitGap53 h.q.hp (by decide) (256) with j0|j0
       ·exfalso;linarith only[q0,j9,ve,j0,q7]
       ·linarith only[ez,g2,q5,w4,w1,q0,t6,uv,j0,w3,q2,q3,bzero,kz]
    ·linarith only[ez,kwz,w1,w4,kz,t6,uv,bone,m1,w3,q2,q3,uk,bzero,q5]
    ·linarith only[ez,kwz,w1,w4,kz,t6,uv,bone,m1,w3,q2,j1,uk,q7,bzero]
    ·exfalso;linarith only[q5,q7]
    ·exfalso;linarith only[q5,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.floor;have t6:=h.pay.pos;have t8:=h.q.he.2;have w0:=h.q.hv.2;have w1:=h.q.hc;have w3:=h.q.hL;have w4:=h.q.hi;have m1:=h.cz;have m3:=h.b0;have m4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q2⟩|⟨q1,q2⟩|⟨q1,q2,g1⟩|⟨q1,q2,g1⟩|⟨q1,q2⟩
  ·rcases costs53 mix hp with ⟨q7,q3⟩|⟨q7,q3,j8⟩|⟨q7,q3,j8⟩|⟨q7,q3⟩
   ·rcases hf with q5|q5
    ·linarith only[w4,q5,t8,h.q.hK,w1,w0,t6,uv,bone,m1,w3,q2,q3,bzero,hg]
    ·linarith only[q1,q5,t8,m4,w4,w1,m3,w0,av,t6,bone,un,m1,w3,q2,q3,bzero,hg]
   ·rcases hf with q5|q5
    ·linarith only[m4,q1,t8,w4,w0,w1,m3,q5,t6,uv,bone,m1,w3,q2,j8,bzero,hg]
    ·linarith only[m4,q1,t8,w0,w4,w1,m3,av,q5,t6,bone,un,m1,w3,q2,j8,bzero,hg]
   ·exfalso;linarith only[q1,q7]
   ·exfalso;linarith only[q1,q7]
  ·rcases costs53 mix hp with ⟨q7,q3⟩|⟨q7,q3,j8⟩|⟨q7,q3,j8⟩|⟨q7,q3⟩
   ·exfalso;linarith only[q1,q7]
   ·rcases hf with q5|q5
    ·linarith only[m4,q1,w0,w4,w1,m3,t8,q5,t6,uv,bone,m1,w3,q2,j8,bzero,hg]
    ·linarith only[m4,q1,t8,w0,w4,w1,m3,av,q5,t6,bone,un,m1,w3,q2,j8,bzero,hg]
   ·exfalso;linarith only[q1,q7]
   ·exfalso;linarith only[q1,q7]
  ·rcases costs53 mix hp with ⟨q7,q3⟩|⟨q7,q3,j8⟩|⟨q7,q3,j8⟩|⟨q7,q3⟩
   ·exfalso;linarith only[q7,q1]
   ·exfalso;linarith only[q3,q1]
   ·rcases h.vCases with q5|⟨q5,q4,j1,f0,g5,o6⟩
    ·rcases hf with q0|q0
     ·linarith only[t6,m4,q0,t8,q5,w1,m3,hg,w0,bone,m1,q3,g1,j8,um,bzero,q7]
     ·rcases h.uCases with q6|⟨q6,j9,f4,f6,y0⟩
      ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
       ·rcases step53 k (512) with q9|q9
        ·linarith only[t6,her,cm,q9,w1,m3,q6,q1,q5,ef,j0,m1,q3,g1,j8,bzero,w4]
        ·linarith only[t6,her,q5,t8,w4,q9,q6,cm,w1,j0,m1,q3,g1,j8,bzero,q7]
       ·linarith only[j0,her,q5,t8,w4,ef,m3,cm,bone,un,t6,m1,q3,g1,j8,w1,q1]
      ·rcases splitGap53 h.q.hp (by decide) (512) with j0|j0
       ·exfalso;linarith only[j0,q0,hw,f4,hg,t8]
       ·linarith only[cm,w1,q5,t8,j0,m4,m3,w4,bone,um,m1,q3,g1,j8,t6,bzero,q7]
    ·rcases hf with q0|q0
     ·linarith only[t6,m4,q0,t8,w1,m3,w4,hg,w0,uv,g5,m1,q3,g1,j8,bzero,q7]
     ·rcases step53 r (1025) with q6|q6
      ·exfalso;linarith only[q0,f0,q4,hg,q6,q7]
      ·rcases splitGap53 h.q.hp (by decide) (512) with j0|j0
       ·exfalso;linarith only[j0,t8,q6]
       ·rcases step53 k (514) with q9|q9
        ·exfalso;linarith only[ie,w4,q9,f0,j0,q5,q1]
        ·linarith only[t8,cm,w1,ie,q9,t6,j0,w4,uv,g5,m1,q3,g1,j8,bzero,q7]
   ·linarith only[hw,t5,ie,t8,her,w1,av,cm,w4,uv,bone,m1,w3,g1,q3,bzero,q7]
  ·rcases costs53 mix hp with ⟨q7,q3⟩|⟨q7,q3,j8⟩|⟨q7,q3,j8⟩|⟨q7,q3⟩
   ·exfalso;linarith only[q7,q1]
   ·exfalso;linarith only[q3,q1]
   ·exfalso;linarith only[q7,q1]
   ·linarith only[hw,t5,ie,av,t8,her,w1,bone,cm,uv,w4,m1,w3,g1,q3,bzero,q1]
  ·rcases costs53 mix hp with ⟨q7,q3⟩|⟨q7,q3,j8⟩|⟨q7,q3,j8⟩|⟨q7,q3⟩
   ·exfalso;linarith only[q7,q1]
   ·exfalso;linarith only[q3,q1]
   ·exfalso;linarith only[q7,q1]
   ·linarith only[hw,t5,ie,av,t8,her,w1,uv,cm,w4,bone,m1,w3,q2,q3,bzero,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pos;have t8:=h.q.he.2;have w0:=h.q.hv.2;have w1:=h.q.hc;have w4:=h.q.hi;have m1:=h.cz;have m3:=h.b0;have m4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j7|j7
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j7 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q7,q3⟩:=mixCell
    rcases nu with q5|q5
    ·have q0:=q5
     linarith only[hk,w0,m4,w4,q5,w1,m3,t8,av,t6,bone,un,m1,q7,wax1,q3,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with q0|⟨q0,j6⟩
     ·have q6:=q5
      linarith only[m4,hk,w0,w4,q5,w1,m3,t8,t6,uv,bone,m1,q7,wax1,q3,lmu,bzero,hg]
     ·have q6:=q5
      linarith only[m4,q0,w0,w4,hk,w1,m3,t6,uv,bone,m1,t8,wax1,q3,q7,q6,bzero,hg]
   ·obtain ⟨q7,q3,j8,f2⟩:=mixCell
    rcases nu with q5|q5
    ·have q0:=q5
     linarith only[hk,w0,m4,w4,w1,m3,t8,av,t6,bone,un,m1,wax3,q7,hg,f2,q0,bzero,wax1]
    ·rcases nearDiv53 nuq with q0|⟨q0,j6⟩
     ·linarith only[m4,hk,w0,w4,q5,w1,m3,t8,t6,uv,bone,m1,wax3,lmu,cm,f2,bzero,q0]
     ·have q6:=q5
      linarith only[m4,w0,w4,hk,w1,m3,t8,t6,uv,bone,m1,wax3,q7,hg,f2,q0,q6,bzero]
   ·obtain ⟨q7,q3,j8,f2⟩:=mixCell
    rcases nu with q5|q5
    ·have q0:=q5
     linarith only[hk,w0,m4,w4,q7,w1,m3,t8,av,t6,bone,un,m1,hg,q5,f2,lmu,bzero,wax3]
    ·rcases nearDiv53 nuq with q0|⟨q0,j6⟩
     ·linarith only[m4,hk,w0,w4,q0,w1,m3,t8,t6,uv,bone,m1,cm,q5,f2,lmu,bzero,wax3]
     ·have q6:=q5
      linarith only[m4,w0,w4,q7,w1,m3,t8,t6,uv,bone,m1,hg,hk,f2,q0,q6,bzero,wax3]
   ·obtain ⟨q7,q3,j8⟩:=mixCell
    rcases nu with q5|q5
    ·linarith only[hk,w0,m4,w4,q5,w1,m3,t8,av,t6,bone,uv,m1,rv,cm,j8,lmu,bzero,wax2]
    ·have q0:=q5
     have q6:=q5
     obtain ⟨j0,j3,f1⟩:=jetCell
     rcases h.vCases with q9|⟨q9,f7,y5,y8,y9,o4⟩
     ·rcases nearDiv53 nuq with q8|⟨q8,f5⟩
      ·linarith only[m4,hk,w0,q9,q5,w1,m3,t8,t6,bone,m1,j8,wax0,q8,um,cm,bzero,wax2]
      ·have j2:=q8
       have f9:=f5
       have j4:=q8
       have g3:=f5
       rcases splitGap53 h.modT (by decide) (0) with g7|g7
       ·rcases step53 k (0) with y4|y4
        ·rcases h.uCases with o1|⟨o1,t0,o8,t1,t2⟩
         ·rcases step53 i (0) with o7|o7
          ·linarith only[re,h.q.he.1,hk,w1,m3,m4,o1,t6,g7,m1,j8,wax0,y4,cm,o7,bzero,wax2]
          ·linarith only[m4,re,o1,ie,w1,m3,hk,t6,g7,m1,j8,wax0,o7,t8,cm,bzero,wax2]
         ·linarith only[g7,t2,um,w1,t8,ie,t6,t1,y4,m1,j8,wax0,hk,cm,bzero,wax2]
        ·rcases h.fix with o1|⟨o1,t0,o8⟩
         ·linarith only[hk,q9,w1,w4,t6,o1,m1,j8,wax0,y4,t8,cm,ue,bzero,wax2]
         ·linarith only[av,q9,w1,o1,bone,ur,g7,y4,m1,j8,wax0,t8,o8,hk,cm,w4,wax2]
       ·linarith only[re,q9,hk,w1,m3,m4,w4,t6,bone,un,m1,j8,wax0,g7,t8,cm,wax2]
     ·have vr:=hv q9
      rcases nearDiv53 nuq with q8|⟨q8,f5⟩
      ·linarith only[m4,hk,w0,q5,w1,m3,w4,t8,t6,uv,y9,m1,j8,wax0,q8,cm,bzero,wax2]
      ·have j2:=q8
       have f9:=f5
       have j4:=q8
       have g3:=f5
       rcases splitGap53 h.q.hp (by decide) (0) with g7|g7
       ·exfalso;linarith only[vr,t8,g7]
       ·rcases step53 k (2) with y4|y4
        ·exfalso;linarith only[y8,g7,y4,w4,ie,hk,q9]
        ·linarith only[g7,t8,w1,hk,q9,t6,uv,w4,m1,j8,wax0,y4,y9,cm,bzero,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q7|q7
   ·rcases nu with q5|q5
    ·linarith only[hk,w0,m4,w4,q7,av,m3,t8,cm,t6,bone,un,m1,y2,y,hL,lmu2,q5,bzero,j7]
    ·linarith only[cm,hk,w0,q5,q7,m4,m3,bone,t8,w4,un,m1,y,t6,lmu2,lmu,y2,av,bzero,j7]
   ·rcases nu with q5|q5
    ·linarith only[cm,hk,w0,q7,q5,m4,m3,bone,t8,w4,uv,m1,y2,t6,lmu,rv,y,av,bzero,j7]
    ·linarith only[m4,hk,w4,q7,t8,m3,cm,t6,uv,bone,m1,y2,rv,y,lmu2,q5,ue,bzero,j7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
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
  rcases h.bucket hg with j7|⟨j7,f8⟩|⟨j7,f8⟩|⟨j7,f8⟩
  ·have fresh73:4*(k-r+w)≤2*1024 ∨ 4*(k-r+w)=3*1024 ∧ -3*1024≤yW ∨ 4*1024≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl j7
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one j7) (mainY j7) (mainJ j7)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨q7,q3,j8⟩:=mixCell
    rcases h.vCases with q5|⟨q5,q4,j1,f0,g5,o6⟩
    ·rcases h.uCases with q0|⟨q0,j6,f3,g0,g2⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
      ·rcases step53 r (1023) with j0|j0
       ·exfalso;linarith only[h.so,h.q.hv.1,h.q.hv.2,h.b0,h.q.ha,hg,j0,high.eq,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (511) with q9|q9
        ·exfalso;linarith only[q9,h.q.he.2,j0]
        ·exfalso;linarith only[h.q.hv.1,h.so,ie,h.b0,q9,hw,h.q.hv.2,wax0]
      ·rcases step53 r (1023) with j0|j0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.q.ha,hg,high.eq,h.so,j0,wax0]
       ·linarith only[q6,h.b0,bone,un,cm,j0,h.q.hc,h.q.he.2,h.q.hv.2,h.pay.pos,hw,h.cz,wax1,wax2,j8,h.so,wax0]
     ·exfalso;linarith only[h.b0,h.q.hv.1,h.so,f3,hg,h.q.hv.2,high.eq,hw,wax0]
    ·exfalso;linarith only[f0,q4,hg,high.eq,hw,wax0]
   ·obtain ⟨q7,q3⟩:=mixCell
    rcases fresh73 with q5|⟨q5,q4⟩|q5
    ·exfalso;linarith only[q5,wax0]
    ·linarith only[h.q.he.2,high.eq,av,h.so,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.pay.pos,hg,bone,un,h.cz,h.q.hL,wax1,q4,bzero,wax0]
    ·exfalso;linarith only[wax0,q5]
   ·obtain ⟨q7,q3,j8,f2⟩:=mixCell
    linarith only[h.b0,high.eq,h.so,h.q.hv.2,h.q.hi,h.q.hc,h.q.he.2,h.pay.pos,hg,av,bone,un,h.cz,wax1,wax3,f2,bzero,wax0]
   ·obtain ⟨q7,q3,j8⟩:=mixCell
    rcases h.vCases with q5|⟨q5,q4,j1,f0,g5,o6⟩
    ·rcases h.uCases with q0|⟨q0,j6,f3,g0,g2⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
      ·rcases splitGap53 h.q.hp (by decide) (357) with j0|j0
       ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,j0,wax0]
       ·linarith only[hg,high.eq,la,h.q.he.2,q0,j0,h.q.hc,h.b0,q6,h.pay.pos,av,q5,h.cz,h.q.hL,wax2,j8,bzero,wax0]
      ·linarith only[la,h.q.hv.2,q5,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,q6,un,bone,h.cz,h.q.hL,wax2,j8,h.q.he.2,wax0]
     ·linarith only[q5,h.so,h.pay.pos,h.q.hi,f3,high.eq,h.q.hc,hg,h.q.he.2,bone,um,h.cz,h.q.hL,wax2,j8,h.b0,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (358) with q0|q0
     ·exfalso;linarith only[f0,q4,high.eq,h.q.he.2,hg,q0,wax0]
     ·linarith only[high.eq,h.pay.pos,ie,j7,q0,q5,uv,h.q.hi,cm,g5,h.cz,h.q.hL,wax2,j8,q4,bzero,wax0]
   ·obtain ⟨q7,q3,j8,_⟩:=mixCell
    rcases h.mains60 high with ⟨q5,q4⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0,g5⟩|⟨q5,q4,j1,f0,g5⟩
    ·linarith only[q4,av,h.q.hv.2,high.w2,lm,j7,h.q.he.2,cm,high.eq,bone,h.cz,wax1,wax2,j8,uv,q5,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (340) with q0|q0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,lm,hg,h.q.he.2,q0]
     ·rcases h.vCases with q6|⟨q6,j9,f4,f6,y0,o5⟩
      ·rcases step53 a (0) with j0|j0
       ·rcases step53 k (853) with q9|q9
        ·rcases step53 r (682) with q8|q8
         ·exfalso;linarith only[h.q.ha,q8,high.eq,q4,hg,q0]
         ·exfalso;linarith only[q8,j0,high.eq,j7,q9,wax0]
        ·rcases step53 p (3394) with q8|q8
         ·linarith only[f0,high.eq,q8,av,j0,cm,j7,h.q.he.2,q9,q5,un,h.cz,wax1,wax2,j8,bzero,wax0]
         ·linarith only[j1,high.eq,av,h.q.ha,h.q.hi,h.q.hc,cm,q8,h.q.he.2,q5,q6,h.cz,wax1,wax2,j8,bzero,wax0]
       ·rcases step53 p (3358) with q9|q9
        ·linarith only[f0,h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,j7,q4,cm,q5,ut,h.cz,wax1,wax2,j8,q9,bzero,wax0]
        ·rcases step53 i (0) with q8|q8
         ·linarith only[f0,j0,cm,lm,high.eq,j1,j7,q8,q5,ut,h.cz,wax1,wax2,j8,q6,bzero,wax0]
         ·linarith only[q4,high.eq,q8,q6,cm,h.q.hc,j0,q9,h.q.he.2,q5,ut,h.cz,wax1,wax2,j8,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (341) with j0|j0
       ·exfalso;linarith only[j0,q6,j9,high.eq,hg,h.q.hv.2,high.w2,h.q.he.2]
       ·linarith only[f0,ie,h.q.he.2,high.eq,j7,h.q.hi,cm,j0,uv,q5,h.cz,wax1,wax2,j8,j9,bzero,wax0]
    ·rcases h.vCases with q0|⟨q0,j6,f3,g0,g2,g8⟩
     ·rcases step53 i (0) with q6|q6
      ·rcases step53 k (853) with j0|j0
       ·exfalso;linarith only[q6,j0,j7,q0,q4,high.eq,lm,wax0]
       ·rcases step53 p (3394) with q9|q9
        ·rcases step53 a (0) with q8|q8
         ·exfalso;linarith only[f0,j0,q6,wax0,q8,q9,j7,q0,h.q.he.2,high.eq]
         ·linarith only[f0,h.q.hi,q8,wax0,h.q.hc,q0,h.q.he.2,high.eq,q5,ut,h.cz,wax1,wax2,j8,j0,bzero,cm]
        ·linarith only[h.q.he.2,hg,q9,h.q.hi,j0,h.q.hc,av,h.q.ha,high.eq,q5,q0,h.cz,wax1,wax2,j8,bzero,wax0]
      ·exfalso;linarith only[q6,h.q.he.2,q4,q0]
     ·exfalso;linarith only[h.q.hi,j1,high.w2,h.q.he.2,q0,j6]
    ·linarith only[f0,j1,h.q.he.2,high.eq,lm,j7,q4,cm,q5,ut,h.cz,wax1,wax2,j8,ie,bzero,wax0]
    ·linarith only[f0,h.q.he.2,cm,q4,high.eq,j7,j1,lm,q5,ut,h.cz,wax1,wax2,j8,ie,bzero,wax0]
   ·rcases se j7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q7,q3⟩:=mixCell
     rcases h.mains60 high with ⟨q5,q4⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0,g5⟩|⟨q5,q4,j1,f0,g5⟩
     ·linarith only[q4,av,h.q.hv.2,high.w2,h.q.he.2,j7,lm,cm,high.eq,bone,h.cz,h.q.hL,y7,q3,uv,q5,wax0]
     ·linarith only[f0,high.eq,q5,h.q.he.2,h.q.hv.1,j1,j7,cm,ut,h.cz,h.q.hL,y7,q3,high.w2,bzero,wax0]
     ·rcases h.vCases with q0|⟨q0,j6,f3,g0,g2,g8⟩
      ·linarith only[f0,cm,h.q.ha,lm,j7,h.q.he.2,q4,q0,q5,ut,h.cz,h.q.hL,y7,q3,high.eq,bzero,wax0]
      ·exfalso;linarith only[h.q.hi,j1,high.w2,h.q.he.2,q0,j6]
     ·linarith only[f0,j1,h.q.he.2,high.eq,lm,j7,q4,cm,q5,ut,h.cz,h.q.hL,y7,q3,ie,bzero,wax0]
     ·linarith only[f0,j1,cm,q4,h.q.he.2,j7,high.eq,lm,q5,ut,h.cz,h.q.hL,y7,q3,ie,bzero,wax0]
    ·obtain ⟨q7,q3⟩:=mixCell
     linarith only[ge8,h.pay.floor,lm,bone,h.q.hv.2,h.q.hc,h.q.he.2,cm,high.w2,av,high.eq,h.cz,h.q.hL,wax1,q3,uv,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,f8,high.w2,h.q.hv.2,h.b0,h.q.he.2,h.so,h.pay.pos,h.q.hi,bone,h.cz,h.q.hL,y,y2,bzero,j7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,f8,la,high.w2,h.q.hv.2,high.eq,h.b0,h.q.he.2,h.so,h.pay.pos,h.q.hi,bone,h.cz,h.q.hL,y,y2,bzero,j7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,la,high.w2,f8,h.q.hv.2,h.b0,h.q.he.2,h.so,h.pay.pos,h.q.hi,bone,h.cz,h.q.hL,y,y2,bzero,j7]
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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
private theorem CJet73x53geFarG32Psi73skipzx253a0n0sb {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G32Psi73skipzx253a0n0sb:JRulesB72 .z .skip 32 ⟨18666571417656166557095648577405890760992741488320,13874343944826351337935185181537213605537435784672,-21654160180127373285597870871375522162850597302368,4221330806488227177651030185454330296604158150796,9474534026752579802399593405771925834512730983620,-13695864833240806980050623591226256131116889134416,623825718949335594214829683205102425619028023532,0,3220486913208902750889507338737269011533209460980,15847650360387666982588602426300984666991773883808,331510930880240637241902731589935023695235666368,383431450969440548729175662448677734753664306280,-9237557228616493477926114462882387659433130562916,0,1228526998714164682868357654523370491640438047325,314075325020487658379514440829091546284125490654,102685473474449156175269468139432230082013978556⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t6:=h.pay.pos;have t7:=h.q.he.1;have t9:=h.q.hv.1;have w0:=h.q.hv.2;have w1:=h.q.hc;have w3:=h.q.hL;have w4:=h.q.hi;have w6:=h.q.hr;have w8:=h.q.hX;have m0:=h.limit;have m2:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q2,g1,g6⟩|⟨q1,q2⟩|⟨q1,q2⟩|⟨q1,q2⟩|⟨q1,q2⟩
  ·linarith only[q1,re,erz,ezr,w1,m2,w4,t6,t3,un,q2,g1,g6,bzero]
  ·rcases h.noGPay with q7|⟨q7,q3⟩|q7
   ·rcases h.zeros60 with ⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩
    ·linarith only[q4,hz.hw,ezr,az,ez,w1,m2,bone,w0,q5,av,un,w3,w8,q2,q1]
    ·linarith only[t9,h.so,m0,w0,w1,h.b0,q4,t6,q5,ut,w3,w8,q2,q7,bzero,q1]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j6⟩|q0|q0|q0
     ·exfalso;linarith only[q0,q5]
     ·exfalso;linarith only[q0,q4]
     ·linarith only[f0,ezr,t9,erz,w1,m2,hz.hw,w6,ut,w3,w8,q2,q0,bzero,q1]
     ·linarith only[q0,erz,w0,w1,m2,hz.hw,t7,w6,q5,ut,w3,w8,q2,m0,bzero,q1]
     ·linarith only[m0,w0,t9,w1,m2,ezr,erz,j6,t3,un,w3,w8,q2,t7,bzero,q1]
     ·linarith only[q0,w0,t9,ezr,erz,w1,m2,t7,j1,q5,ut,w3,w8,q2,bzero,q1]
     ·linarith only[q0,t9,ezr,m0,w1,m2,t7,erz,t3,un,w3,w8,q2,w0,bzero,q1]
     ·linarith only[q0,t9,ezr,m0,w1,m2,t7,erz,t3,un,w3,w8,q2,w0,bzero,q1]
    ·rcases h.zero66 with q0|q0|q0|q0
     ·exfalso;linarith only[q0,q5]
     ·exfalso;linarith only[q4,q0]
     ·rcases h.vCases with q6|⟨q6,j9,f4,f6,y0,o5⟩
      ·rcases h.alignedZero73 q5 q4 with ⟨j0,alignedPay⟩|⟨⟨j0,j3⟩,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩
       ·rcases alignedPay with q9|q9
        ·linarith only[f0,w6,t9,q7,w1,m2,ezr,erz,t3,un,w3,w8,q2,q9,bzero,q1]
        ·linarith only[q9,hz.hw,m0,w6,ut,w1,m2,w0,q5,erz,w3,w8,q2,t7,bzero,q1]
       ·rcases alignedPay with q9|⟨q9,f7⟩
        ·linarith only[f0,erz,t9,w6,w1,m2,ezr,q7,t3,un,w3,w8,q2,q9,bzero,q1]
        ·linarith only[m0,f7,w0,t7,w1,m2,t9,erz,ezr,ut,w3,w8,q2,w6,bzero,q1]
       ·linarith only[f0,j0,t7,w6,w1,m2,ezr,erz,q5,ut,w3,w8,q2,bzero,q1]
       ·rcases alignedPay with q9|q9
        ·linarith only[erz,w6,t9,q7,w1,m2,ezr,f0,t3,un,w3,w8,q2,q9,bzero,q1]
        ·linarith only[q9,t7,erz,w6,w1,m2,ezr,m0,q5,ut,w3,w8,q2,w0,bzero,q1]
       ·rcases alignedPay with q9|q9
        ·linarith only[erz,t9,f0,w6,w1,m2,ezr,q7,t3,un,w3,w8,q2,q9,bzero,q1]
        ·linarith only[q9,t7,m0,w6,w1,m2,ezr,erz,q5,ut,w3,w8,q2,w0,bzero,q1]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       exfalso;linarith only[vr,t7,q7,j1,q6,w0,vw,q1]
     ·linarith only[f0,q0,ez,q7,w1,m2,w0,j1,ezr,t3,un,w3,w8,q2,bzero,q1]
    ·linarith only[f0,t9,ez,ezr,w1,m2,erz,j1,q5,ut,w3,w8,q2,w6,bzero,q1]
    ·rcases h.alignedZero73 q5 q4 with ⟨q0,alignedPay⟩|⟨⟨q0,j6⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
     ·rcases alignedPay with q6|q6
      ·linarith only[f0,q0,t9,q6,w1,m2,t3,ezr,q7,un,w3,w8,q2,w6,bzero,q1]
      ·linarith only[m0,q6,t7,w1,m2,q5,w6,t9,ut,erz,w3,w8,q2,w0,bzero,q1]
     ·rcases alignedPay with q6|⟨q6,j9⟩
      ·linarith only[f0,q6,q7,q0,t7,w1,m2,ezr,t3,un,w3,w8,q2,w6,bzero,q1]
      ·linarith only[erz,w0,m0,t7,w1,m2,ezr,j9,t3,t9,w3,w8,q2,w6,bzero,q1]
     ·linarith only[f0,q0,t7,hz.hw,w1,m2,ezr,w0,erz,t3,un,w3,w8,q2,bzero,q1]
     ·rcases alignedPay with q6|q6
      ·linarith only[f0,q0,t9,w6,w1,m2,ezr,q7,t3,un,w3,w8,q2,q6,bzero,q1]
      ·linarith only[q6,hz.hw,t7,w0,w1,m2,ezr,m0,erz,t3,un,w3,w8,q2,bzero,q1]
     ·rcases alignedPay with q6|q6
      ·linarith only[f0,q0,t3,un,w1,m2,t9,q7,ezr,w6,w3,w8,q2,q6,bzero,q1]
      ·linarith only[q6,hz.hw,w0,w1,m2,ezr,m0,erz,t3,un,w3,w8,q2,t7,bzero,q1]
    ·rcases h.alignedZero73 q5 q4 with ⟨q0,alignedPay⟩|⟨⟨q0,j6⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
     ·rcases alignedPay with q6|q6
      ·linarith only[f0,q0,t9,q6,w1,m2,un,ezr,q7,t3,w3,w8,q2,w6,bzero,q1]
      ·linarith only[m0,q6,t7,t9,w1,m2,q5,w6,erz,ut,w3,w8,q2,w0,bzero,q1]
     ·rcases alignedPay with q6|⟨q6,j9⟩
      ·linarith only[f0,j6,w6,re,w1,m2,ezr,q7,t3,un,w3,w8,q2,q6,bzero,q1]
      ·linarith only[j9,w6,m0,t7,w1,m2,ezr,w0,t3,t9,w3,w8,q2,erz,bzero,q1]
     ·linarith only[f0,q0,t7,w1,m2,ezr,w0,erz,t3,un,w3,w8,q2,hz.hw,bzero,q1]
     ·rcases alignedPay with q6|q6
      ·linarith only[f0,q0,t9,w6,w1,m2,ezr,q7,t3,un,w3,w8,q2,q6,bzero,q1]
      ·linarith only[m0,q6,t7,w1,m2,ezr,w0,erz,t3,un,w3,w8,q2,hz.hw,bzero,q1]
     ·rcases alignedPay with q6|q6
      ·linarith only[f0,q0,t9,w6,w1,m2,ezr,q7,t3,un,w3,w8,q2,q6,bzero,q1]
      ·linarith only[m0,q6,t7,w1,m2,ezr,w0,erz,t3,un,w3,w8,q2,hz.hw,bzero,q1]
   ·linarith only[q3,hz.hw,ezr,az,ez,w1,m2,bone,w0,q7,av,un,w3,w8,q2,q1]
   ·rcases h.zeros60 with ⟨q5,q4⟩|⟨q5,q4⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩|⟨q5,q4,j1,f0⟩
    ·linarith only[q4,hz.hw,ez,az,w6,w1,m2,bone,w0,ezr,erz,w3,w8,q2,q5,q1]
    ·linarith only[q7,m0,ez,ezr,w0,w1,m2,q4,t3,un,w3,w8,q2,w4,bzero,q1]
    ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j6⟩|q0|q0|q0
     ·exfalso;linarith only[q0,q5]
     ·exfalso;linarith only[q4,q0]
     ·linarith only[f0,ezr,t9,erz,w1,m2,hz.hw,w6,ut,w3,w8,q2,q0,bzero,q1]
     ·linarith only[q0,erz,w0,w1,m2,hz.hw,t7,w6,q5,ut,w3,w8,q2,m0,bzero,q1]
     ·linarith only[q0,t3,erz,w1,m2,w6,m0,j6,ezr,un,w3,w8,q2,t7,bzero,q1]
     ·linarith only[q0,w0,t9,ezr,erz,w1,m2,t7,j1,q5,ut,w3,w8,q2,bzero,q1]
     ·linarith only[q0,w0,t3,w1,m2,t7,erz,t9,ezr,un,w3,w8,q2,m0,bzero,q1]
     ·linarith only[q0,w0,m0,erz,t9,w1,m2,t7,t3,w6,w3,w8,q2,ezr,bzero,q1]
    ·rcases h.zero66 with q0|q0|q0|q0
     ·exfalso;linarith only[q0,q5]
     ·exfalso;linarith only[q4,q0]
     ·rcases h.vCases with q6|⟨q6,j9,f4,f6,y0,o5⟩
      ·rcases h.alignedZero73 q5 q4 with ⟨j0,alignedPay⟩|⟨⟨j0,j3⟩,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩|⟨j0,alignedPay⟩
       ·rcases alignedPay with q9|q9
        ·linarith only[ut,t7,erz,w1,m2,ezr,j0,w6,t9,w3,w8,q2,q9,bzero,q1]
        ·linarith only[q9,t9,w6,t7,w1,m2,erz,m0,q5,ut,w3,w8,q2,w0,bzero,q1]
       ·rcases alignedPay with q9|⟨q9,f7⟩
        ·linarith only[j3,t7,w6,w1,m2,ezr,erz,t3,t9,w3,w8,q2,q9,bzero,q1]
        ·linarith only[m0,f7,erz,t7,w1,m2,ezr,w0,q5,ut,w3,w8,q2,w6,bzero,q1]
       ·linarith only[f0,j0,t7,erz,w1,m2,ezr,t3,t9,w3,w8,q2,w6,bzero,q1]
       ·rcases alignedPay with q9|q9
        ·linarith only[j0,w6,t7,erz,w1,m2,ezr,f0,t3,t9,w3,w8,q2,q9,bzero,q1]
        ·linarith only[q9,erz,t7,w0,w1,m2,ezr,m0,q5,ut,w3,w8,q2,w6,bzero,q1]
       ·rcases alignedPay with q9|q9
        ·linarith only[j0,t7,f0,w6,w1,m2,ezr,erz,t3,t9,w3,w8,q2,q9,bzero,q1]
        ·linarith only[q9,t7,m0,erz,w1,m2,ezr,w0,q5,ut,w3,w8,q2,w6,bzero,q1]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       linarith only[f0,vr,ez,erz,w1,m2,w4,av,uv,ut,w3,w8,q2,j9,bzero,q1]
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j9⟩|q6|q6|q6
      ·exfalso;linarith only[q6,q5]
      ·exfalso;linarith only[q6,q4]
      ·linarith only[f0,erz,w4,ezr,w1,m2,q0,q6,t9,ut,w3,w8,q2,t7,bzero,q1]
      ·linarith only[j9,q0,t3,w6,w1,m2,t7,ezr,t9,w3,w8,q2,erz,bzero,q1]
      ·linarith only[f0,q6,t7,w6,w1,m2,ezr,erz,t9,ut,w3,w8,q2,bzero,q1]
      ·linarith only[q6,q0,t9,ezr,w4,w1,m2,f0,t3,un,w3,w8,q2,erz,bzero,q1]
      ·linarith only[q6,q0,w4,t7,j1,w1,m2,w6,ezr,ut,w3,w8,q2,erz,bzero,q1]
    ·linarith only[f0,t9,ez,ezr,w1,m2,erz,j1,q5,ut,w3,w8,q2,w6,bzero,q1]
    ·rcases h.alignedZero73 q5 q4 with ⟨q0,alignedPay⟩|⟨⟨q0,j6⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
     ·rcases alignedPay with q6|q6
      ·linarith only[hz.hw,ut,t7,w1,m2,q0,w6,q5,erz,w3,w8,q2,q6,bzero,q1]
      ·linarith only[m0,q6,w6,t9,t7,w1,m2,w0,erz,q5,ut,w3,w8,q2,bzero,q1]
     ·rcases alignedPay with q6|⟨q6,j9⟩
      ·linarith only[q6,j6,w6,erz,w1,m2,ezr,t3,t9,w3,w8,q2,t7,bzero,q1]
      ·linarith only[w0,j9,w6,m0,erz,w1,m2,ezr,t3,t9,w3,w8,q2,t7,bzero,q1]
     ·linarith only[f0,q0,t7,hz.hw,w1,m2,ezr,w0,erz,t3,un,w3,w8,q2,bzero,q1]
     ·rcases alignedPay with q6|q6
      ·linarith only[f0,q0,t7,w6,w1,m2,ezr,erz,t3,t9,w3,w8,q2,q6,bzero,q1]
      ·linarith only[q6,hz.hw,t7,w0,w1,m2,ezr,m0,erz,t3,un,w3,w8,q2,bzero,q1]
     ·rcases alignedPay with q6|q6
      ·linarith only[f0,q0,t9,ut,w1,m2,t7,erz,ezr,w6,w3,w8,q2,q6,bzero,q1]
      ·linarith only[q6,hz.hw,w0,w1,m2,ezr,m0,erz,t3,un,w3,w8,q2,t7,bzero,q1]
    ·rcases h.alignedZero73 q5 q4 with ⟨q0,alignedPay⟩|⟨⟨q0,j6⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
     ·rcases alignedPay with q6|q6
      ·linarith only[hz.hw,ut,t7,w1,m2,q0,w6,q5,erz,w3,w8,q2,q6,bzero,q1]
      ·linarith only[m0,q6,w6,t9,t7,w1,m2,w0,erz,q5,ut,w3,w8,q2,bzero,q1]
     ·rcases alignedPay with q6|⟨q6,j9⟩
      ·linarith only[j6,w6,t7,w1,m2,ezr,erz,t3,t9,w3,w8,q2,q6,bzero,q1]
      ·linarith only[j9,w6,m0,t7,w1,m2,ezr,erz,t3,t9,w3,w8,q2,w0,bzero,q1]
     ·linarith only[f0,q0,t7,w1,m2,ezr,w0,erz,t3,un,w3,w8,q2,hz.hw,bzero,q1]
     ·rcases alignedPay with q6|q6
      ·linarith only[f0,q0,t7,w6,w1,m2,ezr,erz,t3,t9,w3,w8,q2,q6,bzero,q1]
      ·linarith only[m0,q6,t7,w1,m2,ezr,w0,erz,t3,un,w3,w8,q2,hz.hw,bzero,q1]
     ·rcases alignedPay with q6|q6
      ·linarith only[f0,q0,t7,w6,w1,m2,ezr,erz,t3,t9,w3,w8,q2,q6,bzero,q1]
      ·linarith only[m0,q6,t7,w1,m2,ezr,w0,erz,t3,un,w3,w8,q2,hz.hw,bzero,q1]
  ·linarith only[rb,hz.hw,ez,az,h.pay.floor,w1,m2,erz,w0,ezr,bone,w3,w8,q2,bzero,q1]
  ·linarith only[rb,hz.hw,ez,ezr,w1,m2,uv,w0,um,bone,w3,w8,q2,bzero,q1]
  ·rcases h.vCases with q7|⟨q7,q3,j8,f2,g4,o9⟩
   ·have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
    try simp only[JSpec72,zSpec72] at jetCostZ
    rcases jetCostZ with ⟨q5,q4,j1⟩|⟨q5,q4,j1⟩|⟨q5,q4⟩
    ·rcases h.fix with q0|⟨q0,j6,f3⟩
     ·linarith only[q7,q0,kwz,ez,w1,m2,w4,t6,uk,ut,w3,q4,q2,bzero,q1]
     ·linarith only[q7,kwz,ez,w1,m2,bone,uk,t6,w4,av,w3,q4,q2,f3,bzero,q1]
    ·rcases h.fix with q0|⟨q0,j6,f3⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with q6|q6
      ·exfalso;linarith only[t9,kwz,ez,q6,q1]
      ·linarith only[q0,q6,q7,w1,m2,h.so,w4,t6,ut,w3,w8,q2,h.q.he.2,bzero,q5]
     ·rcases h.uCases with q6|⟨q6,j9,f4,f6,y0⟩
      ·rcases splitGap53 h.q.hp (by decide) (3) with j0|j0
       ·exfalso;linarith only[t9,kwz,ez,j0,q1]
       ·linarith only[q6,j0,q7,w1,m2,q0,w4,t6,h.so,w3,w8,q2,h.q.he.2,bzero,q5]
      ·linarith only[t7,kwz,uk,w1,m2,bone,f4,ut,ez,f3,w3,w8,q2,q6,q7,q1]
    ·linarith only[h.q.he.2,kwz,ut,w1,m2,w4,uk,t6,q7,w3,w8,q2,um,bzero,q5]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
    have jetCostZ:=pickZero73_4 (by decide) q1 jetCost
    try simp only[JSpec72,zSpec72] at jetCostZ
    rcases jetCostZ with ⟨q5,q4,j1⟩|⟨q5,q4,j1⟩|⟨q5,q4⟩
    ·linarith only[kz,ez,w4,w1,m2,kwz,t6,uv,ut,w3,q4,q2,q7,bzero,q1]
    ·rcases h.neg hz with q0|⟨q0,j6⟩
     ·linarith only[h.so,ez,w4,w1,h.b0,t6,uv,ut,q0,w3,w8,q2,q7,bzero,q1]
     ·linarith only[kz,ez,j6,w4,w1,m2,t6,uv,ut,q7,w3,w8,q2,bzero,q1]
    ·linarith only[ut,ez,kwz,w4,w1,m2,kz,t6,uv,w3,w8,q2,q7,bzero,q5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t5:=h.pay.floor;have t6:=h.pay.pos;have t8:=h.q.he.2;have w0:=h.q.hv.2;have w1:=h.q.hc;have w3:=h.q.hL;have w4:=h.q.hi;have w8:=h.q.hX;have m2:=h.bi;have m4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,zSpec72] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q2⟩|⟨q1,q2⟩|⟨q1,q2,g1⟩|⟨q1,q2,g1⟩|⟨q1,q2⟩
  ·rcases CJet73x53geFarG32Psi73skipzx253a0n0sb more with q7|q7|q7
   ·rcases hf with q5|q5
    ·linarith only[m4,q7,ie,w4,w0,w1,m2,q5,t6,uv,ut,w3,w8,q2,bzero,hg]
    ·linarith only[m4,q1,ie,h.q.he.1,w4,w1,m2,av,q5,t6,t3,un,w3,w8,q2,bzero,hg]
   ·linarith only[q1,q7,ie,m4,w4,w1,m2,h.q.he.1,av,t6,t3,un,w3,w8,q2,bzero,hg]
   ·linarith only[m4,q7,w0,w4,w1,m2,ie,q1,t6,uv,ut,w3,w8,q2,bzero,hg]
  ·rcases h.far1 hg more q1 with q7|q7
   ·rcases hf with q5|q5
    ·linarith only[m4,q1,w0,w4,w1,m2,ie,q5,t6,uv,ut,w3,q7,q2,bzero,hg]
    ·linarith only[m4,q1,ie,h.q.he.1,w4,w1,m2,av,q5,t6,t3,un,w3,q7,q2,bzero,hg]
   ·linarith only[m4,q1,w0,w4,gr,ie,m2,cm,t6,uv,ut,w3,w8,q2,bzero,q7]
  ·rcases id hp with q7|⟨q7,q3⟩|q7
   ·exfalso;linarith only[q7,q1]
   ·linarith only[t6,m4,ie,t8,her,gr,m2,cm,w4,uv,ut,q3,w8,g1,bzero,q1]
   ·linarith only[hw,t5,ie,t8,her,gr,m2,av,cm,w4,uv,ut,w3,w8,g1,bzero,q7]
  ·linarith only[hw,t5,ie,av,t8,her,gr,m2,ut,cm,uv,w4,w3,w8,g1,bzero,q1]
  ·linarith only[hw,t5,ie,av,t8,her,gr,m2,uv,cm,w4,ut,w3,w8,q2,bzero,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t3:=h.pay.pole.1;have t6:=h.pay.pos;have t7:=h.q.he.1;have w0:=h.q.hv.2;have w1:=h.q.hc;have w4:=h.q.hi;have w6:=h.q.hr;have m2:=h.bi;have m4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=w6;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j7|j7
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j7 cost cost jetCost (by decide) (by decide) (by decide)
   have jlz : L<0 ∨ (2*32≤L ∧ L<4*32) ∨ 6*32≤L:=by
     have hh:=jlog rfl j7
     clear * - hh
     omega
   simp only[JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q7|q7
    ·linarith only[hk,re,m4,w4,q7,w1,m2,ie,av,t6,t3,un,xmu,w6,wax1,lmu,bzero,hg]
    ·have q5:=q7
     linarith only[m4,hk,w0,w4,q7,w1,m2,ie,t6,uv,ut,wax0,hX,wax1,lmu,bzero,hg]
   ·rcases nu with q7|q7
    ·linarith only[hk,re,m4,w4,q7,w1,m2,ie,av,t6,t3,un,wax3,lmu,hg,xmu,bzero,w6]
    ·have q5:=q7
     linarith only[m4,hk,w0,w4,q7,w1,m2,ie,t6,uv,ut,wax3,wax0,hg,xmu,bzero,wax1]
   ·rcases nu with q7|q7
    ·linarith only[hk,re,m4,w4,w6,w1,m2,ie,av,t6,t3,un,hg,q7,xmu,lmu,bzero,wax3]
    ·have q5:=q7
     rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
     ·rcases h.cash67 with q6|⟨q6,j9⟩
      ·linarith only[m4,hk,h.q.he.2,lmu,wax0,w1,m2,q0,t6,q6,ut,hg,q7,xmu,w0,bzero,wax3]
      ·rcases step53 k (4) with j0|j0
       ·linarith only[hk,ie,lmu,wax0,w1,h.q.hv.1,m4,w0,t6,j0,hg,q7,xmu,um,ut,bzero,wax3]
       ·linarith only[j9,hk,h.q.he.2,q0,w0,wax0,w1,m2,j0,lmu,q6,av,hg,q7,xmu,bone,um,wax3]
     ·rcases step53 k (5) with q6|q6
      ·linarith only[wax1,hk,wax2,m4,cm,j7,q6,q0,t6,um,ut,ie,h.b0,h.q.hv.1,bzero,wax3]
      ·rcases h.vCases with j0|⟨j0,j3,f1,j5,g9,o0⟩
       ·rcases h.fix with q9|⟨q9,f7,y5⟩
        ·linarith only[q6,hk,t7,j0,wax0,w1,m2,w4,t6,q9,ut,hg,q7,xmu,lmu,bzero,wax3]
        ·linarith only[y5,hk,j0,bone,ie,wax0,w1,m2,av,w4,q9,cm,q7,xmu,q6,um,lmu,wax3]
       ·have vr:=hv j0
        linarith only[m4,hk,wax2,j7,m2,w4,ie,t6,uv,ut,cm,wax1,q0,j0,bzero,wax3]
   ·rcases nu with q7|q7
    ·linarith only[hk,re,m4,w4,q7,w1,m2,ie,av,t6,t3,un,w6,hg,xmu,lmu,bzero,wax2]
    ·have q5:=q7
     rcases h.vCases with q0|⟨q0,j6,f3,g0,g2,g8⟩
     ·rcases jlz with q6|⟨q6,j9⟩|q6
      ·exfalso;linarith only[q6,wax0]
      ·exfalso;linarith only[j9,wax0]
      ·linarith only[h.q.hK,hk,t7,q0,j7,m2,w4,t6,ur,ut,wax1,cm,q6,w6,bzero,wax2]
     ·have vr:=hv q0
      rcases nearDiv53 nuq with q6|⟨q6,j9⟩
      ·linarith only[m4,hk,w0,q7,j7,m2,w4,ie,t6,uv,ut,wax1,cm,wax0,q6,bzero,wax2]
      ·obtain ⟨j0,j3⟩:=And.intro q6 j9
       rcases jlz with q9|⟨q9,f7⟩|q9
       ·exfalso;linarith only[q9,wax0]
       ·exfalso;linarith only[f7,wax0]
       ·linarith only[vr,ie,w4,j7,m2,m4,t6,uv,ut,wax1,cm,q9,hk,h.q.he.2,bzero,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q7|q7
   ·rcases nu with q5|q5
    ·linarith only[hk,t7,m4,w4,q7,av,m2,ie,cm,t6,t3,un,y,hX,xmu3,lmu3,q5,bzero,j7]
    ·linarith only[cm,hk,q5,re,q7,m4,m2,xmu3,ie,t3,un,y,w4,w6,t6,av,lmu3,bzero,j7]
   ·rcases nu with q5|q5
    ·linarith only[cm,hk,q7,t7,q5,m4,m2,xmu,ie,t3,un,xmu3,w4,lmu,y,av,t6,bzero,j7]
    ·rcases h.bucket hg with q0|⟨q0,j6⟩|⟨q0,j6⟩|⟨q0,j6⟩
     ·exfalso;linarith only[q0,j7]
     ·linarith only[m4,hk,w4,q7,ie,m2,j6,t6,uv,ut,y,rv,xmu3,lmu3,ur,q5,bzero,j7]
     ·rcases nearDiv53 nuq3 with q6|⟨q6,j9⟩
      ·linarith only[m4,j6,w0,w4,q7,hk,m2,ie,t6,uv,ut,y,q6,xmu3,lmu3,q5,bzero,q0]
      ·rcases h.vCases with j0|⟨j0,j3,f1,j5,g9,o0⟩
       ·linarith only[h.q.hK,q6,t7,j0,j6,xmu3,m2,w6,w4,t6,ut,j9,hk,ur,y,q5,bzero,q0]
       ·have vr:=hv j0
        linarith only[m4,q6,uv,j6,xmu3,m2,w4,ie,t6,j0,ut,j9,hk,rv,y,q5,bzero,q0]
     ·linarith only[m4,hk,w4,j6,q7,m2,ie,t6,uv,ut,y,rv,xmu3,lmu3,ur,q5,bzero,cm]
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
  rcases h.bucket hg with j7|⟨j7,f8⟩|⟨j7,f8⟩|⟨j7,f8⟩
  ·have jlz : L<0 ∨ (2*32≤L ∧ L<4*32) ∨ 6*32≤L:=by
     have hh:=jlog rfl j7
     clear * - hh
     omega
   have extraJ:=mainJ j7
   simp only[Main,JSpec72,zSpec72] at extraJ
   have extra:=mainY j7
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one j7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·linarith only[hw,high.eq,ut,h.q.hv.1,h.q.ha,h.so,h.q.hc,h.b0,av,hg,ie,h.pay.pos,wax1,h.q.hX,wax2,bzero,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (14) with q7|q7
    ·rcases step53 r (28) with q5|q5
     ·exfalso;linarith only[h.so,high.eq,h.q.hv.1,h.q.ha,q5,h.b0,h.q.hv.2,hg,wax0]
     ·linarith only[hg,h.pay.pos,h.pay.pole.1,av,q5,h.q.hc,h.b0,wax0,q7,la,high.eq,un,h.q.hL,h.q.hX,wax1,bzero,h.q.hv.1]
    ·linarith only[q7,uv,av,h.q.hi,cm,high.eq,h.bi,wax0,h.pay.pos,j7,ut,h.q.hL,h.q.hX,wax1,h.so,bzero,ie]
   ·linarith only[av,high.eq,h.bi,h.so,h.q.he.1,h.q.hi,h.q.hc,ie,h.pay.pos,hg,h.pay.pole.1,un,wax1,wax2,wax3,bzero,wax0]
   ·rcases step53 r (22) with q7|q7
    ·rcases splitGap53 h.q.hp (by decide) (10) with q5|q5
     ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,q5,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
     ·exfalso;linarith only[ie,high.eq,h.q.hv.1,q7,h.q.ha,h.so,h.b0,hg,q5,wax0]
    ·rcases h.vCases with q5|⟨q5,q4,j1,f0,g5,o6⟩
     ·rcases h.uCases with q0|⟨q0,j6,f3,g0,g2⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with q6|q6
       ·linarith only[h.q.hi,high.eq,h.pay.pos,q0,cm,j7,h.bi,q5,q6,q7,wax0,ut,h.q.hL,wax1,wax2,bzero,la]
       ·linarith only[cm,q6,h.pay.pos,h.q.hi,j7,h.bi,q5,h.q.he.1,q0,ut,h.q.hL,wax1,wax2,h.so,bzero,wax0]
      ·linarith only[high.eq,h.q.hi,h.so,f3,q5,h.q.hc,h.bi,h.pay.pos,hg,j6,um,h.q.hL,wax1,wax2,h.q.he.1,bzero,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (11) with q0|q0
      ·exfalso;linarith only[high.eq,q4,h.q.he.2,f0,hg,q0,wax0]
      ·linarith only[high.eq,h.pay.floor,q5,uv,cm,h.q.hi,j7,h.bi,q0,ie,ut,h.q.hL,wax1,wax2,q4,bzero,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se j7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.pay.floor,h.q.hv.1,lm,ie,high.eq,j7,h.bi,h.q.he.2,cm,high.w2,av,ut,h.q.hL,h.q.hX,y7,bzero,wax0]
    ·linarith only[ge8,h.pay.floor,ie,lm,h.q.hv.1,high.eq,j7,h.bi,h.q.he.2,cm,high.w2,av,ut,h.q.hL,h.q.hX,wax1,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,high.eq,h.q.he.1,f8,high.w2,lm,h.bi,h.q.hi,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,y,bzero,j7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,f8,h.q.he.1,high.w2,lm,high.eq,h.bi,h.q.hi,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,y,bzero,j7]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,high.eq,h.q.he.1,high.w2,f8,lm,h.bi,h.q.hi,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hL,h.q.hX,y,bzero,j7]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

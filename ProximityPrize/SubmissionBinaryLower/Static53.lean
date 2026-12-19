import ProximityPrize.SubmissionBinaryLower.G48Core
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 8000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
-- These four consequences are shared by both cases of the terminal degree cut.
structure Plain53 (x:ℕ→ℚ) (z:ℚ):Prop where
 hz:z≤x 8
 n0:0≤x 4
 n1:0≤x 5
 n3:0≤x 6
 p8:0≤x 12
 p9:x 8≤x 1
 p10:x 9+2≤x 1
 p11:x 10+x 12+5≤2*x 1
 p12:2*x 13+x 12+3≤2*x 1
 p13:x 13=x 15+2*x 16
 p14:x 19≤x 18
 p15:2*x 17+x 15+1≤x 8+x 9
 p16:x 11=2*x 15+2*x 16+x 17-x 18+2*x 14
 p17:x 8+(x 15-2*x 19)+4*(x 10+x 14-(524288+(x 18-x 19)/2))+2097176≤9*x 1
 odd:2*x 18+1≤x 15
 s:4*x 6-2*x 5-3*x 4≤x 10+x 14-(524288+(x 18-x 19)/2)
 short39:1000*x 1+1310*(2*x 4+x 5)≤304300000+1195*x 6
 tight42:1000*x 1+1317*(x 4+x 5)≤305860000+1142*x 6
 cor:524288+(x 18-x 19)/2+2*(x 15-2*x 19)≤x 10/2+(x 17+x 15-x 19)+x 14+2*x 6+2*(x 4+x 5)
 op3:(1000000*x 1+2501795*x 4+1250811*x 5-1061750*x 6-56231*z)/1000000<289577
 op2:(1000000*x 1+2486881*x 4+1243338*x 5-1104114*x 6-63521*z)/1000000<285937
 op1:(1000000*x 1+2411625*x 4+1205709*x 5-1110330*x 6-75537*z)/1000000<281289
 r0:52+8*x 11+16*x 17≤17*x 1+7*x 8+4*x 12+16*x 16
 r1:70+16*x 11+9*x 17+3*x 18≤22*x 1+3*x 8+15*x 12+13*x 13+6*x 16
 r2:9+2*x 11+x 17+x 18≤3*x 1+x 12+2*x 13
 r3:108+2*x 8+8*x 10+14*x 11+4*x 14+7*x 17+7*x 18≤39*x 1+14*x 13
theorem Core48.plain53 {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z):Plain53 x z:=by
 obtain ⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base
 unfold evenObjective47 at op1
 unfold leadingObjective at op2
 unfold directObjective at op3
 have disj:=cut_disjunction row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.Predicate0 at n0
 unfold terminalSmall.Predicate1 at n1
 unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8
 unfold terminalSmall.Predicate9 at p9
 unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11
 unfold terminalSmall.Predicate12 at p12
 unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14
 unfold terminalSmall.Predicate15 at p15
 unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 unfold sRow qDegree at s
 unfold wall1Correction qDegree uDegree yDegree at cor
 refine ⟨hz,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,by linarith only [p16],p17,odd,s,short39,tight42,cor,op3,op2,op1,?_,?_,?_,?_⟩
 ·rcases disj with cc|⟨c1,c2,c3⟩
  ·linarith only [p9,p10,p13,p15,cc]
  unfold terminalSmall.Predicate33 at c1
  unfold terminalSmall.Predicate35 at c2
  linarith only [p9,c1,c2,c3]
 ·rcases disj with cc|⟨c1,c2,c3⟩
  ·linarith only [p8,p9,p10,p13,p15,odd,cc]
  unfold terminalSmall.Predicate33 at c1
  unfold terminalSmall.Predicate35 at c2
  linarith only [p12,p13,p16,c1,c2,c3]
 ·rcases disj with cc|⟨c1,c2,c3⟩
  ·linarith only [p9,p10,p15,odd,cc]
  unfold terminalSmall.Predicate33 at c1
  unfold terminalSmall.Predicate35 at c2
  linarith only [p12,p13,p16,c1,c3,c2]
 ·rcases disj with cc|⟨c1,c2,c3⟩
  ·linarith only [p9,p10,p11,p13,p15,p16,odd,cc]
  unfold terminalSmall.Predicate33 at c1
  unfold terminalSmall.Predicate35 at c2
  linarith only [p12,p13,p16,p17,c1,c3,c2]

structure Density53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:11*x 10≤5533079+29*x 5+100*x 6
  more:(20320≤x 4+x 5)∨(15911≤x 6)∨(22832≤x 4+x 5+x 6)

structure Residual53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:20*z≤4736092+21*x 5+100*x 6
  more:(z≤236330)∨(244140000+250*z≤1000*x 1+1538*(x 4+x 5))

structure Geometric53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:9697*z+28232*x 17+100000*x 19≤2959729721+8121*x 1+14851*x 5+85201*x 6+15698*x 8+9411*x 12+7149*x 14+30224*x 15+11320*x 18
  more:(4194303+8*x 6≤3*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+13*(x 1+x 4+x 5))∨(80231≤2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5)∨(-1≤2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5))

structure Weighted53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:695135*x 5+78708*x 9+289753*x 10+86408*x 12≤196896974148+1000000*x 6
  q1:1191*z+24*x 8+852*x 10+568*x 11≤968312522+10000*x 6+568*x 13
  more:Density53 x z∨Residual53 x z

structure Exposure53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:9566*z+11810*x 5+2141*x 10+27117*x 17+60657*x 19≤11653410685+100000*x 6+4520*x 12+11715*x 15+10110*x 18
  q1:1203*x 1+100000*x 4+60458*x 5+14811*x 10+8995*x 11+1507*x 12+18725*x 17+22470*x 19≤17513145128+88945*x 6+8995*x 13+3745*x 18
  q2:119128*z+48927*x 10+214656*x 17+693400*x 19≤96821645994+1000000*x 6+82963*x 8+28741*x 12+196968*x 15+84808*x 18
  more:Weighted53 x z∨Geometric53 x z

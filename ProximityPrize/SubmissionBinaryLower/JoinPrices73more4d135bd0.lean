import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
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
theorem A256Other73x289c6b4m0:Rules53 .a 256 ⟨37509918576056273123144591870246400,37509918576056273123144591870246400,-242298112333844351493334001953336320,37509918576056273123144591870246400,83639137590865902623522409106421760,-121149056166922175746667000976668160,0,0,16667744711099026186152191033516045,-10112828540025129987189766113280,4181956879543295131176120455321088,6272935319314942696764180682981632,-73260772012460337741625578152404772,11558367163883244346779086023474962,5876637043933603481387340546799308,8260162920471966528181840975681920,1670363561590005912515032606721910⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o4:=h.pay.floor;have o5:=h.pay.pos;have o6:=h.q.he.1;have o7:=h.q.he.2;have o8:=h.q.hv.1;have o9:=h.q.hv.2;have t0:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t3:=h.q.hr;have t5:=h.q.hX;have t7:=h.limit;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q1,j2,f9⟩|⟨q3,q1,j2,f9,g6⟩|⟨q3,q1⟩|⟨q3,q1,j2⟩|⟨q3,q1⟩|⟨q3,q1,j2⟩|⟨q3,q1,j2⟩|⟨q3,q1⟩
  ·linarith only[t0,t8,o5,o2,un,ezr,erz,q3,q1,j2,f9]
  ·linarith only[t0,o7,w0,w1,o5,o2,un,ezr,q3,q1,j2,f9,g6]
  ·rcases h.noGPay with q5|⟨q5,j4⟩|q5
   ·linarith only[t0,t1,t5,o8,o9,t8,t7,o5,um,ut,ez,az,q3,q1,q5]
   ·rcases h.cash67 with q4|⟨q4,q9⟩
    ·linarith only[t0,t1,t5,o7,o8,o9,t8,t7,re,ut,az,q3,q1,j4,q4]
    ·linarith only[t0,t1,t5,o6,t3,t8,o4,av,ez,ezr,erz,hz.hw,q3,q1,q9]
   ·rcases h.zeros60 with ⟨q4,q9⟩|⟨q4,q9⟩|⟨q4,q9,j8,j5⟩|⟨q4,q9,j8,j5⟩|⟨q4,q9,j8,j5⟩|⟨q4,q9,j8,j5⟩|⟨q4,q9,j8,j5⟩
    ·rcases h.cash67 with q2|⟨q2,j3⟩
     ·linarith only[t0,t1,t5,o6,o8,o9,t8,re,ut,erz,az,q3,q1,q9,q2]
     ·linarith only[t0,t1,t5,o9,t8,t7,o5,re,ez,ezr,az,q3,q1,q5,j3]
    ·linarith only[t0,t1,t5,o7,o8,o9,t8,t7,o2,ezr,q3,q1,q5,q9]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j3⟩|q2|q2|q2
     ·exfalso;linarith only[q4,q2]
     ·linarith only[t0,t1,t5,o7,t2,o9,t8,t7,o5,o2,ezr,q3,q1,j5,q2]
     ·linarith only[t0,t1,t5,o6,o8,o9,t3,t8,ut,erz,q3,q1,q4,j5,q2]
     ·linarith only[t0,t1,t5,o6,o8,o9,t8,t7,ut,erz,q3,q1,q4,q2]
     ·linarith only[t0,t1,t5,o6,o9,t8,t7,o2,re,un,ezr,q3,q1,q2,j3]
     ·linarith only[t0,t1,t5,o6,o9,t3,t8,ut,erz,hz.hw,q3,q1,q4,j8,q2]
     ·linarith only[t0,t1,t5,o6,o9,t8,t7,re,ut,erz,hz.hw,q3,q1,q4,q2]
     ·linarith only[t0,t1,t5,o9,t3,t8,t7,re,ut,erz,hz.hw,q3,q1,q4,q2]
    ·rcases h.alignedZero73 q4 q9 with ⟨q2,alignedPay⟩|⟨⟨q2,j3⟩,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩
     ·rcases alignedPay with q0|q0
      ·linarith only[t0,t1,t5,o6,o9,t3,t8,o2,ezr,erz,q3,q1,j5,q2,q0]
      ·linarith only[t0,t1,t5,o6,o8,o9,t8,t7,ut,erz,q3,q1,q4,q0]
     ·rcases alignedPay with q0|⟨q0,j1⟩
      ·linarith only[t0,t1,t5,o8,o9,t3,t8,o2,un,ezr,q3,q1,j5,j3,q0]
      ·linarith only[t0,t1,t5,o6,o9,t8,t7,o2,re,un,ezr,q3,q1,q0,j1]
     ·linarith only[t0,t1,t5,o9,t3,t8,re,ut,ezr,erz,hz.hw,q3,q1,j5,q2]
     ·rcases alignedPay with q0|q0
      ·linarith only[t0,t1,t5,o9,t3,t8,o2,ezr,erz,q3,q1,j8,j5,q2,q0]
      ·linarith only[t0,t1,t5,o9,t3,t8,t7,re,ut,ezr,erz,hz.hw,q3,q1,q0]
     ·rcases alignedPay with q0|q0
      ·linarith only[t0,t1,t5,o7,o9,t3,t8,o2,ezr,erz,q3,q1,j5,q2,q0]
      ·linarith only[t0,t1,t5,o9,t3,t8,t7,re,ut,ezr,erz,hz.hw,q3,q1,q0]
    ·linarith only[t0,t1,t5,o8,o9,t8,ut,ezr,erz,q3,q1,q4,j8,j5]
    ·rcases h.vCases with q2|⟨q2,j3,f4,j9,g0,g7⟩
     ·rcases h.alignedZero73 q4 q9 with ⟨q0,alignedPay⟩|⟨⟨q0,j1⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
      ·rcases alignedPay with q6|q6
       ·linarith only[t0,t1,t5,o6,o9,t3,t8,o2,ezr,erz,q3,q1,j5,q0,q6]
       ·linarith only[t0,t1,t5,o6,o8,t8,t7,ut,ez,erz,q3,q1,q4,q6]
      ·rcases alignedPay with q6|⟨q6,f5⟩
       ·linarith only[t0,t1,t5,o9,t3,t8,o2,re,ezr,q3,q1,j5,q2,j1,q6]
       ·linarith only[t0,t1,t5,o6,o9,t3,t8,t7,o2,un,ezr,q3,q1,q6,f5]
      ·linarith only[t0,t1,t5,o6,o9,t3,t8,ut,erz,hz.hw,q3,q1,q4,j5,q0]
      ·rcases alignedPay with q6|q6
       ·linarith only[t0,t1,t5,o6,o9,t3,t8,o2,ezr,erz,q3,q1,j5,q0,q6]
       ·linarith only[t0,t1,t5,o9,t3,t8,t7,re,ut,ezr,erz,hz.hw,q3,q1,q6]
      ·rcases alignedPay with q6|q6
       ·linarith only[t0,t1,t5,o6,o9,t3,t8,o2,ezr,erz,q3,q1,j5,q0,q6]
       ·linarith only[t0,t1,t5,o9,t3,t8,t7,re,ut,ezr,erz,hz.hw,q3,q1,q6]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      rcases h.zero67 with q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q4,q0]
      ·linarith only[t0,t1,t5,o6,o8,o9,t8,un,rb,ezr,q3,q1,q5,j3,q0]
      ·linarith only[t0,t1,t5,o6,o9,t8,ut,av,erz,q3,q1,j5,j3,vr,q0]
      ·linarith only[t0,t1,t5,t2,o9,t8,o2,ezr,q3,q1,j5,j3,ve,vr,j1]
      ·linarith only[t0,t1,t5,o6,o9,t8,o2,ezr,erz,q3,q1,j5,j3,vr,q0]
      ·linarith only[t0,t1,t5,o6,o9,t8,o2,ezr,erz,q3,q1,j5,j3,vr,q0]
      ·linarith only[t0,t1,t5,o6,o9,t8,ut,ezr,erz,q3,q1,j5,j3,vr,q0]
    ·rcases h.alignedZero73 q4 q9 with ⟨q2,alignedPay⟩|⟨⟨q2,j3⟩,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩
     ·rcases alignedPay with q0|q0
      ·linarith only[t0,t1,t5,o6,o9,t3,t8,o2,ezr,erz,q3,q1,j5,q2,q0]
      ·linarith only[t0,t1,t5,o6,o8,o9,t8,t7,ut,erz,q3,q1,q4,q0]
     ·rcases alignedPay with q0|⟨q0,j1⟩
      ·linarith only[t0,t1,t5,o6,t3,t8,o2,ez,ezr,erz,q3,q1,j5,j3,q0]
      ·linarith only[t0,t1,t5,o6,o9,t3,t8,t7,o2,un,ezr,q3,q1,q0,j1]
     ·linarith only[t0,t1,t5,o6,o9,t3,t8,ut,ezr,erz,hz.hw,q3,q1,j5,q2]
     ·rcases alignedPay with q0|q0
      ·linarith only[t0,t1,t5,o6,o9,t8,o2,re,ezr,erz,q3,q1,j5,q2,q0]
      ·linarith only[t0,t1,t5,o9,t3,t8,t7,re,ut,ezr,erz,hz.hw,q3,q1,q0]
     ·rcases alignedPay with q0|q0
      ·linarith only[t0,t1,t5,o6,o9,t3,t8,o2,ezr,erz,q3,q1,j5,q2,q0]
      ·linarith only[t0,t1,t5,o9,t3,t8,t7,re,ut,ezr,erz,hz.hw,q3,q1,q0]
  ·rcases h.noGPay with q5|⟨q5,j4⟩|q5
   ·linarith only[t0,t1,t5,o8,o9,t7,o4,um,ut,ez,az,q3,q1,j2,q5]
   ·rcases h.cash67 with q4|⟨q4,q9⟩
    ·linarith only[t0,t1,t5,o6,o8,o9,re,um,erz,az,q3,q1,j2,j4,q4]
    ·linarith only[t0,t1,t5,o9,t3,t7,o5,re,ezr,erz,az,q3,q1,j2,q9]
   ·linarith only[t0,t1,t5,o9,o5,ut,av,ez,ezr,az,hz.hw,q3,q1,j2,q5]
  ·linarith only[t0,t1,t5,o8,o9,t8,t7,o4,re,rb,ez,ezr,az,q3,q1]
  ·rcases h.vCases with q5|⟨q5,j4,f2,j6,f6,y2⟩
   ·rcases h.fix with q4|⟨q4,q9,j8⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q2|q2
     ·linarith only[t0,t1,o7,t8,o5,ut,uk,ez,kwz,q3,q1,j2,q4,q2]
     ·rcases h.zeros60 with ⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩
      ·exfalso;linarith only[q4,q0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
       ·linarith only[t0,t1,t2,w0,w1,t8,o5,ut,ay,q3,q1,j2,q5,q4,q2,j1,q6]
       ·rcases step53 k (0) with q8|q8
        ·linarith only[t0,t1,w0,w1,t8,o5,ut,ez,q3,q1,j2,q5,q4,q2,q8]
        ·linarith only[t0,t1,o7,t2,t8,o5,ut,q1,j2,q5,q4,q2,q8]
      ·linarith only[t0,t1,h.q.hs,w0,w1,t8,o5,o2,o4,av,ez,q3,q1,j2,j1,j7]
      ·linarith only[t0,t1,o7,o8,o9,w0,w1,t8,o2,o4,av,q3,q1,j2,j1,j7]
      ·linarith only[t0,t1,h.q.hs,w0,w1,t8,o5,o2,o4,av,ez,q3,q1,j2,j1,j7]
      ·linarith only[t0,t1,o7,t2,o9,w0,w1,t8,o5,ut,q1,j2,q4,q2,j1,f0]
      ·linarith only[t0,t1,h.q.hs,w0,w1,t8,o5,o2,av,ez,q3,q1,j2,j1,j7,f0]
    ·rcases h.cash67 with q2|⟨q2,j3⟩
     ·exfalso;linarith only[q4,q2]
     ·rcases h.uCases with q0|⟨q0,j1,j7,f0,g1⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with q6|q6
       ·linarith only[t0,t1,o7,t8,o5,av,uk,ez,kwz,q3,q1,j2,q4,j3,q6]
       ·linarith only[t0,t1,w0,w1,t8,o5,o4,ez,az,q3,q1,j2,q5,j8,q0,q6]
      ·rcases splitGap53 h.q.hp (by decide) (31) with q6|q6
       ·linarith only[t0,t1,o7,t8,o5,uk,ez,kwz,q3,q1,j2,j3,q0,j7,q6]
       ·linarith only[t0,t1,o7,t8,o5,uv,uk,ez,q3,q1,j2,j3,q0,j7,q6]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
    rcases h.neg hz with q4|⟨q4,q9⟩
    ·linarith only[t0,t1,o9,w0,w1,t8,o5,ut,av,q3,q1,j2,j4,j6,ve,q4]
    ·rcases splitGap53 h.q.hp (by decide) (32) with q2|q2
     ·exfalso;linarith only[q3,q5,ve,q9,q2]
     ·linarith only[t0,t1,o6,t2,o9,t8,o4,ut,av,q3,q1,j2,j4,q4,q2]
  ·rcases h.vCases with q5|⟨q5,j4,f2,j6,f6,y2⟩
   ·rcases h.fix with q4|⟨q4,q9,j8⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q2|q2
     ·linarith only[t0,t1,t5,o7,o5,ut,uk,ez,kwz,q3,q1,j2,q4,q2]
     ·rcases h.zeros60 with ⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩
      ·exfalso;linarith only[q4,q0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
       ·rcases step53 r (64) with q8|q8
        ·linarith only[t0,t1,t5,w0,w1,o5,ut,q3,q1,j2,q5,q4,q2,q8]
        ·linarith only[t0,t1,t5,o7,t2,o5,ut,ay,q3,q1,j2,q5,q4,j1,q6,q8]
       ·rcases step53 k (0) with q8|q8
        ·rcases step53 r (64) with j0|j0
         ·linarith only[t0,t1,t5,w0,w1,o5,ut,q3,q1,j2,q5,q4,q2,j0]
         ·linarith only[t0,t1,t5,o7,w0,w1,o5,ut,ez,q3,q1,j2,q4,q8,j0]
        ·linarith only[t0,t1,t5,o7,t2,o5,ut,q1,j2,q5,q4,q2,q8]
      ·linarith only[t0,t1,t5,h.q.hs,w0,w1,o5,o2,o4,av,ez,q3,q1,j2,j1,j7]
      ·linarith only[t0,t1,t5,o7,t2,o9,h.q.hK,o2,av,q3,q1,j2,j1,j7,f0]
      ·linarith only[t0,t1,t5,h.q.hs,w0,w1,o5,o4,ut,av,ez,q3,q1,j2,j1,j7]
      ·linarith only[t0,t1,t5,o7,t2,o9,w0,w1,o5,ut,q1,j2,q4,q2,j1,f0]
      ·linarith only[t0,t1,t5,o7,t2,o9,w0,w1,o5,ut,q1,j2,q4,q2,j1,f0]
    ·rcases h.cash67 with q2|⟨q2,j3⟩
     ·exfalso;linarith only[q4,q2]
     ·rcases h.uCases with q0|⟨q0,j1,j7,f0,g1⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with q6|q6
       ·linarith only[t0,t1,t5,o7,o5,av,uk,ez,kwz,q3,q1,j2,q4,j3,q6]
       ·linarith only[t0,t1,t5,o7,w0,w1,o5,q3,q1,j2,q5,q4,q0,q6]
      ·rcases splitGap53 h.q.hp (by decide) (31) with q6|q6
       ·linarith only[t0,t1,t5,o7,o5,uk,ez,kwz,q3,q1,j2,j3,q0,j7,q6]
       ·rcases step53 T (10) with q8|q8
        ·linarith only[t0,t1,t5,t2,uk,ez,q3,q1,j2,q5,j3,q0,j7,q8]
        ·rcases step53 a (3) with j0|j0
         ·rcases splitGap53 h.modT (by decide) (2) with f1|f1
          ·linarith only[t0,t1,t5,o7,o5,av,uk,q1,j2,q6,q8,j0,f1]
          ·linarith only[t0,t1,t5,o7,o5,av,uk,q1,j2,q5,q6,j0,f1]
         ·linarith only[t0,t1,t5,o7,o5,uv,uk,ez,q3,q1,j2,j3,q0,q6,j0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
    rcases h.neg hz with q4|⟨q4,q9⟩
    ·linarith only[t0,t1,t5,o9,w0,w1,o5,ut,av,q3,q1,j2,j4,j6,ve,q4]
    ·rcases splitGap53 h.q.hp (by decide) (32) with q2|q2
     ·exfalso;linarith only[q3,q5,ve,q9,q2]
     ·linarith only[t0,t1,t5,o6,t2,o9,o4,ut,av,q3,q1,j2,j4,q4,q2]
  ·linarith only[t0,t1,t5,o7,h.q.ha,w0,w1,t8,o5,o2,o4,uv,ez,kwz,q3,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o4:=h.pay.floor;have o5:=h.pay.pos;have o7:=h.q.he.2;have o9:=h.q.hv.2;have t1:=h.q.hL;have t5:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q1⟩|⟨q3,q1,j2⟩|⟨q3,q1,j2⟩|⟨q3,q1⟩
  ·rcases hf with q5|q5
   ·linarith only[h.q.hc,t1,t5,o7,h.q.hv.1,o9,h.q.hK,h.b0,h.so,h.cz,o4,ut,uv,av,hg,q1,q5]
   ·linarith only[h.q.hc,t1,t5,o7,o9,h.q.ha,h.b0,h.so,h.cz,o5,o2,o4,av,hg,q3,q1,q5]
  ·rcases hf with q5|q5
   ·linarith only[h.q.hc,t1,t5,o7,o9,h.q.ha,h.q.hs,h.cz,o5,o4,uv,hg,lf,q3,j2,q5]
   ·linarith only[h.q.hc,t1,t5,o7,o9,h.q.ha,h.b0,h.so,h.cz,o5,o4,ut,av,hg,q1,j2,q5]
  ·linarith only[t5,o7,o9,h.q.ha,h.b0,h.so,h.cz,o5,o2,o4,uv,cm,gr,her,q3,q1,j2]
  ·linarith only[t1,t5,o7,o9,h.b0,h.cz,o2,o4,uv,av,cm,ef,gr,her,hw,q3,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o4:=h.pay.floor;have o5:=h.pay.pos;have o7:=h.q.he.2;have o8:=h.q.hv.1;have o9:=h.q.hv.2;have t0:=h.q.hc;have t2:=h.q.hi;have t4:=h.q.ha;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q5|q5
    ·linarith only[t0,o7,o9,t4,w0,w1,t8,o5,o2,o4,av,hg,hs,lmu,xmu,wax0,wax1,q5]
    ·linarith only[t0,o7,o8,o9,h.q.hK,h.q.hs,t8,o4,um,ut,av,hg,hX,lmu,wax0,wax1,q5]
   ·rcases nu with q5|q5
    ·linarith only[t0,o7,o9,t4,h.q.hs,t8,o5,o4,ut,av,hg,hs,xmu,wax0,wax1,wax3,q5]
    ·linarith only[t0,o7,o8,o9,w0,w1,t8,o5,uv,rb,hg,hk,xmu,wax0,wax1,wax3,q5]
   ·rcases nu with q5|q5
    ·linarith only[t0,o7,t2,o9,t4,h.q.hK,t8,o5,av,rb,hg,hs,lmu,xmu,wax1,wax3,q5]
    ·linarith only[t0,o7,t2,o9,w0,w1,t8,o5,o2,uv,hg,hk,lmu,xmu,wax0,wax3,q5]
   ·rcases nu with q5|q5
    ·linarith only[t0,o7,t2,o9,t4,h.q.hK,t8,o5,av,rb,hs,rv,lmu,xmu,wax0,wax2,q5]
    ·rcases h.vCases with q4|⟨q4,q9,j8,j5,f7,g3⟩
     ·rcases nearDiv53 nuq with q2|⟨q2,j3⟩
      ·linarith only[o7,o8,o9,t4,w0,w1,t8,o4,uv,cm,rb,hk,q7,wax0,wax1,wax2,q5,q2]
      ·rcases h.cash67 with q0|⟨q0,j1⟩
       ·rcases step53 k (-1) with q6|q6
        ·exfalso;linarith only[o7,o8,h.q.hs,re,ie,hk,q6]
        ·rcases step53 i (0) with q8|q8
         ·rcases step53 k (0) with j0|j0
          ·linarith only[w0,w1,t8,o5,re,ut,cm,ie,hk,q7,wax1,wax2,q2,q0,q8,j0]
          ·linarith only[o7,t2,t8,o5,re,ut,cm,q7,wax1,wax2,q4,q2,q0,j0]
         ·linarith only[o7,o9,t8,o5,re,ut,cm,q7,wax1,wax2,q2,q0,q6,q8]
       ·rcases h.uCases with q6|⟨q6,f5,g8,y1,y3⟩
        ·linarith only[o7,w0,w1,t8,o5,re,cm,hk,q7,wax1,wax2,q4,q2,q0,q6]
        ·rcases step53 T (7) with q8|q8
         ·rcases splitGap53 h.modT (by decide) (1) with j0|j0
          ·linarith only[o7,t8,av,uk,cm,ie,hk,q7,wax0,wax1,wax2,q4,j1,q6,j0]
          ·exfalso;linarith only[q6,q8,j0]
         ·rcases splitGap53 h.modT (by decide) (1) with j0|j0
          ·exfalso;linarith only[o8,uv,q8,j0]
          ·linarith only[o7,t8,o5,re,um,uk,cm,q7,wax0,wax1,wax2,q4,j0]
     ·have vr:=hv q4
      rcases nearDiv53 nuq with q2|⟨q2,j3⟩
      ·linarith only[o7,t2,o9,h.q.hs,t8,o5,o2,av,cm,hk,q7,wax0,wax1,wax2,q5,q9,q2]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
       ·exfalso;linarith only[o7,vr,q0]
       ·rcases step53 k (2) with q6|q6
        ·linarith only[t2,t8,o5,ut,av,cm,ie,hk,q7,wax1,wax2,q9,j5,q2,q0,q6]
        ·linarith only[o7,t2,t8,o5,o2,av,cm,ie,q7,wax1,wax2,q9,q2,q0,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q5|q5
   ·linarith only[o7,t2,o9,t4,h.q.hK,t8,o5,o2,av,cm,hs,hL,lmu,xmu,q7,y,q5]
   ·rcases nearDiv53 nuq with q4|⟨q4,q9⟩
    ·linarith only[o7,o8,o9,h.q.hs,t8,o2,o4,um,av,cm,hk,lmu,xmu,q7,y,q5,q4]
    ·rcases h.bucket hg with q2|⟨q2,j3⟩|⟨q2,j3⟩|⟨q2,j3⟩
     ·exfalso;linarith only[q7,q2]
     ·linarith only[o7,o8,o9,h.q.hK,h.q.hs,t8,h.limit,o4,re,av,rb,xmu,q7,y,q4,q9,j3]
     ·rcases h.vCases with q0|⟨q0,j1,j7,f0,g1,g9⟩
      ·rcases h.cash67 with q6|⟨q6,f5⟩
       ·rcases step53 k (-1) with q8|q8
        ·exfalso;linarith only[o7,o8,h.q.hs,re,ie,hk,q8]
        ·rcases step53 i (0) with j0|j0
         ·rcases step53 k (0) with f1|f1
          ·linarith only[w0,w1,t8,o5,re,ut,ie,hk,xmu,y,q4,q9,q2,j3,q6,j0,f1]
          ·linarith only[o7,t2,t8,o5,re,ut,xmu,y,q4,q9,q2,j3,q0,q6,f1]
         ·linarith only[o7,o9,t8,o5,re,ut,xmu,y,q4,q9,q2,j3,q6,q8,j0]
       ·rcases h.uCases with q8|⟨q8,g2,y4,y0,g5⟩
        ·linarith only[o7,w0,w1,t8,o5,re,hk,xmu,y,q4,q9,q2,j3,q0,q6,q8]
        ·rcases step53 T (7) with j0|j0
         ·rcases splitGap53 h.modT (by decide) (1) with f1|f1
          ·linarith only[o7,o9,t8,av,uk,hk,xmu,y,q4,q9,q2,j3,q0,f5,q8,f1]
          ·exfalso;linarith only[q8,j0,f1]
         ·rcases splitGap53 h.modT (by decide) (1) with f1|f1
          ·exfalso;linarith only[um,j0,f1]
          ·linarith only[o7,o9,t8,o5,re,uk,ur,xmu,y,q4,q9,q2,j3,q0,f1]
      ·have vr:=hv q0
       rcases splitGap53 h.q.hp (by decide) (0) with q6|q6
       ·exfalso;linarith only[o7,vr,q6]
       ·rcases step53 k (2) with q8|q8
        ·linarith only[w0,w1,t8,o4,ut,av,ie,hk,xmu,y,q4,q9,q2,j3,j1,f0,q6,q8]
        ·linarith only[o7,t2,o9,t8,o5,ut,xmu,y,q4,q9,q2,j3,g1,q6,q8]
     ·linarith only[o7,t2,o9,h.q.hK,t8,h.limit,o5,ut,av,cm,rv,xmu,y,q4,q9,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o4:=h.pay.floor;have o5:=h.pay.pos;have o6:=h.q.he.1;have o7:=h.q.he.2;have o8:=h.q.hv.1;have o9:=h.q.hv.2;have t0:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t4:=h.q.ha;have t5:=h.q.hX;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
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
   ·linarith only[t0,o7,o9,t4,h.q.hs,t8,o5,o2,av,hg,hw,high.eq,wax0,wax1,wax2,wax3]
   ·exfalso;linarith only[o8,o9,t4,w0,w1,hg,hw,high.eq,wax0]
   ·linarith only[t0,t5,o7,o8,o9,t4,w0,w1,t8,o2,o4,av,hg,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (114) with q5|q5
    ·exfalso;linarith only[o7,o8,o9,t4,w0,hg,la,high.eq,wax0,q5]
    ·rcases h.vCases with q4|⟨q4,q9,j8,j5,f7,g3⟩
     ·rcases h.uCases with q2|⟨q2,j3,f4,j9,g0⟩
      ·linarith only[t1,t5,o7,w0,w1,t8,o5,ut,cm,q7,wax0,wax1,q5,q4,q2]
      ·rcases step53 r (231) with q0|q0
       ·exfalso;linarith only[o8,o9,w0,w1,hg,high.eq,wax0,f4,q0]
       ·linarith only[t0,t1,t5,o7,o9,w0,w1,t8,o5,ut,uv,high.eq,wax0,wax1,q4,f4,q0]
     ·rcases splitGap53 h.q.hp (by decide) (115) with q2|q2
      ·exfalso;linarith only[o7,hg,high.eq,wax0,q9,j5,q2]
      ·linarith only[t1,t5,o7,t2,t8,o5,ut,av,cm,ie,high.eq,q7,wax0,wax1,q9,q2]
   ·linarith only[t0,o7,o8,o9,w0,w1,t8,o2,o4,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (178) with q5|q5
    ·linarith only[t0,t1,o8,o9,t4,w0,t8,o5,o2,av,hg,la,high.eq,wax0,wax1,wax2,q5]
    ·rcases h.vCases with q4|⟨q4,q9,j8,j5,f7,g3⟩
     ·rcases h.uCases with q2|⟨q2,j3,f4,j9,g0⟩
      ·rcases step53 k (165) with q0|q0
       ·exfalso;linarith only[o8,o9,t4,w0,w1,hg,high.eq,wax0,q0]
       ·rcases step53 i (0) with q6|q6
        ·linarith only[t0,t1,o7,w0,t8,o5,o2,ut,av,hg,la,high.eq,wax0,wax1,wax2,q4,q6]
        ·linarith only[t1,o7,t8,o5,ut,cm,q7,wax1,wax2,q5,q4,q2,q0,q6]
      ·linarith only[t0,t1,o7,t2,o9,w0,w1,t8,o5,av,hg,high.eq,wax0,wax1,wax2,j3,f4]
     ·rcases step53 r (180) with q2|q2
      ·exfalso;linarith only[hg,high.eq,wax0,q9,j5,q2]
      ·linarith only[t1,o7,t2,o9,t8,o5,ut,uv,cm,high.eq,q7,wax0,wax1,wax2,q9,q2]
   ·rcases h.mains60 high with ⟨q5,j4⟩|⟨q5,j4,f2,j6⟩|⟨q5,j4,f2,j6⟩|⟨q5,j4,f2,j6,f6⟩|⟨q5,j4,f2,j6,f6⟩
    ·rcases h.cash67 with q4|⟨q4,q9⟩
     ·linarith only[t5,o6,o8,o9,t4,t8,av,cm,lm,high.w5,q7,wax0,wax1,wax2,j4,q4]
     ·rcases h.vCases with q2|⟨q2,j3,f4,j9,g0,g7⟩
      ·rcases splitGap53 h.q.hp (by decide) (84) with q0|q0
       ·linarith only[t0,t5,o7,o8,o9,t4,t8,o4,av,lm,high.w2,wax0,wax1,wax2,q9,q0]
       ·rcases h.uCases with q6|⟨q6,f5,g8,y1,y3⟩
        ·linarith only[t5,o7,t8,o4,cm,ie,lm,high.eq,q7,wax0,wax1,wax2,q9,q2,q0,q6]
        ·rcases splitGap53 h.q.hp (by decide) (85) with q8|q8
         ·linarith only[t0,t5,o7,o8,o9,t8,o4,av,lm,high.w5,wax0,wax1,wax2,q9,g8,q8]
         ·linarith only[t5,o7,t8,o4,uv,cm,ie,lm,high.eq,q7,wax0,wax1,wax2,q9,q2,q8]
      ·linarith only[t5,o7,t8,av,cm,high.eq,high.w2,high.w5,q7,wax0,wax1,wax2,q9,j3,j9,g0]
    ·rcases splitGap53 h.q.hp (by decide) (84) with q4|q4
     ·linarith only[t0,t5,o7,o9,t4,t8,o2,av,high.eq,high.w2,wax0,wax1,wax2,j4,j6,q4]
     ·rcases h.vCases with q2|⟨q2,j3,f4,j9,g0,g7⟩
      ·rcases step53 p (798) with q0|q0
       ·linarith only[t5,o7,t8,ut,cm,ie,high.eq,q7,wax0,wax1,wax2,q5,j4,j6,q4,q0]
       ·rcases step53 a (0) with q6|q6
        ·linarith only[t5,o6,o9,t8,o2,av,cm,high.eq,high.w2,q7,wax0,wax1,wax2,j6,q4,q6]
        ·linarith only[t5,t8,ut,cm,high.eq,q7,wax0,wax1,wax2,q5,j4,f2,q4,q2,q0,q6]
      ·linarith only[t5,o7,o9,t8,ut,av,cm,high.eq,high.w2,q7,wax0,wax1,wax2,j6,q2,j3]
    ·rcases h.vCases with q4|⟨q4,q9,j8,j5,f7,g3⟩
     ·linarith only[t5,o7,t8,ut,cm,lm,high.eq,q7,wax0,wax1,wax2,q5,j4,j6,q4]
     ·linarith only[t5,o7,t8,ut,av,cm,high.eq,high.w2,q7,wax0,wax1,wax2,f2,j6,q4,q9]
    ·linarith only[t5,o6,o8,o9,t8,h.limit,o2,av,cm,high.w2,high.w5,q7,wax0,wax1,wax2,j6]
    ·linarith only[t5,o6,o8,o9,t8,h.limit,o2,av,cm,high.w2,high.w5,q7,wax0,wax1,wax2,j6]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t1,t5,o7,o9,t4,t8,o5,o4,ut,av,cm,lm,high.w5,q7,wax0,wax1]
    ·linarith only[t1,t5,o7,o9,t8,o5,o4,av,cm,lm,lb,high.w2,high.w5,q7,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,o7,t2,o9,h.q.hK,w0,t8,o5,ut,av,la,high.eq,high.w2,q7,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,o7,t2,o9,t4,h.q.hs,t8,o5,um,ut,high.eq,high.w2,q7,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,o7,o9,t4,h.q.hs,t8,o5,o4,ut,av,cm,high.eq,high.w2,f3,y]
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
theorem A512New73:Rules53 .a 512 ⟨1203194054513563335680,1203194054513563335680,-1654216438005960383104,490566397618663838720,857115552793981281280,-1347681950412645120000,0,0,435796180071011865165,2089857558546158740480,22987988932093532160,81113957492979421696,-800024953445284044350,214311452190166377060,50032562754714894860,21372023983669507420,35718575365027729510⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o4:=h.pay.floor;have o5:=h.pay.pos;have o6:=h.q.he.1;have o7:=h.q.he.2;have o8:=h.q.hv.1;have o9:=h.q.hv.2;have t0:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t3:=h.q.hr;have t5:=h.q.hX;have t6:=h.oddLimit;have t7:=h.limit;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q1,j2,f9⟩|⟨q3,q1,j2,f9,g6⟩|⟨q3,q1⟩|⟨q3,q1,j2⟩|⟨q3,q1⟩|⟨q3,q1,j2⟩|⟨q3,q1,j2⟩|⟨q3,q1⟩
  ·linarith only[t0,t2,o8,t8,o5,o2,re,ezr,erz,q3,q1,j2,f9]
  ·linarith only[t0,t2,o8,o5,o2,re,ezr,erz,q3,q1,j2,f9,g6]
  ·rcases h.noGPay with q5|⟨q5,j4⟩|q5
   ·exfalso;linarith only[o6,o8,o9,w0,w1,t7,az,q3,q5]
   ·rcases h.cash67 with q4|⟨q4,q9⟩
    ·linarith only[t0,t1,t5,o9,t8,t7,o5,re,ut,erz,az,q3,q1,j4,q4]
    ·linarith only[t0,t1,t5,o7,t8,t7,o5,re,ezr,erz,az,q3,q1,j4,q9]
   ·rcases h.zeros60 with ⟨q4,q9⟩|⟨q4,q9⟩|⟨q4,q9,j8,j5⟩|⟨q4,q9,j8,j5⟩|⟨q4,q9,j8,j5⟩|⟨q4,q9,j8,j5⟩|⟨q4,q9,j8,j5⟩
    ·rcases h.cash67 with q2|⟨q2,j3⟩
     ·linarith only[t0,t1,t5,o9,t8,t7,o5,re,ut,erz,az,q3,q1,q9,q2]
     ·linarith only[t0,t1,t5,o7,t8,t7,o5,re,ezr,erz,az,q3,q1,q9,j3]
    ·linarith only[t0,t1,t5,o7,t8,t7,t6,yn,rb,ez,ezr,erz,q3,q1,q5,q9]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j3⟩|q2|q2|q2
     ·exfalso;linarith only[q4,q2]
     ·linarith only[t0,t1,t5,o7,t2,o9,t8,t7,ut,rb,ezr,q3,q1,j5,q2]
     ·linarith only[t0,t1,t5,o6,o8,t3,t8,o2,ezr,erz,q3,q1,j5,q2]
     ·linarith only[t0,t1,t5,o6,o8,o9,t8,t7,o2,ut,ezr,erz,q3,q1,q2]
     ·linarith only[t0,t1,t5,o6,o8,t8,t7,o2,re,ezr,erz,q3,q1,q2,j3]
     ·linarith only[t0,t1,t5,o9,t3,t8,re,ut,ezr,erz,hz.hw,q3,q1,j8,q2]
     ·linarith only[t0,t1,t5,o9,t3,t8,t7,re,ut,ezr,erz,hz.hw,q3,q1,q2]
     ·linarith only[t0,t1,t5,o9,t3,t8,t7,re,ut,ezr,erz,hz.hw,q3,q1,q2]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·exfalso;linarith only[q4,q2]
     ·linarith only[t0,t1,t5,o7,t2,o9,t3,t8,t7,rb,ezr,q3,q1,q5,q2]
     ·rcases h.alignedZero73 q4 q9 with ⟨q0,alignedPay⟩|⟨⟨q0,j1⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
      ·rcases alignedPay with q6|q6
       ·linarith only[t0,t1,t5,o6,o8,t3,t8,o2,ezr,erz,q3,q1,q0,q6]
       ·linarith only[t0,t1,t5,o6,o8,o9,t8,t7,o2,ut,ezr,erz,q3,q1,q6]
      ·rcases alignedPay with q6|⟨q6,f5⟩
       ·linarith only[t0,t1,t5,o6,o8,t3,t8,o2,ezr,erz,q3,q1,j1,q6]
       ·linarith only[t0,t1,t5,o8,t3,t8,t7,o2,re,ezr,erz,q3,q1,q6,f5]
      ·linarith only[t0,t1,t5,t3,t8,ut,ezr,erz,q3,q1,q4,j5,q2,q0]
      ·rcases alignedPay with q6|q6
       ·linarith only[t0,t1,t5,o6,t8,re,ut,ezr,erz,q3,q1,q4,j5,q0,q6]
       ·linarith only[t0,t1,t5,o6,o9,t8,t7,re,ut,ezr,erz,q3,q1,q4,q6]
      ·rcases alignedPay with q6|q6
       ·linarith only[t0,t1,t5,o6,t8,re,ut,ezr,erz,q3,q1,q4,j5,q0,q6]
       ·linarith only[t0,t1,t5,o6,o9,t8,t7,re,ut,erz,q3,q1,q4,j5,q6]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q4,q0]
      ·linarith only[t0,t1,t5,o7,t2,o9,t3,t8,rb,ezr,q3,q1,q5,q2,q0]
      ·linarith only[t0,t1,t5,t8,t6,re,ut,av,yn,erz,q3,q1,q4,j5,q2,q0]
      ·linarith only[t0,t1,t5,t8,t6,re,ut,yn,ay,ezr,erz,q3,q1,q2,q0,j1]
      ·linarith only[t0,t1,t5,t8,t6,re,ut,yn,ezr,erz,az,q3,q1,j5,q2,q0]
      ·linarith only[t0,t1,t5,t8,re,ut,av,ezr,erz,q3,q1,q4,j5,q2,q0]
      ·linarith only[t0,t1,t5,t8,re,ut,av,ez,erz,q3,q1,q4,j5,q2,q0]
    ·linarith only[t0,t1,t5,o6,o8,t8,re,ut,ez,ezr,erz,q3,q1,j8,j5]
    ·rcases h.alignedZero73 q4 q9 with ⟨q2,alignedPay⟩|⟨⟨q2,j3⟩,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩
     ·rcases alignedPay with q0|q0
      ·linarith only[t0,t1,t5,o6,o8,t8,o2,un,ezr,erz,q3,q1,q2,q0]
      ·linarith only[t0,t1,t5,o6,o8,o9,t8,t7,o2,ut,ezr,erz,q3,q1,q0]
     ·rcases alignedPay with q0|⟨q0,j1⟩
      ·linarith only[t0,t1,t5,o6,o8,t8,o2,re,ezr,erz,q3,q1,j3,q0]
      ·linarith only[t0,t1,t5,o8,o9,t3,t8,t7,o2,ezr,erz,q3,q1,q0,j1]
     ·linarith only[t0,t1,t5,o6,o9,t8,re,ut,ezr,erz,hz.hw,q3,q1,j5,q2]
     ·rcases alignedPay with q0|q0
      ·linarith only[t0,t1,t5,o6,t8,re,ut,ezr,erz,hz.hw,q3,q1,j5,q2,q0]
      ·linarith only[t0,t1,t5,o6,o9,t8,t7,re,ut,ezr,erz,hz.hw,q3,q1,q0]
     ·rcases alignedPay with q0|q0
      ·linarith only[t0,t1,t5,o6,t8,re,ut,ezr,erz,hz.hw,q3,q1,j5,q2,q0]
      ·linarith only[t0,t1,t5,o6,o9,t8,t7,re,ut,ezr,erz,hz.hw,q3,q1,q0]
    ·rcases h.alignedZero73 q4 q9 with ⟨q2,alignedPay⟩|⟨⟨q2,j3⟩,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩
     ·rcases alignedPay with q0|q0
      ·linarith only[t0,t1,t5,o6,o8,t8,o2,re,ezr,erz,q3,q1,q2,q0]
      ·linarith only[t0,t1,t5,o6,o8,o9,t8,t7,o2,ut,ezr,erz,q3,q1,q0]
     ·rcases alignedPay with q0|⟨q0,j1⟩
      ·linarith only[t0,t1,t5,o6,o8,t3,t8,o2,ezr,erz,q3,q1,j3,q0]
      ·linarith only[t0,t1,t5,o6,o8,t8,t7,o2,re,ezr,erz,q3,q1,q0,j1]
     ·linarith only[t0,t1,t5,o6,o9,t8,re,ut,ezr,erz,hz.hw,q3,q1,j5,q2]
     ·rcases alignedPay with q0|q0
      ·linarith only[t0,t1,t5,o6,t8,re,ut,ezr,erz,hz.hw,q3,q1,j5,q2,q0]
      ·linarith only[t0,t1,t5,o6,o9,t8,t7,re,ut,ezr,erz,hz.hw,q3,q1,q0]
     ·rcases alignedPay with q0|q0
      ·linarith only[t0,t1,t5,o6,t8,re,ut,ezr,erz,hz.hw,q3,q1,j5,q2,q0]
      ·linarith only[t0,t1,t5,o6,o9,t8,t7,re,ut,ezr,erz,hz.hw,q3,q1,q0]
  ·linarith only[t0,t1,t5,o7,t7,o5,o4,re,ut,ezr,erz,az,q3,q1,j2]
  ·linarith only[t0,t1,t5,h.q.ha,t8,t7,o4,ut,ue,rb,ez,ezr,az,q3,q1]
  ·rcases h.vCases with q5|⟨q5,j4,f2,j6,f6,y2⟩
   ·rcases h.fix with q4|⟨q4,q9,j8⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with q2|q2
     ·exfalso;linarith only[o8,ez,kwz,q3,q2]
     ·rcases h.zeros60 with ⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩
      ·exfalso;linarith only[q4,q0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
       ·rcases step53 r (128) with q8|q8
        ·linarith only[t0,t1,t2,h.q.hK,t8,o5,ut,q1,j2,q5,q4,q2,q8]
        ·linarith only[t0,t1,t2,t8,o5,ut,ay,q3,q1,j2,q5,q4,q2,j1,q6,q8]
       ·rcases step53 k (0) with q8|q8
        ·rcases step53 r (128) with j0|j0
         ·linarith only[t0,t1,w0,w1,t8,o5,ut,q3,q1,j2,q5,q4,q2,q8,j0]
         ·linarith only[t0,t1,o8,w0,w1,t8,o5,ut,ez,q3,q1,j2,q4,q8,j0]
        ·linarith only[t0,t1,o7,t2,t8,o5,ut,q1,j2,q5,q4,q2,q8]
      ·linarith only[t0,t1,o7,w0,w1,t8,o5,o4,ut,av,q3,q1,j2,j1,j7,f0]
      ·linarith only[t0,t1,o7,t2,o9,h.q.hK,t8,o4,ut,av,q3,q1,j2,j1,j7]
      ·linarith only[t0,t1,o7,h.q.hs,w0,w1,t8,o4,ut,av,ez,q3,q1,j2,j1,j7]
      ·linarith only[t0,t1,o7,w0,w1,t8,ut,rb,ez,q3,q1,j2,q4,j1,j7,f0]
      ·linarith only[t0,t1,o7,w0,w1,t8,o5,ut,av,ez,q3,q1,j2,j1,j7,f0]
    ·rcases h.uCases with q2|⟨q2,j3,f4,j9,g0⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
      ·exfalso;linarith only[o8,ez,kwz,q3,q0]
      ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
       ·exfalso;linarith only[q4,q2,q6]
       ·rcases step53 k (0) with q8|q8
        ·linarith only[t0,t1,o7,w0,w1,t8,o5,ez,q3,q1,j2,q2,q0,q6,q8]
        ·linarith only[t0,t1,o7,t2,t8,o5,q1,j2,q5,q2,q0,q6,q8]
     ·rcases h.cash67 with q0|⟨q0,j1⟩
      ·exfalso;linarith only[q4,q0]
      ·rcases splitGap53 h.q.hp (by decide) (63) with q6|q6
       ·linarith only[t0,t1,o7,t8,o5,uk,ez,kwz,q3,q1,j2,q2,f4,j1,q6]
       ·rcases step53 T (10) with q8|q8
        ·linarith only[t0,t1,t2,t8,uk,ez,q3,q1,j2,q5,q2,f4,j1,q6,q8]
        ·linarith only[t0,t1,o7,t2,t8,o5,uv,uk,q1,j2,q5,q6,q8]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
    rcases h.neg hz with q4|⟨q4,q9⟩
    ·linarith only[t0,t1,w0,w1,t8,o5,o4,ut,av,q3,q1,j2,j4,j6,ve,q4]
    ·linarith only[t0,t1,t2,t8,o5,ut,kz,q3,q1,j2,q5,f6,ve,q9]
  ·linarith only[t0,t1,t5,o7,w0,w1,o5,ut,uv,uk,ez,kwz,q3,q1,j2]
  ·linarith only[t0,t1,t5,o7,w0,w1,t8,o5,ut,uv,uk,ez,kwz,q3,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o5:=h.pay.pos;have o6:=h.q.he.1;have t1:=h.q.hL;have t5:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q1⟩|⟨q3,q1,j2⟩|⟨q3,q1,j2⟩|⟨q3,q1⟩
  ·rcases hf with q5|q5
   ·linarith only[h.q.hc,t1,t5,h.q.he.2,h.q.hi,h.q.hs,h.cz,o5,uv,uk,hg,ie,lf,q1,q5]
   ·linarith only[h.q.hc,t1,t5,o6,h.q.ha,h.q.hs,h.b0,h.so,h.cz,o5,o2,av,hg,lf,q3,q1,q5]
  ·rcases hf with q5|q5
   ·linarith only[h.q.hc,t1,t5,o6,h.q.hs,h.b0,h.so,h.cz,o5,o2,uv,hg,ie,q3,j2,q5]
   ·linarith only[h.q.hc,t1,t5,o6,h.q.ha,h.q.hs,h.b0,h.so,h.cz,o5,o2,av,hg,lf,q1,j2,q5]
  ·linarith only[t5,o6,h.b0,h.so,h.cz,o5,o2,h.pay.floor,ut,uv,av,cm,gr,her,q3,q1,j2]
  ·linarith only[t1,t5,o6,h.q.hi,h.q.hv.2,h.q.ha,h.cz,o2,h.pay.floor,uv,cm,gr,her,hw,q3,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o4:=h.pay.floor;have o5:=h.pay.pos;have o6:=h.q.he.1;have o9:=h.q.hv.2;have t0:=h.q.hc;have t2:=h.q.hi;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q5|q5
    ·linarith only[t0,o6,t2,h.q.hv.1,h.q.ha,w0,w1,t8,o5,o2,av,hg,hs,hL,hX,wax0,wax1,q5]
    ·linarith only[t0,o6,t2,o9,h.q.hK,h.q.hs,t8,o4,um,ut,av,hg,hX,lmu,wax0,wax1,q5]
   ·rcases nu with q5|q5
    ·linarith only[t0,o6,h.q.ha,h.q.hs,w0,w1,t8,o5,o2,av,rb,hg,hs,xmu,wax0,wax1,wax3,q5]
    ·linarith only[t0,o6,t2,o9,h.q.hs,t8,o5,um,ut,hg,hk,xmu,wax0,wax1,wax3,q5]
   ·rcases nu with q5|q5
    ·linarith only[t0,o6,h.q.ha,h.q.hs,w0,w1,t8,o5,o2,av,rb,hg,hs,lmu,xmu,wax0,wax3,q5]
    ·linarith only[t0,o6,t2,o9,w0,w1,t8,o5,um,ut,hg,hk,lmu,xmu,wax0,wax3,q5]
   ·linarith only[o6,t2,w0,w1,t8,o5,ut,uk,ur,cm,hk,rv,q7,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q5|q5
   ·linarith only[t0,h.q.hL,o6,t2,o9,h.q.ha,h.q.hK,t8,o5,o2,av,hs,lmu,xmu,q7,y,q5]
   ·rcases nearDiv53 nuq with q4|⟨q4,q9⟩
    ·linarith only[o6,t2,o9,h.q.hs,t8,o2,o4,um,av,cm,hk,lmu,xmu,q7,y,q5,q4]
    ·rcases h.bucket hg with q2|⟨q2,j3⟩|⟨q2,j3⟩|⟨q2,j3⟩
     ·exfalso;linarith only[q7,q2]
     ·linarith only[o6,w0,w1,t8,h.limit,o5,o4,ut,av,rb,hk,rv,xmu,q7,y,q5,q4,j3]
     ·linarith only[o6,t2,w0,w1,t8,o5,ut,ur,ie,hk,rv,xmu,y,q5,q4,q2,j3]
     ·linarith only[o6,w0,w1,t8,h.limit,o5,o4,ut,av,cm,rb,hk,rv,xmu,y,q5,q4,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o4:=h.pay.floor;have o5:=h.pay.pos;have o6:=h.q.he.1;have o7:=h.q.he.2;have o8:=h.q.hv.1;have t0:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t4:=h.q.ha;have t5:=h.q.hX;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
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
   ·linarith only[t0,o6,t4,h.q.hs,w0,w1,t8,o5,ut,av,hg,lb,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[t0,t1,o6,t4,h.q.hs,w0,w1,t8,o5,ut,av,hg,lb,high.eq,wax0,wax1,wax2]
   ·linarith only[t0,t5,o6,t4,h.q.hs,w0,w1,t8,o5,o2,av,hg,lb,high.eq,wax0,wax1,wax2]
   ·linarith only[t0,t1,t5,o6,t4,h.q.hs,w0,w1,t8,o5,o2,av,hg,lb,high.eq,wax0,wax1]
   ·linarith only[t0,o6,t4,h.q.hs,w0,w1,t8,o5,o2,av,hg,lb,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (358) with q5|q5
    ·rcases splitGap53 h.q.hp (by decide) (178) with q4|q4
     ·exfalso;linarith only[o7,o8,h.q.hv.2,t4,w0,hg,la,high.eq,wax0,q4]
     ·exfalso;linarith only[o8,t4,w0,w1,hg,ie,high.eq,wax0,q5,q4]
    ·rcases h.uCases with q4|⟨q4,q9,j8,j5,f7⟩
     ·rcases h.vCases with q2|⟨q2,j3,f4,j9,g0,g7⟩
      ·rcases splitGap53 h.q.hp (by decide) (179) with q0|q0
       ·linarith only[t1,t2,w0,w1,t8,o5,ut,cm,q7,wax0,wax1,wax2,q5,q4,q2,q0]
       ·linarith only[t1,o6,t2,w0,w1,t8,o5,ut,cm,ie,q7,wax0,wax1,wax2,q4,q0]
      ·rcases splitGap53 h.q.hp (by decide) (179) with q0|q0
       ·exfalso;linarith only[o7,hg,high.eq,wax0,j3,j9,q0]
       ·linarith only[t0,t1,o7,t2,t8,o5,o2,av,ie,high.eq,wax0,wax1,wax2,j3,j9,q0]
     ·rcases step53 k (333) with q2|q2
      ·linarith only[t0,t1,o8,w0,w1,t8,o5,av,hg,ie,high.eq,wax0,wax1,wax2,q9,j8,q2]
      ·linarith only[t0,t1,t2,w0,w1,t8,o5,av,hg,ie,high.eq,wax0,wax1,wax2,q9,j8,q2]
   ·rcases h.mains60 high with ⟨q5,j4⟩|⟨q5,j4,f2,j6⟩|⟨q5,j4,f2,j6⟩|⟨q5,j4,f2,j6,f6⟩|⟨q5,j4,f2,j6,f6⟩
    ·rcases h.cash67 with q4|⟨q4,q9⟩
     ·linarith only[t5,o6,t4,t8,av,cm,ie,lm,high.w2,high.w5,q7,wax0,wax1,wax2,j4,q4]
     ·linarith only[t5,o6,t4,t8,o4,av,cm,lm,high.w2,high.w5,q7,wax0,wax1,wax2,j4,q9]
    ·rcases splitGap53 h.q.hp (by decide) (170) with q4|q4
     ·rcases step53 p (1653) with q2|q2
      ·exfalso;linarith only[o7,o8,h.q.hv.2,t4,high.w2,wax0,j6,q4,q2]
      ·linarith only[t0,t5,t4,t8,o2,av,hg,lm,high.w2,wax0,wax1,wax2,j4,f2,q4,q2]
     ·rcases h.vCases with q2|⟨q2,j3,f4,j9,g0,g7⟩
      ·rcases step53 p (1679) with q0|q0
       ·linarith only[t5,o6,t8,ut,cm,high.eq,q7,wax0,wax1,wax2,q5,j4,j6,q4,q2,q0]
       ·linarith only[t5,t2,t8,ut,cm,ie,high.eq,q7,wax0,wax1,wax2,q5,j4,q4,q2,q0]
      ·linarith only[t5,t2,t8,ut,av,cm,ie,high.eq,high.w2,q7,wax0,wax1,wax2,j6,q2,j3]
    ·rcases h.vCases with q4|⟨q4,q9,j8,j5,f7,g3⟩
     ·linarith only[t5,t2,t8,ut,av,cm,lm,high.eq,q7,wax0,wax1,wax2,q5,j4,j6,q4]
     ·linarith only[t5,t2,t8,ut,av,cm,high.eq,high.w2,q7,wax0,wax1,wax2,f2,j6,q4,q9]
    ·linarith only[t5,o6,o8,h.q.hv.2,t8,o2,av,cm,lm,high.w2,high.w5,q7,wax0,wax1,wax2,j6]
    ·linarith only[t5,o6,t4,t8,o2,av,cm,ie,lm,high.w5,q7,wax0,wax1,wax2,j6,f6]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t1,t5,o6,t4,t8,o5,o2,o4,av,cm,high.eq,high.w2,high.w5,q7,wax0,wax1]
    ·linarith only[t1,t5,o6,w0,w1,t8,o5,o2,o4,av,cm,lm,high.w2,high.w5,q7,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,o6,t4,h.q.hs,w0,w1,t8,o5,o2,av,lb,high.eq,high.w2,q7,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,o6,h.q.hs,w0,w1,t8,o5,o2,av,la,lb,high.eq,high.w2,q7,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,o6,t4,h.q.hs,w0,w1,t8,o5,ut,av,lb,high.eq,high.w2,q7,f3,y]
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
theorem A64Other73x195c3b4m1:Rules53 .a 64 ⟨6795913303973451082526313984,8308214524840706917287233120,-35455410786661863284835998720,6634832593518797804456265740,11092872799812133837961733620,-17727705393330931642417999360,-161080710454653278070048244,0,4924117959572970235033372064,2404351405836921871089366016,410076131230431323514022528,1011163982689661791286364032,-10218754482088914372123180448,2474389439277498446747376300,661905162591064770278192083,461720077843636391380657122,412398239879583074457896050⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o4:=h.pay.floor;have o5:=h.pay.pos;have o6:=h.q.he.1;have o7:=h.q.he.2;have o8:=h.q.hv.1;have o9:=h.q.hv.2;have t0:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t3:=h.q.hr;have t5:=h.q.hX;have t7:=h.limit;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q1,j2,f9⟩|⟨q3,q1,j2,f9,g6⟩|⟨q3,q1⟩|⟨q3,q1,j2⟩|⟨q3,q1⟩|⟨q3,q1,j2⟩|⟨q3,q1,j2⟩|⟨q3,q1⟩
  ·linarith only[t0,w0,t8,o5,o2,un,ezr,erz,q3,q1,j2,f9]
  ·linarith only[t0,w0,o5,o2,un,ezr,erz,q3,q1,j2,f9,g6]
  ·rcases h.fix with q5|⟨q5,j4,f2⟩
   ·rcases h.noGPay with q4|⟨q4,q9⟩|q4
    ·linarith only[t0,t1,t5,o8,o9,w0,t8,o5,ut,ez,az,hz.hw,q3,q1,q5,q4]
    ·linarith only[t0,t1,t5,o7,o8,o9,w0,t8,t7,re,ut,az,q3,q1,q5,q9]
    ·rcases h.zeros60 with ⟨q2,j3⟩|⟨q2,j3⟩|⟨q2,j3,f4,j9⟩|⟨q2,j3,f4,j9⟩|⟨q2,j3,f4,j9⟩|⟨q2,j3,f4,j9⟩|⟨q2,j3,f4,j9⟩
     ·linarith only[t0,t1,t5,o6,o8,o9,t3,w0,t8,um,erz,az,q3,q1,q5,j3]
     ·linarith only[t0,t1,t5,o7,t2,o9,t3,w0,t8,t7,o2,ezr,q3,q1,q4,j3]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t0,t1,t5,o7,t2,o9,w0,w1,t8,t7,ut,ezr,q3,q1,j9,q0]
      ·linarith only[t0,t1,t5,o6,o8,o9,t3,w0,t8,o2,ezr,erz,q3,q1,j9,q0]
      ·linarith only[t0,t1,t5,o6,o8,o9,w0,t8,t7,ut,ezr,erz,q3,q1,q5,q0]
      ·linarith only[t0,t1,t5,o6,t3,w0,t8,t7,ut,ez,ezr,erz,q3,q1,q0,j1]
      ·linarith only[t0,t1,t5,o6,o9,w0,t8,ut,ezr,erz,hz.hw,q3,q1,q5,f4,q0]
      ·linarith only[t0,t1,t5,o9,t3,w0,t8,t7,re,ut,ezr,erz,hz.hw,q3,q1,q0]
      ·linarith only[t0,t1,t5,o9,t3,w0,t8,t7,re,ut,ezr,erz,hz.hw,q3,q1,q0]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q5,q0]
      ·linarith only[t0,t1,t5,o7,t2,o9,w0,t8,t7,re,ut,ezr,q3,q1,q4,q0]
      ·linarith only[t0,t1,t5,o6,o9,t3,w0,t8,o2,un,ezr,q3,q1,f4,j9,q0]
      ·linarith only[t0,t1,t5,o6,o8,o9,w0,t8,t7,ut,ezr,erz,q3,q1,q5,q0]
      ·linarith only[t0,t1,t5,o6,t3,w0,t8,t7,ut,ez,ezr,erz,q3,q1,q0,j1]
      ·linarith only[t0,t1,t5,o6,t3,w0,t8,ut,ez,ezr,erz,hz.hw,q3,q1,j9,q0]
      ·linarith only[t0,t1,t5,o6,o8,o9,w0,t8,t7,o2,un,ezr,erz,q3,q1,q0]
      ·linarith only[t0,t1,t5,o6,o8,o9,t3,w0,t8,t7,o2,ezr,erz,q3,q1,q0]
     ·linarith only[t0,t1,t5,o8,o9,w0,t8,ut,ezr,erz,q3,q1,q5,f4,j9]
     ·rcases h.vCases with q0|⟨q0,j1,j7,f0,g1,g9⟩
      ·rcases h.neg hz with q6|⟨q6,f5⟩
       ·rcases h.alignedZero73 q2 j3 with ⟨q8,alignedPay⟩|⟨⟨q8,g2⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
        ·rcases alignedPay with j0|j0
         ·linarith only[t0,t1,t5,o6,o9,t3,w0,t8,o2,ezr,erz,q3,q1,j9,q8,j0]
         ·linarith only[t0,t1,t5,o6,o8,o9,w0,t8,t7,ut,ezr,erz,q3,q1,q5,j0]
        ·rcases alignedPay with j0|⟨j0,g4⟩
         ·linarith only[t0,t1,t5,o6,o9,t3,w0,t8,o2,un,ezr,q3,q1,j9,g2,j0]
         ·linarith only[t0,t1,t5,o6,o9,t3,w0,t8,t7,o2,un,ezr,erz,q3,q1,j0]
        ·linarith only[t0,t1,t5,o6,o9,t3,w0,t8,ut,ezr,erz,hz.hw,q3,q1,j9,q8]
        ·rcases alignedPay with j0|j0
         ·linarith only[t0,t1,t5,o6,o9,t3,w0,t8,o2,un,ezr,q3,q1,j9,q8,j0]
         ·linarith only[t0,t1,t5,o9,t3,w0,t8,t7,re,ut,ezr,erz,hz.hw,q3,q1,j0]
        ·rcases alignedPay with j0|j0
         ·linarith only[t0,t1,t5,o6,o9,t3,w0,t8,o2,ezr,erz,q3,q1,j9,q8,j0]
         ·linarith only[t0,t1,t5,o9,t3,w0,t8,t7,re,ut,ezr,erz,hz.hw,q3,q1,j0]
       ·rcases h.zero67 with q8|q8|q8|⟨q8,g2⟩|q8|q8|q8
        ·exfalso;linarith only[q5,q8]
        ·linarith only[t0,t1,t5,o7,t2,o9,w0,t8,t7,re,ut,ezr,q3,q1,q4,q8]
        ·linarith only[t0,t1,t5,o6,o9,t3,w0,t8,t7,o2,ezr,erz,q3,q1,q6,q8]
        ·linarith only[t0,t1,t5,o6,o8,o9,w0,t8,t7,un,rb,ezr,q3,q1,q6,g2]
        ·linarith only[t0,t1,t5,o6,h.q.ha,w0,t8,t7,o2,av,ez,q3,q1,q0,q6,q8]
        ·linarith only[t0,t1,t5,o6,o9,t3,w0,t8,o2,un,ezr,q3,q1,q4,q6,q8]
        ·linarith only[t0,t1,t5,t2,o9,t3,w0,t8,t7,o2,re,ezr,q3,q1,q6,q8]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       linarith only[t0,t1,t5,t2,o9,w0,t8,o2,ezr,q3,q1,q4,j9,j1,ve,vr]
     ·rcases h.vCases with q0|⟨q0,j1,j7,f0,g1,g9⟩
      ·rcases h.alignedZero73 q2 j3 with ⟨q6,alignedPay⟩|⟨⟨q6,f5⟩,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩|⟨q6,alignedPay⟩
       ·rcases alignedPay with q8|q8
        ·linarith only[t0,t1,t5,o6,o9,t3,w0,t8,o2,ezr,erz,q3,q1,j9,q6,q8]
        ·linarith only[t0,t1,t5,o6,o8,o9,w0,t8,t7,ut,ezr,erz,q3,q1,q5,q8]
       ·rcases alignedPay with q8|⟨q8,g2⟩
        ·linarith only[t0,t1,t5,o6,o8,w0,t8,o2,un,ez,ezr,q3,q1,j9,f5,q8]
        ·linarith only[t0,t1,t5,o8,o9,t3,w0,t8,t7,ut,ezr,erz,q3,q1,q8,g2]
       ·linarith only[t0,t1,t5,o6,o9,t3,w0,t8,ut,ezr,erz,hz.hw,q3,q1,j9,q6]
       ·rcases alignedPay with q8|q8
        ·linarith only[t0,t1,t5,o6,o9,t3,w0,t8,o2,un,ezr,q3,q1,j9,q6,q8]
        ·linarith only[t0,t1,t5,o6,o8,o9,t3,w0,t8,t7,o2,ezr,erz,q3,q1,q8]
       ·rcases alignedPay with q8|q8
        ·linarith only[t0,t1,t5,o6,o8,o9,t3,w0,t8,o2,ezr,erz,q3,q1,q6,q8]
        ·linarith only[t0,t1,t5,o6,o8,o9,t3,w0,t8,t7,o2,ezr,erz,q3,q1,q8]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
       linarith only[t0,t1,t5,t2,o9,w0,t8,o2,rb,ezr,q3,q1,j9,j1,ve,vr]
   ·rcases h.cash67 with q4|⟨q4,q9⟩
    ·linarith only[t0,t1,t5,o7,o8,o9,w0,t8,t7,re,ut,az,q3,q1,f2,q4]
    ·linarith only[t0,t1,t5,o9,t3,w0,t8,t7,o5,re,ezr,erz,az,q3,q1,q9]
  ·linarith only[t0,t1,t5,o9,w0,o5,re,ut,rb,ezr,erz,q3,q1,j2]
  ·linarith only[t0,t1,t5,o6,o8,t3,w0,t8,o4,rb,ez,ezr,erz,az,q3,q1]
  ·rcases h.vCases with q5|⟨q5,j4,f2,j6,f6,y2⟩
   ·rcases h.fix with q4|⟨q4,q9,j8⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with q2|q2
     ·linarith only[t0,t1,o7,w0,t8,o5,ut,uk,ez,kwz,q3,q1,j2,q4,q2]
     ·rcases h.zeros60 with ⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩
      ·exfalso;linarith only[q4,q0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
       ·rcases step53 r (16) with q8|q8
        ·linarith only[t0,t1,w0,w1,t8,o5,ut,q3,q1,j2,q5,q4,q2,q8]
        ·linarith only[t0,t1,t2,w0,t8,o5,ut,ay,q3,q1,j2,q5,q4,q2,j1,q6,q8]
       ·rcases step53 k (0) with q8|q8
        ·rcases step53 r (16) with j0|j0
         ·linarith only[t0,t1,w0,t8,o5,ut,kz,q3,q1,j2,q5,q4,q2,j0]
         ·linarith only[t0,t1,o8,w0,w1,t8,o5,ut,ez,q3,q1,j2,q4,q8,j0]
        ·linarith only[t0,t1,o7,t2,w0,t8,o5,ut,q3,q1,j2,q5,q4,q2,q8]
      ·linarith only[t0,t1,o7,w0,w1,t8,o5,ut,av,ez,q3,q1,j2,j1,j7,f0]
      ·linarith only[t0,t1,o7,t2,o9,h.q.hs,w0,t8,o5,o2,av,q3,q1,j2,j1,j7]
      ·linarith only[t0,t1,h.q.hs,w0,w1,t8,o5,o4,uv,rb,ez,q3,q1,j2,j1,j7]
      ·linarith only[t0,t1,o7,w0,w1,t8,o5,ut,av,ez,q3,q1,j2,j1,j7,f0]
      ·linarith only[t0,t1,o7,w0,w1,t8,o5,ut,av,ez,q3,q1,j2,j1,j7,f0]
    ·rcases h.uCases with q2|⟨q2,j3,f4,j9,g0⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
      ·linarith only[t0,t1,o7,w0,t8,o5,av,uk,ez,kwz,q3,q1,j2,q4,j8,q0]
      ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
       ·exfalso;linarith only[q4,q2,q6]
       ·rcases step53 k (0) with q8|q8
        ·linarith only[t0,t1,w0,w1,t8,o5,ez,q3,q1,j2,q5,q2,q0,q6,q8]
        ·linarith only[t0,t1,o7,t2,w0,t8,o5,q3,q1,j2,q5,q2,q0,q6,q8]
     ·rcases h.cash67 with q0|⟨q0,j1⟩
      ·exfalso;linarith only[q4,q0]
      ·rcases splitGap53 h.q.hp (by decide) (7) with q6|q6
       ·linarith only[t0,t1,o7,w0,t8,o5,uk,ez,kwz,q3,q1,j2,q4,f4,j1,q6]
       ·rcases step53 T (10) with q8|q8
        ·linarith only[t0,t1,o7,w0,t8,uk,ez,q3,q1,j2,q5,q2,f4,j1,q6,q8]
        ·linarith only[t0,t1,o7,w0,t8,o5,uv,uk,q3,q1,j2,q5,q6,q8]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
    rcases h.neg hz with q4|⟨q4,q9⟩
    ·linarith only[t0,t1,w0,w1,t8,o5,ut,av,ez,q3,q1,j2,j4,j6,ve,q4]
    ·rcases splitGap53 h.q.hp (by decide) (8) with q2|q2
     ·exfalso;linarith only[q3,q5,ve,q9,q2]
     ·linarith only[t0,t1,o6,t2,o9,w0,t8,o4,ut,av,q3,q1,j2,j4,q4,q2]
  ·linarith only[t0,t1,t5,o7,h.q.ha,w0,w1,o5,o2,o4,uv,ez,kwz,q3,q1,j2]
  ·linarith only[t0,t1,t5,o7,h.q.ha,w0,w1,t8,o5,o2,o4,uv,ez,kwz,q3,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o4:=h.pay.floor;have o5:=h.pay.pos;have o7:=h.q.he.2;have o9:=h.q.hv.2;have t1:=h.q.hL;have t5:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q1⟩|⟨q3,q1,j2⟩|⟨q3,q1,j2⟩|⟨q3,q1⟩
  ·rcases hf with q5|q5
   ·linarith only[h.q.hc,t1,t5,o7,h.q.hi,o9,h.q.hK,h.b0,h.so,h.cz,o5,o2,um,hg,q1,q5]
   ·linarith only[h.q.hc,t1,t5,o7,o9,h.q.ha,h.b0,h.so,h.cz,o5,o2,o4,av,hg,q3,q1,q5]
  ·rcases hf with q5|q5
   ·linarith only[h.q.hc,t1,t5,o7,o9,h.q.ha,h.q.hs,h.b0,h.cz,o5,o4,uv,hg,lf,q3,j2,q5]
   ·linarith only[h.q.hc,t1,t5,o7,o9,h.q.ha,h.b0,h.so,h.cz,o5,o4,ut,av,hg,q1,j2,q5]
  ·linarith only[t5,o7,o9,h.b0,h.so,h.cz,o5,o2,o4,uv,av,cm,gr,her,q3,q1,j2]
  ·linarith only[t1,t5,o7,o9,h.b0,h.cz,o2,o4,uv,av,cm,ef,gr,her,hw,q3,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o4:=h.pay.floor;have o5:=h.pay.pos;have o7:=h.q.he.2;have o8:=h.q.hv.1;have o9:=h.q.hv.2;have t0:=h.q.hc;have t2:=h.q.hi;have t4:=h.q.ha;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q5|q5
    ·linarith only[t0,o7,o9,t4,w0,w1,t8,o5,o4,ut,av,hg,hs,lmu,xmu,wax0,wax1,q5]
    ·linarith only[t0,o7,t2,o9,h.q.hs,w0,t8,o4,um,ut,av,hg,hk,hX,lmu,wax0,wax1,q5]
   ·rcases nu with q5|q5
    ·linarith only[t0,o7,o9,t4,w0,w1,t8,o5,o4,ut,av,hg,hs,xmu,wax0,wax1,wax3,q5]
    ·linarith only[t0,o7,t2,o9,h.q.hK,h.q.hs,w0,t8,o5,um,ut,hg,xmu,wax0,wax1,wax3,q5]
   ·rcases nu with q5|q5
    ·linarith only[t0,o7,o9,t4,w0,w1,t8,o5,o2,o4,av,hg,hs,lmu,xmu,wax0,wax3,q5]
    ·linarith only[t0,o7,o9,w0,w1,t8,o5,o2,uv,rb,hg,hk,lmu,xmu,wax0,wax3,q5]
   ·rcases nu with q5|q5
    ·linarith only[t0,o7,t2,o9,w0,w1,t8,h.limit,o5,o2,re,av,cm,lmu,xmu,wax0,wax2,q5]
    ·rcases h.vCases with q4|⟨q4,q9,j8,j5,f7,g3⟩
     ·rcases nearDiv53 nuq with q2|⟨q2,j3⟩
      ·linarith only[o7,o8,o9,t4,w0,w1,t8,o4,uv,cm,rb,hk,q7,wax0,wax1,wax2,q5,q2]
      ·rcases h.cash67 with q0|⟨q0,j1⟩
       ·rcases step53 k (-1) with q6|q6
        ·exfalso;linarith only[o7,o8,h.q.hs,re,ie,hk,q6]
        ·rcases step53 i (0) with q8|q8
         ·rcases step53 k (0) with j0|j0
          ·linarith only[w0,w1,t8,o5,re,ut,cm,hk,q7,wax0,wax1,wax2,q4,q0,q8,j0]
          ·linarith only[o7,t2,w0,t8,o5,re,ut,cm,hk,q7,wax1,wax2,q4,q2,q0,j0]
         ·linarith only[o7,o9,w0,t8,o5,re,ut,cm,hk,q7,wax1,wax2,q2,q0,q6,q8]
       ·rcases h.uCases with q6|⟨q6,f5,g8,y1,y3⟩
        ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
         ·exfalso;linarith only[q0,q6,q8]
         ·linarith only[o7,w0,w1,t8,o5,re,cm,hk,q7,wax1,wax2,q4,q2,q6,q8]
        ·rcases step53 T (7) with q8|q8
         ·rcases splitGap53 h.modT (by decide) (1) with j0|j0
          ·linarith only[o7,w0,t8,re,av,uk,cm,ie,hk,q7,wax0,wax1,wax2,q4,j1,q6,j0]
          ·exfalso;linarith only[q6,q8,j0]
         ·rcases splitGap53 h.modT (by decide) (1) with j0|j0
          ·linarith only[o7,o9,w0,w1,t8,o5,av,ur,cm,hk,q7,wax1,wax2,q2,j1,q8,j0]
          ·linarith only[o7,w0,w1,t8,o5,re,uv,uk,cm,q7,wax1,wax2,q2,q6,j0]
     ·have vr:=hv q4
      rcases nearDiv53 nuq with q2|⟨q2,j3⟩
      ·linarith only[o7,o9,w0,w1,t8,o5,o2,o4,av,cm,hk,q7,wax0,wax1,wax2,q5,q9,q2]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
       ·exfalso;linarith only[o7,vr,q0]
       ·rcases step53 k (2) with q6|q6
        ·linarith only[w0,w1,t8,o2,o4,av,cm,ie,hk,q7,wax1,wax2,q9,j5,q2,q0,q6]
        ·linarith only[o7,t2,o9,w0,t8,o5,o2,av,cm,hk,q7,wax1,wax2,q9,q2,q0,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q5|q5
   ·linarith only[o7,o8,o9,t4,w0,w1,t8,o2,o4,av,cm,rb,hs,lmu,xmu,q7,y,q5]
   ·rcases nearDiv53 nuq with q4|⟨q4,q9⟩
    ·linarith only[o7,t2,o9,w0,w1,t8,o5,um,ut,cm,hk,lmu,xmu,q7,y,q5,q4]
    ·rcases h.bucket hg with q2|⟨q2,j3⟩|⟨q2,j3⟩|⟨q2,j3⟩
     ·exfalso;linarith only[q7,q2]
     ·linarith only[o7,o8,w0,w1,t8,o5,ut,uv,hk,rv,xmu,q7,y,q4,q9,j3]
     ·rcases h.vCases with q0|⟨q0,j1,j7,f0,g1,g9⟩
      ·rcases h.cash67 with q6|⟨q6,f5⟩
       ·rcases step53 k (-1) with q8|q8
        ·exfalso;linarith only[o7,o8,h.q.hs,re,ie,hk,q8]
        ·rcases step53 i (0) with j0|j0
         ·rcases step53 k (0) with f1|f1
          ·linarith only[w0,w1,t8,o5,re,ut,hk,xmu,y,q4,q9,q2,j3,q0,q6,j0,f1]
          ·linarith only[o7,t2,w0,t8,o5,re,ut,hk,xmu,y,q4,q9,q2,j3,q0,q6,f1]
         ·linarith only[o7,o9,w0,t8,o5,re,ut,hk,xmu,y,q4,q9,q2,j3,q6,q8,j0]
       ·rcases h.uCases with q8|⟨q8,g2,y4,y0,g5⟩
        ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
         ·exfalso;linarith only[q6,q8,j0]
         ·linarith only[o7,w0,w1,t8,o5,re,hk,xmu,y,q4,q9,q2,j3,q0,q8,j0]
        ·rcases step53 T (7) with j0|j0
         ·rcases splitGap53 h.modT (by decide) (1) with f1|f1
          ·linarith only[o7,w0,t8,re,av,uk,ie,hk,xmu,y,q4,q9,q2,j3,q0,f5,q8,f1]
          ·exfalso;linarith only[q8,j0,f1]
         ·rcases splitGap53 h.modT (by decide) (1) with f1|f1
          ·exfalso;linarith only[um,j0,f1]
          ·linarith only[o7,o9,h.q.hs,w0,t8,o5,uv,uk,xmu,y,q4,q9,q2,j3,q0,y0,f1]
      ·have vr:=hv q0
       rcases splitGap53 h.q.hp (by decide) (0) with q6|q6
       ·exfalso;linarith only[o7,vr,q6]
       ·rcases step53 k (2) with q8|q8
        ·exfalso;linarith only[t2,ie,hk,q0,f0,q6,q8]
        ·linarith only[o7,t2,o9,w0,t8,o5,ut,hk,xmu,y,q4,q9,q2,j3,g1,q6,q8]
     ·linarith only[o7,o8,o9,w0,w1,t8,o4,ut,uv,av,cm,hk,rv,xmu,y,q4,q9,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o4:=h.pay.floor;have o5:=h.pay.pos;have o7:=h.q.he.2;have o8:=h.q.hv.1;have o9:=h.q.hv.2;have t0:=h.q.hc;have t1:=h.q.hL;have t4:=h.q.ha;have t5:=h.q.hX;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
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
   ·linarith only[t0,o7,t4,h.q.hs,w0,t8,o5,o2,av,hg,ie,hw,high.eq,wax0,wax1,wax2,wax3]
   ·exfalso;linarith only[o8,o9,t4,w0,w1,hg,hw,high.eq,wax0]
   ·linarith only[t0,t5,o7,o9,t4,w0,w1,t8,o5,o2,o4,av,hg,high.eq,wax0,wax1,wax2]
   ·linarith only[t0,t1,t5,o7,h.q.hi,o9,t4,w0,t8,o5,o2,um,hg,la,high.eq,wax0,wax1]
   ·linarith only[t0,o7,o9,w0,w1,t8,o5,o2,av,la,high.eq,high.w2,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
    ·exfalso;linarith only[o7,o8,o9,t4,w0,hg,la,high.eq,wax0,q5]
    ·rcases h.vCases with q4|⟨q4,q9,j8,j5,f7,g3⟩
     ·rcases h.uCases with q2|⟨q2,j3,f4,j9,g0⟩
      ·rcases h.highCash64 high with ⟨q0,j1⟩|q0|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
        ·linarith only[t0,t1,o7,o9,w0,w1,t8,o5,av,hg,high.eq,wax0,wax1,wax2,q0,q6]
        ·linarith only[t1,o7,w0,w1,t8,o5,cm,q7,wax0,wax1,wax2,q5,q4,q2,q6]
       ·rcases step53 i (0) with q6|q6
        ·linarith only[t0,t1,o7,t4,w0,t8,o5,ut,av,hg,la,high.eq,wax0,wax1,wax2,q4,q6]
        ·linarith only[t1,w0,t8,o5,ut,cm,ie,high.eq,q7,wax0,wax1,wax2,q5,q4,q2,q0,q6]
       ·linarith only[t0,t1,o7,o9,w0,w1,t8,o5,ut,hg,high.eq,wax0,wax1,wax2,q4,q0,j1]
       ·linarith only[t0,t1,o7,h.q.hi,o9,w0,w1,t8,o5,ut,uv,high.eq,wax0,wax1,wax2,q5,j7]
      ·linarith only[t0,t1,o7,o9,w0,w1,t8,o5,ut,av,hg,high.eq,wax0,wax1,wax2,q4,f4]
     ·rcases splitGap53 h.q.hp (by decide) (22) with q2|q2
      ·exfalso;linarith only[o7,hg,high.eq,wax0,q9,j5,q2]
      ·linarith only[t1,o7,h.q.hi,w0,t8,o5,ut,av,cm,ie,high.eq,q7,wax0,wax1,wax2,q9,q2]
   ·rcases h.mains60 high with ⟨q5,j4⟩|⟨q5,j4,f2,j6⟩|⟨q5,j4,f2,j6⟩|⟨q5,j4,f2,j6,f6⟩|⟨q5,j4,f2,j6,f6⟩
    ·rcases h.cash67 with q4|⟨q4,q9⟩
     ·linarith only[t5,o7,o8,w0,t8,av,cm,ie,lm,high.w2,high.w5,q7,wax0,wax1,wax2,j4,q4]
     ·linarith only[t5,o7,h.q.hi,o9,t4,w0,t8,o4,av,cm,lm,high.eq,q7,wax0,wax1,wax2,q9]
    ·rcases splitGap53 h.q.hp (by decide) (20) with q4|q4
     ·linarith only[t0,t5,o7,o9,t4,w0,t8,o2,av,high.eq,high.w2,wax0,wax1,wax2,j4,j6,q4]
     ·rcases h.vCases with q2|⟨q2,j3,f4,j9,g0,g7⟩
      ·rcases step53 p (158) with q0|q0
       ·linarith only[t5,o7,w0,t8,ut,cm,ie,high.eq,q7,wax0,wax1,wax2,q5,j4,j6,q4,q0]
       ·rcases step53 a (0) with q6|q6
        ·linarith only[t5,w0,t8,o2,av,cm,high.eq,high.w2,q7,wax0,wax1,wax2,j6,q4,q2,q0,q6]
        ·linarith only[t5,w0,t8,ut,cm,high.eq,q7,wax0,wax1,wax2,q5,j4,f2,q4,q2,q0,q6]
      ·linarith only[t5,o7,o9,w0,t8,ut,av,cm,high.eq,high.w2,q7,wax0,wax1,wax2,j6,q2,j3]
    ·rcases h.vCases with q4|⟨q4,q9,j8,j5,f7,g3⟩
     ·rcases step53 i (0) with q2|q2
      ·linarith only[t5,o7,t4,w0,t8,ut,cm,lm,high.eq,q7,wax0,wax1,wax2,q5,j6,q4,q2]
      ·exfalso;linarith only[o7,o9,j4,q2]
     ·linarith only[t5,o7,w0,t8,ut,av,cm,high.eq,high.w2,q7,wax0,wax1,wax2,f2,j6,q4,q9]
    ·linarith only[t5,h.q.he.1,o8,o9,w0,t8,o2,um,av,cm,high.w2,high.w5,q7,wax0,wax1,wax2,j6]
    ·linarith only[t5,h.q.he.1,o8,o9,w0,t8,ut,cm,high.eq,high.w2,high.w5,q7,wax0,wax1,wax2,q5,j6]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[t1,t5,o7,o9,w0,t8,o5,o4,ut,av,cm,lm,high.w2,high.w5,q7,wax0,wax1]
    ·linarith only[t1,t5,o7,o9,w0,t8,o5,ut,uv,av,cm,lm,lb,high.w2,q7,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,o7,o9,w0,w1,t8,o5,ut,av,la,high.eq,high.w2,q7,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,o7,o9,w0,w1,t8,o5,ut,av,la,high.eq,high.w2,q7,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,t5,o7,o9,w0,w1,t8,o5,ut,av,la,high.eq,high.w2,q7,f3,y]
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
theorem A64Trim73x0u14208b1n1c1p8:RulesB72 .a 64 ⟨40979578859255115057885590436105856099673444048,40979578859255115057885590436105856099673444048,-139176617972496722615916846064710466135790816368,14475311248316126989739443914574776823595390812,55112997737932234318218979117780456244300017372,-69588308986248361307958423032355233067895408184,10449016039606792839542697059673502049384938364,0,34069780344872097864226705194637363602111960800,0,2492884960094763968894242762886529631730939160,-9598037432841473892321288880344024592583487852,-52387415310342466489080842702209467156131060508,16353494565538606974828818493425934529013741184,2875919724123987263002199117161157708399176887,0,2725582427589767829138136415570989088168956864⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pos;have o6:=h.q.he.1;have o7:=h.q.he.2;have o8:=h.q.hv.1;have o9:=h.q.hv.2;have t0:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t3:=h.q.hr;have t7:=h.limit;have t8:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q1,j2,f9⟩|⟨q3,q1,j2,f9,g6⟩|⟨q3,q1⟩|⟨q3,q1,j2⟩|⟨q3,q1⟩|⟨q3,q1,j2⟩|⟨q3,q1,j2⟩|⟨q3,q1⟩
  ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
   ·linarith only[t0,t2,t8,o5,h.pay.pole.1,ezr,erz,boost0,q3,q1,f9,q5]
   ·linarith only[t0,t8,o5,un,rb,ezr,erz,boost1,q3,q1,f9,q5]
  ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
   ·linarith only[t0,t2,o5,h.pay.pole.1,ezr,erz,boost0,q3,q1,f9,g6,q5]
   ·linarith only[t0,o5,un,rb,ezr,erz,boost1,q3,q1,f9,g6,q5]
  ·rcases h.noGPay with q5|⟨q5,j4⟩|q5
   ·linarith only[t0,t1,o8,o9,t8,o5,ut,ez,az,hz.hw,boost0,boost1,q3,q1,q5]
   ·linarith only[t0,t1,o6,t2,t3,t8,t7,av,ez,hz.hw,boost0,boost1,q3,q1,j4]
   ·rcases h.fix with q4|⟨q4,q9,j8⟩
    ·rcases h.zeros60 with ⟨q2,j3⟩|⟨q2,j3⟩|⟨q2,j3,f4,j9⟩|⟨q2,j3,f4,j9⟩|⟨q2,j3,f4,j9⟩|⟨q2,j3,f4,j9⟩|⟨q2,j3,f4,j9⟩
     ·linarith only[t0,t1,o6,h.q.ha,t8,o5,ez,ezr,az,hz.hw,boost0,boost1,q3,q1,j3]
     ·linarith only[t0,t1,o6,t8,t7,o5,un,ez,ezr,boost0,boost1,q3,q1,q5,j3]
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q4,q0]
      ·linarith only[t0,t1,o6,t8,t7,rb,ez,ezr,boost0,boost1,q3,q1,q5,j9,q0]
      ·linarith only[t0,t1,o6,o8,o9,t3,t8,ezr,erz,boost0,q3,q1,q4,j9,q0]
      ·linarith only[t0,t1,o6,o8,o9,t8,t7,ut,ezr,erz,boost0,q3,q1,q4,q0]
      ·linarith only[t0,t1,o6,o8,o9,t8,t7,un,ezr,boost0,q3,q1,q4,q0,j1]
      ·linarith only[t0,t1,o6,o9,t3,t8,ut,ezr,erz,boost0,q3,q1,q4,f4,q0]
      ·linarith only[t0,t1,o6,o9,t3,t8,t7,ut,ezr,erz,boost0,q3,q1,q4,q0]
      ·linarith only[t0,t1,o6,o9,t3,t8,t7,ut,ezr,erz,boost0,q3,q1,q4,q0]
     ·rcases h.alignedZero73 q2 j3 with ⟨q0,alignedPay⟩|⟨⟨q0,j1⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
      ·rcases alignedPay with q6|q6
       ·linarith only[t0,t1,o6,o9,t3,t8,ezr,erz,boost0,q3,q1,q4,j9,q0,q6]
       ·linarith only[t0,t1,o6,o8,t8,t7,ut,ez,ezr,erz,boost0,q3,q1,q4,q6]
      ·rcases alignedPay with q6|⟨q6,f5⟩
       ·linarith only[t0,t1,o6,o9,t3,t8,un,ezr,boost0,q3,q1,q4,j9,j1,q6]
       ·linarith only[t0,t1,o6,o8,o9,t8,t7,un,ezr,boost0,q3,q1,q4,q6,f5]
      ·linarith only[t0,t1,o6,o9,t3,t8,ut,ezr,erz,boost0,q3,q1,q4,j9,q0]
      ·rcases alignedPay with q6|q6
       ·linarith only[t0,t1,o6,o8,o9,t8,un,ezr,boost0,q3,q1,q4,j9,q0,q6]
       ·linarith only[t0,t1,o6,o8,o9,t8,t7,un,ezr,erz,boost0,q3,q1,q4,q6]
      ·rcases alignedPay with q6|q6
       ·linarith only[t0,t1,o6,o9,t3,t8,ezr,erz,boost0,q3,q1,q4,j9,q0,q6]
       ·linarith only[t0,t1,o6,o9,t3,t8,t7,ut,ezr,erz,boost0,q3,q1,q4,q6]
     ·linarith only[t0,t1,o8,o9,t8,ut,ezr,erz,boost0,q3,q1,q4,f4,j9]
     ·rcases h.neg hz with q0|⟨q0,j1⟩
      ·rcases h.vCases with q6|⟨q6,f5,g8,y1,y3,o1⟩
       ·rcases h.alignedZero73 q2 j3 with ⟨q8,alignedPay⟩|⟨⟨q8,g2⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
        ·rcases alignedPay with j0|j0
         ·linarith only[t0,t1,o6,o9,t3,t8,ezr,erz,boost0,q3,q1,q4,j9,q8,j0]
         ·linarith only[t0,t1,o6,o8,t3,t8,t7,ut,ez,erz,boost0,q3,q1,q4,j0]
        ·rcases alignedPay with j0|⟨j0,g4⟩
         ·linarith only[t0,t1,o6,o9,t3,t8,un,ezr,boost0,q3,q1,q4,j9,g2,j0]
         ·linarith only[t0,t1,o6,o9,t3,t8,t7,un,ezr,boost0,q3,q1,q4,j0,g4]
        ·linarith only[t0,t1,o6,o9,t3,t8,ut,ezr,erz,boost0,q3,q1,q4,j9,q8]
        ·rcases alignedPay with j0|j0
         ·linarith only[t0,t1,o6,o9,t3,t8,un,ezr,boost0,q3,q1,q4,j9,q8,j0]
         ·linarith only[t0,t1,o6,o9,t3,t8,t7,ut,ezr,erz,boost0,q3,q1,q4,j0]
        ·rcases alignedPay with j0|j0
         ·linarith only[t0,t1,o6,o9,t3,t8,ezr,erz,boost0,q3,q1,q4,j9,q8,j0]
         ·linarith only[t0,t1,o6,o9,t3,t8,t7,ut,ezr,erz,boost0,q3,q1,q4,j0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
        linarith only[t0,t1,o9,t8,ez,ezr,erz,boost0,q3,q1,q4,j9,q0,f5,vr]
      ·rcases h.zero67 with q6|q6|q6|⟨q6,f5⟩|q6|q6|q6
       ·exfalso;linarith only[q4,q6]
       ·linarith only[t0,t1,o6,t8,t7,o5,un,ez,ezr,boost0,boost1,q3,q1,q5,q6]
       ·linarith only[t0,t1,o6,o9,t3,t8,t7,ezr,erz,boost0,q3,q1,q4,q0,q6]
       ·linarith only[t0,t1,o6,o9,t3,t8,t7,un,ezr,boost0,q3,q1,q4,q0,f5]
       ·linarith only[t0,t1,o6,o9,h.q.ha,t8,t7,av,erz,boost0,q3,q1,q4,q0,q6]
       ·linarith only[t0,t1,o6,o9,t3,t8,t7,un,ezr,boost0,q3,q1,q4,q0,q6]
       ·linarith only[t0,t1,o6,o9,t3,t8,un,ezr,boost0,q3,q1,q5,q4,q0,q6]
     ·rcases h.alignedZero73 q2 j3 with ⟨q0,alignedPay⟩|⟨⟨q0,j1⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
      ·rcases alignedPay with q6|q6
       ·linarith only[t0,t1,o6,o9,t3,t8,ezr,erz,boost0,q3,q1,q4,j9,q0,q6]
       ·linarith only[t0,t1,o6,o8,o9,t8,t7,ut,ezr,erz,boost0,q3,q1,q4,q6]
      ·rcases alignedPay with q6|⟨q6,f5⟩
       ·linarith only[t0,t1,o6,t8,re,un,ez,ezr,boost0,q3,q1,q4,j9,j1,q6]
       ·linarith only[t0,t1,o6,o8,o9,t8,t7,un,ezr,boost0,q3,q1,q4,q6,f5]
      ·linarith only[t0,t1,o6,o9,t3,t8,ut,ezr,erz,boost0,q3,q1,q4,j9,q0]
      ·rcases alignedPay with q6|q6
       ·linarith only[t0,t1,o6,o8,o9,t8,un,ezr,boost0,q3,q1,q4,j9,q0,q6]
       ·linarith only[t0,t1,o6,o8,o9,t3,t8,t7,ezr,erz,boost0,q3,q1,q4,q6]
      ·rcases alignedPay with q6|q6
       ·linarith only[t0,t1,o6,o9,t3,t8,ezr,erz,boost0,q3,q1,q4,j9,q0,q6]
       ·linarith only[t0,t1,o6,o9,t3,t8,t7,ut,ezr,erz,boost0,q3,q1,q4,q6]
    ·linarith only[t0,t1,o6,h.q.ha,t8,o5,ez,ezr,az,hz.hw,boost0,boost1,q3,q1,j8]
  ·linarith only[t0,t1,o6,h.q.ha,t7,o5,rb,ez,ezr,erz,boost0,boost1,q3,q1,j2]
  ·rcases h.noGPay with q5|⟨q5,j4⟩|q5
   ·linarith only[t0,t1,o8,o9,t8,o5,ut,ez,az,hz.hw,boost0,boost1,q3,q1,q5]
   ·linarith only[t0,t1,o9,t8,t7,o5,re,ezr,erz,az,boost0,boost1,q3,q1,j4]
   ·linarith only[t0,t1,o9,t8,re,av,ez,ezr,az,hz.hw,boost0,boost1,q3,q1,q5]
  ·rcases h.vCases with q5|⟨q5,j4,f2,j6,f6,y2⟩
   ·rcases h.fix with q4|⟨q4,q9,j8⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with q2|q2
     ·linarith only[t0,t1,o7,t8,o5,ut,uk,ez,kwz,boost0,q3,j2,q4,q2]
     ·rcases h.zeros60 with ⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩
      ·exfalso;linarith only[q4,q0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
       ·rcases step53 r (16) with q8|q8
        ·linarith only[t0,t1,t2,h.b0,h.so,t8,o5,ut,boost0,q3,j2,q5,q4,q2,q8]
        ·linarith only[t0,t1,t2,t8,o5,ut,ay,boost0,q3,j2,q5,q4,q2,j1,q6,q8]
       ·rcases step53 k (0) with q8|q8
        ·linarith only[t0,t1,t2,h.b0,h.so,t8,o5,ut,boost0,q3,j2,q5,q4,q2,q8]
        ·linarith only[t0,t1,o7,t2,t8,o5,ut,boost0,q3,j2,q5,q4,q2,q8]
      ·linarith only[t0,t1,o7,h.b0,h.so,t8,o5,uv,ez,boost0,boost1,q3,j2,j1,j7,f0]
      ·linarith only[t0,t1,o7,t2,o9,t8,o5,ut,uk,boost0,q3,j2,q4,j1,j7]
      ·linarith only[t0,t1,h.q.hs,t8,o5,h.pay.floor,uv,rb,ez,boost0,boost1,q3,j2,j1,j7]
      ·linarith only[t0,t1,h.q.hs,h.b0,h.so,t8,av,rb,ez,boost0,boost1,q3,j2,j1,j7,f0]
      ·linarith only[t0,t1,h.q.hs,h.b0,h.so,t8,o5,av,ez,boost0,boost1,q3,j2,j1,j7,f0]
    ·rcases h.uCases with q2|⟨q2,j3,f4,j9,g0⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
      ·exfalso;linarith only[o8,ez,kwz,q3,q0]
      ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
       ·exfalso;linarith only[q4,q2,q6]
       ·linarith only[t0,t1,o7,t2,h.q.hs,t8,o5,un,boost1,q3,j2,q5,q0,q6]
     ·rcases h.cash67 with q0|⟨q0,j1⟩
      ·exfalso;linarith only[q4,q0]
      ·rcases splitGap53 h.q.hp (by decide) (7) with q6|q6
       ·linarith only[t0,t1,o7,t8,uk,ez,kwz,boost0,boost1,q3,j2,q2,f4,j1,q6]
       ·linarith only[t0,t1,t2,t8,uv,av,ez,boost0,boost1,q3,j2,q5,g0,j1,q6]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
    rcases h.neg hz with q4|⟨q4,q9⟩
    ·linarith only[t0,t1,t2,t8,o5,ut,ez,kz,boost0,q3,j2,q5,f6,q4]
    ·rcases splitGap53 h.q.hp (by decide) (8) with q2|q2
     ·exfalso;linarith only[q3,q5,ve,q9,q2]
     ·linarith only[t0,t1,t2,o9,t8,o5,av,boost0,q3,j2,j4,f6,q4,q2]
  ·linarith only[t0,t1,o7,h.b0,h.so,o5,uv,rb,ez,kwz,boost0,boost1,q3,q1,j2]
  ·linarith only[t0,t1,o7,h.b0,h.so,t8,o5,uv,rb,ez,kwz,boost0,boost1,q3,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.floor;have o5:=h.pay.pos;have o7:=h.q.he.2;have o9:=h.q.hv.2;have t1:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q1⟩|⟨q3,q1,j2⟩|⟨q3,q1,j2⟩|⟨q3,q1⟩
  ·rcases hf with q5|q5
   ·linarith only[h.q.hc,t1,o7,o9,h.q.hK,h.b0,h.cz,o4,ut,av,hg,ef,lf,boost0,boost1,q1,q5]
   ·linarith only[h.q.hc,t1,o7,o9,h.q.ha,h.b0,h.so,h.cz,o5,o4,av,hg,boost0,boost1,q3,q1,q5]
  ·rcases hf with q5|q5
   ·linarith only[h.q.hc,t1,o7,o9,h.q.hs,h.cz,o5,uv,hg,lf,boost0,boost1,q3,j2,q5]
   ·linarith only[h.q.hc,t1,o7,o9,h.q.ha,h.b0,h.so,h.cz,o5,o4,av,hg,boost0,boost1,q1,j2,q5]
  ·linarith only[o7,o9,h.q.ha,h.b0,h.so,h.cz,o5,o4,uv,cm,gr,her,boost0,boost1,q3,q1,j2]
  ·linarith only[t1,o7,o9,h.b0,h.cz,o4,uv,av,cm,ef,gr,her,hw,boost0,boost1,q3,q1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.floor;have o5:=h.pay.pos;have o7:=h.q.he.2;have o9:=h.q.hv.2;have t0:=h.q.hc;have t2:=h.q.hi;have t4:=h.q.ha;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q5|q5
    ·linarith only[t0,o7,o9,t4,w0,w1,t8,o5,o4,av,hg,hs,boost0,boost1,lmu,wax0,wax1,q5]
    ·linarith only[t0,o7,o9,h.q.hs,t8,o5,uv,rb,hg,hk,boost0,boost1,lmu,wax0,wax1,q5]
   ·rcases nu with q5|q5
    ·linarith only[t0,o7,o9,t4,w0,w1,t8,o5,o4,av,hg,hs,boost0,boost1,wax0,wax1,wax3,q5]
    ·linarith only[t0,o7,o9,t4,h.q.hs,t8,o5,o4,uv,hg,hk,boost0,boost1,wax0,wax1,wax3,q5]
   ·rcases nu with q5|q5
    ·linarith only[t0,o7,o9,t4,h.q.hs,t8,o5,o4,av,hg,hs,boost0,boost1,lmu,wax0,wax3,q5]
    ·linarith only[t0,o7,o9,t4,w0,w1,t8,o5,o4,uv,hg,hk,boost0,boost1,lmu,wax0,wax3,q5]
   ·rcases nu with q5|q5
    ·linarith only[t0,h.q.hL,o7,t2,o9,h.q.hK,t8,h.limit,o5,re,av,cm,boost0,boost1,lmu,wax2,q5]
    ·rcases h.vCases with q4|⟨q4,q9,j8,j5,f7,g3⟩
     ·rcases nearDiv53 nuq with q2|⟨q2,j3⟩
      ·linarith only[o7,h.q.hv.1,o9,t4,h.q.hK,t8,o4,uv,cm,hk,boost0,boost1,q7,wax0,wax2,q5,q2]
      ·rcases h.cash67 with q0|⟨q0,j1⟩
       ·rcases step53 k (0) with q6|q6
        ·linarith only[w0,w1,t8,o5,re,ut,cm,ie,hk,boost0,q7,wax0,wax2,q4,q0,q6]
        ·linarith only[o7,t8,o5,re,ut,ue,cm,hk,boost0,q7,wax0,wax2,q4,q0,q6]
       ·rcases h.uCases with q6|⟨q6,f5,g8,y1,y3⟩
        ·rcases splitGap53 h.modT (by decide) (0) with q8|q8
         ·exfalso;linarith only[q0,q6,q8]
         ·linarith only[o7,w0,w1,t8,o5,h.oddLimit,re,un,av,yn,cm,hk,boost1,q7,wax2,q2,j1,q8]
        ·linarith only[o7,o9,t8,ut,uv,uk,cm,hk,boost1,q7,wax2,q2,j1,q6,g8,y1]
     ·have vr:=hv q4
      rcases nearDiv53 nuq with q2|⟨q2,j3⟩
      ·linarith only[o7,t2,o9,h.q.hs,t8,o5,av,cm,hk,boost0,boost1,q7,wax0,wax2,q5,q9,q2]
      ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
       ·exfalso;linarith only[o7,vr,q0]
       ·rcases step53 k (2) with q6|q6
        ·linarith only[t2,t8,o4,av,cm,ie,hk,boost0,q7,wax2,q9,j5,f7,q2,q0,q6]
        ·linarith only[o7,t2,o9,t8,o5,av,cm,hk,boost0,q7,wax0,wax2,q9,f7,q0,q6]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q5|q5
   ·linarith only[h.q.hL,o7,h.q.hv.1,o9,t4,h.q.hK,t8,o4,av,cm,hs,boost0,boost1,lmu,q7,y,q5]
   ·rcases nearDiv53 nuq with q4|⟨q4,q9⟩
    ·linarith only[o7,o9,t4,w0,w1,t8,o5,o4,uv,cm,hk,boost0,boost1,lmu,q7,y,q5,q4]
    ·rcases h.bucket hg with q2|⟨q2,j3⟩|⟨q2,j3⟩|⟨q2,j3⟩
     ·exfalso;linarith only[q7,q2]
     ·linarith only[o7,h.q.hs,t8,h.limit,o5,uv,av,rb,hk,rv,boost0,boost1,q7,y,q4,q9,j3]
     ·rcases h.vCases with q0|⟨q0,j1,j7,f0,g1,g9⟩
      ·rcases h.cash67 with q6|⟨q6,f5⟩
       ·rcases step53 k (0) with q8|q8
        ·linarith only[w0,w1,t8,o5,re,ut,ie,hk,boost0,y,q4,q9,q2,j3,q0,q6,q8]
        ·linarith only[o7,t8,o5,re,ut,ue,hk,boost0,y,q4,q9,q2,j3,q0,q6,q8]
       ·rcases h.uCases with q8|⟨q8,g2,y4,y0,g5⟩
        ·rcases splitGap53 h.modT (by decide) (0) with j0|j0
         ·exfalso;linarith only[q6,q8,j0]
         ·linarith only[w0,w1,t8,o5,o4,re,un,av,hk,rv,boost1,y,q4,q9,q2,j3,f5,j0]
        ·linarith only[o7,o9,t8,uv,av,hk,boost0,boost1,y,q4,q9,q2,j3,q0,f5,y0,g5]
      ·have vr:=hv q0
       rcases splitGap53 h.q.hp (by decide) (0) with q6|q6
       ·exfalso;linarith only[o7,vr,q6]
       ·rcases step53 k (2) with q8|q8
        ·linarith only[w0,w1,t8,o4,av,ie,hk,boost0,y,q4,q9,q2,j3,j1,f0,g1,q6,q8]
        ·linarith only[o7,t2,o9,t8,o5,uv,hk,boost0,y,q4,q9,q2,j3,g1,q6,q8]
     ·linarith only[o7,h.q.hs,t8,h.limit,o5,uv,av,cm,rb,hk,rv,boost0,boost1,y,q4,q9,j3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pos;have o7:=h.q.he.2;have o8:=h.q.hv.1;have o9:=h.q.hv.2;have t0:=h.q.hc;have t1:=h.q.hL;have t4:=h.q.ha;have t8:=h.cz;have w0:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,f3⟩|⟨q7,f3⟩|⟨q7,f3⟩
  ·specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[o8,o9,t4,h.q.hs,hg,hw,high.eq,wax0]
   ·linarith only[t0,t1,o7,o9,w0,t8,o5,av,hg,la,lb,hw,high.eq,boost0,boost1,wax0,wax2]
   ·linarith only[t0,o7,o9,w0,t8,o5,av,hg,la,lb,hw,high.eq,boost0,boost1,wax0,wax1,wax2]
   ·linarith only[t0,t1,o7,o9,w0,t8,o5,av,hg,la,lb,hw,high.eq,boost0,boost1,wax0,wax1]
   ·linarith only[t0,o7,o9,w0,h.so,t8,o5,h.pay.floor,av,la,high.eq,high.w2,boost0,boost1,wax0,wax1,wax3]
   ·rcases h.vCases with q5|⟨q5,j4,f2,j6,f6,y2⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
     ·rcases splitGap53 h.q.hp (by decide) (21) with q2|q2
      ·exfalso;linarith only[o7,o8,o9,t4,w0,h.so,hg,high.eq,wax0,q2]
      ·rcases h.uCases with q0|⟨q0,j1,j7,f0,g1⟩
       ·linarith only[t0,t1,o7,h.q.hi,w0,t8,o5,av,cm,la,high.eq,boost0,wax2,q5,q4,q2,q0]
       ·linarith only[t0,t1,o7,o9,w0,h.so,t8,o5,av,hg,high.eq,boost0,boost1,wax0,wax2,q5,j7]
     ·linarith only[t0,t1,o7,o9,w0,t8,o5,un,av,hg,la,high.eq,boost1,wax0,wax2,q5,q4]
    ·rcases splitGap53 h.q.hp (by decide) (22) with q4|q4
     ·exfalso;linarith only[o7,hg,high.eq,wax0,j4,j6,q4]
     ·linarith only[t1,o7,h.q.hi,t8,o5,av,cm,ie,high.eq,boost0,q7,wax0,wax2,j4,f6,q4]
   ·rcases h.mains60 high with ⟨q5,j4⟩|⟨q5,j4,f2,j6⟩|⟨q5,j4,f2,j6⟩|⟨q5,j4,f2,j6,f6⟩|⟨q5,j4,f2,j6,f6⟩
    ·linarith only[o9,t4,t8,o5,av,cm,lm,high.w2,high.w5,boost0,boost1,q7,wax0,wax1,wax2,j4]
    ·rcases splitGap53 h.q.hp (by decide) (20) with q4|q4
     ·linarith only[t0,o7,o9,t4,t8,av,high.eq,high.w2,boost0,wax0,wax1,wax2,q5,j4,j6,q4]
     ·rcases h.vCases with q2|⟨q2,j3,f4,j9,g0,g7⟩
      ·linarith only[o7,t8,ut,cm,ie,high.eq,boost0,q7,wax0,wax1,wax2,q5,j4,j6,q4,q2]
      ·linarith only[o7,o9,t8,av,cm,high.eq,high.w2,boost0,q7,wax0,wax1,wax2,q5,j6,q2,j3]
    ·rcases h.vCases with q4|⟨q4,q9,j8,j5,f7,g3⟩
     ·rcases step53 b (0) with q2|q2
      ·rcases step53 i (0) with q0|q0
       ·linarith only[o7,t8,ut,av,cm,lm,high.eq,boost0,q7,wax0,wax1,wax2,q5,j6,q4,q0]
       ·exfalso;linarith only[o7,o9,j4,q0]
      ·exfalso;linarith only[o7,o9,h.bi,j4,q2]
     ·linarith only[o7,t8,av,cm,high.eq,high.w2,boost0,q7,wax0,wax1,wax2,q5,f2,j6,q4,q9]
    ·linarith only[o7,o8,t8,av,cm,ie,lm,high.w2,high.w5,boost0,boost1,q7,wax0,wax1,wax2,j6]
    ·linarith only[o7,o8,t4,t8,av,cm,ie,lm,high.w5,boost0,boost1,q7,wax0,wax1,wax2,j6]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q5,j4⟩|⟨q5,j4,f2,j6⟩|⟨q5,j4,f2,j6⟩|⟨q5,j4,f2,j6,f6⟩|⟨q5,j4,f2,j6,f6⟩
     ·linarith only[t1,o9,t4,t8,o5,av,cm,lm,lb,high.w5,boost0,boost1,q7,wax0,wax1,j4]
     ·linarith only[t1,o7,o8,o9,t8,ut,cm,high.eq,high.w2,boost0,boost1,q7,wax0,wax1,j4,j6]
     ·linarith only[t1,o7,t8,o5,ut,cm,lm,high.w2,high.w5,boost0,boost1,q7,wax0,wax1,j4,j6]
     ·linarith only[t1,h.q.he.1,o8,o9,t8,h.limit,av,cm,high.w2,high.w5,boost0,boost1,q7,wax0,wax1,j6]
     ·linarith only[t1,h.q.he.1,o8,o9,t8,av,cm,lm,high.w2,high.w5,boost0,boost1,q7,wax0,wax1,j6]
    ·linarith only[t1,o7,o9,t8,o5,h.pay.floor,av,cm,lm,lb,high.w2,high.w5,boost0,boost1,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,o7,o9,w0,h.so,t8,o5,av,la,hw,high.eq,high.w2,boost0,boost1,q7,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,o7,o9,t4,w0,h.so,t8,o5,av,hw,high.eq,high.w2,boost0,boost1,q7,f3,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t1,o7,o9,w0,h.so,t8,o5,av,la,lb,hw,high.eq,high.w2,boost0,boost1,f3,y]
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
theorem G1024Pay73Mainx1028a0n0S:Rules53 .g 1024 ⟨1621743796222315910323200,1621743796222315910323200,-1983029732816835128374144,408318120319269723315060,1197026604348232255593100,-1605344724667501978908160,-309029249477267935616140,0,45178765484594939146915,2758725259156971384169344,29174078271799298432000,43676061785915276224000,-640316317502726682551090,0,62591895144679084053380,16233589777801752691510,37916440843400565362560⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o4:=h.pay.floor;have o6:=h.q.he.1;have o8:=h.q.hv.1;have o9:=h.q.hv.2;have t0:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t3:=h.q.hr;have t5:=h.q.hX;have t7:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q1,j2,f9⟩|⟨q3,q1⟩|⟨q3,q1⟩|⟨q3,q1⟩|⟨q3,q1⟩
  ·linarith only[q3,re,erz,ezr,t0,t2,h.pay.pos,o2,o8,q1,j2,f9]
  ·rcases h.noGPay with q5|⟨q5,j4⟩|q5
   ·exfalso;linarith only[h.so,hz.hw,az,q5,h.b0,o8,o9,o6,q3]
   ·rcases h.cash67 with q4|⟨q4,q9⟩
    ·exfalso;linarith only[q5,q4]
    ·linarith only[o4,hz.hw,t3,o9,av,t0,erz,q9,o8,ezr,t1,t5,q1,q3]
   ·rcases h.zeros60 with ⟨q4,q9⟩|⟨q4,q9⟩|⟨q4,q9,j8,j5⟩|⟨q4,q9,j8,j5⟩|⟨q4,q9,j8,j5⟩|⟨q4,q9,j8,j5⟩|⟨q4,q9,j8,j5⟩
    ·rcases h.cash67 with q2|⟨q2,j3⟩
     ·exfalso;linarith only[q4,q2]
     ·linarith only[q5,hz.hw,ezr,o9,o8,t0,j3,erz,t3,av,t1,t5,q1,q3]
    ·linarith only[q5,t7,ez,ezr,o2,t0,q9,un,re,t1,t5,q1,t2,q3]
    ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j3⟩|q2|q2|q2
     ·exfalso;linarith only[q2,q4]
     ·exfalso;linarith only[q2,q9]
     ·linarith only[j5,ezr,o8,erz,t0,hz.hw,o2,un,t1,t5,q1,q2,q3]
     ·linarith only[q2,erz,o9,t0,hz.hw,t3,o6,q4,ut,t1,t5,q1,t7,q3]
     ·linarith only[q2,o2,erz,t0,t3,t7,j3,ezr,o8,t1,t5,q1,o9,q3]
     ·linarith only[q2,q4,o8,ezr,j8,t0,erz,o6,ut,t1,t5,q1,o9,q3]
     ·linarith only[q2,o9,t7,t3,t0,o6,erz,ezr,o8,t1,t5,q1,o2,q3]
     ·linarith only[q2,o9,t7,erz,o8,t0,o6,o2,t3,t1,t5,q1,ezr,q3]
    ·rcases h.zero66 with q2|q2|q2|q2
     ·exfalso;linarith only[q2,q4]
     ·exfalso;linarith only[q9,q2]
     ·rcases h.alignedZero73 q4 q9 with ⟨q0,alignedPay⟩|⟨⟨q0,j1⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
      ·rcases alignedPay with q6|q6
       ·linarith only[t3,o6,erz,t0,ezr,q0,o2,o8,t1,t5,q1,q6,q3]
       ·linarith only[q6,erz,ez,t3,t0,o6,q4,o8,ut,t1,t5,q1,t7,q3]
      ·rcases alignedPay with q6|⟨q6,f5⟩
       ·linarith only[j1,o6,t3,t0,ezr,erz,o2,o8,t1,t5,q1,q6,q3]
       ·linarith only[t7,f5,q4,t3,t0,re,erz,o8,ut,t1,t5,q1,ez,q3]
      ·linarith only[j5,q0,erz,t0,q4,re,o8,ut,t1,t5,q1,t3,q3]
      ·rcases alignedPay with q6|q6
       ·linarith only[q0,t3,o6,erz,t0,ezr,j5,o2,o8,t1,t5,q1,q6,q3]
       ·linarith only[q6,erz,o9,t0,o8,t7,o6,ezr,ut,t1,t5,q1,t3,q3]
      ·rcases alignedPay with q6|q6
       ·linarith only[q0,t3,j5,o6,t0,ezr,erz,o2,o8,t1,t5,q1,q6,q3]
       ·linarith only[q6,erz,t7,re,t0,q4,o9,o8,ut,t1,t5,q1,t3,q3]
     ·rcases h.zero67 with q0|q0|q0|⟨q0,j1⟩|q0|q0|q0
      ·exfalso;linarith only[q0,q4]
      ·exfalso;linarith only[q9,q0]
      ·linarith only[t3,erz,o6,j8,t2,t0,q2,q0,q4,ut,t1,t5,q1,q3]
      ·linarith only[j1,q2,o8,t3,t0,o6,ezr,ut,t1,t5,q1,erz,q3]
      ·linarith only[j5,q0,o8,t3,t0,o6,ezr,ut,t1,t5,q1,erz,q3]
      ·linarith only[q0,q2,ezr,o8,t0,j5,o6,o2,re,t1,t5,q1,erz,q3]
      ·linarith only[q0,q2,re,o8,j8,t0,q4,t3,ut,t1,t5,q1,erz,q3]
    ·linarith only[j5,q4,ez,t3,erz,t0,j8,o8,re,ut,t1,t5,q1,q3]
    ·rcases h.alignedZero73 q4 q9 with ⟨q2,alignedPay⟩|⟨⟨q2,j3⟩,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩
     ·rcases alignedPay with q0|q0
      ·linarith only[t3,o6,ezr,t0,hz.hw,q2,erz,ut,t1,t5,q1,q0,q3]
      ·linarith only[t7,q0,ez,erz,t0,o8,t3,q4,ut,t1,t5,q1,o6,q3]
     ·rcases alignedPay with q0|⟨q0,j1⟩
      ·linarith only[j3,erz,o6,t0,t3,ezr,o2,o8,t1,t5,q1,q0,q3]
      ·linarith only[j1,erz,t7,o6,t0,t3,ezr,o2,o8,t1,t5,q1,o9,q3]
     ·linarith only[j5,q2,o8,o9,t0,erz,t3,hz.hw,q4,ut,t1,t5,q1,q3]
     ·rcases alignedPay with q0|q0
      ·linarith only[q2,t3,o6,erz,t0,ezr,j5,o2,o8,t1,t5,q1,q0,q3]
      ·linarith only[q0,o9,o8,t3,t0,erz,t7,re,q4,ut,t1,t5,q1,q3]
     ·rcases alignedPay with q0|q0
      ·linarith only[q2,t3,j5,o6,t0,ezr,erz,o2,o8,t1,t5,q1,q0,q3]
      ·linarith only[q0,o9,t7,o8,t0,erz,t3,re,q4,ut,t1,t5,q1,q3]
    ·rcases h.alignedZero73 q4 q9 with ⟨q2,alignedPay⟩|⟨⟨q2,j3⟩,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩
     ·rcases alignedPay with q0|q0
      ·linarith only[t3,o6,ezr,t0,ut,q2,hz.hw,erz,t1,t5,q1,q0,q3]
      ·linarith only[t7,q0,ez,erz,t0,o8,t3,q4,ut,t1,t5,q1,o6,q3]
     ·rcases alignedPay with q0|⟨q0,j1⟩
      ·linarith only[j3,o6,t3,t0,ezr,erz,o2,o8,t1,t5,q1,q0,q3]
      ·linarith only[j1,o6,t7,t3,t0,ezr,erz,o2,o8,t1,t5,q1,o9,q3]
     ·linarith only[j5,q2,hz.hw,o9,t0,erz,t3,q4,ut,t1,t5,q1,o8,q3]
     ·rcases alignedPay with q0|q0
      ·linarith only[q2,erz,o6,t3,t0,ezr,j5,o2,o8,t1,t5,q1,q0,q3]
      ·linarith only[q0,t3,re,o9,t0,erz,t7,q4,ut,t1,t5,q1,o8,q3]
     ·rcases alignedPay with q0|q0
      ·linarith only[q2,o6,j5,t3,t0,ezr,erz,o2,o8,t1,t5,q1,q0,q3]
      ·linarith only[q0,re,t7,o9,t0,erz,t3,q4,ut,t1,t5,q1,o8,q3]
  ·rcases h.noGPay with q5|⟨q5,j4⟩|q5
   ·exfalso;linarith only[h.so,hz.hw,az,q5,h.b0,o8,o9,o6,q3]
   ·rcases h.cash67 with q4|⟨q4,q9⟩
    ·exfalso;linarith only[q5,q4]
    ·linarith only[o4,hz.hw,t3,o9,av,t0,erz,q9,o8,ezr,t1,t5,q1,q3]
   ·rcases h.zeros60 with ⟨q4,q9⟩|⟨q4,q9⟩|⟨q4,q9,j8,j5⟩|⟨q4,q9,j8,j5⟩|⟨q4,q9,j8,j5⟩|⟨q4,q9,j8,j5⟩|⟨q4,q9,j8,j5⟩
    ·linarith only[q9,hz.hw,ez,az,t3,t0,o8,erz,q5,t1,t5,q1,ezr,q3]
    ·linarith only[q5,t7,ez,ezr,o2,t0,q9,un,re,t1,t5,q1,t2,q3]
    ·linarith only[j5,erz,o8,o9,t0,hz.hw,t7,q4,ut,t1,t5,q1,t3,q3]
    ·linarith only[j5,ezr,o8,erz,t0,t2,h.q.he.2,o2,un,t1,t5,q1,t7,q3]
    ·linarith only[j5,q4,ez,t3,erz,t0,j8,o8,re,ut,t1,t5,q1,q3]
    ·linarith only[j5,q5,ez,t2,t0,ezr,o2,un,re,t1,t5,q1,t7,q3]
    ·linarith only[j5,erz,ez,t2,t0,ezr,o2,un,re,t1,t5,q1,t7,q3]
  ·rcases h.noGPay with q5|⟨q5,j4⟩|q5
   ·exfalso;linarith only[h.so,hz.hw,az,q5,h.b0,o8,o9,o6,q3]
   ·rcases h.cash67 with q4|⟨q4,q9⟩
    ·exfalso;linarith only[q5,q4]
    ·linarith only[o4,hz.hw,t3,o9,av,t0,erz,q9,o8,ezr,t1,t5,q1,q3]
   ·linarith only[q5,t3,ez,az,hz.hw,t0,erz,o8,ut,t1,t5,q1,ezr,q3]
  ·linarith only[ez,kwz,t0,t2,uk,h.pay.pos,uv,ut,t1,t5,q1,kz,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o4:=h.pay.floor;have o5:=h.pay.pos;have o6:=h.q.he.1;have o7:=h.q.he.2;have o8:=h.q.hv.1;have o9:=h.q.hv.2;have t0:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t4:=h.q.ha;have t5:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q1⟩|⟨q3,q1⟩|⟨q3,q1,j2⟩|⟨q3,q1,j2⟩|⟨q3,q1⟩
  ·rcases hf with q5|q5
   ·rcases h.vCases with q4|⟨q4,q9,j8,j5,f7,g3⟩
    ·rcases h.fix with q2|⟨q2,j3,f4⟩
     ·rcases step53 p (40909) with q0|q0
      ·rcases step53 w (-10246) with q6|q6
       ·exfalso;linarith only[o8,t4,o4,q0,ie,o9,h.q.hK,q6]
       ·rcases splitGap53 h.q.hp (by decide) (1023) with q8|q8
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j0|j0
         ·exfalso;linarith only[o7,h.q.hK,o8,q8,o9,q6,j0]
         ·linarith only[q2,q5,ie,o4,q4,t0,av,q8,j0,h.q.hK,ut,t1,t5,q1,hg]
        ·linarith only[av,t2,cm,q2,ie,q5,o4,q4,q0,h.q.hK,ut,t1,t5,q1,q8]
      ·rcases step53 w (-10246) with q6|q6
       ·rcases step53 p (40913) with q8|q8
        ·rcases h.bucket hg with j0|⟨j0,g4⟩|⟨j0,g4⟩|⟨j0,g4⟩
         ·rcases step53 r (2047) with f1|f1
          ·exfalso;linarith only[h.q.hK,f1,lf,o9,o8,q6,uk,q8,q2]
          ·linarith only[h.q.hK,cm,o4,q4,ie,j0,av,f1,q6,uk,ut,t1,t5,q1,q8]
         ·linarith only[ie,g4,t4,q4,q5,o4,h.q.hK,j0,o7,uk,ut,t1,t5,q1,q8]
         ·linarith only[ie,o4,t4,q4,g4,q5,h.q.hK,j0,o7,uk,ut,t1,t5,q1,q8]
         ·linarith only[ie,o4,t4,q4,g4,q5,h.q.hK,j0,o7,uk,ut,t1,t5,q1,q8]
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j0|j0
         ·linarith only[lf,o7,h.q.hK,q4,ie,q5,t0,cm,uk,q2,t1,t5,q1,j0]
         ·linarith only[q4,q5,ie,lf,ut,o9,t0,j0,hg,q6,q2,t1,t5,q1]
       ·rcases step53 p (40910) with q8|q8
        ·rcases splitGap53 h.q.hp (by decide) (1023) with j0|j0
         ·rcases splitMultiple53 hb0 (by decide) (-49) with f1|f1
          ·exfalso;linarith only[o7,o8,q6,j0,o9,h.q.hK,f1]
          ·linarith only[q2,q5,ie,f1,q4,t0,j0,hg,h.q.hK,ut,t1,t5,q1,q0]
         ·linarith only[av,t2,cm,q2,ie,q5,o4,q4,j0,h.q.hK,ut,t1,t5,q1,q8]
        ·rcases splitGap53 h.q.hp (by decide) (1023) with j0|j0
         ·linarith only[q2,q5,ie,q6,q4,t0,j0,hg,h.q.hK,ut,t1,t5,q1,q8]
         ·rcases step53 w (-10241) with f1|f1
          ·linarith only[q2,cm,ie,lf,uk,o4,q5,q4,j0,f1,h.q.hK,t4,t1,t5,q1]
          ·linarith only[av,t2,cm,q2,ie,q5,o4,q4,j0,h.q.hK,ut,t1,t5,q1,f1]
     ·linarith only[ie,q5,f4,h.q.hK,q4,o4,t0,o6,o5,t4,t1,t5,q1,uk,hg]
    ·rcases splitGap53 h.q.hp (by decide) (1023) with q2|q2
     ·exfalso;linarith only[q5,o7,q2,q4,o9,hg]
     ·rcases h.bucket hg with q0|⟨q0,j1⟩|⟨q0,j1⟩|⟨q0,j1⟩
      ·rcases splitMultiple53 hb0 (by decide) (-49) with q6|q6
       ·linarith only[cm,ie,h.q.hK,t2,o7,q0,q2,lf,uk,f7,t1,t5,q1,q6]
       ·linarith only[q4,cm,h.q.hK,ie,o4,q0,q9,t2,q6,uv,ut,t1,t5,q1,q2]
      ·linarith only[uk,q0,j1,h.q.hK,q5,ie,av,o9,lf,uv,f7,t1,t5,q1,o4]
      ·linarith only[o7,j1,h.q.hK,ie,q5,o4,uk,av,lf,uv,f7,t1,t5,q1,q0]
      ·linarith only[o7,o4,h.q.hK,ie,j1,q5,uk,av,lf,uv,f7,t1,t5,q1,q0]
   ·linarith only[q3,q5,t2,h.so,t4,t0,h.b0,o6,o8,o5,av,ut,t1,t5,q1,hg]
  ·rcases hf with q5|q5
   ·linarith only[h.so,q3,t2,t0,h.b0,ie,q5,o5,o6,ut,t1,t5,q1,um,hg]
   ·linarith only[h.so,q3,o8,o6,t2,t0,h.b0,av,q5,o5,h.pay.pole.1,un,t1,t5,q1,hg]
  ·linarith only[o5,h.so,ie,her,gr,h.b0,t0,o6,t2,ut,t1,t5,j2,um,q3]
  ·linarith only[hw,o4,ie,av,her,gr,ut,o6,uv,t2,t1,t5,j2,t0,q3]
  ·linarith only[hw,o4,ie,av,her,gr,uv,o6,t2,ut,t1,t5,q1,t0,q3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o5:=h.pay.pos;have o6:=h.q.he.1;have o8:=h.q.hv.1;have t0:=h.q.hc;have t2:=h.q.hi;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q5|q5
    ·linarith only[hk,o6,w1,h.q.ha,q5,t0,w0,t2,o8,o5,av,ut,wax0,hX,wax1,lmu,hg]
    ·linarith only[w1,hk,t2,q5,t0,w0,ie,o5,o6,ut,wax0,hX,wax1,lmu,um,hg]
   ·rcases nu with q5|q5
    ·linarith only[hk,o6,w1,h.q.ha,q5,t0,w0,t2,o8,o5,av,ut,wax3,wax0,hg,xmu,wax1]
    ·linarith only[w1,hk,t2,q5,t0,w0,ie,o5,o6,ut,wax3,wax0,hg,xmu,um,wax1]
   ·rcases nu with q5|q5
    ·linarith only[hk,o6,w1,h.q.ha,wax0,t0,w0,t2,o8,o5,av,ut,hg,q5,xmu,lmu,wax3]
    ·linarith only[w1,hk,t2,wax0,t0,w0,ie,o5,o6,ut,hg,q5,xmu,lmu,um,wax3]
   ·linarith only[h.q.hr,w0,ur,ie,q7,h.q.hs,w1,t2,o5,hk,ut,wax1,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q5|q5
   ·linarith only[hk,o6,w1,h.q.ha,q5,o8,w0,t2,cm,o5,av,ut,y,hX,hL,lmu,q7]
   ·linarith only[w1,hk,t2,q5,ie,w0,o6,cm,o5,ur,ut,y,rv,xmu,lmu,q7]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o4:=h.pay.floor;have o5:=h.pay.pos;have o6:=h.q.he.1;have o7:=h.q.he.2;have o8:=h.q.hv.1;have o9:=h.q.hv.2;have t0:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t4:=h.q.ha;have t5:=h.q.hX;have w0:=h.b0;have w1:=h.so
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
   ·exfalso;linarith only[hw,high.eq,w0,o9,o8,w1,t4,wax0,hg]
   ·exfalso;linarith only[o8,t4,o9,wax0,w0,hw,w1,high.eq,hg]
   ·linarith only[hw,o8,ut,av,ie,w1,t0,w0,t4,hg,high.eq,o5,wax1,t5,wax2,wax0]
   ·rcases step53 r (921) with q5|q5
    ·linarith only[ie,high.eq,q5,t4,w1,t0,w0,o5,hg,o8,av,ut,t1,t5,wax1,wax0]
    ·rcases h.uCases with q4|⟨q4,q9,j8,j5,f7⟩
     ·rcases step53 k (563) with q2|q2
      ·linarith only[o5,o8,w1,q4,q2,q5,q7,w0,ie,cm,ut,t1,t5,wax1,wax0]
      ·rcases h.vCases with q0|⟨q0,j1,j7,f0,g1,g9⟩
       ·linarith only[o5,q5,t2,q4,wax0,q7,q2,q0,cm,ut,t1,t5,wax1,ie]
       ·linarith only[q0,w1,o5,q4,t2,wax0,t0,w0,j1,hg,high.eq,ut,t1,t5,wax1,ie]
     ·linarith only[o5,w1,q9,o6,t2,t0,w0,wax0,j8,hg,high.eq,o8,t1,t5,wax1,uv]
   ·linarith only[w0,high.eq,w1,o6,t2,t0,o8,o5,hg,av,o2,un,wax1,wax2,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (358) with q5|q5
    ·rcases step53 r (716) with q4|q4
     ·exfalso;linarith only[o8,q4,o9,t4,high.eq,w0,hg,w1,wax0]
     ·linarith only[la,high.eq,q4,q5,av,t0,w0,ut,hg,o5,w1,o8,t1,wax1,wax2,wax0]
    ·rcases h.uCases with q4|⟨q4,q9,j8,j5,f7⟩
     ·linarith only[cm,q7,ie,w0,q5,o5,q4,t2,o6,ut,t1,wax1,wax2,w1,wax0]
     ·rcases step53 r (718) with q2|q2
      ·exfalso;linarith only[high.eq,w1,hg,j8,w0,q5,q2,o8,ie,wax0]
      ·linarith only[t2,q2,w1,o6,q7,w0,o5,cm,uv,q9,q4,t1,wax1,wax2,wax0]
   ·rcases h.mains60 high with ⟨q5,j4⟩|⟨q5,j4,f2,j6⟩|⟨q5,j4,f2,j6⟩|⟨q5,j4,f2,j6,f6⟩|⟨q5,j4,f2,j6,f6⟩
    ·rcases h.cash67 with q4|⟨q4,q9⟩
     ·exfalso;linarith only[q5,q4]
     ·rcases splitGap53 h.q.hp (by decide) (341) with q2|q2
      ·rcases splitGap53 h.modT (by decide) (343) with q0|q0
       ·rcases step53 r (682) with q6|q6
        ·exfalso;linarith only[ie,hg,t4,o8,o9,lm,q6]
        ·rcases h.vCases with q8|⟨q8,g2,y4,y0,g5,y8⟩
         ·rcases h.uCases with j0|⟨j0,g4,y5,y9,o0⟩
          ·rcases splitGap53 h.modT (by decide) (342) with f1|f1
           ·linarith only[f1,cm,q8,q6,q2,q7,t2,q9,lm,j0,high.eq,wax1,t5,wax2,wax0]
           ·rcases step53 k (853) with f8|f8
            ·linarith only[cm,q0,q6,q2,high.eq,lm,q7,q8,q9,f8,j0,wax1,t5,wax2,wax0]
            ·linarith only[f8,q0,hg,high.eq,t2,t0,av,q9,o7,un,wax1,t5,wax2,q2,wax0]
          ·exfalso;linarith only[o9,hg,y5,q2,lm,o7,o8]
         ·exfalso;linarith only[q5,g5]
       ·rcases step53 r (682) with q6|q6
        ·exfalso;linarith only[hg,o9,o8,q6,t4,lm,ie]
        ·rcases h.vCases with q8|⟨q8,g2,y4,y0,g5,y8⟩
         ·rcases h.uCases with j0|⟨j0,g4,y5,y9,o0⟩
          ·rcases step53 p (1310) with f1|f1
           ·rcases step53 i (0) with f8|f8
            ·exfalso;linarith only[q2,q6,f1,lm,q7,f8,high.eq,o4,wax0]
            ·linarith only[cm,q2,q8,high.eq,lm,q7,f8,q9,q6,j0,o4,wax1,t5,wax2,wax0]
           ·rcases step53 i (0) with f8|f8
            ·linarith only[q2,q0,q6,high.eq,f8,q8,q7,j0,lm,o4,cm,wax1,t5,wax2,wax0]
            ·linarith only[q6,q0,ie,f8,q7,o9,lm,j0,high.eq,f1,wax1,t5,wax2,cm,wax0]
          ·exfalso;linarith only[hg,o9,o8,lm,o7,y5,q2]
         ·exfalso;linarith only[g5,q0,un]
      ·rcases h.uCases with q0|⟨q0,j1,j7,f0,g1⟩
       ·rcases step53 k (853) with q6|q6
        ·linarith only[o8,cm,q6,high.eq,q7,ie,q9,o4,q0,q2,wax1,t5,wax2,lm,wax0]
        ·rcases h.vCases with q8|⟨q8,g2,y4,y0,g5,y8⟩
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j0|j0
          ·linarith only[o4,o6,j0,q8,ay,high.eq,q7,q2,q9,wax0,q0,wax1,t5,wax2,t2,cm]
          ·rcases step53 T (1371) with f1|f1
           ·linarith only[f1,q6,wax0,ya,high.eq,q7,q8,q9,cm,o6,q0,wax1,t5,wax2,t2,j0]
           ·linarith only[q6,f1,cm,t2,q2,high.eq,q7,q8,o6,o4,wax1,t5,wax2,q0,wax0]
         ·exfalso;linarith only[q5,g5]
       ·rcases step53 k (853) with q6|q6
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
         ·exfalso;linarith only[o8,q6,q2,ay,high.eq,q7,lm,q8,ie,wax0]
         ·rcases step53 r (684) with j0|j0
          ·exfalso;linarith only[o8,ie,q2,lm,j0,hg,q8,ya]
          ·linarith only[o8,cm,q6,high.w5,o4,high.eq,q7,q9,j0,um,wax1,t5,wax2,ie,wax0]
        ·rcases step53 r (684) with q8|q8
         ·exfalso;linarith only[q6,j7,high.eq,q8,wax0,hg]
         ·rcases splitGap53 h.q.hp (by decide) (342) with j0|j0
          ·linarith only[o4,j0,wax0,cm,uv,t2,q9,q7,q6,q0,wax1,t5,wax2,q8,high.eq]
          ·linarith only[o4,q6,wax0,o6,high.eq,j0,uv,q9,q7,q0,wax1,t5,wax2,t2,cm]
    ·rcases splitGap53 h.q.hp (by decide) (341) with q4|q4
     ·rcases step53 r (682) with q2|q2
      ·exfalso;linarith only[o8,o9,j4,q2,lm,hg,high.eq,t4]
      ·rcases h.vCases with q0|⟨q0,j1,j7,f0,g1,g9⟩
       ·linarith only[j6,high.eq,q2,f2,ie,cm,q7,q0,q5,ut,wax1,t5,wax2,q4,wax0]
       ·exfalso;linarith only[high.eq,q0,j1,high.w2,hg,o9,q4,o7]
     ·rcases h.vCases with q2|⟨q2,j3,f4,j9,g0,g7⟩
      ·rcases h.highCash64 high with ⟨q0,j1⟩|q0|⟨q0,j1,j7,f0⟩|⟨q0,j1,j7,f0⟩
       ·exfalso;linarith only[q5,q0]
       ·linarith only[j6,ie,o6,t2,high.eq,q7,cm,q4,q5,ut,wax1,t5,wax2,q0,wax0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
        ·exfalso;linarith only[j1,ay,q6]
        ·rcases step53 p (3389) with q8|q8
         ·linarith only[f0,ie,q2,q8,q4,high.eq,q7,j4,cm,q5,ut,wax1,t5,wax2,wax0]
         ·linarith only[j4,high.eq,q2,o6,q7,j1,q8,t2,q5,ut,wax1,t5,wax2,cm,wax0]
       ·linarith only[f0,q2,j4,high.eq,cm,q7,t2,j7,q5,ut,wax1,t5,wax2,q4,wax0]
      ·linarith only[j6,ie,q2,high.eq,q7,t2,cm,q4,uv,ut,wax1,t5,wax2,j3,wax0]
    ·rcases h.vCases with q4|⟨q4,q9,j8,j5,f7,g3⟩
     ·rcases step53 k (853) with q2|q2
      ·exfalso;linarith only[lm,q4,q7,o7,j4,q2,high.eq,wax0]
      ·linarith only[j6,high.eq,f2,o7,hg,t0,q2,q4,q5,ut,wax1,t5,wax2,t2,wax0]
     ·exfalso;linarith only[t2,f2,high.w2,o7,q4,q9]
    ·linarith only[j6,o8,o6,high.eq,lm,q7,j4,cm,q5,ut,wax1,t5,wax2,ie,wax0]
    ·linarith only[j6,o6,cm,j4,high.eq,q7,o8,lm,q5,ut,wax1,t5,wax2,ie,wax0]
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q5,j4⟩|⟨q5,j4,f2,j6⟩|⟨q5,j4,f2,j6⟩|⟨q5,j4,f2,j6,f6⟩|⟨q5,j4,f2,j6,f6⟩
     ·rcases h.cash67 with q4|⟨q4,q9⟩
      ·exfalso;linarith only[q5,q4]
      ·linarith only[o4,cm,o6,ie,high.eq,q7,t2,q9,high.w2,av,lm,t1,t5,y7,wax0]
     ·linarith only[j6,high.eq,t2,j4,o6,o8,q7,cm,q5,ut,t1,t5,y7,high.w2,wax0]
     ·linarith only[j6,t2,cm,high.w5,high.w2,q7,ie,q5,lm,ut,t1,t5,y7,high.eq,wax0]
     ·linarith only[j6,o8,o6,high.eq,lm,q7,j4,cm,q5,ut,t1,t5,y7,ie,wax0]
     ·linarith only[j6,o8,cm,j4,o6,q7,high.eq,lm,q5,ut,t1,t5,y7,ie,wax0]
    ·rcases h.mains60 high with ⟨q5,j4⟩|⟨q5,j4,f2,j6⟩|⟨q5,j4,f2,j6⟩|⟨q5,j4,f2,j6,f6⟩|⟨q5,j4,f2,j6,f6⟩
     ·rcases h.cash67 with q4|⟨q4,q9⟩
      ·exfalso;linarith only[q5,q4]
      ·linarith only[o4,cm,o6,ie,high.eq,q7,t2,q9,high.w2,av,lm,t1,t5,wax1,ge8]
     ·linarith only[j6,high.eq,j4,o6,o8,q7,cm,t2,high.w2,q5,ut,t1,t5,wax1,ge8]
     ·linarith only[j6,ie,cm,high.w5,t2,q7,high.w2,q5,lm,ut,t1,t5,wax1,high.eq,ge8]
     ·linarith only[j6,lm,o6,high.eq,j4,q7,o8,cm,q5,ut,t1,t5,wax1,ie,ge8]
     ·linarith only[j6,o8,cm,j4,o6,q7,high.eq,lm,q5,ut,t1,t5,wax1,ie,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 q7 with q5|⟨q5,j4⟩|q5
   ·linarith only[o8,high.eq,o6,f3,t4,q5,w0,t2,w1,o5,av,ut,t1,t5,y,q7]
   ·linarith only[w1,t2,av,f3,high.eq,o6,w0,o5,q7,o8,o2,un,j4,t5,y,q5]
   ·rcases h.mains60 high with ⟨q4,q9⟩|⟨q4,q9,j8,j5⟩|⟨q4,q9,j8,j5⟩|⟨q4,q9,j8,j5,f7⟩|⟨q4,q9,j8,j5,f7⟩
    ·rcases h.cash67 with q2|⟨q2,j3⟩
     ·exfalso;linarith only[q4,q2]
     ·rcases splitGap53 h.q.hp (by decide) (682) with q0|q0
      ·linarith only[f3,t4,o8,high.w2,q0,o9,o4,j3,lm,o7,av,t1,t5,y,q5]
      ·rcases h.uCases with q6|⟨q6,f5,g8,y1,y3⟩
       ·rcases splitGap53 h.modT (by decide) (170) with q8|q8
        ·rcases step53 k (1450) with j0|j0
         ·linarith only[o8,f3,q8,j0,ie,high.eq,q7,q0,j3,lm,q6,t1,t5,y,q5]
         ·linarith only[q8,f3,q6,q0,high.eq,t2,j3,o6,ie,j0,t1,t5,y,lm,q7]
        ·rcases step53 k (1450) with j0|j0
         ·linarith only[q7,f3,o8,q0,lm,ie,j3,j0,q6,o4,t1,t5,y,high.eq,q5]
         ·rcases step53 T (685) with f1|f1
          ·rcases step53 w (2731) with f8|f8
           ·linarith only[q7,f3,o6,high.eq,t2,j0,f1,ie,j3,q0,q6,t1,t5,y,f8]
           ·linarith only[j0,f3,high.w2,f8,lm,t2,ie,j3,q6,o4,t1,t5,y,high.eq,q7]
          ·rcases splitGap53 h.modT (by decide) (171) with f8|f8
           ·exfalso;linarith only[f1,q6,f8]
           ·rcases step53 w (2731) with y6|y6
            ·linarith only[o6,f3,high.eq,q7,q6,ie,q5,f8,o4,q0,t1,t5,y,t2,y6]
            ·linarith only[j0,f3,high.w2,f8,y6,lm,q6,ie,t2,o4,high.eq,t1,t5,y,q7]
       ·rcases splitGap53 h.q.hp (by decide) (683) with q8|q8
        ·linarith only[high.eq,f3,g8,ie,q8,q7,o4,j3,lm,q6,t1,t5,y,uv,q5]
        ·linarith only[o4,f3,uv,high.w5,high.eq,q7,t2,j3,ie,o6,t1,t5,y,q8,q5]
    ·rcases splitGap53 h.q.hp (by decide) (682) with q2|q2
     ·linarith only[j5,av,lm,f3,high.eq,q9,o9,o7,o2,un,t1,t5,y,q2,q5]
     ·rcases h.vCases with q0|⟨q0,j1,j7,f0,g1,g9⟩
      ·rcases step53 p (1679) with q6|q6
       ·linarith only[j5,ie,q0,f3,high.eq,q6,q9,q7,q4,ut,t1,t5,y,q2,q5]
       ·linarith only[q5,o6,f3,q6,t2,q7,ie,q2,q4,ut,t1,t5,y,q9,high.eq]
      ·linarith only[j5,t2,high.w2,f3,high.eq,q0,ie,q7,uv,ut,t1,t5,y,j1,q5]
    ·rcases h.vCases with q2|⟨q2,j3,f4,j9,g0,g7⟩
     ·linarith only[j5,f3,q7,t4,lm,t2,q9,q2,q4,ut,t1,t5,y,high.eq,q5]
     ·exfalso;linarith only[j8,t2,high.w2,o7,q2,j3]
    ·linarith only[j5,o8,o6,high.eq,lm,q9,f3,q7,q4,ut,t1,t5,y,ie,q5]
    ·linarith only[j5,f3,q7,q9,high.eq,o6,o8,lm,q4,ut,t1,t5,y,ie,q5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q7 with q5|⟨q5,j4,f2⟩|q5
   ·linarith only[o8,f3,o6,q5,t4,high.eq,w0,t2,w1,o5,av,ut,t1,t5,y,q7]
   ·linarith only[o5,f3,t2,av,o6,high.eq,high.w2,w0,o8,t4,o2,w1,j4,f2,y,q7]
   ·linarith only[q5,q7,ie,lm,high.eq,o8,o4,o6,cm,high.w2,av,ut,t1,t5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[t2,high.eq,o6,t4,f3,lm,w0,ie,w1,o5,av,ut,t1,t5,y,q7]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

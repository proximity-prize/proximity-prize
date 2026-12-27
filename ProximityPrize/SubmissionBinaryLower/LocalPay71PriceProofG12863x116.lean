import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.LocalBands73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay71PriceProofG12863x116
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
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG12863x116
section ProofsPay69PriceProofG12863N2
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashG128x68p4d70966041:MixRules62 .aux 128 ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ 4207041:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g5:=h.pay.pole.1;have g7:=h.pay.floor;have g8:=h.pay.pos;have g9:=h.q.he.1;have y0:=h.q.he.2;have y1:=h.q.hv.1;have y3:=h.q.hv.2;have y4:=h.q.hc;have y5:=h.q.hL;have y6:=h.q.hi;have y8:=h.q.hr;have o0:=h.q.hX;have o2:=h.limit;have o3:=h.cz;have o4:=h.bi;have o6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q6,f4,f9⟩|⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6⟩
  ·rcases compatibleZero67x0 (mix) q1 (by decide) with ⟨q0,q8,j0,j4⟩|⟨q0,q8,j0,j4,f5⟩
   ·linarith only[y4,y6,o4,o6,o3,g8,g5,un,ue,ezr,erz,q1,q6,f4,f9,j4]
   ·linarith only[y4,y6,o4,o6,g8,g5,un,ue,ezr,erz,q1,q6,f4,f9,j4,f5]
  ·rcases h.fix with q0|⟨q0,q8,j0⟩
   ·rcases compatibleZero67x1 (mix) q1 (by decide) with ⟨q2,q4⟩|⟨q2,q4,j3⟩
    ·rcases h.zeros60 with ⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7,j6,j7⟩|⟨q3,q7,j6,j7⟩|⟨q3,q7,j6,j7⟩|⟨q3,q7,j6,j7⟩|⟨q3,q7,j6,j7⟩
     ·exfalso;linarith only[q0,q3]
     ·linarith only[y4,y5,o0,y1,y3,o4,o3,o2,ut,rb,ez,ezr,q1,q6,q0,q4,q7]
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,j2⟩|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[q7,q5]
      ·linarith only[y4,y5,o0,y1,o4,o3,g5,un,ezr,erz,hz.hw,q1,q6,q4,j6,j7,q5]
      ·linarith only[y4,y5,o0,g9,y1,y8,o4,o3,o2,ut,ez,erz,q1,q6,q0,q4,q5]
      ·linarith only[y4,y5,o0,y1,y3,o4,o3,o2,g5,un,ezr,erz,hz.hw,q1,q6,q4,j2]
      ·linarith only[y4,y5,o0,g9,y1,y3,y8,o4,o3,ut,erz,q1,q6,q0,q4,j6,q5]
      ·linarith only[y4,y5,o0,y1,y3,y8,o4,o3,o2,ut,ezr,erz,q1,q6,q0,q4,q5]
      ·linarith only[y4,y5,o0,g9,y1,y3,y8,o4,o3,o2,ut,erz,q1,q6,q0,q4,q5]
     ·rcases h.zero66 with q5|q5|q5|q5
      ·exfalso;linarith only[q0,q5]
      ·exfalso;linarith only[q7,q5]
      ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,f0⟩|q9|q9|q9
       ·exfalso;linarith only[q0,q9]
       ·exfalso;linarith only[q7,q9]
       ·linarith only[y4,y5,o0,y6,y8,o4,o3,g5,un,ezr,erz,q1,q6,q4,j7,q5,q9]
       ·linarith only[y4,y5,o0,g9,y1,y3,y8,o4,o3,o2,ut,erz,q1,q6,q0,q4,q9]
       ·linarith only[y4,y5,o0,y1,y3,y8,o4,o3,o2,ut,erz,q1,q6,q0,q4,q5,f0]
       ·linarith only[y4,y5,o0,y1,y3,y8,o4,o3,ut,erz,q1,q6,q0,q4,j7,q5,q9]
       ·linarith only[y4,y5,o0,y1,y3,y8,o4,o3,o2,ut,erz,q1,q6,q0,q4,q5,q9]
       ·linarith only[y4,y5,o0,g9,y1,y3,y8,o4,o3,o2,ut,erz,q1,q6,q0,q4,q9]
      ·linarith only[y4,y5,o0,y0,y6,y1,o4,o3,g5,un,ezr,erz,q1,q6,q4,j7,q5]
     ·linarith only[y4,y5,o0,y1,y3,y8,o4,o3,ut,ez,erz,q1,q6,q0,q4,j6,j7]
     ·rcases h.noGPay with q5|⟨q5,j2⟩|q5
      ·exfalso;linarith only[g9,y1,y3,h.b0,o6,az,hz.hw,q1,q5]
      ·exfalso;linarith only[q0,q5]
      ·rcases h.alignedZero73 q3 q7 with ⟨q9,alignedPay⟩|⟨⟨q9,f0⟩,alignedPay⟩|⟨q9,alignedPay⟩|⟨q9,alignedPay⟩|⟨q9,alignedPay⟩
       ·rcases alignedPay with j5|j5
        ·linarith only[y4,y5,o0,g9,y1,y8,o4,o3,ut,erz,q1,q6,q0,q4,j7,q9,j5]
        ·linarith only[y4,y5,o0,g9,y1,y8,o4,o3,o2,ut,ez,erz,q1,q6,q0,q4,j5]
       ·rcases alignedPay with j5|⟨j5,f8⟩
        ·linarith only[y4,y5,o0,y8,o4,o3,re,ut,ezr,erz,q1,q6,q0,q4,j7,f0,j5]
        ·linarith only[y4,y5,o0,y1,y3,y8,o4,o3,o2,ut,ez,erz,q1,q6,q0,q4,f8]
       ·linarith only[y4,y5,o0,g9,y1,y3,y8,o4,o3,ut,erz,q1,q6,q0,q4,j7,q9]
       ·rcases alignedPay with j5|j5
        ·linarith only[y4,y5,o0,y8,o4,o3,re,ut,ezr,erz,q1,q6,q0,q4,j7,q9,j5]
        ·linarith only[y4,y5,o0,y1,y3,y8,o4,o3,o2,ut,ez,erz,q1,q6,q0,q4,j5]
       ·rcases alignedPay with j5|j5
        ·linarith only[y4,y5,o0,y1,y8,o4,o3,g5,un,ezr,erz,q1,q6,q4,j7,q9,j5]
        ·linarith only[y4,y5,o0,g9,y1,y3,y8,o4,o3,o2,ut,erz,q1,q6,q0,q4,j5]
     ·rcases h.alignedZero73 q3 q7 with ⟨q5,alignedPay⟩|⟨⟨q5,j2⟩,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩
      ·rcases alignedPay with q9|q9
       ·linarith only[y4,y5,o0,g9,y1,y8,o4,o3,ut,erz,q1,q6,q0,q4,j7,q5,q9]
       ·linarith only[y4,y5,o0,g9,y1,y3,y8,o4,o3,o2,ut,erz,q1,q6,q0,q4,q9]
      ·rcases alignedPay with q9|⟨q9,f0⟩
       ·linarith only[y4,y5,o0,y8,o4,o3,re,ut,ezr,erz,q1,q6,q0,q4,j7,j2,q9]
       ·linarith only[y4,y5,o0,y1,y3,y8,o4,o3,o2,ut,ez,erz,q1,q6,q0,q4,f0]
      ·linarith only[y4,y5,o0,g9,y1,y3,y8,o4,o3,ut,erz,q1,q6,q0,q4,j7,q5]
      ·rcases alignedPay with q9|q9
       ·linarith only[y4,y5,o0,y8,o4,o3,re,ut,ezr,erz,q1,q6,q0,q4,j7,q5,q9]
       ·linarith only[y4,y5,o0,y1,y3,y8,o4,o3,o2,ut,ez,erz,q1,q6,q0,q4,q9]
      ·rcases alignedPay with q9|q9
       ·linarith only[y4,y5,o0,y8,o4,o3,re,ut,ezr,erz,q1,q6,q0,q4,j7,q5,q9]
       ·linarith only[y4,y5,o0,g9,y1,y3,y8,o4,o3,o2,ut,erz,q1,q6,q0,q4,q9]
    ·linarith only[y4,y5,o0,y1,y3,y8,o4,ut,rb,ez,erz,q1,q6,q0,q4,j3]
   ·rcases h.cash67 with q2|⟨q2,q4⟩
    ·exfalso;linarith only[q0,q2]
    ·rcases compatibleZero67x1 (mix) q1 (by decide) with ⟨q3,q7⟩|⟨q3,q7,j6⟩
     ·linarith only[y4,y5,o0,g9,y1,y3,y8,o4,o3,g7,av,ezr,erz,q1,q6,q4,q7]
     ·linarith only[y4,y5,o0,g9,y1,y3,y8,o4,g7,av,ezr,erz,q1,q6,q4,q7,j6]
  ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
   ·exfalso;linarith only[g9,y1,y3,h.b0,o6,az,hz.hw,q1,q0]
   ·rcases h.cash67 with q2|⟨q2,q4⟩
    ·exfalso;linarith only[q0,q2]
    ·obtain ⟨q3,q7⟩:=compatibleZero67x2 (mix) q1 (by decide)
     linarith only[y4,y5,o0,y1,y3,y8,o4,o3,g7,ezr,erz,az,hz.hw,q1,q6,q4,q7]
   ·rcases h.zeros60 with ⟨q2,q4⟩|⟨q2,q4⟩|⟨q2,q4,j3,j9⟩|⟨q2,q4,j3,j9⟩|⟨q2,q4,j3,j9⟩|⟨q2,q4,j3,j9⟩|⟨q2,q4,j3,j9⟩
    ·rcases h.cash67 with q3|⟨q3,q7⟩
     ·exfalso;linarith only[q2,q3]
     ·obtain ⟨q5,j2⟩:=compatibleZero67x2 (mix) q1 (by decide)
      linarith only[y4,y5,o0,y1,y3,y8,o4,o3,ezr,erz,az,hz.hw,q1,q6,q0,q7,j2]
    ·obtain ⟨q3,q7⟩:=compatibleZero67x2 (mix) q1 (by decide)
     linarith only[y4,y5,o0,y0,y6,o4,o3,o2,g5,un,ez,ezr,q1,q6,q0,q4,q7]
    ·obtain ⟨q3,q7⟩:=compatibleZero67x2 (mix) q1 (by decide)
     linarith only[y4,y5,o0,g9,y1,y3,y8,o4,o3,o2,ut,erz,q1,q6,q2,j9,q7]
    ·obtain ⟨q3,q7⟩:=compatibleZero67x2 (mix) q1 (by decide)
     linarith only[y4,y5,o0,y0,y1,o4,o3,o2,g5,un,ez,ezr,erz,q1,q6,j9,q7]
    ·obtain ⟨q3,q7⟩:=compatibleZero67x2 (mix) q1 (by decide)
     linarith only[y4,y5,o0,y1,y3,y8,o4,o3,ut,ez,erz,q1,q6,q2,j3,j9,q7]
    ·obtain ⟨q3,q7⟩:=compatibleZero67x2 (mix) q1 (by decide)
     linarith only[y4,y5,o0,y0,y6,o4,o3,o2,g5,un,ez,ezr,q1,q6,q0,j9,q7]
    ·obtain ⟨q3,q7⟩:=compatibleZero67x2 (mix) q1 (by decide)
     linarith only[y4,y5,o0,y0,y6,o4,o3,o2,g5,un,ez,ezr,erz,q1,q6,j9,q7]
  ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
   ·exfalso;linarith only[g9,y1,y3,h.b0,o6,az,hz.hw,q1,q0]
   ·rcases h.cash67 with q2|⟨q2,q4⟩
    ·exfalso;linarith only[q0,q2]
    ·obtain ⟨q3,q7⟩:=compatibleZero67x3 (mix) q1 (by decide)
     linarith only[y4,y5,o0,y1,y3,y8,o4,o3,g7,ezr,erz,az,hz.hw,q1,q6,q4,q7]
   ·rcases h.zeros60 with ⟨q2,q4⟩|⟨q2,q4⟩|⟨q2,q4,j3,j9⟩|⟨q2,q4,j3,j9⟩|⟨q2,q4,j3,j9⟩|⟨q2,q4,j3,j9⟩|⟨q2,q4,j3,j9⟩
    ·rcases h.cash67 with q3|⟨q3,q7⟩
     ·exfalso;linarith only[q2,q3]
     ·obtain ⟨q5,j2⟩:=compatibleZero67x3 (mix) q1 (by decide)
      linarith only[y4,y5,o0,y1,y3,y8,o4,o3,ezr,erz,az,hz.hw,q1,q6,q0,q7,j2]
    ·obtain ⟨q3,q7⟩:=compatibleZero67x3 (mix) q1 (by decide)
     linarith only[y4,y5,o0,y0,y6,o4,o3,o2,g5,un,ez,ezr,q1,q6,q0,q4,q7]
    ·obtain ⟨q3,q7⟩:=compatibleZero67x3 (mix) q1 (by decide)
     linarith only[y4,y5,o0,g9,y1,y3,y8,o4,o3,o2,ut,erz,q1,q6,q2,j9,q7]
    ·obtain ⟨q3,q7⟩:=compatibleZero67x3 (mix) q1 (by decide)
     linarith only[y4,y5,o0,y0,y1,o4,o3,o2,g5,un,ez,ezr,erz,q1,q6,j9,q7]
    ·obtain ⟨q3,q7⟩:=compatibleZero67x3 (mix) q1 (by decide)
     linarith only[y4,y5,o0,y1,y3,y8,o4,o3,ut,ez,erz,q1,q6,q2,j3,j9,q7]
    ·obtain ⟨q3,q7⟩:=compatibleZero67x3 (mix) q1 (by decide)
     linarith only[y4,y5,o0,y0,y6,o4,o3,o2,g5,un,ez,ezr,q1,q6,q0,j9,q7]
    ·obtain ⟨q3,q7⟩:=compatibleZero67x3 (mix) q1 (by decide)
     linarith only[y4,y5,o0,y0,y6,o4,o3,o2,g5,un,ez,ezr,erz,q1,q6,j9,q7]
  ·rcases compatibleZero67x4 (mix) q1 (by decide) with ⟨q0,q8,j0⟩|⟨q0,q8,j0⟩|⟨q0,q8⟩
   ·rcases h.vCases with q2|⟨q2,q4,j3,j9,g4,g0⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with q3|q3
     ·exfalso;linarith only[y1,ez,kwz,q1,q3]
     ·rcases h.uCases with q5|⟨q5,j2,j8,f1,g2⟩
      ·rcases h.zeros60 with ⟨q9,f0⟩|⟨q9,f0⟩|⟨q9,f0,f3,f6⟩|⟨q9,f0,f3,f6⟩|⟨q9,f0,f3,f6⟩|⟨q9,f0,f3,f6⟩|⟨q9,f0,f3,f6⟩
       ·rcases splitGap53 h.modT (by decide) (0) with j5|j5
        ·exfalso;linarith only[q5,q9,j5]
        ·rcases step53 w (0) with f2|f2
         ·linarith only[y4,y5,y6,h.q.hK,o4,o3,g8,q6,q0,q8,j0,q2,q3,q5,j5,f2]
         ·linarith only[y4,y5,y0,y1,h.b0,o6,o3,g8,ez,q1,q6,q8,j0,q5,j5,f2]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j5|j5
        ·rcases step53 w (0) with f2|f2
         ·linarith only[y4,y5,y6,h.q.hK,o4,o3,g8,g5,q6,q0,q8,j0,q2,q3,q5,f2]
         ·linarith only[y4,y5,y1,h.b0,o6,o3,g8,g5,ay,ez,q6,q8,j0,q3,q5,f0,j5,f2]
        ·rcases step53 w (0) with f2|f2
         ·linarith only[y4,y5,y6,h.q.hK,o4,o3,g8,g5,q6,q0,q8,j0,q2,q3,q5,f2]
         ·linarith only[y4,y5,y0,y1,h.b0,o6,o3,g8,g5,ez,q1,q6,q8,j0,q5,f2]
       ·linarith only[y4,y5,y0,o4,o6,o3,g5,g7,ez,q1,q6,q8,j0,q2,q5,f0,f3]
       ·linarith only[y4,y5,y0,y6,o4,o6,o3,g5,q1,q6,q8,j0,q2,q5,f0,f3,f6]
       ·linarith only[y4,y5,y0,o4,o6,o3,g5,g7,ez,q1,q6,q8,j0,q2,q5,f0,f3]
       ·linarith only[y4,y5,y0,y6,o4,o6,o3,g5,q1,q6,q8,j0,q2,q5,f0,f3,f6]
       ·linarith only[y4,y5,y0,o4,o6,o3,g5,ez,q1,q6,q8,j0,q2,q5,f0,f3,f6]
      ·rcases h.fix with q9|⟨q9,f0,f3⟩
       ·exfalso;linarith only[j2,q9]
       ·rcases h.cash67 with j5|⟨j5,f8⟩
        ·exfalso;linarith only[j2,j5]
        ·rcases step53 T (10) with f2|f2
         ·linarith only[y4,y5,y0,y6,o4,o3,uk,q1,q6,q8,j0,q2,q3,q5,j8,f8,f2]
         ·linarith only[y4,y5,y0,y6,o4,o3,g8,um,uk,q1,q6,q8,j0,q2,q3,f2]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
     rcases h.neg hz with q3|⟨q3,q7⟩
     ·linarith only[y4,y5,y6,o4,o3,g8,g5,q1,q6,q8,j0,q2,j9,g0,ve,q3]
     ·linarith only[y4,y5,y6,o4,o3,g8,g5,kz,q1,q6,q8,j0,q2,g0,ve,q7]
   ·linarith only[y4,y5,o0,y6,o4,g8,ut,uv,uk,ez,kz,kwz,q1,q6,q8,j0]
   ·linarith only[y4,y5,o0,y6,o4,o3,g8,ut,uv,uk,ez,kz,kwz,q6,q0,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g5:=h.pay.pole.1;have g7:=h.pay.floor;have g8:=h.pay.pos;have g9:=h.q.he.1;have y1:=h.q.hv.1;have y3:=h.q.hv.2;have y5:=h.q.hL;have y6:=h.q.hi;have y9:=h.q.ha;have o0:=h.q.hX;have o3:=h.cz;have o4:=h.bi;have o6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,f4⟩|⟨q1,q6,f4⟩|⟨q1,q6⟩
  ·rcases hf with q0|q0
   ·rcases compatibleFar67x0 (costs53 mix hp) q1 (by decide) with ⟨q2,q4⟩|⟨q2,q4,j3⟩
    ·linarith only[y5,o0,y6,y3,o4,o6,o3,g8,g5,uv,uk,cm,hg,ie,q6,q0,q4]
    ·linarith only[y5,o0,g9,y6,o4,o6,o3,g8,ut,uv,cm,hg,ie,q6,q0,q2,j3]
   ·rcases compatibleFar67x0 (costs53 mix hp) q1 (by decide) with ⟨q2,q4⟩|⟨q2,q4,j3⟩
    ·linarith only[y5,o0,y6,y1,y9,o4,o6,o3,g8,g5,av,cm,hg,ie,q1,q6,q0,q4]
    ·linarith only[y5,o0,y6,y1,o4,o6,o3,g8,ut,av,yn,ya,cm,hg,ie,q1,q6,q0,j3]
  ·rcases hf with q0|q0
   ·rcases h.far1 hg more q1 with q2|q2
    ·obtain ⟨q3,q7,j6⟩:=compatibleFar67x1 (costs53 mix hp) q1 (by decide)
     linarith only[y5,y6,o4,o6,o3,g8,um,ut,uv,cm,hg,ie,q1,q6,q0,q2,j6]
    ·rcases h.bucket hg with q3|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
     ·exfalso;linarith only[q2,q3]
     ·obtain ⟨q5,j2,j8⟩:=compatibleFar67x1 (costs53 mix hp) q1 (by decide)
      linarith only[y5,o0,y6,o4,o6,o3,g8,um,ut,uv,ie,q1,q6,q0,q2,q7,j8]
     ·obtain ⟨q5,j2,j8⟩:=compatibleFar67x1 (costs53 mix hp) q1 (by decide)
      linarith only[y5,o0,y6,o4,o6,o3,g8,um,ut,uv,ie,q1,q6,q0,q3,q7,j8]
     ·obtain ⟨q5,j2,j8⟩:=compatibleFar67x1 (costs53 mix hp) q1 (by decide)
      linarith only[y5,o0,y6,o4,o6,o3,g8,um,ut,uv,ie,q1,q6,q0,q3,q7,j8]
   ·rcases h.far1 hg more q1 with q2|q2
    ·obtain ⟨q3,q7,j6⟩:=compatibleFar67x1 (costs53 mix hp) q1 (by decide)
     linarith only[y5,y6,y1,y9,o4,o6,o3,g8,g5,av,cm,hg,ie,q1,q6,q0,q2,j6]
    ·rcases h.bucket hg with q3|⟨q3,q7⟩|⟨q3,q7⟩|⟨q3,q7⟩
     ·exfalso;linarith only[q2,q3]
     ·obtain ⟨q5,j2,j8⟩:=compatibleFar67x1 (costs53 mix hp) q1 (by decide)
      linarith only[y5,o0,g9,y6,y1,y9,o4,o6,o3,g8,g5,av,q1,q6,q0,q2,q7,j8]
     ·obtain ⟨q5,j2,j8⟩:=compatibleFar67x1 (costs53 mix hp) q1 (by decide)
      linarith only[y5,o0,g9,y6,y1,y9,o4,o6,o3,g8,g5,av,q1,q6,q0,q3,q7,j8]
     ·obtain ⟨q5,j2,j8⟩:=compatibleFar67x1 (costs53 mix hp) q1 (by decide)
      linarith only[y5,o0,y6,y1,y9,o4,o6,o3,g8,g5,av,ie,q1,q6,q0,q3,q7,j8]
  ·rcases id hp with q0|⟨q0,q8⟩|q0
   ·exfalso;linarith only[q1,q0]
   ·rcases compatibleFar67x2 (costs53 mix hp) q1 (by decide) with ⟨q2,q4,j3⟩|⟨q2,q4⟩
    ·rcases hf with q3|q3
     ·linarith only[o0,g9,y6,o4,o6,o3,g8,ut,uv,cm,hg,ie,q1,f4,q8,j3,q3]
     ·linarith only[o0,y6,o4,o3,g8,ut,av,cm,hg,ie,ef,gr,her,q1,f4,q8,j3,q3]
    ·exfalso;linarith only[q0,q2]
   ·rcases compatibleFar67x2 (costs53 mix hp) q1 (by decide) with ⟨q2,q4,j3⟩|⟨q2,q4⟩
    ·exfalso;linarith only[q0,q2]
    ·linarith only[y5,o0,y6,y3,o4,o3,g7,ut,uv,av,cm,ie,gr,her,hw,f4,q0,q4]
  ·obtain ⟨q0,q8⟩:=compatibleFar67x3 (costs53 mix hp) q1 (by decide)
   linarith only[y5,o0,y6,y3,o4,o3,g7,ut,uv,av,cm,ie,gr,her,hw,q1,f4,q8]
  ·obtain ⟨q0,q8⟩:=compatibleFar67x4 (costs53 mix hp) q1 (by decide)
   linarith only[y5,o0,y6,y3,o4,o3,g7,ut,uv,av,cm,ie,gr,her,hw,q1,q6,q8]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g5:=h.pay.pole.1;have g8:=h.pay.pos;have g9:=h.q.he.1;have y1:=h.q.hv.1;have y4:=h.q.hc;have y6:=h.q.hi;have y9:=h.q.ha;have o3:=h.cz;have o4:=h.bi;have o6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with j1|j1
  ·specialize eqn2 j1
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn j1
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q0|q0
    ·rcases nu with q2|q2
     ·obtain ⟨q3,q7⟩:=eqn2
      linarith only[y4,g9,y6,y1,y9,o4,o6,o3,g8,g5,av,hg,hk,hL,hX,wax1,q0,q3,q7]
     ·obtain ⟨q3,q7⟩:=eqn2
      linarith only[y4,y6,o4,o6,o3,g8,um,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,q2,q7]
    ·rcases nearDiv53 nuq2 with q2|⟨q2,q4⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q5,j2⟩:=eqn2
       linarith only[y4,y6,o4,o6,o3,g8,um,ut,uv,hg,ie,hk,hL,hX,wax1,q0,q5,j2]
      ·obtain ⟨q5,j2⟩:=eqn2
       linarith only[y4,y6,o4,o6,o3,g8,um,ut,uv,hg,ie,hk,hL,hX,wax1,q0,q5,j2]
     ·rcases nu with q3|q3
      ·obtain ⟨q5,j2⟩:=eqn2
       exfalso;linarith only[hg,q4,q5]
      ·obtain ⟨q5,j2⟩:=eqn2
       exfalso;linarith only[hg,q4,q5]
   ·rcases nu2 with q0|q0
    ·rcases nu with q2|q2
     ·obtain ⟨q3,q7,j6,j7⟩:=eqn2
      linarith only[y4,g9,y6,y1,y9,o4,o6,o3,g8,g5,av,hg,hk,wax1,wax2,wax3,q0,q3,j7]
     ·obtain ⟨q3,q7,j6,j7⟩:=eqn2
      linarith only[y4,g9,y6,o4,o6,o3,g8,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,q2,j7]
    ·rcases nearDiv53 nuq2 with q2|⟨q2,q4⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q5,j2,j8,f1⟩:=eqn2
       linarith only[y4,g9,y6,o4,o6,o3,g8,ut,uv,hg,ie,hk,wax1,wax2,wax3,q0,q5,f1]
      ·obtain ⟨q5,j2,j8,f1⟩:=eqn2
       linarith only[y4,g9,y6,o4,o6,o3,g8,ut,uv,hg,ie,hk,wax1,wax2,wax3,q0,q5,f1]
     ·rcases nu with q3|q3
      ·obtain ⟨q5,j2,j8,f1⟩:=eqn2
       exfalso;linarith only[hg,q4,q5]
      ·obtain ⟨q5,j2,j8,f1⟩:=eqn2
       exfalso;linarith only[hg,q4,q5]
   ·rcases nu2 with q0|q0
    ·rcases nu with q2|q2
     ·obtain ⟨q3,q7,j6,j7⟩:=eqn2
      linarith only[y4,g9,y6,y1,y9,o4,o6,o3,g8,g5,av,hg,hk,wax1,wax2,wax3,q0,q3,j7]
     ·rcases nearDiv53 nuq2 with q3|⟨q3,q7⟩
      ·obtain ⟨q5,j2,j8,f1⟩:=eqn2
       linarith only[y4,g9,y6,y1,y9,o4,o6,o3,g8,g5,av,hk,j1,wax1,wax2,wax3,q0,q3,f1]
      ·obtain ⟨q5,j2,j8,f1⟩:=eqn2
       exfalso;linarith only[hg,q7,q5]
    ·rcases nearDiv53 nuq2 with q2|⟨q2,q4⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q5,j2,j8,f1⟩:=eqn2
       linarith only[y4,g9,y6,y1,y9,o4,o6,o3,g8,g5,av,hg,hk,wax0,wax1,wax2,wax3,q3,f1]
      ·obtain ⟨q5,j2,j8,f1⟩:=eqn2
       linarith only[y4,g9,y6,o4,o6,o3,g8,ut,uv,ie,hk,j1,wax1,wax2,wax3,q0,q2,f1]
     ·rcases nu with q3|q3
      ·obtain ⟨q5,j2,j8,f1⟩:=eqn2
       exfalso;linarith only[hg,q4,q5]
      ·obtain ⟨q5,j2,j8,f1⟩:=eqn2
       exfalso;linarith only[hg,q4,q5]
   ·rcases nu2 with q0|q0
    ·rcases nu with q2|q2
     ·obtain ⟨q3,q7,j6⟩:=eqn2
      linarith only[y4,g9,y6,y9,o4,o6,o3,g8,g5,av,ur,hg,ie,hk,lmu2,xmu2,wax2,q0,j6]
     ·obtain ⟨q3,q7,j6⟩:=eqn2
      linarith only[y4,g9,y6,y9,o4,o6,o3,g8,g5,av,ur,hg,ie,hk,lmu2,xmu2,wax2,q0,j6]
    ·rcases nu with q2|q2
     ·obtain ⟨q3,q7,j6⟩:=eqn2
      linarith only[y4,g9,y6,y9,o4,o6,o3,g8,g5,av,ur,hg,ie,hk,lmu,xmu,wax2,q2,j6]
     ·obtain ⟨q3,q7,j6⟩:=eqn2
      linarith only[y4,g9,y6,h.q.hr,o4,o6,o3,g8,g5,ur,hk,rv,j1,wax0,wax1,wax2,j6]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·rcases nu with q2|q2
    ·linarith only[g9,y6,y1,y9,o4,o6,o3,g8,g5,av,cm,hk,hL,lmu2,xmu2,j1,y2,y,q0,q2]
    ·linarith only[g9,y6,y1,y9,o4,o6,o3,g8,g5,av,cm,hk,lmu2,xmu2,xmu,j1,y2,y,q0,q2]
   ·rcases nearDiv53 nuq2 with q2|⟨q2,q4⟩
    ·rcases nu with q3|q3
     ·linarith only[g9,y6,y1,y9,o4,o6,o3,g8,g5,av,cm,hk,lmu,xmu,j1,y2,y,q0,q2,q3]
     ·linarith only[g9,y6,o4,o6,o3,g8,ut,uv,cm,ie,hk,lmu2,xmu2,j1,y2,y,q0,q2,q3]
    ·rcases nu with q3|q3
     ·linarith only[g9,y6,y9,o4,o6,o3,g8,g5,av,uk,ur,cm,hk,lmu,xmu,j1,y2,y,q0,q3]
     ·rcases h.bucket hg with q5|⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2⟩
      ·exfalso;linarith only[j1,q5]
      ·linarith only[g9,y6,h.q.hr,o4,o6,o3,g8,g5,ur,hk,rv,xmu2,j1,y2,y,q2,q4,q3,j2]
      ·linarith only[g9,y6,h.q.hr,o4,o6,o3,g8,g5,ur,hk,rv,xmu2,y2,y,q2,q4,q3,q5,j2]
      ·linarith only[g9,y6,o4,o6,o3,g8,g5,ur,cm,ie,hk,rv,xmu,y2,y,q0,q2,q3,j2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g5:=h.pay.pole.1;have g7:=h.pay.floor;have g8:=h.pay.pos;have g9:=h.q.he.1;have y0:=h.q.he.2;have y1:=h.q.hv.1;have y4:=h.q.hc;have y5:=h.q.hL;have y6:=h.q.hi;have y9:=h.q.ha;have o0:=h.q.hX;have o3:=h.cz;have o4:=h.bi;have o6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j1|⟨j1,f7⟩|⟨j1,f7⟩|⟨j1,f7⟩
  ·have extra:=mainY j1
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one j1
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[y1,h.q.hv.2,y9,h.b0,o6,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[y1,h.q.hv.2,y9,h.b0,o6,hg,hw,high.eq,wax0]
   ·obtain ⟨q0,q8,j0⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    linarith only[y4,o0,y1,y9,h.b0,o6,o3,g8,g5,av,hg,ie,hw,high.eq,wax0,wax1,wax2,j0]
   ·obtain ⟨q0,q8⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    linarith only[y4,y5,o0,g9,y6,y1,y9,o4,o6,o3,g8,g5,av,hg,high.eq,wax0,wax1,q8]
   ·obtain ⟨q0,q8,j0,j4⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith only[y4,g9,y6,y1,y9,o4,o6,o3,g8,g5,av,hg,high.eq,wax0,wax1,wax2,wax3,j4]
   ·obtain ⟨q0,q8,j0⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (89) with q2|q2
    ·linarith only[y4,y5,y1,y9,h.b0,o6,o3,g8,g5,av,hg,ie,high.eq,wax0,wax1,wax2,j0,q2]
    ·rcases h.vCases with q3|⟨q3,q7,j6,j7,g3,g1⟩
     ·rcases h.uCases with q5|⟨q5,j2,j8,f1,g2⟩
      ·rcases step53 a (0) with q9|q9
       ·linarith only[y4,y5,g9,y6,o4,o3,g8,g5,high.eq,j1,wax0,wax1,wax2,j0,q2,q3,q5,q9]
       ·rcases step53 k (83) with j5|j5
        ·linarith only[y4,y5,y1,h.b0,o6,o3,g8,g5,ie,j1,wax0,wax1,wax2,j0,q2,q5,j5]
        ·linarith only[y4,y5,g9,y6,o4,o3,g8,g5,hg,high.eq,wax0,wax1,wax2,j0,q3,q5,q9,j5]
      ·linarith only[y4,y5,g9,y6,o4,o6,o3,g8,um,hg,high.eq,wax0,wax1,wax2,j0,q3,j2,j8]
     ·linarith only[y4,y5,y6,o4,o6,o3,g8,g5,hg,ie,high.eq,wax0,wax1,wax2,j0,q3,q7,g1]
   ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j0,j4⟩|⟨q0,q8,j0,j4⟩|⟨q0,q8,j0,j4,f5⟩|⟨q0,q8,j0,j4,f5⟩
    ·rcases h.cash67 with q2|⟨q2,q4⟩
     ·exfalso;linarith only[q0,q2]
     ·obtain ⟨q3,q7,j6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      linarith only[y4,o0,g9,y6,o4,o3,g7,av,ie,lm,high.eq,high.w2,j1,wax0,wax1,wax2,q4,j6]
    ·obtain ⟨q2,q4,j3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (42) with q3|q3
     ·rcases step53 p (373) with q5|q5
      ·exfalso;linarith only[y0,y1,h.q.hv.2,high.eq,j1,wax0,q8,j4,q3,q5]
      ·linarith only[y4,o0,y1,y9,o4,o3,ut,lm,high.w2,j1,wax0,wax1,wax2,q0,j0,j3,q3,q5]
     ·linarith only[y4,o0,y6,o4,o3,ut,ie,high.eq,j1,wax0,wax1,wax2,q0,q8,j0,j4,j3,q3]
    ·obtain ⟨q2,q4,j3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with q3|⟨q3,q7,j6,j7,g3,g1⟩
     ·linarith only[y4,o0,y0,y9,o4,o3,ut,lm,high.eq,j1,wax0,wax1,wax2,q0,q8,j4,j3,q3]
     ·exfalso;linarith only[y0,y6,high.w2,j0,q3,q7]
    ·obtain ⟨q2,q4,j3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     linarith only[y4,o0,g9,y1,o4,o3,ut,ie,lm,high.eq,j1,wax0,wax1,wax2,q0,q8,j4,j3]
    ·obtain ⟨q2,q4,j3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     linarith only[y4,o0,g9,y1,o4,o3,ut,ie,lm,high.eq,j1,wax0,wax1,wax2,q0,q8,j4,j3]
   ·rcases se j1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j0,j4⟩|⟨q0,q8,j0,j4⟩|⟨q0,q8,j0,j4,f5⟩|⟨q0,q8,j0,j4,f5⟩
     ·rcases h.cash67 with q2|⟨q2,q4⟩
      ·exfalso;linarith only[q0,q2]
      ·obtain ⟨q3,q7⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[y4,y5,o0,g9,y6,o4,o3,g7,av,ie,lm,high.eq,high.w2,j1,wax0,y7,q4,q7]
     ·obtain ⟨q2,q4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[y4,y5,o0,g9,y1,o4,o3,ut,ie,high.eq,high.w2,j1,wax0,y7,q0,q8,j4,q4]
     ·obtain ⟨q2,q4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[y4,y5,o0,y0,o4,o3,ut,ie,lm,high.eq,high.w2,high.w5,j1,wax0,y7,q0,j4,q4]
     ·obtain ⟨q2,q4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[y4,y5,o0,g9,y1,o4,o3,ut,ie,lm,high.eq,j1,wax0,y7,q0,q8,j4,q4]
     ·obtain ⟨q2,q4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[y4,y5,o0,g9,y1,o4,o3,ut,ie,lm,high.eq,j1,wax0,y7,q0,q8,j4,q4]
    ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j0,j4⟩|⟨q0,q8,j0,j4⟩|⟨q0,q8,j0,j4,f5⟩|⟨q0,q8,j0,j4,f5⟩
     ·rcases h.cash67 with q2|⟨q2,q4⟩
      ·exfalso;linarith only[q0,q2]
      ·obtain ⟨q3,q7⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[y4,y5,o0,g9,y6,o4,o3,g7,av,ie,lm,high.eq,high.w2,j1,wax1,ge8,q4,q7]
     ·obtain ⟨q2,q4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[y4,y5,o0,g9,y1,o4,o3,ut,ie,high.eq,high.w2,j1,wax1,ge8,q0,q8,j4,q4]
     ·obtain ⟨q2,q4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[y4,y5,o0,y0,o4,o3,ut,ie,lm,high.eq,high.w2,high.w5,j1,wax1,ge8,q0,j4,q4]
     ·obtain ⟨q2,q4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[y4,y5,o0,g9,y1,o4,o3,ut,ie,lm,high.eq,j1,wax1,ge8,q0,q8,j4,q4]
     ·obtain ⟨q2,q4⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[y4,y5,o0,g9,y1,o4,o3,ut,ie,lm,high.eq,j1,wax1,ge8,q0,q8,j4,q4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[y5,o0,g9,y6,o4,o6,o3,g8,g5,un,av,lm,high.eq,high.w2,j1,f7,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[y5,o0,g9,y6,o4,o6,o3,g8,g5,un,av,lm,high.eq,high.w2,j1,f7,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[y5,o0,g9,y6,y1,y9,o4,o6,o3,g8,g5,av,high.eq,high.w2,j1,f7,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPay69PriceProofG12863N2

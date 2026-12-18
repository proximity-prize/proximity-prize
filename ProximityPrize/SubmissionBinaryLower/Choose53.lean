import ProximityPrize.SubmissionBinaryLower.Base53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 8000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
-- Common consequences of failing any one of the nine intermediate estimates.
structure Primary53 (x:ℕ→ℚ) (z ee db dt du ix sl back:ℚ) : Prop where
 q0:943*x 4+496*x 5+77*x 8+78*x 9+192*x 10≤161334263+819*x 6+878*db+1000*dt+56*du
 q1:570*x 5+38*x 9+254*x 10+76*x 12≤163463860+841*x 6+880*db+1000*dt+22*du
 q2:28*z+112*x 5+142*x 8+27*x 10≤57790278+26*x 1+431*x 6+877*db+1000*dt+11*ee
 q3:194*x 1+943*x 4+534*x 5+88*x 8+128*x 10+2*x 11+50*x 12≤161627912+819*x 6+2*x 13+878*db+1000*dt+56*du
 q4:1993*x 1+85823*x 4+53519*x 5+1952*x 8+15352*x 10+12571*x 11+2357*x 12+5291*x 17+2143*x 18≤15465434473+834*z+78490*x 6+10997*x 13+3148*x 16+84741*db+100000*dt+8283*du
 q5:176*x 1+8874*x 4+5525*x 5+69*x 8+1538*x 10+1395*x 11+106*x 12+602*x 17+240*x 18≤1591674682+8060*x 6+1214*x 13+362*x 16+8649*db+10000*dt+580*du
structure Bounds53 (x:ℕ→ℚ) (z ee db dt du ix sl back:ℚ) : Prop where
 q0:27*z+242*x 4+210*x 5+100*x 8+61*x 10≤51466340+72*x 1+212*x 6+870*db+1000*dt
 q1:271*z+1005*x 8+604*x 10≤513542288+716*x 1+2123*x 6+8702*db+10000*dt
 q2:27*z+242*x 4+181*x 5+74*x 8+82*x 10≤51436742+88*x 1+212*x 6+870*db+1000*dt
structure Toll53 (x:ℕ→ℚ) (z ee db dt du ix sl back:ℚ) : Prop where
 q0:66*x 10≤37325541+212*x 4+157*x 6+1000*dt
structure Meters53 (x:ℕ→ℚ) (z ee db dt du ix sl back:ℚ) : Prop where
 q0:73*z+18*x 10≤27473855+79*x 5+604*x 6+689*db+1000*dt+2*du
inductive Other53 (x:ℕ→ℚ) (z ee db dt du ix sl back:ℚ) : Prop where
 | bound (h:Bounds53 x z ee db dt du ix sl back)
 | toll (h:Toll53 x z ee db dt du ix sl back) (which:(5000≤x 4+dt) ∨ (2072*(241683+2*x 6)+151500000≤2072*(x 1+4*x 4+2*x 5)+8288*dt))
 | meter (h:Meters53 x z ee db dt du ix sl back) (need:Move48.needs52 x db dt du ix back) {j:ℚ}
   (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5)
   (which:(23610000000≤9176*1478661+318*(2097152-x 4-x 5-x 6-ee)+2300*x 6+10346*j-1+8288*dt+6224*x 4+
   6640*db+2072*(4194300+x 1)) ∨ (23604000000+5000*13000≤9176*1478661+318*(2097152-x 4-x 5-x 6-ee)+2300*x 6+10346*j-1+8288*dt+6224*x 4+
   6640*db+2072*(4194300+x 1) +5000*(x 4+x 5+x 6)) ∨ (23674000000+15392*13000≤9176*1478661+318*(2097152-x 4-x 5-x 6-ee)+2300*x 6+10346*j-1+8288*dt+6224*x 4+
   6640*db+2072*(4194300+x 1) +15392*(x 4+x 5+x 6)))
 | wide (need:Move48.needs52 x db dt du ix back) {B:ℚ} (bp:0≤B)
  (spent:30355500000000+120076100*x 6 ≤
   100000000*x 1+136880000*x 4+130236400*x 5+393036000*dt+165600000*ix+84298*B) (lost:318*124000+B+8288*dt≤318*(x 4+x 5+x 6+ee))
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

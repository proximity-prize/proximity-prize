import ProximityPrize.SubmissionBinaryLower.Base53

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}

-- Common consequences of failing any one of the nine intermediate estimates.

structure Primary53 (x:ℕ→ℚ) (z ee db dt du ix sl back:ℚ):Prop where
  q0:481*x 4+38852*x 5+1903*x 8+4937*x 9+14630*x 10+4363*x 12≤10813644159+53915*x 6+57871*db+100000*dt+6777*du
  q1:31*z+100*x 5+127*x 8+37*x 10≤51238100+55*x 1+395*x 6+874*db+1000*dt+79*du+12*ee
  q2:1511*x 1+7771*x 4+4805*x 5+773*x 9+1236*x 10+231*x 12≤1424774318+7194*x 6+7354*db+10000*dt+577*du
  q3:3046*z+6191*x 5+5353*x 8+9599*x 10≤5138212700+9837*x 1+39629*x 6+87400*db+100000*dt+7942*du+1186*ee
  q4:266897*x 1+1000000*x 4+554479*x 5+36163*x 8+3236*x 9+124091*x 10+49971*x 12≤166119301483+852566*x 6+852864*db+970142*dt+26974*du
  q5:5932831*x 4+4163999*x 5+155959*x 8+1307412*x 10+820220*x 11+565092*x 12+548892*x 17+142376*x 18≤1234191171912+6703118*x 6+616962*x 13+406516*x 16+8382881*db+10000000*dt+826490*du+301597*ix+38902*ee
  q6:5263*x 1+91960*x 4+57972*x 5+1077*x 8+15384*x 10+11876*x 11+3006*x 12+1422*x 15+4851*x 17+2007*x 18≤16126791202+81828*x 6+11876*x 13+83446*db+100000*dt+8242*du

structure Bounds53 (x:ℕ→ℚ) (z ee db dt du ix sl back:ℚ):Prop where
  q0:29*z+199*x 4+173*x 5+72*x 8+82*x 10≤41548156+120*x 1+175*x 6+863*db+1000*dt
  q1:2928*z+9966*x 8+5988*x 10≤4164278589+10322*x 1+17473*x 6+86271*db+100000*dt
  q2:29*z+72*x 8+82*x 10≤41508405+120*x 1+175*x 6+863*db+1000*dt
  q3:294*z+1909*x 4+1430*x 5+1005*x 8+592*x 10≤416847187+1027*x 1+1748*x 6+8630*db+10000*dt
  q4:32*z+105*x 5+25*x 8+45*x 10+42*x 12≤42111222+176*x 6+871*db+1000*dt+455*ix

structure Toll53 (x:ℕ→ℚ) (z ee db dt du ix sl back:ℚ):Prop where
  q0:66*x 10≤36689961+264*x 4+157*x 6+1000*dt
  q1:38*z+55*x 10+27*x 11+15*x 12≤48703451+344*x 4+210*x 6+27*x 13+1000*dt

structure Meters53 (x:ℕ→ℚ) (z ee db dt du ix sl back:ℚ):Prop where
  q0:73*z+17*x 10≤26406581+78*x 5+606*x 6+687*db+1000*dt
  q1:8*back+657*x 5+167*x 8+666*x 10≤435921456+263*x 4+3154*x 6+5769*db+10000*dt+514*du
  q2:85*back+9617*x 5+619*x 8+7991*x 10≤4859104490+32617*x 6+57662*db+100000*dt+5459*du
  q3:64*z+37*x 10+23*x 11≤42941500+63*x 4+652*x 6+23*x 13+676*db+1000*dt+33*du

inductive Other53 (x:ℕ→ℚ) (z ee db dt du ix sl back:ℚ):Prop where
 | bound (h:Bounds53 x z ee db dt du ix sl back)
 | toll (h:Toll53 x z ee db dt du ix sl back) (which:(5760≤x 4+dt)∨(2072*(241443+2*x 6)+159300000≤2072*(x 1+4*x 4+2*x 5)+8288*dt))
 | meter (h:Meters53 x z ee db dt du ix sl back) (need:Move48.needs52 x db dt du ix back) {j:ℚ}
   (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5)
   (which:(23620000000≤9176*1478581+320*(2097152-x 4-x 5-x 6-ee)+2300*x 6+10346*j-1+8288*dt+6224*x 4+
   6640*db+2072*(4194300+x 1))∨(23618000000+5000*13000≤9176*1478581+320*(2097152-x 4-x 5-x 6-ee)+2300*x 6+10346*j-1+8288*dt+6224*x 4+
   6640*db+2072*(4194300+x 1) +5000*(x 4+x 5+x 6))∨(23715000000+15392*13000≤9176*1478581+320*(2097152-x 4-x 5-x 6-ee)+2300*x 6+10346*j-1+8288*dt+6224*x 4+
   6640*db+2072*(4194300+x 1) +15392*(x 4+x 5+x 6)))
 | wide (need:Move48.needs52 x db dt du ix back) {B:ℚ} (bp:0≤B)
  (spent:30417500000000+120076100*x 6 ≤
   100000000*x 1+136862000*x 4+130236400*x 5+392924000*dt+165600000*ix+84298*B) (lost:320*135000+B+8288*dt≤320*(x 4+x 5+x 6+ee))

import ProximityPrize.SubmissionBinaryLower.EdgeBill70
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.Price60
set_option linter.all false
set_option Elab.async false
section ProofsEdgeDue0x70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit0 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (row0_31:107*0+87*0≤20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (pay:EdgeLine0 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,ll⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row0_31
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 have b1:=base.op1
 have b2:=base.op2
 have b3:=base.op3
 simp only[directObjective,leadingObjective,evenObjective47] at b1 b2 b3
 unfold sRow qDegree at s
 rcases div with cc|⟨c,p,bb⟩
 ·exfalso;linarith only[n3,p15,ll,p9,p11,lo,p10,gate.short63,p8,n0,row0_31,n1]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  exfalso;linarith only[s,p8,n1,p14,p9,gate.short41b,p17,ll,p11,p15,p10,row0_31,n0]
theorem edgePrice0 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (row0_31:107*db+87*(2*dt+du)≤20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (pay:EdgeLine0 x db (2*dt+du)) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,ll⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row0_31
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 have b1:=base.op1
 have b2:=base.op2
 have b3:=base.op3
 simp only[directObjective,leadingObjective,evenObjective47] at b1 b2 b3
 unfold sRow qDegree at s
 rcases div with cc|⟨c,p,bb⟩
 ·exfalso;linarith only[mv.dn,row0_31,lo,mv.un,mv.tn,p8,gate.short41b,p11,p9,n1,p10,ll,fit.high,n0,p15]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  exfalso;linarith only[fit.high,mv.tn,p11,lo,mv.dn,n0,n1,p9,p10,p8,ll,p15,gate.short41b,row0_31,mv.un]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue0x70

section ProofsEdgeDue3x70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit3 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:EdgeLine3 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,row4_83,e72row5_72345⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row4_83 e72row5_72345
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 have b1:=base.op1
 have b2:=base.op2
 have b3:=base.op3
 simp only[directObjective,leadingObjective,evenObjective47] at b1 b2 b3
 unfold sRow qDegree at s
 rcases div with cc|⟨c,p,bb⟩
 ·refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[base.tight42,hi,n3,p8,p9,p10,p11,p14,p15,e72row5_72345]
  ·linarith only[gate.short63,gate.cross15,hi,n0,n1,p8,p9,p10,p11,p13,p14,p15,row4_83]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[gate.short63,gate.cross15,hi,n0,n1,p8,p9,p10,p11,p14,p15,e72row5_72345]
  ·linarith only[gate.short63,gate.cross22,hi,n0,n1,p8,p9,p10,p11,p14,p15,e72row5_72345]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[gate.short63,gate.cross15,hi,n0,n1,p8,p9,p10,p11,p14,p15,row4_83]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,hi,ll]
  ·linarith only[gate.short63,hi,n0,n1,p8,p9,p10,p11,p14,p15,p17,row4_83,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left;linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,gate.cross15,hi,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[base.tight42,hi,n3,p8,p9,p10,p11,p14,p15,e72row5_72345]
  ·linarith only[gate.short63,hi,n0,n1,p9,p10,p11,p13,p14,p15,p16,s,c,p,row4_83]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[gate.short63,gate.cross15,hi,n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,e72row5_72345]
  ·linarith only[gate.short63,gate.cross22,hi,n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,e72row5_72345]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[gate.short63,hi,n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,row4_83]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,c,p,bb,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p9,p10,p11,p12,p13,p15,p16,c,p,bb,gate.short41b,hi,ll]
  ·linarith only[gate.short63,gate.cross15,hi,n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,bb,row4_83,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left;linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,c,p,bb,gate.short41b,gate.cross15,hi,ll]
theorem edgePrice3 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine3 x db (2*dt+du)) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,row4_83,e72row5_72345⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row4_83 e72row5_72345
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 have b1:=base.op1
 have b2:=base.op2
 have b3:=base.op3
 simp only[directObjective,leadingObjective,evenObjective47] at b1 b2 b3
 unfold sRow qDegree at s
 rcases div with cc|⟨c,p,bb⟩
 ·refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p14,p15,gate.short41b,hi,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,ll]
  ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,hi,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,hi,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   exfalso
   linarith only[mv.tn,gate.short41b,mv.dn,mv.un,mv.bn,hi,n0,n3,p9,p10,p14,p15,hn,jn1,l1,gn,hbad,mv.roof.lbs,mv.roof.lk,row4_83]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,hi,mv.tn,mv.un,mv.sn,mv.ha,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,hi,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,hi,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   exfalso
   linarith only[mv.tn,gate.short41b,mv.dn,mv.un,mv.sn,mv.ha,mv.bn,hi,n0,n3,p9,p13,p14,p15,p16,c,p,hn,jn1,l1,gn,hbad,mv.roof.ldet,mv.roof.lbs,row4_83]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue3x70

section ProofsEdgeDue4x70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit4 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:EdgeLine4 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,base7,row4_83,e72row5_72345⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll base7 row4_83 e72row5_72345
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 have b1:=base.op1
 have b2:=base.op2
 have b3:=base.op3
 simp only[directObjective,leadingObjective,evenObjective47] at b1 b2 b3
 unfold sRow qDegree at s
 rcases div with cc|⟨c,p,bb⟩
 ·refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[base.tight42,hi,n3,p8,p9,p10,p11,p14,p15,e72row5_72345]
  ·linarith only[gate.wr72,hi,n0,n1,p8,p9,p10,p11,p14,p15,e72row5_72345]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[gate.short63,gate.cross15,hi,n0,n1,p8,p9,p10,p11,p14,p15,e72row5_72345]
  ·linarith only[gate.short63,gate.cross22,hi,n0,n1,p8,p9,p10,p11,p14,p15,e72row5_72345]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,p11,n1,p14,gate.short41b,p9,hi,e72row5_72345,p8,p15,p10]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,odd,cc,gate.short41b,hi,ll]
  ·linarith only[gate.wr72,gate.cross15,hi,n0,n1,p8,p9,p10,p11,p14,p15,p17,e72row5_72345,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left;linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.short41b,gate.cross15,hi,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[base.tight42,hi,n3,p8,p9,p10,p11,p14,p15,e72row5_72345]
  ·linarith only[gate.wr72,hi,n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,e72row5_72345]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[gate.short63,hi,n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,e72row5_72345]
  ·linarith only[gate.crossFour68,n0,hi,n1,p10,p14,p9,p15,e72row5_72345,gate.short41b,p11,p8]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,hi,p8,e72row5_72345,p10,p14,p11,n1,p15,p9,gate.short41b]
  ·linarith only[n0,n1,p9,p10,p13,p15,p16,p17,odd,c,p,bb,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p12,p13,p15,p16,c,bb,gate.short41b,hi,ll]
  ·linarith only[p8,n0,bb,p13,p14,hi,p10,e72row5_72345,n1,p9,p15,p11,gate.short41b,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left;linarith only[n0,n1,p9,p10,p13,p15,p16,p17,odd,c,p,bb,gate.short41b,gate.cross15,hi,ll]
theorem edgePrice4 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine4 x db (2*dt+du)) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,base7,row4_83,e72row5_72345⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll base7 row4_83 e72row5_72345
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 have b1:=base.op1
 have b2:=base.op2
 have b3:=base.op3
 simp only[directObjective,leadingObjective,evenObjective47] at b1 b2 b3
 unfold sRow qDegree at s
 rcases div with cc|⟨c,p,bb⟩
 ·refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p8,p14,p15,gate.short41b,hi,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.ldet,ll]
  ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,hi,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,hi,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·by_contra! fail73
    obtain ⟨no0,no1,no2,no3⟩:=fail73
    linarith only[p15,mv.ha,gn,n1,n0,n3,p11,jn,hi,p14,row4_83,p9,p8,mv.bn,mv.un,hbad,l1,mv.sn,p10,no0,gate.short41b]
   ·linarith only[mv.un,mv.tn,fit.high,p10,l1,mv.bn,n0,p15,mv.sn,gate.short41b,p8,mv.dn,gn,e72row5_72345,mv.ha,p9,p11,hi,hbad,p14]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,hi,mv.tn,mv.un,mv.sn,mv.ha,ll]
  ·linarith only[n1,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,hi,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p15,p16,c,p,hi,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   exfalso
   linarith only[gate.short41b,mv.un,mv.sn,mv.ha,mv.bn,hi,n0,n3,p9,p13,p14,p15,p16,c,p,hn,jn1,l1,gn,hbad,mv.floor71,mv.roof.ldet,mv.roof.lbs,row4_83]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue4x70

section ProofsEdgeDue2x70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit2 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:EdgeLine2 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,ll,row2_42,e72row2_72046⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row2_42 e72row2_72046
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 have b1:=base.op1
 have b2:=base.op2
 have b3:=base.op3
 simp only[directObjective,leadingObjective,evenObjective47] at b1 b2 b3
 unfold sRow qDegree at s
 rcases div with cc|⟨c,p,bb⟩
 ·refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,lt_of_lt_of_le ?_ (le_add_of_nonneg_right (le_max_left _ _)),?_⟩
  ·linarith only[p15,p10,p9,gate.short41b,p8,n0,p14,lo,ll,p11,row2_42]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[p11,gate.short41b,p15,p10,p9,n0,p14,p8,row2_42,ll,lo]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p15,p16,cc,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,lo,ll]
  ·linarith only[p8,ll,n0,gate.short41b,p17,p9,p14,p15,p10,e72row2_72046,p11,lo]
  ·left;linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p15,p16,cc,gate.short41b,gate.cross15,lo,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,lt_of_lt_of_le ?_ (le_add_of_nonneg_right (le_max_left _ _)),?_⟩
  ·linarith only[row2_42,p11,p9,p10,p15,ll,p8,n0,p14,gate.short41b,lo]
  ·linarith only[p15,p13,c,row2_42,ll,p9,p16,e72row2_72046,p11,n0,p10,gate.short41b,p,lo]
  ·linarith only[p9,ll,p11,p15,p8,p14,b1,p10,n1,row2_42,n0,lo]
  ·linarith only[p15,e72row2_72046,p11,c,p9,p,p14,p13,row2_42,p16,gate.short41b,n0,p10,lo]
  ·linarith only[p9,p11,p,p14,row2_42,n0,p10,c,p16,e72row2_72046,p13,gate.short41b,p15,gate.cross15,lo]
  ·linarith only[p14,p,e72row2_72046,n0,p13,p16,row2_42,p10,gate.cross15,p15,c,p9,gate.short41b,p11,lo]
  ·linarith only[p15,n0,row2_42,gate.short41b,c,p14,p9,gate.cross15,e72row2_72046,p11,p13,p10,p16,p,lo]
  ·linarith only[row2_42,e72row2_72046,p10,p14,p13,p11,n0,p16,p,gate.short41b,p9,p15,c,lo]
  ·linarith only[e72row2_72046,bb,p10,gate.cross15,p13,row2_42,n0,gate.short41b,p11,c,p15,p16,p,p9,p14,lo]
  ·linarith only[gate.short41b,p11,p10,p,p13,p15,p9,p14,c,e72row2_72046,p16,n0,bb,row2_42,lo]
  ·linarith only[bb,gate.short41b,p11,p14,p13,c,p15,p9,p16,p,p10,n0,e72row2_72046,row2_42,lo]
  ·left;linarith only[p13,c,gate.short41b,p9,p16,p14,p11,e72row2_72046,p15,n0,p,p10,gate.cross15,bb,row2_42,lo]
theorem edgePrice2 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine2 x db (2*dt+du)) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,ll,row2_42,e72row2_72046⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row2_42 e72row2_72046
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 have b1:=base.op1
 have b2:=base.op2
 have b3:=base.op3
 simp only[directObjective,leadingObjective,evenObjective47] at b1 b2 b3
 unfold sRow qDegree at s
 rcases div with cc|⟨c,p,bb⟩
 ·refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p8,p14,p15,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.ldet,ll]
  ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,lo,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·by_contra! nope72
    obtain ⟨no0,no1,no2,no3⟩:=nope72
    linarith only[gate.short41b,mv.un,mv.sn,mv.ha,mv.floor71,lo,row2_42,n0,p9,p14,p15,jn,l1,gn,hbad,mv.roof.lbs,mv.roof.lk,e72row2_72046,no0,no1]
   ·linarith only[fit.range,mv.dn,mv.tn,mv.un,mv.bn,lo,ll,row2_42,n0,p9,p10,p14,p15,jn,mv.roof.lbs,mv.roof.lk]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[p11,n3,mv.un,p9,ll,mv.tn,n0,p10,mv.sn,p14,p15,p8,n1,mv.ha,lo,gate.short41b]
  ·linarith only[c,p13,lo,mv.un,p,e72row2_72046,p9,mv.tn,mv.dn,ll,gate.short41b,p15,p16,n3,p11,row2_42,p10]
  ·intro db0 dt0 du0 ix0;left;linarith only[e72row2_72046,n3,p11,p16,p13,ll,p,mv.un,mv.tn,mv.dn,p15,p9,row2_42,n0,mv.bn,lo,p10,c]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·exfalso;linarith only[p11,lo,e72row2_72046,mv.sn,p15,n1,hbad,mv.ha,p13,p9,hn,row2_42,gn,l1,p14,mv.bn,gate.short41b,mv.dn,n0,p16,p10,c,p,mv.un]
   ·linarith only[hbad,p11,n1,l1,gn,mv.sn,gate.short41b,hn,p,row2_42,mv.bn,c,p13,p9,mv.ha,mv.un,p10,p14,p15,n0,lo,p16,mv.dn,e72row2_72046]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue2x70

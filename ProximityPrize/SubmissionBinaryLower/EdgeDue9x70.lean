import ProximityPrize.SubmissionBinaryLower.EdgeBill70
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false

section ProofsEdgeDue9x70
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit9 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:EdgeLine9 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,ll,row8_32,row9_83,e72row9_72316,e72row9_72378⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row8_32 row9_83 e72row9_72316 e72row9_72378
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
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,lo,ll]
  ·linarith only[gate.short63,lo,n0,n1,p8,p9,p10,p11,p14,p15,e72row9_72316]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,lo,ll]
  ·linarith only[gate.short63,ll,n0,n1,p8,p9,p10,p11,p14,p15,row8_32]
  ·linarith only[gate.crossFour68,lo,row8_32,n0,p8,p9,p10,p11,p14,p15,e72row9_72316,e72row9_72378]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.short41b,lo,ll,n0,p8,p9,p10,p11,p14,p15,row8_32]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short63,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,lo,ll]
  ·linarith only[gate.wr72,lo,n0,n1,p8,p9,p10,p11,p14,p15,p17,e72row9_72316,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left;linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short63,gate.cross15,lo,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,ll]
  ·linarith only[gate.short63,gate.cross15,lo,n0,n1,p8,p9,p10,p11,p14,p15,e72row9_72316]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.crossFour68,lo,ll]
  ·linarith only[gate.short63,ll,n0,n1,p9,p10,p11,p13,p14,p15,p16,s,c,p,row8_32]
  ·linarith only[gate.crossFour68,lo,row8_32,n0,p8,p9,p10,p11,p14,p15,e72row9_72316,e72row9_72378]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.crossFour68,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.short41b,lo,ll,n0,p9,p10,p11,p13,p14,p15,p16,c,p,row8_32]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,c,p,bb,gate.short41b,lo,ll]
  ·linarith only[gate.wr72,lo,n0,n1,p8,p9,p10,p11,p13,p15,p16,p17,c,p,e72row9_72316,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left;linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,gate.cross15,lo,ll]
theorem edgePrice9 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine9 x db (2*dt+du))
 {fund:ℚ} (fee72:125*db+125*(2*dt+du)≤125*uDegree x-125*yDegree x-74*qDegree x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+3*fund) (cover72:fund≤back) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,ll,row8_32,row9_83,e72row9_72316,e72row9_72378⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row8_32 row9_83 e72row9_72316 e72row9_72378 fee72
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
   ·left;linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,jn,l1,gd,hbad,mv.un,mv.sn,mv.ht,mv.ha,lo,e72row9_72378,fee72,cover72]
   ·linarith only[p8,p14,p15,gate.short41b,lo,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,bound,hn,jn1,ln,l1,gn,hbad,mv.roof.ldet,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·left;linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,gate.crossFour68,c,p,jn,l1,gn,hbad,mv.un,mv.sn,mv.ht,mv.ha,lo,e72row9_72378,fee72,cover72]
   ·linarith only[fit.range,mv.dn,mv.tn,mv.un,mv.bn,ll,n0,n3,p9,p10,p13,p14,p15,p16,c,p,jn,mv.roof.ldet,mv.roof.lbs,row8_32]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue9x70

section ProofsEdgeDue12x70
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit12 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:EdgeLine12 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,row12_29,row12_83,e72row13_72043⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row12_29 row12_83 e72row13_72043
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
  ·linarith only[base.tight42,lo,n3,p8,p9,p10,p11,p14,p15,row12_29]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.short63,gate.cross15,lo,ll,n0,p8,p9,p10,p11,p14,p15,row12_29]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.short63,gate.cross15,lo,ll,n0,p8,p9,p10,p11,p14,p15,row12_29]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,lo,ll]
  ·left;linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,gate.cross15,lo,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,lt_of_lt_of_le ?_ (le_add_of_nonneg_right (le_max_left _ _)),?_⟩
  ·linarith only[base.tight42,lo,n3,p8,p9,p10,p11,p14,p15,row12_29]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.short63,gate.cross15,lo,ll,n0,p8,p9,p10,p11,p14,p15,row12_29]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.short63,lo,ll,n0,p8,p9,p10,p11,p14,p15,row12_29]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p12,p13,p15,p16,c,p,gate.short41b,lo,ll]
  ·left;linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,gate.cross15,lo,ll]
theorem edgePrice12 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine12 x db (2*dt+du))
 {fund:ℚ} (fee72:25*db+25*(2*dt+du)≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(yDegree x/8-127)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund) (cover72:fund≤back) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,row12_29,row12_83,e72row13_72043⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row12_29 row12_83 e72row13_72043 fee72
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
   ·left;linarith only[n1,p8,p10,p11,p14,p15,gate.crossFour68,jn,ln,l1,gd,hbad,mv.un,mv.sn,mv.ht,mv.ha,mv.roof.low,lo,row12_83,e72row13_72043,fee72,cover72]
   ·linarith only[gate.short41b,mv.dn,mv.tn,mv.un,mv.bn,lo,row12_29,n0,p9,p10,p14,p15,l1,gn,hbad,mv.roof.lbs,mv.roof.lk,e72row13_72043]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·left;linarith only[n0,n1,p11,p13,p14,p15,p16,gate.crossFour68,c,p,jn,l1,gd,hbad,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.roof.low,lo,row12_83,e72row13_72043,fee72,cover72]
   ·linarith only[gate.short41b,mv.dn,mv.tn,mv.un,mv.bn,lo,row12_29,n0,p9,p10,p14,p15,l1,gn,hbad,mv.roof.lbs,mv.roof.lk,e72row13_72043]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue12x70

section ProofsEdgeDue8x70
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit8 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:EdgeLine8 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,row8_29,row8_32,e72row9_72316,e72row9_72378⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row8_29 row8_32 e72row9_72316 e72row9_72378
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
  ·linarith only[gate.short41b,hi,n0,n3,p8,p9,p10,p11,p14,p15,row8_32]
  ·linarith only[gate.short63,hi,n0,n1,p8,p9,p10,p11,p14,p15,row8_32]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[base.tight42,hi,n3,p8,p9,p10,p11,p14,p15,row8_32]
  ·linarith only[gate.cross3,row8_32,n0,n1,p8,p9,p10,p11,p14,p15,e72row9_72316,e72row9_72378]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.short41b,hi,n0,n3,p8,p9,p10,p11,p14,p15,row8_32]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,odd,cc,gate.short63,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.short41b,hi,ll]
  ·linarith only[gate.short41b,hi,n0,n1,p8,p9,p10,p11,p14,p15,p17,row8_32,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left;linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,odd,cc,gate.short63,gate.cross15,hi,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[gate.short41b,hi,n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,row8_32]
  ·linarith only[gate.short63,gate.cross15,hi,n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,row8_32]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[base.tight42,hi,n3,p8,p9,p10,p11,p14,p15,row8_32]
  ·linarith only[gate.cross3,row8_32,n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,e72row9_72316,e72row9_72378]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.short41b,hi,n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,row8_32]
  ·linarith only[n0,n1,p8,p9,p10,p13,p15,p17,odd,bb,gate.short63,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p9,p10,p12,p13,p15,p16,p17,odd,c,bb,gate.short41b,hi,ll]
  ·linarith only[gate.short41b,hi,n0,n1,p8,p9,p10,p11,p13,p15,p16,p17,c,p,row8_32,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left;linarith only[n0,n1,p8,p9,p10,p13,p15,p17,odd,bb,gate.short63,gate.cross15,hi,ll]
theorem edgePrice8 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine8 x db (2*dt+du))
 {fund:ℚ} (fee72:25*db+25*(2*dt+du)≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*yDegree x)/5)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund) (cover72:fund≤back) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,row8_29,row8_32,e72row9_72316,e72row9_72378⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row8_29 row8_32 e72row9_72316 e72row9_72378 fee72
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
   ·left;linarith only[n0,n1,p10,p14,p15,gate.crossFour68,jn,l1,gd,hbad,mv.un,mv.sn,mv.ht,mv.ha,mv.hm,mv.roof.low,lo,row8_29,row8_32,fee72,cover72]
   ·linarith only[n3,p14,p15,gate.short41b,lo,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,bound,hn,ln,l1,gn,hbad,mv.roof.lk,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p8,p10,p13,p15,p16,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,mv.roof.ldet,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,lo,mv.dn,mv.tn,mv.un,mv.sn,mv.hm,mv.roof.low,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p15,p16,c,p,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·left;linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,gate.crossFour68,c,p,jn,l1,gd,hbad,mv.un,mv.sn,mv.ht,mv.ha,lo,row8_29,row8_32,fee72,cover72]
   ·linarith only[n3,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,lo,mv.un,mv.sn,mv.ha,mv.bn,bound,hn,ln,l1,gn,hbad,mv.roof.lk,ll]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue8x70

section ProofsEdgeDue6x70
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit6 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:EdgeLine6 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,base7,row4_83,row6_11683,e72row5_72345⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll base7 row4_83 row6_11683 e72row5_72345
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
  ·linarith only[gate.short63,gate.cross15,lo,n0,n1,p8,p9,p10,p11,p13,p14,p15,base7]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[gate.short63,lo,base7,n0,n1,p8,p9,p10,p11,p14,p15]
  ·linarith only[gate.short63,gate.cross22,lo,base7,n0,n1,p8,p9,p10,p11,p14,p15]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[gate.short63,lo,n0,n1,p8,p9,p10,p11,p14,p15,base7]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,hi,ll]
  ·linarith only[gate.short63,lo,n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,p17,base7,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left;linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,gate.cross15,hi,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,lt_of_lt_of_le ?_ (le_add_of_nonneg_right (le_max_left _ _)),?_⟩
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,hi,ll]
  ·linarith only[base.hz,gate.wr72,lo,base7,n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,hi,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[gate.short63,lo,n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,base7]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,c,p,bb,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p9,p10,p11,p12,p13,p15,p16,c,p,bb,gate.short41b,hi,ll]
  ·linarith only[gate.wr72,gate.cross15,base7,n0,n1,p8,p9,p10,p11,p13,p15,p16,p17,c,p,e72row5_72345]
  ·left;linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,c,p,bb,gate.short41b,gate.cross15,hi,ll]
theorem edgePrice6 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine6 x db (2*dt+du))
 {fund:ℚ} (fee72:25*db+25*(2*dt+du)≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*yDegree x)/255)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund) (cover72:fund≤back) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,base7,row4_83,row6_11683,e72row5_72345⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll base7 row4_83 row6_11683 e72row5_72345 fee72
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
   ·right;left;linarith only[n0,n1,p8,p9,p14,p15,gate.crossFour68,jn,l1,gd,hbad,mv.un,mv.sn,mv.ht,mv.hb,mv.roof.low,mv.roof.ldet,row4_83,row6_11683,e72row5_72345,fee72,cover72]
   ·linarith only[fit.range,mv.dn,mv.tn,mv.un,mv.bn,lo,n0,n3,p9,p14,p15,jn,l1,gn,hbad,mv.roof.lbs,mv.roof.lk,base7]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,hi,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,hi,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,hi,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·left;linarith only[n0,n1,p9,p13,p14,p15,p16,gate.crossFour68,c,p,jn,l1,gn,hbad,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.roof.ldet,row4_83,row6_11683,e72row5_72345,fee72,cover72]
   ·linarith only[fit.area,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,base7,n0,p9,p13,p14,p15,p16,c,p,jn,mv.roof.ldet,mv.roof.lbs,e72row5_72345]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue6x70

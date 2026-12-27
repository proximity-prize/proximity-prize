import ProximityPrize.SubmissionBinaryLower.EdgeBill70
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.Price60
set_option linter.all false
set_option Elab.async false
section ProofsEdgeDue9x70
set_option linter.all false
set_option Elab.async false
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
  ·linarith only[ll,e72row9_72316,p8,gate.short41b,row8_32,p10,p9,n0,p15,p14,p11]
  ·linarith only[gate.crossFour68,lo,row8_32,n0,p8,p9,p10,p11,p14,p15,e72row9_72316,e72row9_72378]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[p11,p15,e72row9_72316,n0,p8,p14,p9,p10,gate.short41b,e72row9_72378,lo]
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
  ·linarith only[p10,e72row9_72378,c,n0,p,p9,p11,ll,p16,p13,p15,row8_32,gate.short41b,p14]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,c,p,bb,gate.short41b,lo,ll]
  ·linarith only[gate.wr72,lo,n0,n1,p8,p9,p10,p11,p13,p15,p16,p17,c,p,e72row9_72316,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left;linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,gate.cross15,lo,ll]
theorem edgePrice9 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (row9_94:519*db+519*(2*dt+du)≤519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*back)
 (pay:EdgeLine9 x db (2*dt+du))
 {fund:ℚ} (fee72:125*db+125*(2*dt+du)≤125*uDegree x-125*yDegree x-74*qDegree x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+3*fund) (cover72:fund≤back) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,ll,row8_32,row9_83,e72row9_72316,e72row9_72378⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row8_32 row9_83 e72row9_72316 e72row9_72378 fee72 row9_94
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
   ·by_contra! fail73
    obtain ⟨no0,no1,no2,no3⟩:=fail73
    linarith only[jn,n0,row9_94,p14,mv.ha,hbad,no0,mv.un,ll,p8,p9,n1,mv.tn,p10,gate.short41b,n3,p15,gd,p11,mv.sn,lo]
   ·linarith only[gate.short41b,p9,p11,mv.ha,p10,row8_32,e72row9_72378,cover72,n0,jn,p8,n1,mv.tn,p14,mv.dn,p15,mv.sn,fee72,mv.un]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·by_contra! fail73
    obtain ⟨no0,no1,no2,no3⟩:=fail73
    linarith only[no0,mv.sn,mv.ha,c,n1,e72row9_72378,p16,hbad,jn,l1,mv.dn,p11,p,p15,p13,p10,mv.un,n0,n3,lo,gate.short41b,p9,row9_94,p14]
   ·linarith only[fit.range,mv.dn,mv.tn,mv.un,mv.bn,ll,n0,n3,p9,p10,p13,p14,p15,p16,c,p,jn,mv.roof.ldet,mv.roof.lbs,row8_32]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue9x70

section ProofsEdgeDue12x70
set_option linter.all false
set_option Elab.async false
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
  ·linarith only[n0,p8,p10,p9,n1,p11,p15,p14,gate.short41b,p17,e72row13_72043,lo]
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
 (row12_94:45*db+45*(2*dt+du)≤45*uDegree x-45*yDegree x-27*qDegree x+55*(x 4+x 5)-55*x 6+18*(-128)+55*((x 15-2*x 19)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+1*back)
 (pay:EdgeLine12 x db (2*dt+du))
 {fund:ℚ} (fee72:25*db+25*(2*dt+du)≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(yDegree x/8-127)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund) (cover72:fund≤back) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,row12_29,row12_83,e72row13_72043⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row12_29 row12_83 e72row13_72043 fee72 row12_94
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
   ·by_contra! fail73
    obtain ⟨no0,no1,no2,no3⟩:=fail73
    linarith only[p9,hbad,row12_94,p15,mv.tn,n1,gd,no0,n3,n0,row12_83,p8,mv.sn,mv.un,p10,gate.short41b,p14,p11,lo,mv.ha,jn]
   ·linarith only[gate.short41b,mv.dn,mv.tn,mv.un,mv.bn,lo,row12_29,n0,p9,p10,p14,p15,l1,gn,hbad,mv.roof.lbs,mv.roof.lk,e72row13_72043]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·by_contra! fail73
    obtain ⟨no0,no1,no2,no3⟩:=fail73
    linarith only[n3,mv.un,p15,p9,c,n0,p14,p10,jn,gate.short41b,gd,p11,mv.sn,no0,p,p13,p16,mv.tn,n1,mv.ha,row12_83,hbad,lo,row12_94]
   ·linarith only[gate.short41b,mv.dn,mv.tn,mv.un,mv.bn,lo,row12_29,n0,p9,p10,p14,p15,l1,gn,hbad,mv.roof.lbs,mv.roof.lk,e72row13_72043]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue12x70

section ProofsEdgeDue8x70
set_option linter.all false
set_option Elab.async false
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
 (row8_94:55*db+55*(2*dt+du)≤55*uDegree x-55*yDegree x-33*qDegree x+55*(x 4+x 5)-55*x 6+22*(-32)+55*((400+2*(x 15-2*x 19))/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*back)
 (row9_94:519*db+519*(2*dt+du)≤519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*back)
 (pay:EdgeLine8 x db (2*dt+du))
 {fund:ℚ} (fee72:25*db+25*(2*dt+du)≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*yDegree x)/5)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund) (cover72:fund≤back) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,row8_29,row8_32,e72row9_72316,e72row9_72378⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row8_29 row8_32 e72row9_72316 e72row9_72378 fee72 row8_94 row9_94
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
   ·by_contra! fail73
    obtain ⟨no0,no1,no2,no3⟩:=fail73
    linarith only[p9,no1,cover72,p14,p15,mv.dn,row8_32,gd,row9_94,gate.crossFour68,l1,p11,mv.sn,mv.un,row8_94,fee72,jn,mv.ht,p10,mv.ha,n0,p8,hbad]
   ·linarith only[mv.sn,n3,n0,fee72,hi,jn,mv.tn,p8,p9,mv.un,mv.ha,p11,p14,p15,mv.dn,p10,row8_32,gate.short41b,cover72]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p8,p10,p13,p15,p16,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,mv.roof.ldet,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,lo,mv.dn,mv.tn,mv.un,mv.sn,mv.hm,mv.roof.low,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p15,p16,c,p,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·by_contra! fail73
    obtain ⟨no0,no1,no2,no3⟩:=fail73
    linarith only[row8_94,fee72,gate.crossFour68,mv.ha,no1,row8_32,hbad,p15,mv.dn,row8_29,n0,mv.un,mv.ht,cover72,c,n1,mv.sn,jn,p11,p13,p9,p,p16,p10,p14,l1]
   ·linarith only[ll,gate.short41b,mv.bn,hi,n0,p15,p9,p16,gn,mv.tn,c,l1,n3,hbad,p13,row8_32,mv.ha,mv.dn,p10,p11,p,mv.sn,mv.un]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue8x70

section ProofsEdgeDue6x70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit6 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (row6_40:22*0+19*0≤3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((13056+128*(x 15-2*x 19))/255)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (pay:EdgeLine6 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,base7,row4_83,row6_11683,e72row5_72345⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll base7 row4_83 row6_11683 e72row5_72345 row6_40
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
  ·linarith only[gate.short41b,row6_40,n1,p10,p8,lo,p9,p15,p14,p11,p17,n0,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left;linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,gate.cross15,hi,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,lt_of_lt_of_le ?_ (le_add_of_nonneg_right (le_max_left _ _)),?_⟩
  ·linarith only[p16,hi,p9,p14,p11,p,e72row5_72345,p10,gate.short41b,c,p13,p15,n3,n0]
  ·linarith only[base.hz,gate.wr72,lo,base7,n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[p9,c,p11,gate.short41b,p13,p14,n0,p10,p15,p16,n1,base7,lo,p]
  ·linarith only[c,p16,p,p14,n0,p13,p11,gate.crossFour68,base7,p15,p9,n1,gate.short41b,p10,lo]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[gate.short63,lo,n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,base7]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,c,p,bb,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p9,p10,p11,p12,p13,p15,p16,c,p,bb,gate.short41b,hi,ll]
  ·linarith only[p10,p15,p,row6_40,gate.wr72,p11,n0,lo,p16,p8,base7,bb,c,p9,p13]
  ·left;linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,c,p,bb,gate.short41b,gate.cross15,hi,ll]
theorem edgePrice6 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (row6_94:45*db+45*(2*dt+du)≤45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*((13056+128*(x 15-2*x 19))/255)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*back)
 (pay:EdgeLine6 x db (2*dt+du))
 {fund:ℚ} (fee72:25*db+25*(2*dt+du)≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*yDegree x)/255)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund) (cover72:fund≤back) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,base7,row4_83,row6_11683,e72row5_72345⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll base7 row4_83 row6_11683 e72row5_72345 fee72 row6_94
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
    linarith only[n0,mv.ha,p10,p8,no1,row6_94,mv.sn,gate.short41b,mv.un,hi,hbad,n3,p14,p11,p9,l1,p15,jn,row6_11683,mv.dn,row4_83]
   ·linarith only[fit.range,mv.dn,mv.tn,mv.un,mv.bn,lo,n0,n3,p9,p14,p15,jn,l1,gn,hbad,mv.roof.lbs,mv.roof.lk,base7]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,hi,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,hi,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,hi,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·by_contra! fail73
    obtain ⟨no0,no1,no2,no3⟩:=fail73
    linarith only[p9,mv.un,p13,jn,no1,mv.tn,hbad,mv.roof.ldet,mv.sn,ll,mv.dn,mv.hb,c,p15,n0,p16,mv.ht,l1,row6_94,b1,mv.ha,n3,hi,p14,p]
   ·linarith only[fit.area,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,base7,n0,p9,p13,p14,p15,p16,c,p,jn,mv.roof.ldet,mv.roof.lbs,e72row5_72345]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue6x70

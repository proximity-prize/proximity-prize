import ProximityPrize.SubmissionBinaryLower.EdgeBill70
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false
set_option linter.all false

section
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
end

section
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
end

section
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
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit13 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:EdgeLine13 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,ll,row12_29,e72row13_72043⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row12_29 e72row13_72043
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
  ·linarith only[base.tight42,lo,n0,n1,p8,p9,p10,p11,p14,p15,e72row13_72043]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[base.tight42,lo,n0,n1,p8,p9,p10,p11,p14,p15,e72row13_72043]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.short63,lo,ll,n0,p8,p9,p10,p11,p14,p15,row12_29]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,odd,cc,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,lo,ll]
  ·linarith only[gate.wr72,lo,n0,n1,p8,p9,p10,p11,p14,p15,p17,e72row13_72043]
  ·left;linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,odd,cc,gate.short41b,gate.cross15,lo,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,lt_of_lt_of_le ?_ (le_add_of_nonneg_right (le_max_left _ _)),?_⟩
  ·linarith only[base.tight42,lo,row12_29,n3,p8,p9,p10,p11,p14,p15]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[base.tight42,lo,n0,n1,p8,p9,p10,p11,p14,p15,e72row13_72043]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.short63,lo,ll,n0,p8,p9,p10,p11,p13,p15,p16,c,p,row12_29]
  ·linarith only[n0,n1,p9,p10,p11,p12,p13,p15,p16,odd,c,bb,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,c,p,bb,gate.short41b,lo,ll]
  ·linarith only[gate.wr72,gate.cross15,lo,n0,n1,p8,p9,p10,p11,p14,p15,p17,e72row13_72043]
  ·left;linarith only[n0,n1,p9,p10,p11,p12,p13,p15,p16,odd,c,bb,gate.short41b,gate.cross15,lo,ll]
theorem edgePrice13 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine13 x db (2*dt+du))
 {fund:ℚ} (fee72:62*db+62*(2*dt+du)≤62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund) (cover72:fund≤back) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,ll,row12_29,e72row13_72043⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row12_29 e72row13_72043 fee72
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
   ·left;linarith only[n0,n1,n3,p8,p10,p14,p15,gate.crossFour68,jn,l1,gn,hbad,mv.un,mv.sn,mv.ht,mv.ha,mv.roof.low,mv.roof.ldet,lo,e72row13_72043,fee72,cover72]
   ·linarith only[n3,p14,p15,gate.short41b,lo,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,bound,hn,ln,l1,gn,hbad,mv.roof.lk,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p8,p10,p11,p13,p15,p16,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,lo,mv.dn,mv.tn,mv.un,mv.sn,mv.hm,mv.roof.low,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p15,p16,c,p,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·left;linarith only[n0,n1,n3,p9,p13,p14,p15,p16,gate.crossFour68,c,p,jn,l1,gn,hbad,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.roof.ldet,lo,e72row13_72043,fee72,cover72]
   ·linarith only[n3,p13,p15,p16,c,p,gate.short41b,lo,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,bound,hn,ln,l1,gn,hbad,mv.roof.ldet,mv.roof.lk,ll]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit1 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:EdgeLine1 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,row1_83,row2_42,e72row1_72315,e72row2_72046⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row1_83 row2_42 e72row1_72315 e72row2_72046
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
  ·linarith only[gate.short41b,ll,row2_42,n0,p8,p9,p10,p11,p14,p15,e72row1_72315]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,hi,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,hi,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[gate.wr72,ll,n0,p8,p9,p10,p11,p14,p15,e72row1_72315,e72row2_72046]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,p17,cc,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,hi,ll]
  ·linarith only[gate.wr72,ll,n0,p8,p9,p10,p11,p14,p15,p17,e72row1_72315,e72row2_72046]
  ·left;linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,p17,cc,gate.short41b,gate.cross15,hi,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,lt_of_lt_of_le ?_ (le_add_of_nonneg_right (le_max_left _ _)),?_⟩
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.wr72,ll,n0,p8,p9,p10,p11,p13,p14,p15,p16,s,c,p,e72row1_72315]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,gate.cross15,ll]
  ·linarith only[base.tight42,hi,ll,row2_42,p9,p10,p11,p13,p15,p16,p17,c,p,bb]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p15,p16,c,p,gate.short41b,ll]
  ·left;linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,gate.cross15,ll]
theorem edgePrice1 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine1 x db (2*dt+du)) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,row1_83,row2_42,e72row1_72315,e72row2_72046⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row1_83 row2_42 e72row1_72315 e72row2_72046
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
   ·by_contra! nope72
    obtain ⟨no0,no1,no2,no3⟩:=nope72
    linarith only[gate.wr72,mv.un,mv.sn,mv.ha,mv.floor71,lo,n0,p9,p14,p15,jn,l1,gn,hbad,mv.roof.lbs,mv.roof.lk,e72row1_72315,e72row2_72046,no0,no1]
   ·linarith only[fit.range,mv.dn,mv.tn,mv.un,mv.bn,ll,n0,n3,p9,p10,p14,p15,jn,mv.roof.lbs,mv.roof.lk,row2_42]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.ldet,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·by_contra! nope72
    obtain ⟨no0,no1,no2,no3⟩:=nope72
    linarith only[gate.wr72,mv.un,mv.sn,mv.ha,mv.floor71,lo,n0,p9,p14,p15,jn,l1,gn,hbad,mv.roof.lbs,mv.roof.lk,e72row1_72315,e72row2_72046,no0,no1]
   ·linarith only[fit.range,mv.dn,mv.tn,mv.un,mv.bn,ll,n0,n3,p9,p10,p13,p14,p15,p16,c,p,jn,mv.roof.ldet,mv.roof.lbs,mv.roof.lk]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit10 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:EdgeLine10 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,row10_30,row10_83⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row10_30 row10_83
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
  ·linarith only[n0,n3,p8,p9,p10,p11,p15,odd,gate.short41b,lo,ll]
  ·linarith only[base.tight42,gate.short63,hi,n0,p8,p9,p10,p11,p14,p15,row10_30]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.crossFour68,lo,ll]
  ·linarith only[gate.short41b,lo,ll,row10_30,n0,p8,p9,p10,p11,p14,p15]
  ·linarith only[n0,n1,p8,p9,p10,p11,p15,odd,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.crossFour68,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p15,odd,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.short41b,lo,ll,row10_30,n0,p8,p9,p10,p11,p14,p15]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,odd,cc,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.short41b,hi,ll]
  ·linarith only[gate.short63,hi,n0,n1,p8,p9,p10,p11,p14,p15,p17,row10_30,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left;linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,odd,cc,gate.short41b,gate.cross15,lo,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[n0,n3,p8,p9,p10,p11,p15,odd,gate.short41b,lo,ll]
  ·linarith only[base.tight42,gate.short63,hi,n0,p8,p9,p10,p11,p14,p15,row10_30]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.crossFour68,lo,ll]
  ·linarith only[gate.short41b,lo,ll,row10_30,n0,p8,p9,p10,p11,p14,p15]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,odd,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,odd,c,p,gate.crossFour68,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,odd,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.short41b,gate.cross15,lo,ll,row10_30,n0,p8,p9,p10,p11,p13,p15,p16,s,c,p]
  ·linarith only[n0,n1,p9,p10,p13,p15,p16,p17,odd,c,p,bb,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,odd,bb,gate.short41b,hi,ll]
  ·linarith only[gate.short63,hi,n0,n1,p8,p9,p10,p11,p14,p15,p17,row10_30,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left;linarith only[n0,n1,p9,p10,p13,p15,p16,p17,odd,c,p,bb,gate.short41b,gate.cross15,lo,ll]
theorem edgePrice10 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine10 x db (2*dt+du))
 {fund:ℚ} (fee72:25*db+25*(2*dt+du)≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-64)+21*(yDegree x/3)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund) (cover72:fund≤back) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,row10_30,row10_83⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row10_30 row10_83 fee72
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
  ·linarith only[n0,n1,n3,p15,odd,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,ll]
  ·linarith only[n1,n3,p8,p9,p10,p11,p15,odd,gate.short41b,lo,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·left;linarith only[n0,n1,p8,p9,p14,p15,gate.cross15,jn,l1,gd,hbad,mv.un,mv.sn,mv.ht,mv.hb,mv.roof.low,mv.roof.ldet,lo,row10_30,row10_83,fee72,cover72]
   ·linarith only[p9,p10,p15,odd,gate.short41b,lo,mv.un,mv.sn,mv.ha,mv.bn,bound,hn,jn1,ln,l1,gn,hbad,mv.roof.lk,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p10,p15,odd,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.hm,mv.roof.low,ll]
  ·linarith only[n1,n3,p8,p9,p10,p11,p15,odd,gate.short41b,lo,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·left;linarith only[n0,n1,p9,p10,p13,p14,p15,p16,gate.cross15,c,p,jn,l1,gd,hbad,mv.un,mv.sn,mv.ht,mv.ha,mv.roof.ldet,lo,row10_30,row10_83,fee72,cover72]
   ·linarith only[p15,odd,gate.short41b,lo,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,bound,hn,jn1,ln,l1,gn,hbad,mv.roof.lk,ll]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit15 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:EdgeLine15 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,ll,row15_29,e72row15_72275,e72row15_75231⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row15_29 e72row15_72275 e72row15_75231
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
  ·linarith only[base.tight42,lo,n3,p8,p9,p10,p11,p14,p15,row15_29]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.short63,gate.cross15,lo,ll,n0,p8,p9,p10,p11,p14,p15,row15_29]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.short63,gate.cross15,lo,ll,n0,p8,p9,p10,p11,p14,p15,row15_29]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,lo,ll]
  ·linarith only[gate.wr72,lo,n0,n1,p8,p9,p10,p11,p14,p15,p17,e72row15_75231]
  ·left;linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,gate.cross15,lo,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,lt_of_lt_of_le ?_ (le_add_of_nonneg_right (le_max_left _ _)),?_⟩
  ·linarith only[base.tight42,lo,n3,p8,p9,p10,p11,p14,p15,row15_29]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.short63,gate.cross15,lo,ll,n0,p8,p9,p10,p11,p13,p15,p16,c,p,row15_29]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.short63,lo,ll,n0,p9,p10,p11,p13,p14,p15,p16,c,p,row15_29]
  ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,c,p,bb,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,c,p,bb,gate.short41b,lo,ll]
  ·linarith only[gate.wr72,lo,n0,n1,p8,p9,p10,p11,p14,p15,p17,e72row15_75231]
  ·left;linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,c,p,bb,gate.short41b,gate.cross15,lo,ll]
theorem edgePrice15 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine15 x db (2*dt+du)) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,ll,row15_29,e72row15_72275,e72row15_75231⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row15_29 e72row15_72275 e72row15_75231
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
   ·right;left;linarith only[mv.tn,gate.cross15,gate.crossFour68,mv.dn,mv.un,mv.sn,mv.ht,mv.ha,mv.floor71,lo,p10,p14,p15,jn,ln,l1,gd,hbad,mv.roof.low,mv.roof.lk,e72row15_72275]
   ·linarith only[fit.range,mv.dn,mv.tn,mv.un,mv.bn,lo,row15_29,n0,p9,p10,p14,p15,jn,mv.roof.lbs,mv.roof.lk,e72row15_75231]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p8,p11,p13,p15,p16,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,ll]
  ·linarith only[n1,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,lo,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,c,p,lo,mv.dn,mv.tn,mv.un,mv.sn,mv.hm,mv.bn,mv.roof.low,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·left;linarith only[gate.crossFour68,mv.un,mv.sn,mv.ht,mv.ha,mv.floor71,lo,n0,n3,p9,p11,p13,p14,p15,p16,c,p,jn,jn1,l1,gn,hbad,mv.roof.lbs,e72row15_72275]
   ·linarith only[fit.range,mv.dn,mv.tn,mv.un,mv.bn,lo,row15_29,n0,p9,p10,p14,p15,jn,mv.roof.lbs,mv.roof.lk,e72row15_75231]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit14 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:EdgeLine14 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,row14_83⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row14_83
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
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,lo,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,lo,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,lo,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,lo,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,odd,cc,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,odd,cc,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,lo,ll]
  ·left;linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,odd,cc,gate.short41b,gate.cross15,lo,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,lt_of_lt_of_le ?_ (le_add_of_nonneg_right (le_max_left _ _)),?_⟩
  ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,odd,c,p,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,lo,ll]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,odd,c,p,gate.crossFour68,lo,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,odd,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,odd,c,p,gate.crossFour68,lo,ll]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,odd,c,p,gate.crossFour68,lo,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,odd,c,p,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p9,p10,p13,p15,p16,p17,odd,c,p,bb,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n1,n3,p12,p13,p16,p17,odd,c,bb,base.hz,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,odd,c,p,gate.short41b,lo,ll]
  ·left;linarith only[n0,n1,p9,p10,p13,p15,p16,p17,odd,c,p,bb,gate.short41b,gate.cross15,lo,ll]
theorem edgePrice14 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine14 x db (2*dt+du))
 {fund:ℚ} (fee72:25*db+25*(2*dt+du)≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund) (cover72:fund≤back) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,row14_83⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row14_83 fee72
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
   ·left;linarith only[n0,n1,p8,p9,p14,p15,gate.crossFour68,jn,l1,gd,hbad,mv.un,mv.sn,mv.ht,mv.hb,mv.roof.low,mv.roof.ldet,lo,ll,row14_83,fee72,cover72]
   ·linarith only[n1,p8,p9,p10,p14,p15,gate.short41b,lo,mv.un,mv.sn,mv.ha,mv.bn,hn,jn1,ln,l1,gn,hbad,mv.roof.ldet,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p10,p13,p15,p16,odd,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,mv.roof.ldet,ll]
  ·linarith only[n1,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,lo,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,odd,c,p,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·left;linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,gate.crossFour68,c,p,jn,l1,gd,hbad,mv.un,mv.sn,mv.ht,mv.ha,lo,ll,row14_83,fee72,cover72]
   ·linarith only[n1,p13,p15,p16,odd,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,jn1,ln,l1,gn,hbad,mv.roof.ldet,ll]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit11 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:EdgeLine11 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,ll,row11_83⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row11_83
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
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,lo,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,lo,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,lo,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,lo,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,odd,cc,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,odd,cc,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,lo,ll]
  ·left;linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,odd,cc,gate.short41b,gate.cross15,lo,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,lt_of_lt_of_le ?_ (le_add_of_nonneg_right (le_max_left _ _)),?_⟩
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,ll]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.crossFour68,lo,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.crossFour68,lo,ll]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.crossFour68,lo,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,c,p,bb,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p12,p15,p16,p17,c,p,bb,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,odd,c,p,bb,gate.short41b,lo,ll]
  ·left;linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,c,p,bb,gate.short41b,gate.cross15,lo,ll]
theorem edgePrice11 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine11 x db (2*dt+du))
 {fund:ℚ} (fee72:62*db+62*(2*dt+du)≤62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund) (cover72:fund≤back) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,ll,row11_83⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row11_83 fee72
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
   ·left;linarith only[n0,n1,n3,p8,p14,p15,gate.crossFour68,jn,l1,gd,hbad,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.roof.low,mv.roof.ldet,lo,row11_83,fee72,cover72]
   ·linarith only[n3,p8,p14,p15,gate.short41b,lo,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,bound,hn,ln,l1,gn,hbad,mv.roof.ldet,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·left;linarith only[n0,n1,n3,p13,p14,p15,p16,gate.crossFour68,c,p,jn,l1,gn,hbad,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.roof.low,mv.roof.ldet,lo,row11_83,fee72,cover72]
   ·linarith only[n3,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,bound,hn,ln,l1,gn,hbad,ll]
end ProximityPrize.SubmissionBinaryLower.T60
end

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

import ProximityPrize.SubmissionBinaryLower.EdgeBill70
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.Price60
set_option linter.all false
set_option Elab.async false
section ProofsEdgeDue11x70
set_option linter.all false
set_option Elab.async false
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
 (row11_94:1970*db+1970*(2*dt+du)≤1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*back)
 (pay:EdgeLine11 x db (2*dt+du))
 {fund:ℚ} (fee72:62*db+62*(2*dt+du)≤62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund) (cover72:fund≤back) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,ll,row11_83⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row11_83 fee72 row11_94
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
    linarith only[row11_83,lo,p9,p14,mv.un,no0,mv.sn,n3,gate.short41b,n0,l1,p15,mv.hb,mv.roof.lk,row11_94,jn,hbad,mv.ha,n1,mv.dn]
   ·linarith only[n3,p8,p14,p15,gate.short41b,lo,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,bound,hn,ln,l1,gn,hbad,mv.roof.ldet,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·by_contra! fail73
    obtain ⟨no0,no1,no2,no3⟩:=fail73
    linarith only[p15,row11_83,hbad,l1,p16,jn,n1,p9,mv.sn,mv.un,lo,p,gate.short41b,n0,p10,mv.dn,mv.ha,c,no0,p13,row11_94,n3,p11,p14]
   ·linarith only[n3,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,bound,hn,ln,l1,gn,hbad,ll]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue11x70

section ProofsEdgeDue14x70
set_option linter.all false
set_option Elab.async false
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
   ·by_contra! fail73
    obtain ⟨no0,no1,no2,no3⟩:=fail73
    linarith only[gd,no1,l1,p8,n0,lo,mv.ha,ll,p11,gate.short41b,p15,row14_83,p9,mv.un,hbad,cover72,p10,jn,n3,p14,mv.sn,fee72]
   ·linarith only[n1,p8,p9,p10,p14,p15,gate.short41b,lo,mv.un,mv.sn,mv.ha,mv.bn,hn,jn1,ln,l1,gn,hbad,mv.roof.ldet,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p10,p13,p15,p16,odd,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,mv.roof.ldet,ll]
  ·linarith only[n1,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,lo,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,odd,c,p,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·by_contra! fail73
    obtain ⟨no0,no1,no2,no3⟩:=fail73
    linarith only[p13,c,l1,no1,lo,p15,gate.crossFour68,n3,ll,p14,row14_83,p10,mv.un,jn,mv.ha,fee72,p16,p11,mv.sn,cover72,mv.ht,bound,p9,n0,p,hbad]
   ·linarith only[n1,p13,p15,p16,odd,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,jn1,ln,l1,gn,hbad,mv.roof.ldet,ll]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue14x70

section ProofsEdgeDue15x70
set_option linter.all false
set_option Elab.async false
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
  ·linarith only[lo,e72row15_75231,n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[p11,p10,p15,e72row15_75231,p8,p9,n0,p14,row15_29,gate.short41b,lo]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,p15,row15_29,e72row15_75231,p14,p8,p9,gate.short41b,p10,p11,lo]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,lo,ll]
  ·linarith only[gate.wr72,lo,n0,n1,p8,p9,p10,p11,p14,p15,p17,e72row15_75231]
  ·left;linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,gate.cross15,lo,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,lt_of_lt_of_le ?_ (le_add_of_nonneg_right (le_max_left _ _)),?_⟩
  ·linarith only[base.tight42,lo,n3,p8,p9,p10,p11,p14,p15,row15_29]
  ·linarith only[p13,n1,p15,p9,p11,c,p14,p,gate.short41b,p10,n0,e72row15_75231,p16,lo]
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
 (row15_93:176*db+176*(2*dt+du)≤176*uDegree x-175*yDegree x-105*qDegree x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+yDegree x/4)+12*((6*(x 18-x 19)+yDegree x)/8)+3*back)
 (pay:EdgeLine15 x db (2*dt+du)) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,ll,row15_29,e72row15_72275,e72row15_75231⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row15_29 e72row15_72275 e72row15_75231 row15_93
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
    linarith only[gate.short41b,l1,mv.sn,row15_93,mv.hb,n0,jn,p9,mv.dn,n3,mv.tn,p14,n1,p15,ll,lo,mv.roof.lk,no0,hbad,mv.un]
   ·linarith only[fit.range,mv.dn,mv.tn,mv.un,mv.bn,lo,row15_29,n0,p9,p10,p14,p15,jn,mv.roof.lbs,mv.roof.lk,e72row15_75231]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p8,p11,p13,p15,p16,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,ll]
  ·linarith only[n1,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,lo,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,c,p,lo,mv.dn,mv.tn,mv.un,mv.sn,mv.hm,mv.bn,mv.roof.low,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·by_contra! fail73
    obtain ⟨no0,no1,no2,no3⟩:=fail73
    linarith only[mv.roof.ldet,p16,gate.short41b,n1,n0,hbad,p15,p,l1,mv.un,mv.dn,p14,p13,mv.ha,row15_93,ll,mv.sn,p9,mv.hb,no0,n3,jn,c,lo]
   ·linarith only[fit.range,mv.dn,mv.tn,mv.un,mv.bn,lo,row15_29,n0,p9,p10,p14,p15,jn,mv.roof.lbs,mv.roof.lk,e72row15_75231]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue15x70

section ProofsEdgeDue10x70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit10 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (row10_51:8*0+7*0≤1*(x 10/2)+6*uDegree x-7*yDegree x-4*qDegree x+2*(x 4+x 5)-14*x 6+3*(-64)+13*((x 15-2*x 19)/3)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (pay:EdgeLine10 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,row10_30,row10_83⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row10_30 row10_83 row10_51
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
  ·linarith only[lo,p11,row10_51,p9,n3,p15,p10,gate.short41b,ll,p8,n0]
  ·linarith only[base.tight42,gate.short63,hi,n0,p8,p9,p10,p11,p14,p15,row10_30]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.crossFour68,lo,ll]
  ·linarith only[row10_51,p11,p10,n0,ll,row10_30,gate.short41b,p15,p9,p8,p14]
  ·linarith only[p11,row10_30,p14,p9,ll,gate.cross15,n0,p8,p15,p10,gate.short41b,lo]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.crossFour68,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p15,odd,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.short41b,p15,p9,n3,hi,row10_51,n0,p8,p14,p11,p10]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,odd,cc,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.short41b,hi,ll]
  ·linarith only[gate.short63,hi,n0,n1,p8,p9,p10,p11,p14,p15,p17,row10_30,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left;linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,odd,cc,gate.short41b,gate.cross15,lo,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[p8,p9,n3,lo,p15,p10,p11,n0,ll,row10_51,gate.short41b]
  ·linarith only[base.tight42,gate.short63,hi,n0,p8,p9,p10,p11,p14,p15,row10_30]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.crossFour68,lo,ll]
  ·linarith only[p16,c,n0,p9,gate.short41b,p,row10_30,lo,row10_83,p10,row10_51,p15,p13,p11]
  ·linarith only[ll,gate.cross15,n0,gate.short41b,p11,p9,p14,p15,lo,p10,row10_30,p8]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,odd,c,p,gate.crossFour68,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,odd,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[p14,hi,p8,p9,gate.short41b,p15,p11,p10,row10_51,n0,n3]
  ·linarith only[n0,n1,p9,p10,p13,p15,p16,p17,odd,c,p,bb,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,odd,bb,gate.short41b,hi,ll]
  ·linarith only[gate.short63,hi,n0,n1,p8,p9,p10,p11,p14,p15,p17,row10_30,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left;linarith only[n0,n1,p9,p10,p13,p15,p16,p17,odd,c,p,bb,gate.short41b,gate.cross15,lo,ll]
theorem edgePrice10 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (row11_94:1970*db+1970*(2*dt+du)≤1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*back)
 (pay:EdgeLine10 x db (2*dt+du))
 {fund:ℚ} (fee72:25*db+25*(2*dt+du)≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-64)+21*(yDegree x/3)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund) (cover72:fund≤back) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,row10_30,row10_83⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row10_30 row10_83 fee72 row11_94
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
   ·by_contra! fail73
    obtain ⟨no0,no1,no2,no3⟩:=fail73
    linarith only[jn,mv.roof.lk,row11_94,n0,bound,hbad,mv.sn,n1,gate.crossFour68,no1,l1,fit.high,p14,mv.ha,mv.un,row10_83,mv.ht,p9,p15,lo,mv.hb]
   ·linarith only[p9,p10,p15,odd,gate.short41b,lo,mv.un,mv.sn,mv.ha,mv.bn,bound,hn,jn1,ln,l1,gn,hbad,mv.roof.lk,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p10,p15,odd,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.hm,mv.roof.low,ll]
  ·linarith only[n1,n3,p8,p9,p10,p11,p15,odd,gate.short41b,lo,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·by_contra! fail73
    obtain ⟨no0,no1,no2,no3⟩:=fail73
    linarith only[p14,p9,fit.high,row11_94,p,p13,n0,gate.crossFour68,p16,no1,n1,mv.ha,p11,p15,lo,mv.ht,jn,row10_83,c,p10,mv.un,l1,hbad,bound,mv.sn]
   ·linarith only[p15,odd,gate.short41b,lo,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,bound,hn,jn1,ln,l1,gn,hbad,mv.roof.lk,ll]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue10x70

section ProofsEdgeDue1x70
set_option linter.all false
set_option Elab.async false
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
  ·linarith only[p8,p14,ll,gate.short41b,p9,e72row1_72315,e72row2_72046,n0,p11,n1,p10,p15]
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
  ·linarith only[p9,p11,ll,gate.short41b,p15,p,n0,e72row1_72315,c,p13,n1,p14,p10,lo,p16]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[p,p16,ll,p9,gate.short41b,p14,n0,n1,c,p10,p11,e72row1_72315,p13,p15,lo]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.wr72,ll,n0,p8,p9,p10,p11,p13,p14,p15,p16,s,c,p,e72row1_72315]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,gate.cross15,ll]
  ·linarith only[base.tight42,hi,ll,row2_42,p9,p10,p11,p13,p15,p16,p17,c,p,bb]
  ·linarith only[p10,p,p14,gate.short41b,n1,ll,p16,e72row1_72315,p15,p13,p9,p11,c,lo,n0]
  ·left;linarith only[n1,ll,c,p11,p9,p15,p,p16,gate.short41b,p10,p13,p14,e72row1_72315,n0,lo]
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
end ProofsEdgeDue1x70

section ProofsEdgeDue13x70
set_option linter.all false
set_option Elab.async false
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
  ·linarith only[p8,p11,p15,p14,e72row13_72043,p10,gate.short41b,p9,n3,n0,lo]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,odd,cc,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,lo,ll]
  ·linarith only[gate.wr72,lo,n0,n1,p8,p9,p10,p11,p14,p15,p17,e72row13_72043]
  ·left;linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,odd,cc,gate.short41b,gate.cross15,lo,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,lt_of_lt_of_le ?_ (le_add_of_nonneg_right (le_max_left _ _)),?_⟩
  ·linarith only[base.tight42,lo,row12_29,n3,p8,p9,p10,p11,p14,p15]
  ·linarith only[p9,p13,p14,e72row13_72043,p10,p15,c,p,p16,p11,n0,n1,gate.short41b,lo]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[base.tight42,lo,n0,n1,p8,p9,p10,p11,p14,p15,e72row13_72043]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[p16,p11,p,gate.short41b,p13,p15,c,p9,p14,p10,row12_29,e72row13_72043,n0,lo]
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
   ·by_contra! fail73
    obtain ⟨no0,no1,no2,no3⟩:=fail73
    linarith only[l1,fee72,n0,p15,cover72,p9,n1,no1,p10,n3,mv.ha,mv.ht,hbad,jn,lo,p8,p14,mv.sn,mv.un,p11,gate.crossFour68,e72row13_72043,bound]
   ·linarith only[mv.hb,p15,n0,p14,gate.short41b,p10,lo,e72row13_72043,gn,mv.un,mv.sn,n3,mv.dn,l1,mv.roof.lk,hbad,mv.tn,mv.bn,p9]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p8,p10,p11,p13,p15,p16,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,lo,mv.dn,mv.tn,mv.un,mv.sn,mv.hm,mv.roof.low,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p15,p16,c,p,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·by_contra! fail73
    obtain ⟨no0,no1,no2,no3⟩:=fail73
    linarith only[p14,mv.ht,n3,fee72,hbad,l1,p13,p,gate.crossFour68,p16,n1,no1,c,p10,p15,p11,jn,p9,e72row13_72043,lo,n0,bound,mv.ha,mv.un,mv.sn,cover72]
   ·linarith only[gn,p,mv.dn,hbad,mv.un,mv.sn,p13,hn,ll,e72row13_72043,p10,n0,mv.ha,p16,row12_29,gate.short41b,c,p11,mv.bn,p15,l1,p9,lo]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue13x70

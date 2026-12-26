import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.EdgeBill70
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit6 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:EdgeLine6 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,base7,row4_83,row6_11683⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll base7 row4_83 row6_11683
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
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,hi,ll]
  ·linarith only[gate.short63,gate.cross15,lo,n0,n1,p8,p9,p10,p11,p13,p14,p15,base7]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,hi,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,hi,ll]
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
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,hi,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,hi,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[gate.short63,lo,n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,base7]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,c,p,bb,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p9,p10,p11,p12,p13,p15,p16,c,p,bb,gate.short41b,hi,ll]
  ·linarith only[n0,n1,p9,p10,p11,p12,p13,p15,p16,c,p,bb,gate.short41b,hi,ll]
  ·left;linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,c,p,bb,gate.short41b,gate.cross15,hi,ll]
theorem edgePrice6 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine6 x db (2*dt+du)) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,base7,row4_83,row6_11683⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll base7 row4_83 row6_11683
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
  ·intro eqdb eqdt eqdu eqix;linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,hi,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·by_contra! no71
    obtain ⟨no0,no1,no2,no3⟩:=no71
    linarith only[gate.cross15,gate.crossFour68,mv.un,mv.sn,mv.ht,mv.ha,n0,p9,p14,p15,jn,l1,gn,hbad,mv.floor71,mv.roof.lbs,mv.roof.lk,row4_83,row6_11683,no0,no1]
   ·linarith only[fit.range,mv.dn,mv.tn,mv.un,mv.bn,lo,n0,n3,p9,p14,p15,jn,l1,gn,hbad,mv.roof.lbs,mv.roof.lk,base7]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,hi,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,hi,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,hi,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   exfalso
   linarith only[gate.short41b,mv.dn,mv.un,mv.sn,mv.ha,n0,n3,p9,p13,p14,p15,p16,c,p,bb,hn,jn1,l1,gn,hbad,mv.floor71,mv.roof.ldet,mv.roof.lbs,row4_83,row6_11683]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit7 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:EdgeLine7 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,ll,row6_11683⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row6_11683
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
  ·linarith only[n0,n1,p8,p9,p10,p11,p12,p15,p16,c,p,bb,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p15,p16,c,p,bb,gate.short41b,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,c,p,bb,gate.short41b,lo,ll]
  ·left;linarith only[n0,n1,p8,p9,p10,p11,p12,p15,p16,c,p,bb,gate.short41b,gate.cross15,lo,ll]
theorem edgePrice7 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine7 x db (2*dt+du)) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,ll,row6_11683⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row6_11683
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
  ·intro eqdb eqdt eqdu eqix;linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·left;linarith only[gate.short41b,mv.un,mv.sn,mv.ha,lo,n0,n3,p9,p14,p15,jn,jn1,l1,gn,hbad,mv.floor71,mv.roof.lbs,mv.roof.lk,row6_11683]
   ·linarith only[p8,p9,p14,p15,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,hn,jn1,ln,l1,gn,hbad,mv.roof.ldet,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   exfalso
   linarith only[gate.short41b,mv.dn,mv.un,mv.sn,mv.ha,lo,ll,n0,n3,p9,p13,p14,p15,p16,c,p,hn,l1,gn,hbad,mv.floor71,mv.roof.ldet,mv.roof.lbs,row6_11683]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit8 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:EdgeLine8 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,row8_29,row8_32⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row8_29 row8_32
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
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short63,gate.cross15,lo,ll]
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
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short63,gate.cross15,lo,ll]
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
 (pay:EdgeLine8 x db (2*dt+du)) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,row8_29,row8_32⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row8_29 row8_32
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
  ·intro eqdb eqdt eqdu eqix;linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·left;linarith only[gate.short41b,mv.un,mv.sn,mv.ha,mv.hm,hi,n0,n1,p9,p14,p15,jn,l1,gn,hbad,mv.floor71,mv.roof.lbs,row8_29,row8_32]
   ·linarith only[n3,p14,p15,gate.short41b,lo,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,bound,hn,ln,l1,gn,hbad,mv.roof.lk,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p8,p10,p13,p15,p16,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,mv.roof.ldet,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,lo,mv.dn,mv.tn,mv.un,mv.sn,mv.hm,mv.roof.low,ll]
  ·intro eqdb eqdt eqdu eqix;linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p15,p16,c,p,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·left;linarith only[gate.short41b,mv.un,mv.sn,mv.ha,mv.hb,lo,p9,p11,p13,p14,p15,p16,c,p,jn,jn1,ln,l1,gn,hbad,mv.floor71,row8_29,row8_32]
   ·linarith only[n3,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,lo,mv.un,mv.sn,mv.ha,mv.bn,bound,hn,ln,l1,gn,hbad,mv.roof.lk,ll]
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
 obtain ⟨lo,ll,row8_32,row9_83⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row8_32 row9_83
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
  ·linarith only[gate.short63,ll,n0,n1,p8,p9,p10,p11,p14,p15,row8_32]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,lo,ll]
  ·linarith only[gate.short63,ll,n0,n1,p8,p9,p10,p11,p14,p15,row8_32]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short63,gate.cross15,lo,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.short41b,lo,ll,n0,p8,p9,p10,p11,p14,p15,row8_32]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short63,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,lo,ll]
  ·linarith only[gate.short63,gate.cross15,ll,n0,n1,p8,p9,p10,p11,p14,p15,p17,row8_32,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left;linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short63,gate.cross15,lo,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,ll]
  ·linarith only[gate.short63,ll,n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,row8_32]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.crossFour68,lo,ll]
  ·linarith only[gate.short63,ll,n0,n1,p9,p10,p11,p13,p14,p15,p16,s,c,p,row8_32]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.crossFour68,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[gate.short41b,lo,ll,n0,p9,p10,p11,p13,p14,p15,p16,c,p,row8_32]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,c,p,bb,gate.short41b,lo,ll]
  ·linarith only[gate.short63,gate.cross15,ll,n0,n1,p8,p9,p10,p11,p13,p15,p16,p17,c,p,row8_32,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left;linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,gate.cross15,lo,ll]
theorem edgePrice9 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine9 x db (2*dt+du)) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,ll,row8_32,row9_83⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row8_32 row9_83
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
  ·intro eqdb eqdt eqdu eqix;linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·left;linarith only[gate.short41b,gate.cross15,mv.un,mv.sn,mv.ht,mv.ha,lo,n0,p9,p14,p15,jn,jn1,l1,gn,hbad,mv.floor71,mv.roof.lbs,mv.roof.lk,row9_83]
   ·linarith only[p8,p14,p15,gate.short41b,lo,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,bound,hn,jn1,ln,l1,gn,hbad,mv.roof.ldet,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·left;linarith only[gate.short41b,mv.un,mv.sn,mv.ha,lo,ll,n0,n3,p9,p13,p14,p15,p16,c,p,hn,l1,gn,hbad,mv.floor71,mv.roof.ldet,mv.roof.lbs,row9_83]
   ·linarith only[fit.range,mv.dn,mv.tn,mv.un,mv.bn,ll,n0,n3,p9,p10,p13,p14,p15,p16,c,p,jn,mv.roof.ldet,mv.roof.lbs,row8_32]
end ProximityPrize.SubmissionBinaryLower.T60
end

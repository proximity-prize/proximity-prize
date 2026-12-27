import ProximityPrize.SubmissionBinaryLower.EdgeBill70
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false

section ProofsEdgeDue0x70
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit0 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:EdgeLine0 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,ll⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll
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
 ·exfalso;linarith only[gate.short41b,gate.wr72,lo,ll,n0,n1,p8,p9,p10,p11,p15,odd]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  exfalso;linarith only[gate.short41b,gate.wr72,lo,ll,n0,n1,p8,p9,p10,p11,p15,odd]
theorem edgePrice0 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine0 x db (2*dt+du)) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,ll⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll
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
 ·exfalso;linarith only[gate.wr72,fit.high,mv.dn,mv.tn,mv.un,lo,ll,n0,n1,p8,p9,p10,p11,p13,p15,p16,odd,s]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  exfalso;linarith only[gate.wr72,fit.high,mv.dn,mv.tn,mv.un,lo,ll,n0,n1,p8,p9,p10,p11,p13,p15,p16,odd,s,c]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue0x70

section ProofsEdgeDue2x70
set_option linter.all false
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
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,lo,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p15,p16,cc,gate.short41b,gate.cross15,lo,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,lo,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,lo,ll]
  ·left;linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p15,p16,cc,gate.short41b,gate.cross15,lo,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  exfalso;linarith only[gate.short41b,lo,row2_42,n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,e72row2_72046]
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
  exfalso;linarith only[gate.short41b,mv.dn,mv.tn,mv.un,lo,row2_42,n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,e72row2_72046]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue2x70

section ProofsEdgeDue3x70
set_option linter.all false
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
  ·linarith only[gate.short63,n0,n1,p8,p9,p10,p11,p13,p14,p15,base7,row4_83]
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
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[gate.short63,gate.cross15,n0,n1,p9,p10,p11,p13,p14,p15,p16,s,c,p,base7,row4_83]
  ·linarith only[n0,n1,p9,p10,p13,p15,p16,p17,odd,c,p,bb,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p12,p13,p15,p16,c,bb,gate.short41b,hi,ll]
  ·linarith only[base.hz,gate.short63,hi,n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,bb,row4_83,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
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
   exfalso
   linarith only[gate.short41b,mv.un,mv.bn,hi,n0,n3,p9,p10,p14,p15,p16,hn,jn1,l1,gn,hbad,mv.floor71,mv.roof.lbs,mv.roof.lk,row4_83]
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

section ProofsEdgeDue5x70
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit5 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:EdgeLine5 x 0 0) : FitsBare69 x z := by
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
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,hi,ll]
  ·linarith only[gate.wr72,base7,n0,n1,p8,p9,p10,p11,p14,p15,e72row5_72345]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,hi,ll]
  ·linarith only[gate.short63,gate.cross15,base7,n0,n1,p8,p9,p10,p11,p14,p15,e72row5_72345]
  ·linarith only[gate.short63,gate.cross22,base7,n0,n1,p8,p9,p10,p11,p14,p15,e72row5_72345]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,hi,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[gate.short63,gate.cross15,base7,n0,n1,p8,p9,p10,p11,p14,p15,e72row5_72345]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,hi,ll]
  ·linarith only[gate.wr72,base7,n0,n1,p8,p9,p10,p11,p14,p15,p17,e72row5_72345,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left;linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,gate.cross15,hi,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,lt_of_lt_of_le ?_ (le_add_of_nonneg_right (le_max_left _ _)),?_⟩
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,hi,ll]
  ·linarith only[gate.wr72,gate.cross15,base7,n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,e72row5_72345]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.crossFour68,hi,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,hi,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.crossFour68,hi,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,hi,ll]
  ·linarith only[n0,n1,p9,p10,p11,p12,p13,p15,p16,c,p,bb,gate.short41b,gate.cross15,hi,ll]
  ·linarith only[n0,n3,p9,p10,p11,p12,p13,p15,p16,c,p,bb,gate.short41b,hi,ll]
  ·linarith only[gate.wr72,gate.cross15,hi,base7,n0,n1,p9,p10,p11,p13,p15,p16,c,p,bb,e72row5_72345]
  ·left;linarith only[n0,n1,p9,p10,p11,p12,p13,p15,p16,c,p,bb,gate.short41b,gate.cross15,hi,ll]
theorem edgePrice5 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine5 x db (2*dt+du)) :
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
   ·right;left;linarith only[gate.crossFour68,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.floor71,hi,row4_83,p9,p14,p15,jn,jn1,ln,l1,gn,hbad,mv.roof.lk,e72row5_72345]
   ·linarith only[fit.area,fit.range,mv.dn,mv.tn,mv.un,mv.bn,hi,n0,p9,p10,p14,p15,jn,mv.roof.lbs,mv.roof.lk,e72row5_72345]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,hi,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,hi,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,hi,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   exfalso
   linarith only[gate.short41b,mv.un,mv.sn,mv.ha,mv.bn,hi,n0,n3,p9,p13,p14,p15,p16,c,p,hn,jn1,l1,gn,hbad,mv.floor71,mv.roof.ldet,mv.roof.lbs,row4_83]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue5x70

section ProofsEdgeDue7x70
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
 (pay:EdgeLine7 x db (2*dt+du))
 {fund:ℚ} (fee72:56*db+56*(2*dt+du)≤56*uDegree x-56*yDegree x-33*qDegree x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund) (cover72:fund≤back) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,ll,row6_11683⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row6_11683 fee72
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
   ·left;linarith only[n0,n1,n3,p8,p9,p14,p15,gate.crossFour68,jn,l1,gd,hbad,mv.un,mv.sn,mv.ht,mv.hb,mv.roof.low,mv.roof.ldet,lo,row6_11683,fee72,cover72]
   ·linarith only[p8,p9,p14,p15,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,hn,jn1,ln,l1,gn,hbad,mv.roof.ldet,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.tn,mv.un,mv.sn,mv.ha,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,gate.short41b,lo,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,lo,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·left;linarith only[n0,n1,n3,p11,p13,p14,p15,p16,gate.short41b,c,p,jn,l1,gn,hbad,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,lo,row6_11683,fee72,cover72]
   ·linarith only[gate.short41b,fit.range,mv.dn,mv.tn,mv.un,mv.bn,lo,ll,n0,p9,p13,p14,p15,p16,c,p,jn,l1,gn,hbad,mv.roof.ldet,mv.roof.lbs]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeDue7x70

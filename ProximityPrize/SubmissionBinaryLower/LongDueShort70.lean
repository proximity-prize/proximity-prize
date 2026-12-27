import ProximityPrize.SubmissionBinaryLower.LLBill69
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.Price60
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem LLFit69Short {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:LLShort70 x 0 0) : FitsBare69 x z := by
 obtain ⟨ye,ll,paid71⟩:=pay
 unfold yDegree at ye
 unfold qDegree uDegree yDegree at ll paid71
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 rcases div with cc|⟨c,p,bb⟩
 ·refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,lt_of_lt_of_le ?_ (le_add_of_nonneg_right (le_max_left _ _)),?_⟩
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,ye,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,ye,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.crossFour68,ye,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,ye,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,gate.cross15,ye,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.crossFour68,ye,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.crossFour68,ye,ll]
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,ye,ll,paid71]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,gate.cross15,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,ll]
  ·left;linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,gate.cross15,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,lt_of_lt_of_le ?_ (le_add_of_nonneg_right (le_max_left _ _)),?_⟩
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,ye,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,ye,ll]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.crossFour68,ye,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,ye,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,gate.cross15,ye,ll]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.crossFour68,ye,ll]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.crossFour68,ye,ll]
  ·linarith only[n0,p9,p10,p11,p13,p14,p15,p16,gate.short41b,c,p,bb,ye,ll,paid71]
  ·linarith only[n0,n1,p9,p11,p12,p13,p14,p16,c,p,bb,gate.short41b,gate.cross15,ye,ll]
  ·linarith only[n0,n1,n3,p9,p11,p12,p13,p16,c,p,bb,gate.short41b,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,c,p,bb,gate.short41b,ye,ll]
  ·left;linarith only[n0,n1,p9,p11,p12,p13,p14,p16,c,p,bb,gate.short41b,gate.cross15,ye,ll]
theorem LLPrice69Short {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:LLShort70 x db (2*dt+du))
 {cash:ℚ} (paid:cash≤back) (paid72:96*db+60*(2*dt+du)≤30*(x 10/2)+30*uDegree x-13*yDegree x-6*(qDegree x-x 14)-30*qDegree x+62*(x 4+x 5)-73*x 6+30*(-4) ∨ 246*db+157*(2*dt+du)≤76*(x 10/2)+81*uDegree x-37*yDegree x-13*(qDegree x-x 14)-81*qDegree x+129*(x 4+x 5)-191*x 6+81*(-4)+2*cash) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨ye,ll,paid71⟩:=pay
 unfold yDegree at ye
 unfold qDegree uDegree yDegree at ll paid71 paid72
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 rcases div with cc|⟨c,p,bb⟩
 ·refine ⟨?_,?_,?_,?_⟩
  ·linarith only[mv.tn,n0,n1,n3,p8,p11,p14,p15,p17,gate.cross15,ye,mv.dn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.roof.low,ll]
  ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,ye,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,ye,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·rcases paid72 with paid72|paid72
    ·left;linarith only[p14,p15,p17,gate.crossFour68,hn,jn1,ln,l1,gn,hbad,mv.un,mv.sn,mv.ht,mv.ha,mv.floor71,fit.volume,bound,mv.roof.low,mv.roof.lbs,mv.roof.lk,ll,paid72,paid]
    ·left;linarith only[n0,n1,n3,p8,p10,p13,p14,p15,p16,gate.crossFour68,cc,jn,l1,gn,gd,hbad,mv.un,mv.sn,mv.ht,mv.ha,mv.roof.low,mv.roof.ldet,ll,paid72,paid]
   ·linarith only[n3,p8,p11,p13,p14,p15,p16,cc,gate.short41b,ye,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,bound,hn,ln,l1,gn,hbad,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[mv.tn,n0,n1,n3,p11,p13,p14,p15,p16,c,p,bb,gate.cross15,ye,mv.dn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.roof.low,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,ye,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,bb,ye,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·rcases paid72 with paid72|paid72
    ·left;linarith only[p14,p15,p17,gate.crossFour68,hn,jn1,ln,l1,gn,hbad,mv.un,mv.sn,mv.ht,mv.ha,mv.floor71,fit.volume,bound,mv.roof.low,mv.roof.lbs,mv.roof.lk,ll,paid72,paid]
    ·left;linarith only[n0,n1,n3,p9,p10,p13,p14,p15,p16,gate.crossFour68,c,p,bb,jn,l1,gn,gd,hbad,mv.un,mv.sn,mv.ht,mv.ha,mv.roof.ldet,ye,paid72,paid]
   ·linarith only[n3,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,ye,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,bound,hn,ln,l1,gn,hbad,ll]
end ProximityPrize.SubmissionBinaryLower.T60

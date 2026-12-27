import ProximityPrize.SubmissionBinaryLower.LongDueShort70
import ProximityPrize.SubmissionBinaryLower.LongDueArc70
import ProximityPrize.SubmissionBinaryLower.LongDueLow70
import ProximityPrize.SubmissionBinaryLower.LongDueDeep70
import ProximityPrize.SubmissionBinaryLower.LongDueWide70
import ProximityPrize.SubmissionBinaryLower.LongDueBroad70
import ProximityPrize.SubmissionBinaryLower.LLBill69
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem LLPrice69Narrow {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (pay:LLNarrow70 x z db (2*dt+du) dt cash) (paid:cash≤back) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨ye,ll,res⟩:=pay
 unfold yDegree at ye
 unfold qDegree uDegree yDegree at ll res
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 rcases div with cc|⟨c,p,bb⟩
 ·refine ⟨?_,?_,?_,?_⟩
  ·linarith only[mv.tn,n0,n1,n3,p9,p14,p15,p17,gate.short41b,ye,ll,mv.dn,mv.un,mv.sn,mv.ha,mv.hb,mv.hm]
  ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,ye,ll,mv.dn,mv.tn,mv.un]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,ye,ll,mv.dn,mv.tn,mv.un,mv.bn]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   -- LL at cost 70 may satisfy the premise. Pay the first alternative and the common bound directly.
   refine ⟨Or.inr (Or.inl ?_),?_⟩
   ·linarith only[n0,n3,p9,p13,p14,p15,p16,gate.crossFour68,cc,jn,l1,gd,hbad,mv.dn,mv.un,mv.sn,mv.ht,mv.hb,mv.floor71,mv.roof.low,mv.roof.ldet,mv.roof.lk,ye,res,paid]
   ·linarith only[n3,p8,p11,p14,p15,p17,gate.cross15,ye,ll,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.bn,mv.roof.low,bound,hn,ln,l1,gn,hbad,cc,n0,n1,p9,p10,p13,p16,mv.roof.ldet,mv.roof.lk,res,paid]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[mv.tn,c,p,bb,n0,n1,n3,p9,p11,p13,p14,p15,p16,gate.short41b,ye,ll,mv.dn,mv.un,mv.sn,mv.ha,mv.hb]
  ·linarith only[c,p,bb,n1,n3,p9,p10,p11,p13,p14,p15,p16,gate.short41b,ye,ll,mv.dn,mv.tn,mv.un]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,ye,ll,mv.dn,mv.tn,mv.un,mv.bn]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   refine ⟨Or.inl ?_,?_⟩
   ·linarith only[mv.tn,ye,ll,n0,n1,n3,p9,p10,p13,p14,p15,p16,c,p,bb,jn,ln,gn,gd,hbad,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.ldet,mv.roof.lk,bound,res,paid,jn1,l1,gate.crossFour68,mv.dn,mv.un,mv.ht,mv.hm]
   ·linarith only[n3,p8,p11,p14,p15,p17,gate.cross15,ye,ll,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.bn,mv.roof.low,bound,hn,ln,l1,gn,hbad,c,p,bb,n0,n1,p9,p10,p13,p16,mv.roof.ldet,mv.roof.lk,res,paid]
theorem LLPrice69 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (pay:LLBill69 x z db (2*dt+du) dt cash) (paid:cash≤back) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 rcases pay with pay|pay|pay|pay|pay|pay|pay
 ·exact LLPrice69Narrow gate fit mv bound pay paid
 ·exact LLPrice69Short gate fit mv bound pay.1 paid pay.2
 ·exact LLPrice69Arc gate fit mv bound pay.1 paid pay.2
 ·exact LLPrice69Low gate fit mv bound pay.1 paid pay.2
 ·exact LLPrice69Deep gate fit mv bound pay.1 paid pay.2
 ·exact LLPrice69Wide gate fit mv bound pay
 ·exact LLPrice69Broad gate fit mv bound pay
end ProximityPrize.SubmissionBinaryLower.T60

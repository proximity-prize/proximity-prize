import ProximityPrize.SubmissionBinaryLower.RatioBill69
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.LLOneRoute73

import ProximityPrize.SubmissionBinaryLower.LongDueLow70




import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.EdgeDue0x70
import ProximityPrize.SubmissionBinaryLower.EdgeDue11x70



import ProximityPrize.SubmissionBinaryLower.EdgeDue7x70
import ProximityPrize.SubmissionBinaryLower.EdgeDue9x70










import ProximityPrize.SubmissionBinaryLower.CapsBilling65
set_option linter.all false
set_option Elab.async false
section ProofsRatioFit69
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem RatioFit69 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:RatioBill69 x z 0 0 0) : FitsBare69 x z := by
 obtain ⟨ba,bbt,bc,bd,be,sp,_⟩:=pay
 unfold qDegree uDegree yDegree at ba bbt bc bd be sp
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,ba,bbt,bc,be,bd]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,bbt,bc,be,bd]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross15,ba,be,bd]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,ba,bbt,bc,be,bd]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.cross15,ba,bbt,bc,be,bd]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross15,ba,be,bd]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross15,ba,be,bd]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,ba,bbt,bc,be,bd]
 ·rcases div with cc|⟨c,p,bb⟩
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,cc,gate.cross15,ba,bbt,be,bd]
  unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  linarith only[n0,n1,p9,p11,p12,p13,p14,p16,gate.short41b,gate.cross15,c,p,bb,ba,bc,be,bd]
 ·rcases div with cc|⟨c,p,bb⟩
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,p17,cc,gate.short41b,ba,bbt,be,bd]
  unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  linarith only[n0,n1,p9,p11,p12,p13,p14,p16,gate.short41b,c,p,bb,ba,bc,be,bd]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,ba,bbt,bc,sp,le_max_right (0:ℚ) (max (x 6) (x 23)),le_max_right (x 6) (x 23)]
 ·left;rcases div with cc|⟨c,p,bb⟩
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,cc,gate.cross15,ba,bbt,be,bd]
  unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  linarith only[n0,n1,p9,p11,p12,p13,p14,p16,gate.short41b,gate.cross15,c,p,bb,ba,bc,be,bd]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsRatioFit69

section ProofsLLFit69
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem LLFit69Narrow {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} (pay:LLNarrow70 x z 0 0 0 cash) : FitsBare69 x z := by
 obtain ⟨ye,ll,_⟩:=pay
 unfold yDegree at ye
 unfold qDegree uDegree yDegree at ll
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 rcases div with cc|⟨c,p,bb⟩
 ·refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,lt_of_lt_of_le ?_ (le_add_of_nonneg_right (le_max_left _ _)),?_⟩
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,ye,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,ye,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross15,ye,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,ye,ll]
  ·linarith only[cc,n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,gate.cross15,ye,ll]
  ·linarith only[cc,n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,gate.cross15,ye,ll]
  ·linarith only[cc,n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,gate.cross15,ye,ll]
  ·linarith only[cc,n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,gate.short41b,ye,ll]
  ·linarith only[cc,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,gate.cross15,ye,ll]
  ·linarith only[cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,gate.short41b,ye,ll]
  ·linarith only[cc,n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,gate.short41b,ye,ll]
  ·left;linarith only[cc,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,gate.cross15,ye,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,lt_of_lt_of_le ?_ (le_add_of_nonneg_right (le_max_left _ _)),?_⟩
  ·linarith only[c,p,bb,n0,n3,p9,p10,p11,p13,p14,p15,p16,gate.short41b,ye,ll]
  ·linarith only[c,p,bb,n0,n1,p9,p10,p11,p13,p14,p15,p16,gate.short41b,ye,ll]
  ·linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,gate.cross15,ye,ll]
  ·linarith only[c,p,bb,n0,n3,p9,p10,p11,p13,p14,p15,p16,gate.short41b,ye,ll]
  ·linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,gate.cross15,ye,ll]
  ·linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,gate.cross15,ye,ll]
  ·linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,gate.cross15,ye,ll]
  ·linarith only[c,p,bb,n0,n3,p9,p10,p11,p13,p14,p15,p16,gate.short41b,ye,ll]
  ·linarith only[c,p,bb,n0,n1,n3,p9,p11,p12,p13,p14,p16,gate.cross15,ye,ll]
  ·linarith only[c,p,bb,n0,n1,n3,p11,p12,p14,p16,p17,gate.short41b,ye,ll]
  ·linarith only[c,p,bb,n0,n1,p8,p9,p10,p11,p13,p15,p16,gate.short41b,ye,ll]
  ·left;linarith only[c,p,bb,n0,n1,n3,p9,p11,p12,p13,p14,p16,gate.cross15,ye,ll]
theorem LLFit69 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} (pay:LLBill69 x z 0 0 0 cash) : FitsBare69 x z := by
 rcases pay with pay|pay|pay|pay|pay|pay|pay|pay
 ·exact LLFit69Narrow base gate pay.1
 ·exact LLFit69Short base gate pay.1
 ·exact LLFit69Arc base gate pay.1
 ·exact LLFit69Low base gate pay.1
 ·exact LLFit69Deep base gate pay.1
 ·exact LLFit69Wide base gate pay.1
 ·exact LLFit69Broad base gate pay.1
 ·exact LLFitOne73 base gate pay
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsLLFit69

section ProofsEdgePrice70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
theorem edgeFit70 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {fund:ℚ} (pay:EdgeBill70 x 0 0 fund) : FitsBare69 x z := by
 rcases pay with p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0
 ·obtain ⟨row0_31,p0⟩:=p0
  exact edgeFit0 base gate row0_31 p0
 ·exact edgeFit1 base gate p0
 ·exact edgeFit2 base gate p0
 ·exact edgeFit3 base gate p0
 ·exact edgeFit4 base gate p0
 ·obtain ⟨row6_40,row6_94,p0⟩:=p0
  exact edgeFit5 base gate row6_40 p0
 ·obtain ⟨row6_40,row6_94,p0⟩:=p0
  exact edgeFit6 base gate row6_40 p0.1
 ·obtain ⟨row6_40,p0⟩:=p0
  exact edgeFit7 base gate row6_40 p0.1
 ·obtain ⟨row8_94,row9_94,p0⟩:=p0
  exact edgeFit8 base gate p0.1
 ·obtain ⟨row9_94,p0⟩:=p0
  exact edgeFit9 base gate p0.1
 ·obtain ⟨row10_51,row11_94,p0⟩:=p0
  exact edgeFit10 base gate row10_51 p0.1
 ·obtain ⟨row11_94,p0⟩:=p0
  exact edgeFit11 base gate p0.1
 ·obtain ⟨row12_94,p0⟩:=p0
  exact edgeFit12 base gate p0.1
 ·exact edgeFit13 base gate p0.1
 ·exact edgeFit14 base gate p0.1
 ·obtain ⟨row15_93,p0⟩:=p0
  exact edgeFit15 base gate p0
theorem edgePrice70 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {fund:ℚ} (pay:EdgeBill70 x db (2*dt+du) fund) (cover72:fund≤back) :
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 rcases pay with p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0
 ·obtain ⟨row0_31,p0⟩:=p0
  apply Price60.to71;exact edgePrice0 gate fit mv bound row0_31 p0
 ·apply Price60.to71;exact edgePrice1 gate fit mv bound p0
 ·apply Price60.to71;exact edgePrice2 gate fit mv bound p0
 ·apply Price60.to71;exact edgePrice3 gate fit mv bound p0
 ·apply Price60.to71;exact edgePrice4 gate fit mv bound p0
 ·obtain ⟨row6_40,row6_94,p0⟩:=p0
  apply Price60.to71;exact edgePrice5 gate fit mv bound (by linarith only[row6_94,cover72]) p0
 ·obtain ⟨row6_40,row6_94,p0⟩:=p0
  apply Price60.to71;exact edgePrice6 gate fit mv bound (by linarith only[row6_94,cover72]) p0.1 p0.2 cover72
 ·obtain ⟨row6_40,p0⟩:=p0
  exact edgePrice7 gate fit mv bound p0.1 p0.2 cover72
 ·obtain ⟨row8_94,row9_94,p0⟩:=p0
  apply Price60.to71;exact edgePrice8 gate fit mv bound (by linarith only[row8_94,cover72]) (by linarith only[row9_94,cover72]) p0.1 p0.2 cover72
 ·obtain ⟨row9_94,p0⟩:=p0
  apply Price60.to71;exact edgePrice9 gate fit mv bound (by linarith only[row9_94,cover72]) p0.1 p0.2 cover72
 ·obtain ⟨row10_51,row11_94,p0⟩:=p0
  apply Price60.to71;exact edgePrice10 gate fit mv bound (by linarith only[row11_94,cover72]) p0.1 p0.2 cover72
 ·obtain ⟨row11_94,p0⟩:=p0
  apply Price60.to71;exact edgePrice11 gate fit mv bound (by linarith only[row11_94,cover72]) p0.1 p0.2 cover72
 ·obtain ⟨row12_94,p0⟩:=p0
  apply Price60.to71;exact edgePrice12 gate fit mv bound (by linarith only[row12_94,cover72]) p0.1 p0.2 cover72
 ·apply Price60.to71;exact edgePrice13 gate fit mv bound p0.1 p0.2 cover72
 ·apply Price60.to71;exact edgePrice14 gate fit mv bound p0.1 p0.2 cover72
 ·obtain ⟨row15_93,p0⟩:=p0
  apply Price60.to71;exact edgePrice15 gate fit mv bound (by linarith only[row15_93,cover72]) p0
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgePrice70

section ProofsLLPrice69
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem LLPrice69Narrow {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (pay:LLNarrow70 x z db (2*dt+du) dt cash) (paid:cash≤back) (upper:46*db+33*(2*dt+du)≤13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-64)+2*cash) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have u73:=upper
 unfold qDegree uDegree yDegree at u73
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
   ·linarith only[bound,paid,ye,ll,res,n0,n3,p9,p10,p13,p14,p15,p16,p8,cc,jn,ln,gd,gn,hn,jn1,l1,hbad,gate.crossFour68,mv.roof.ldet,mv.roof.lbs,mv.roof.lk,mv.un,mv.ht,mv.sn,mv.ha,u73]
   ·linarith only[n3,p8,p11,p14,p15,p17,gate.cross15,ye,ll,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.bn,mv.roof.low,bound,hn,ln,l1,gn,hbad,cc,n0,n1,p9,p10,p13,p16,mv.roof.ldet,mv.roof.lk,res,paid]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[mv.tn,c,p,bb,n0,n1,n3,p9,p11,p13,p14,p15,p16,gate.short41b,ye,ll,mv.dn,mv.un,mv.sn,mv.ha,mv.hb]
  ·linarith only[c,p,bb,n1,n3,p9,p10,p11,p13,p14,p15,p16,gate.short41b,ye,ll,mv.dn,mv.tn,mv.un]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,ye,ll,mv.dn,mv.tn,mv.un,mv.bn]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   refine ⟨Or.inr (Or.inl ?_),?_⟩
   ·linarith only[bound,paid,ye,ll,res,n0,n3,p9,p10,p13,p14,p15,p16,c,p,bb,jn,ln,gd,gn,hn,jn1,l1,hbad,gate.crossFour68,mv.roof.ldet,mv.roof.lbs,mv.roof.lk,mv.un,mv.ht,mv.sn,mv.ha,u73]
   ·linarith only[n3,p8,p11,p14,p15,p17,gate.cross15,ye,ll,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.bn,mv.roof.low,bound,hn,ln,l1,gn,hbad,c,p,bb,n0,n1,p9,p10,p13,p16,mv.roof.ldet,mv.roof.lk,res,paid]
-- LLRoute73
theorem LLPrice69 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (pay:LLBill69 x z db (2*dt+du) dt cash) (paid:cash≤back) :
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 rcases pay with pay|pay|pay|pay|pay|pay|pay|pay
 ·exact Price60.to71 (LLPrice69Narrow gate fit mv bound pay.1 paid pay.2)
 ·exact LLPrice69Short gate fit mv bound pay.1 paid pay.2
 ·exact Price60.to71 (LLPrice69Arc gate fit mv bound pay.1 paid pay.2)
 ·exact Price60.to71 (LLPrice69Low gate fit mv bound pay.1 paid pay.2)
 ·exact LLPrice69Deep gate fit mv bound pay.1 paid pay.2
 ·exact Price60.to71 (LLPrice69Wide gate fit mv bound pay.1 paid pay.2)
 ·exact Price60.to71 (LLPrice69Broad gate fit mv bound pay.1 paid pay.2)
 ·exact LLPriceOne73 gate fit mv bound pay
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsLLPrice69

section ProofsFirstCharge69
set_option linter.all false
set_option Elab.async false
section UnitExpenseCut65
section
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
open T60
private theorem expense_cut_d0 {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)≤315865000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤319150000+1145*x 6)
  (cc:x 11-x 13-x 1+7/2-x 12/2≤0)
  (direct:directObjective x z < 296041) (lead:leadingObjective x z < 298360) (even:evenObjective47 x z < 290683)
  (extra65:StableGuard63 x z)
  (e8gate:eighthGuard64 x z)
  (log:Bill x z):False:=by
 simp only [directObjective, leadingObjective, evenObjective47] at direct lead even
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.Predicate0 at n0; unfold terminalSmall.Predicate1 at n1; unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8; unfold terminalSmall.Predicate9 at p9; unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11; unfold terminalSmall.Predicate12 at p12; unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14; unfold terminalSmall.Predicate15 at p15; unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17; unfold sRow qDegree at s
 cases log with
  | sm log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | sp log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | f2wide70 ht e0 log => unfold qDegree uDegree yDegree at log;unfold yDegree at ht e0;linarith only[log,p9,n1,n0,p16,p17,extra65.cross15,cc,e0,p13,p10,s,p15,n3,p11]
  | f2short70 ht e0 log => unfold qDegree uDegree yDegree at log;unfold yDegree at ht e0;linarith only[log,p9,n1,n0,p10,p11,p13,p15,p16,p17,s,extra65.cross3,extra65.cross15,cc,ht,e0]
  | f2guard70 ht e0 log => unfold qDegree uDegree yDegree at log; unfold yDegree at ht e0; linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,s,extra65.cross3,extra65.crossFour68,log,ht,e0]
  | f2final70 ht e0 log => unfold qDegree uDegree yDegree at log;unfold yDegree at ht e0;linarith only[log,n1,p17,extra65.cross3,p15,cc,p13,e0,p11,extra65.crossFour73,p14,n0,p10,p9,n3,p16]
  | f3log73 log => unfold qDegree uDegree yDegree at log;linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,hz,short39,extra65.cross3,cc,log]
  | f3flat73 log => unfold qDegree uDegree yDegree at log;linarith only[extra65.cross3,p11,p10,p9,cc,n3,hz,log,s,odd,p17,p16,p15,n0,p12,p13,p14]
  | f3zero73 log => unfold qDegree uDegree yDegree at log;linarith only[p8,p15,n1,log,p14,p11,short39,p10,p9,n3,n0,p17]
  | zhPayNil73 log => unfold qDegree uDegree yDegree at log;linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,short39,cc,log]
  | zhPayFst73 log => unfold qDegree uDegree yDegree at log;linarith only[p10,hz,even,n1,p13,p11,log,n3,cc,p16,p17,p9,p14,n0,p15]
  | zhPayLst73 log => unfold qDegree uDegree yDegree at log;linarith only[p11,n1,p10,log,p17,p15,n3,short39,p8,p14,p9,n0]
  | zhPaySb73 log => unfold qDegree uDegree yDegree at log;linarith only[p14,p9,p17,hz,p13,p11,p16,n1,n3,log,cc,p15,direct,p10,n0]
  | zhPaySd73 log => unfold qDegree uDegree yDegree at log;linarith only[p11,cc,p15,p17,extra65.short41b,p16,p14,log,n1,p10,n0,p9,p13]
  | hPayNon73 log => unfold qDegree uDegree yDegree at log;linarith only[p9,p14,n1,n3,hz,p17,p10,p15,p8,p11,log,even,n0]
  | hPayNo73 log => unfold qDegree uDegree yDegree at log;linarith only[p9,n3,p15,short39,p8,p14,p10,n1,log,p11,n0]
  | hPayYes73 log => unfold qDegree uDegree yDegree at log;linarith only[log,p8,p11,p17,short39,p14,p10,p15,p9,n1,n3,n0]
  | z5PayYes73 log => unfold qDegree uDegree yDegree at log;linarith only[p8,p17,p10,p14,p11,log,n1,p15,n3,p9,short39,n0]
  | z3low67 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short63,odd,p17,p15,p14,p11,p10,p9,p8,n1]
  | z3high67 high log => unfold qDegree uDegree yDegree at log;unfold yDegree at high;unfold eighthGuard64 at e8gate;linarith only[log,high,e8gate.1,n0,p9,p11,extra65.highPeak72,p10,n1,p14,hz,p8,p15,p17,s]
  | u3lo63 j8 fee directFee cover log =>
    unfold qDegree uDegree yDegree at log
    unfold yDegree at fee directFee cover
    rcases cover with lo0|hi0|big0|cut0
    ·linarith only[lo0,log,directFee,cc,extra65.short63,p17,p16,p15,p14,p13,p11,p10,p9,n0]
    ·linarith only[p17,cc,hi0,p10,n0,p11,s,short39,p13,n1,fee,p14,log,p15,p9,p16]
    ·linarith only[p9,extra65.short63,p17,cc,directFee,p16,p11,fee,p13,p15,big0,n0,log,p10]
    ·linarith only[cut0,p17,p14,log,extra65.short63,p10,p15,p16,p13,p9,cc,p11,n0,directFee]
  | u3hi63 high log => unfold qDegree uDegree yDegree at log; unfold yDegree at high;linarith only[log,high,p11,n1,p17,p8,p15,n0,p9,s,p10,p14,extra65.wr72]
  | e8lo63 r0 r1 r2 r3 r4 nn24 nn25 =>
    unfold eighthGuard64 at e8gate
    unfold qDegree uDegree yDegree at r0 r1 r2 r3 r4
    have size:7296*(x 20+x 5)+320*x 1≤390120320:=by linarith only[r0,p14,p10,n3,p9,p13,n0,p11,p15,p16,p17,extra65.cross3,extra65.cross13,e8gate.1,cc]
    have size43:x 20+x 5≤43000:=by linarith only[r0,p9,extra65.cross13,p14,extra65.cross3,p13,n3,e8gate.1,p11,p10,cc,n0,p17,p15,p16]
    have lft:=e8gate.2.2.1 size43 size
    have w0:0≤-72274042-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+5504*x 6:=by linarith only[r1,p9,p11,cc,n3,e8gate.1,n0,p13,odd,hz,p10,p17,size,nn25,extra65.cross13,p15,p16]
    have small:x 20+x 5≤35000:=by linarith only[r2,p17,lft w0,n0,e8gate.1,p10,p13,p11,nn25,p9,extra65.cross3,cc,extra65.crossFour68,odd,n3,p16,w0,p14,p15]
    have rgt:=e8gate.2.2.2 small
    have w1:0≤841011498-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6:=by linarith only[r3,n0,p10,hz,nn24,p14,p13,nn25,cc,w0,p15,e8gate.1,lft w0,p9,n1,p16,p11,odd,p17]
    linarith only[r4,p15,odd,n1,rgt w1,p17,p16,nn25,p13,nn24,extra65.crossFour68,n0,n3,p10,cc,w0,p9,p11,lft w0]
  | d8 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
private theorem expense_cut_d1 {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)≤315865000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤319150000+1145*x 6)
  (c:terminalSmall.Predicate33 x) (p:terminalSmall.Predicate35 x)
  (bb:4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11≤0)
  (direct:directObjective x z < 296041) (lead:leadingObjective x z < 298360) (even:evenObjective47 x z < 290683)
  (extra65:StableGuard63 x z)
  (e8gate:eighthGuard64 x z)
  (log:Bill x z):False:=by
 simp only [directObjective, leadingObjective, evenObjective47] at direct lead even
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.Predicate0 at n0; unfold terminalSmall.Predicate1 at n1; unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8; unfold terminalSmall.Predicate9 at p9; unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11; unfold terminalSmall.Predicate12 at p12; unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14; unfold terminalSmall.Predicate15 at p15; unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17; unfold sRow qDegree at s
 unfold terminalSmall.Predicate33 at c; unfold terminalSmall.Predicate35 at p
 cases log with
  | sm log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | sp log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | f2wide70 ht e0 log => unfold qDegree uDegree yDegree at log;unfold yDegree at ht e0;linarith only[log,p11,n0,p12,n3,extra65.cross15,e0,c,n1,p8,p13,s,p9,p17,p10,p16]
  | f2short70 ht e0 log => unfold qDegree uDegree yDegree at log;unfold yDegree at ht e0;linarith only[log,p16,p11,extra65.cross3,p10,p15,p9,c,extra65.crossFour73,p13,n3,n1,p12,n0,e0,ht]
  | f2guard70 ht e0 log => unfold qDegree uDegree yDegree at log; unfold yDegree at ht e0; linarith only[n0,n1,p9,p11,p13,p16,p17,s,c,p,bb,extra65.cross3,extra65.crossFour68,log,ht,e0]
  | f2final70 ht e0 log => unfold qDegree uDegree yDegree at log;unfold yDegree at ht e0;linarith only[log,p11,extra65.crossFour68,p13,p12,ht,p,n1,p10,p9,extra65.cross3,s,p15,n0,e0,p16,c]
  | f3log73 log => unfold qDegree uDegree yDegree at log;linarith only[p12,s,odd,p15,p16,p11,log,p9,n3,n1,extra65.short41b,p13,p10,n0,c,p14]
  | f3flat73 log => unfold qDegree uDegree yDegree at log;linarith only[hz,s,p13,p10,p12,p11,p14,c,bb,log,p16,p9,extra65.cross15,n3,n1,n0,p15]
  | f3zero73 log => unfold qDegree uDegree yDegree at log;linarith only[p10,p8,n3,c,log,p15,p13,p11,n1,short39,p12,p16,p14,n0,p9]
  | zhPayNil73 log => unfold qDegree uDegree yDegree at log;linarith only[p13,extra65.short41b,p12,n3,p11,n1,p10,s,p9,n0,c,log,p15,bb,p16,p14]
  | zhPayFst73 log => unfold qDegree uDegree yDegree at log;linarith only[n1,p10,even,p16,p13,p12,p15,p8,c,p11,n3,p9,hz,log,n0,p14]
  | zhPayLst73 log => unfold qDegree uDegree yDegree at log;linarith only[p14,p9,p11,p16,n1,p8,log,short39,p15,p12,c,p13,n3,p10,n0]
  | zhPaySb73 log => unfold qDegree uDegree yDegree at log;linarith only[p11,log,n1,p14,p9,p10,p15,p16,n3,direct,hz,s,odd,p12,p13,c,n0]
  | zhPaySd73 log => unfold qDegree uDegree yDegree at log;linarith only[extra65.short41b,p16,p10,p14,p12,p11,c,p13,log,p8,p9,n1,p15,n0]
  | hPayNon73 log => unfold qDegree uDegree yDegree at log;linarith only[even,n1,p10,n3,p13,p14,log,p12,hz,p9,p16,p15,p11,c,p8,n0]
  | hPayNo73 log => unfold qDegree uDegree yDegree at log;linarith only[p10,n3,p11,n1,short39,p15,p8,p9,p14,log,n0]
  | hPayYes73 log => unfold qDegree uDegree yDegree at log;linarith only[log,p10,p15,p11,p14,n3,p8,n1,p17,p9,n0,short39]
  | z5PayYes73 log => unfold qDegree uDegree yDegree at log;linarith only[p10,p15,short39,p9,n3,log,n1,p17,p11,p8,p14,n0]
  | z3low67 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short63,odd,p17,p15,p14,p11,p10,p9,p8,n1]
  | z3high67 high log => unfold qDegree uDegree yDegree at log;unfold yDegree at high;unfold eighthGuard64 at e8gate;linarith only[log,high,n1,p11,p17,c,p16,e8gate.1,p9,p8,hz,extra65.short63,p12,p,s,n0,p13]
  | u3lo63 j8 fee directFee cover log =>
    unfold qDegree uDegree yDegree at log
    unfold yDegree at fee directFee cover
    rcases cover with lo0|hi0|big0|cut0
    ·linarith only[c,n0,p16,log,p8,p9,p11,directFee,p12,extra65.short63,p10,p15,lo0,p13,p14]
    ·linarith only[p10,fee,n0,p11,n1,s,p12,p8,p16,p15,log,c,short39,p13,p9,hi0,p14]
    ·linarith only[p15,p13,p11,extra65.wr72,p10,p12,log,directFee,fee,s,p16,extra65.highPeak72,c,n0,p,p8,p9]
    ·linarith only[p,c,p9,p8,log,p11,n0,fee,p16,p12,p10,directFee,p13,p15,extra65.short63]
  | u3hi63 high log => unfold qDegree uDegree yDegree at log; unfold yDegree at high;linarith only[log,p12,n0,p16,short39,s,n1,high,p15,p10,p,p13,p8,p11,c,p9]
  | e8lo63 r0 r1 r2 r3 r4 nn24 nn25 =>
    unfold eighthGuard64 at e8gate
    unfold qDegree uDegree yDegree at r0 r1 r2 r3 r4
    have size:7296*(x 20+x 5)+320*x 1≤390120320:=by linarith only[r0,p10,p16,p11,extra65.cross3,p15,p9,c,even,p14,e8gate.1,p13,n3,n0,p12,p17]
    have size43:x 20+x 5≤43000:=by linarith only[r0,n0,p9,p14,p12,extra65.cross22,n3,p11,p16,extra65.cross3,c,p10,e8gate.1,p13,p15,p17]
    have lft:=e8gate.2.2.1 size43 size
    have w0:0≤-72274042-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+5504*x 6:=by linarith only[r1,n3,p8,c,p11,e8gate.1,extra65.cross13,p13,p12,p17,hz,bb,n0,odd,nn25,p16,size]
    have small:x 20+x 5≤35000:=by linarith only[r2,p10,n0,e8gate.1,p13,p12,p15,extra65.cross3,p16,extra65.crossFour68,p11,w0,bb,p9,c,p14,n3,odd,nn25,lft w0]
    have rgt:=e8gate.2.2.2 small
    have w1:0≤841011498-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6:=by linarith only[r3,n3,p14,p9,p13,lft w0,p8,nn24,n1,p11,nn25,bb,p17,hz,w0,n0,odd]
    linarith only[r4,nn24,p15,odd,w0,p10,nn25,p9,n3,p13,n0,c,bb,n1,p16,extra65.crossFour68,p12,p11,rgt w1,lft w0]
  | d8 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
theorem expense_cut {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)≤315865000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤319150000+1145*x 6)
  (extra65:StableGuard63 x z)
  (e8gate:eighthGuard64 x z)
  (log:Bill x z):terminalPrices x z:=by
 unfold terminalPrices
 by_contra fail
 push Not at fail
 obtain ⟨direct,lead,even⟩:=fail
 rcases cut_disjunction row with cc | ⟨c,p,bb⟩
 ·exact expense_cut_d0 row hz short39 tight42 cc direct lead even extra65 e8gate log
 ·exact expense_cut_d1 row hz short39 tight42 c p bb direct lead even extra65 e8gate log
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
end UnitExpenseCut65
end ProofsFirstCharge69

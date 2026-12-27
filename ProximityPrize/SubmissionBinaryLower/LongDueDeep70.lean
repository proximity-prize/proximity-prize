import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.Price71
set_option linter.all false
set_option Elab.async false
section ProofsLLOneRoute73
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem LLFitOne73 {x:ℕ→ℚ} {z:ℚ} (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:LLOne73 x 0 0) : FitsBare69 x z := by
 obtain ⟨ye,plain,shift⟩:=pay
 unfold yDegree at ye
 unfold qDegree uDegree yDegree at plain shift
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 rcases div with cc|⟨c,p,bb⟩
 ·refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[shift,cc,gate.short41b,p16,p15,p14,p13,p11,p10,p9,p8,n3,n0]
  ·linarith only[p14,p16,gate.short41b,p15,cc,ye,p10,plain,n0,n1,p8,p9,p11,p13]
  ·linarith only[p15,cc,p14,p11,gate.cross3,p13,gate.short41b,p10,ye,n3,p16,p8,p9,n0,plain]
  ·linarith only[shift,gate.short41b,p9,p10,n0,p14,cc,p13,n3,p8,p16,p15,p11]
  ·linarith only[n0,p9,p15,n3,p11,gate.cross15,p8,ye,p10,plain,p16,base.hz,p14,p13,cc]
  ·linarith only[p15,gate.short41b,gate.cross3,p9,ye,p11,p8,cc,plain,p13,n3,p16,p10,n0,p14]
  ·linarith only[p13,p8,cc,n3,base.hz,gate.cross13,p11,p16,ye,p10,p9,p15,n0,plain,p14]
  ·linarith only[p15,p16,p10,p9,shift,p11,gate.short41b,n0,p13,cc,p8,p14,n3]
  ·linarith only[p16,p13,gate.cross18,p9,gate.cross13,p11,p10,cc,p14,p8,base.hz,n0,plain,p15,n1]
  ·linarith only[p15,p8,n3,p13,plain,p9,gate.cross13,p10,cc,p11,base.hz,n1,n0,p16,p14]
  ·linarith only[p10,n1,n0,p8,p11,plain,p9,gate.short41b,odd,p15,p14,cc,p13,p16,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left;linarith only[gate.cross13,ye,p11,p9,p8,n0,base.hz,p16,cc,p13,p10,p15,plain,p14,gate.cross15]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[p15,p,p14,n0,n3,p16,gate.short41b,p11,p10,shift,ye,p9,p13,c,bb]
  ·linarith only[p16,p15,ye,p13,gate.short41b,p11,n1,p12,p8,p10,p14,c,plain,p9,n0]
  ·linarith only[p13,n3,p16,p12,p8,ye,p10,gate.short41b,p15,p9,gate.cross3,n0,p14,plain,c,p11]
  ·linarith only[shift,n0,p11,p16,ye,p9,p13,p,p10,p15,bb,p14,gate.short41b,c,n3]
  ·linarith only[ye,p10,gate.cross15,p13,base.hz,p9,p14,p15,plain,p12,n0,gate.cross13,p16,p,c,p11]
  ·linarith only[ye,p8,p9,gate.short41b,p12,p13,p14,n3,p10,n0,plain,p11,p15,gate.cross3,p16,c]
  ·linarith only[gate.cross13,p12,plain,p15,c,p9,p14,ye,p16,base.hz,n0,n3,p10,p,p11,p13]
  ·linarith only[n3,p9,gate.short41b,n0,p16,ye,c,p11,p13,bb,p15,p10,p,p14,shift]
  ·linarith only[gate.cross15,p8,p9,p10,n0,p11,p12,p14,base.hz,p13,plain,c,gate.cross13,odd,p16,p15]
  ·linarith only[p16,bb,c,n0,p11,p14,p,p10,plain,base.hz,n3,p9,gate.cross13,p13,p15,ye]
  ·linarith only[c,p15,p11,n0,p9,plain,p16,gate.short41b,p13,p8,p14,p10,n1,odd,p12,le_max_left (x 6) (x 23),le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left;linarith only[c,p15,base.hz,gate.cross13,p12,p13,n0,p16,odd,p11,p9,p8,p14,plain,p10,gate.cross15]
theorem LLPriceOne73 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:LLOne73 x db (2*dt+du)) :
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨ye,plain,shift⟩:=pay
 unfold yDegree at ye
 unfold qDegree uDegree yDegree at plain shift
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 rcases div with cc|⟨c,p,bb⟩
 ·refine ⟨?_,?_,?_,?_⟩
  ·linarith only[shift,mv.un,mv.dn,mv.roof.lk,mv.roof.lbs,mv.roof.ldet,cc,p15,p9,p8,p16,gate.short41b,n0,p13,n1,n3,p14]
  ·linarith only[ye,p9,n1,p17,p15,p14,p11,p10,gate.short41b,p8,plain,n3]
  ·intro edb edt edu eix;left;linarith only[plain,mv.bn,ye,p10,n1,p11,p15,n3,gate.short41b,p9,p8,p17,p14]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad;exfalso;linarith only[shift,hbad,mv.roof.lbs,mv.roof.ldet,p15,mv.dn,p16,mv.un,p10,n3,p8,gate.short41b,cc,n1,p13,p14,mv.bn,n0,hn,l1,p9,gn]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[c,gate.short41b,p16,mv.roof.lbs,p13,p8,n0,n3,n1,mv.dn,mv.roof.ldet,p9,shift,mv.roof.lphi,mv.roof.lk,p15,p14,mv.un]
  ·linarith only[ye,p11,n1,p12,p13,p10,p14,plain,c,gate.short41b,p9,n3,p15,p16,p8]
  ·intro edb edt edu eix;left;linarith only[c,p,p10,fit.den,p9,p16,mv.bn,p14,p13,p15,base.hz,n3,p12,ye,n1,p11,plain]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad;exfalso;linarith only[mv.roof.lphi,n3,gate.short41b,p15,p9,p13,mv.bn,l1,n0,p16,gn,p14,mv.un,p,hn,ye,p10,shift,mv.roof.lbs,c,mv.roof.ldet,n1,mv.dn,hbad]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsLLOneRoute73

section ProofsLongDueDeep70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
-- LLRoute73
theorem LLFit69Deep {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:LLDeep70 x 0 0) : FitsBare69 x z := by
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
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,ye,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,ye,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,gate.cross15,ye,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,ye,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,ye,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,ye,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,cc,gate.short41b,gate.cross15,ye,ll]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,ye,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,ye,ll]
  ·left;linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,cc,gate.short41b,gate.cross15,ye,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,lt_of_lt_of_le ?_ (le_add_of_nonneg_right (le_max_left _ _)),?_⟩
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,ye,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,ye,ll]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.crossFour68,ye,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,ye,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,gate.cross15,ye,ll]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.crossFour68,ye,ll]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.crossFour68,ye,ll]
  ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,gate.short41b,c,p,bb,ye,ll]
  ·linarith only[n0,n1,p9,p11,p13,p14,p16,p17,c,p,bb,gate.short41b,gate.cross15,ye,ll]
  ·linarith only[n0,n3,p9,p11,p13,p14,p16,p17,c,p,bb,gate.short41b,ye,ll]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,c,p,bb,gate.short41b,ye,ll]
  ·left;linarith only[n0,n1,p9,p11,p13,p14,p16,p17,c,p,bb,gate.short41b,gate.cross15,ye,ll]
theorem LLPrice69Deep {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:LLDeep70 x db (2*dt+du))
 {cash:ℚ} (paid:cash≤back) (paid72:78*db+53*(2*dt+du)≤23*(x 10/2)+30*uDegree x-53*yDegree x-2*(qDegree x-x 14)-30*qDegree x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(yDegree x/4)+1*cash) :
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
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
  ·linarith only[mv.tn,n0,n1,n3,p9,p11,p13,p14,p15,p16,cc,gate.cross15,ye,mv.dn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.hm,ll]
  ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,ye,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,ye,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·right;right;right;right;right;linarith only[bound,paid,paid72,ye,ll,n0,n1,p8,p9,p10,p13,p14,p15,p16,cc,jn,ln,gn,gd,hbad,mv.roof.ldet,mv.roof.lbs,mv.floor71]
   ·linarith only[n3,p8,p10,p11,p13,p14,p15,p16,cc,gate.short41b,ye,mv.un,mv.sn,mv.ha,mv.hm,mv.bn,bound,hn,ln,l1,gn,hbad,ll]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_⟩
  ·linarith only[mv.tn,n0,n1,n3,p9,p11,p13,p14,p15,p16,c,p,bb,gate.cross15,ye,mv.dn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,ll]
  ·linarith only[n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,ye,mv.dn,mv.tn,mv.un,ll]
  ·intro eqdb eqdt eqdu eqix;left;linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,c,p,bb,ye,mv.dn,mv.tn,mv.un,mv.bn,ll]
  ·intro j l g jn hn jn1 ln l1 gn gd hbad
   constructor
   ·left;linarith only[bound,paid,paid72,ye,ll,n0,p9,p13,p14,p15,p16,c,p,bb,jn1,l1,gn,hbad,gate.short41b,mv.roof.ldet,mv.roof.lbs,mv.un,mv.sn,mv.ha,mv.floor71]
   ·linarith only[n3,p9,p10,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,ye,mv.un,mv.sn,mv.ha,mv.bn,bound,hn,ln,l1,gn,hbad,ll]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsLongDueDeep70

section ProofsLongDueShort70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
-- LLRoute73
theorem LLFit69Short {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:LLShort70 x 0 0) : FitsBare69 x z := by
 obtain ⟨ye,ll,paid71,cap73⟩:=pay
 unfold yDegree at ye
 unfold qDegree uDegree yDegree at ll paid71 cap73
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 rcases div with cc|⟨c,p,bb⟩
 ·refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,ye,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,ye,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.crossFour68,ye,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,ye,ll]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,gate.cross15,ye,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.crossFour68,ye,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.crossFour68,ye,ll]
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,ye,ll,paid71]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,gate.cross15,ll]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,cap73]
  ·linarith only[n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,cc,gate.short41b,ll,cap73,
    le_max_right (0:ℚ) (max (x 6) (x 23)),le_max_left (x 6) (x 23)]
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
 {cash:ℚ} (paid:cash≤back) (paid72:96*db+60*(2*dt+du)≤30*(x 10/2)+30*uDegree x-13*yDegree x-6*(qDegree x-x 14)-30*qDegree x+62*(x 4+x 5)-73*x 6+30*(-4) ∨ 441*db+285*(2*dt+du)≤135*(x 10/2)+150*uDegree x-75*yDegree x-21*(qDegree x-x 14)-150*qDegree x+276*(x 4+x 5)-350*x 6+150*(-4)+4*cash) :
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨ye,ll,paid71,cap73⟩:=pay
 unfold yDegree at ye
 unfold qDegree uDegree yDegree at ll paid71 cap73 paid72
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
    ·left;linarith only[bound,paid,ye,n0,n1,n3,p9,p13,p14,p15,p16,p8,cc,jn,l1,gn,gd,hbad,gate.crossFour68,mv.roof.ldet,mv.roof.lbs,mv.roof.lk,mv.un,mv.ht,mv.sn,mv.ha,paid72]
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
    ·left;linarith only[bound,paid,ye,n0,n1,n3,p9,p13,p14,p15,p16,c,p,bb,jn,l1,gn,gd,hbad,gate.crossFour68,mv.roof.ldet,mv.roof.lbs,mv.roof.lk,mv.un,mv.ht,mv.sn,mv.ha,paid72]
   ·linarith only[n3,p11,p13,p14,p15,p16,c,p,bb,gate.short41b,ye,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,bound,hn,ln,l1,gn,hbad,ll]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsLongDueShort70

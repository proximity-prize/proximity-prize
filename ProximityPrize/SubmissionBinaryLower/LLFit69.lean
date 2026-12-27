import ProximityPrize.SubmissionBinaryLower.LongDueShort70
import ProximityPrize.SubmissionBinaryLower.LongDueArc70
import ProximityPrize.SubmissionBinaryLower.LongDueLow70
import ProximityPrize.SubmissionBinaryLower.LongDueDeep70
import ProximityPrize.SubmissionBinaryLower.LongDueWide70
import ProximityPrize.SubmissionBinaryLower.LongDueBroad70
import ProximityPrize.SubmissionBinaryLower.LLBill69
import ProximityPrize.SubmissionBinaryLower.Bare69
set_option Elab.async false
set_option linter.all false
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
 rcases pay with pay|pay|pay|pay|pay|pay|pay
 ·exact LLFit69Narrow base gate pay
 ·exact LLFit69Short base gate pay.1
 ·exact LLFit69Arc base gate pay.1
 ·exact LLFit69Low base gate pay.1
 ·exact LLFit69Deep base gate pay.1
 ·exact LLFit69Wide base gate pay
 ·exact LLFit69Broad base gate pay
end ProximityPrize.SubmissionBinaryLower.T60

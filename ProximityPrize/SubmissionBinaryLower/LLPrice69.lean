import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.Work73
import ProximityPrize.SubmissionBinaryLower.LongDueShort70
import ProximityPrize.SubmissionBinaryLower.LongDueArc70
import ProximityPrize.SubmissionBinaryLower.LongDueLow70
import ProximityPrize.SubmissionBinaryLower.LongDueDeep70
import ProximityPrize.SubmissionBinaryLower.LongDueWide70
import ProximityPrize.SubmissionBinaryLower.LongDueBroad70
import ProximityPrize.SubmissionBinaryLower.LLBill69
import ProximityPrize.SubmissionBinaryLower.Bare69
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem LLPrice69Narrow {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (pay:LLNarrow70 x z db (2*dt+du) dt cash) (paid:cash≤back) :
 PriceShape72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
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
 unfold sRow qDegree at s
 rcases div with cc|⟨c,p,bb⟩
 ·refine ⟨?_,?_,?_⟩
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (1328280595300/9687287 : ℚ) ≤ 160000 := by
    linarith only [n0, n1, n3, p8, p10, p11, p14, p15, p17, mv.dn, mv.un, mv.sn, mv.ht, mv.ha, mv.hb, gate.crossFour68, ye, ll]
   linarith only [margin]
  ·have margin : x 4 + (72620450/5209 : ℚ) ≤ 15000 := by
    linarith only [n1, n3, p8, p9, p10, p11, p14, p15, p17, mv.dn, mv.tn, mv.un, gate.short41b, ye, ll]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (158619156000/53 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, p17, mv.dn, mv.tn, mv.un, ye, ll, res, paid]
   linarith only [margin]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_⟩
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (1339831876525/9687287 : ℚ) ≤ 160000 := by
    linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, mv.dn, mv.un, mv.sn, mv.ht, mv.ha, gate.crossFour68, ye, ll, c, p, bb]
   linarith only [margin]
  ·have margin : x 4 + (72927350/5209 : ℚ) ≤ 15000 := by
    linarith only [n1, n3, p9, p10, p11, p13, p14, p15, p16, mv.dn, mv.tn, mv.un, gate.short41b, ye, ll, c, p, bb]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (165358168500/53 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, mv.dn, mv.tn, mv.un, ye, ll, res, c, p, bb, paid]
   linarith only [margin]

theorem LLPrice69Core {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (pay:LLBill69 x z db (2*dt+du) dt cash) (paid:cash≤back) :
 PriceShape72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 rcases pay with pay|pay|pay|pay|pay|pay|pay
 ·exact LLPrice69Narrow gate fit mv bound pay paid
 ·exact LLPrice69Short gate fit mv bound pay
 ·exact LLPrice69Arc gate fit mv bound pay
 ·exact LLPrice69Low gate fit mv bound pay
 ·exact LLPrice69Deep gate fit mv bound pay
 ·exact LLPrice69Wide gate fit mv bound pay
 ·exact LLPrice69Broad gate fit mv bound pay

theorem LLPrice69 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (pay:LLPaid73 x z db (2*dt+du) dt cash) (paid:cash≤back) :
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have old:=LLPrice69Core gate fit mv bound pay.old paid
 refine ⟨.inl old.span,old.few,old.unit,?_⟩
 intro j l g jn jt jm ln lm gn gd hbad
 obtain ⟨cases73,side⟩:=work73 gate fit mv bound (.inl (pay.mono paid)) j l g jn jt jm ln lm gn gd (by linarith only [hbad])
 refine ⟨?_,side⟩
 rcases cases73 with w|w|w|w|w
 ·left;linarith only [w]
 ·right;left;linarith only [w]
 ·right;right;left;linarith only [w]
 ·right;right;right;left;linarith only [w]
 ·right;right;right;right;right;linarith only [w]
end ProximityPrize.SubmissionBinaryLower.T60

import ProximityPrize.SubmissionBinaryLower.LLBill69
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.Work73
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem LLFit69Broad {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
 (pay:LLBroad70 x 0 0) : FitsBare69 x z := by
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
 unfold sRow qDegree at s
 rcases div with cc|⟨c,p,bb⟩
 ·refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·have margin : x 4+x 5 + (1609900/129 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p8, p9, p10, p11, p14, p15, p17, gate.short41b, ye, paid71]
   linarith only [margin]
  ·have margin : x 6 + (1049600/169 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, gate.short41b, ye, ll]
   linarith only [margin]
  ·linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, p17, gate.crossFour68, ye, paid71]
  ·linarith only [n0, p8, p9, p10, p11, p14, p15, p17, gate.short41b, ye, ll, paid71]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, gate.short41b, gate.cross15, ye, ll]
  ·linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, p17, gate.crossFour68, ye, paid71]
  ·linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, p17, gate.crossFour68, ye, paid71]
  ·have margin : x 1+3*(x 4+x 5) + (3459793/327 : ℚ) ≤ 343800 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, p17, gate.short41b, ye, ll, paid71]
   linarith only [margin]
  ·linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, p17, gate.short41b, gate.cross15, ye, ll, cc]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (18063830/129 : ℚ) ≤ 163308 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, p17, gate.short41b, ye, paid71, cc]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (449837/13 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, gate.short41b, ye, ll]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, p17, gate.short41b, gate.cross15, ye, ll, cc]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·have margin : x 4+x 5 + (3731675/258 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.short41b, ye, paid71, c, p, bb]
   linarith only [margin]
  ·have margin : x 6 + (1561475/169 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, ye, ll, c, p, bb]
   linarith only [margin]
  ·linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, ye, paid71, c, p, bb]
  ·linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, ye, ll, paid71, c, p, bb]
  ·linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, gate.crossFour68, ye, ll, c, p, bb]
  ·linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, ye, paid71, c, p, bb]
  ·linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, ye, paid71, c, p, bb]
  ·have margin : x 1+3*(x 4+x 5) + (19838347/1308 : ℚ) ≤ 343800 := by
    linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, ye, ll, paid71, c, p, bb]
   linarith only [margin]
  ·linarith only [n0, n1, p9, p11, p12, p13, p14, p16, gate.short41b, gate.crossFour68, ye, ll, c, p, bb]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (18325910/129 : ℚ) ≤ 163308 := by
    linarith only [n0, n3, p9, p11, p12, p13, p14, p16, gate.short41b, ye, paid71, c, p, bb]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (1305079/26 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, gate.short41b, ye, ll, c, p, bb]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, n1, p9, p11, p12, p13, p14, p16, gate.short41b, gate.crossFour68, ye, ll, c, p, bb]

theorem LLPrice69Broad {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:LLBroad70 x db (2*dt+du)) :
 PriceShape72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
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
 unfold sRow qDegree at s
 rcases div with cc|⟨c,p,bb⟩
 ·refine ⟨?_,?_,?_⟩
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (1722609151225/12063414 : ℚ) ≤ 160000 := by
    linarith only [n0, n1, n3, p8, p11, p14, p15, p17, mv.dn, mv.un, mv.sn, mv.ht, mv.ha, mv.hb, mv.roof.low, gate.crossFour68, ye, paid71]
   linarith only [margin]
  ·have margin : x 4 + (11653900/833 : ℚ) ≤ 15000 := by
    linarith only [n1, n3, p8, p9, p10, p11, p14, p15, p17, mv.dn, mv.tn, mv.un, gate.short41b, ye, paid71]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (2611772000/1 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, p17, mv.bn, mv.dn, mv.tn, mv.un, ye, paid71]
   linarith only [margin]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_⟩
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (7121631603025/48253656 : ℚ) ≤ 160000 := by
    linarith only [n0, n1, n3, p11, p13, p14, p15, p16, mv.dn, mv.un, mv.sn, mv.ht, mv.ha, mv.hb, mv.roof.low, gate.crossFour68, ye, paid71, c, p, bb]
   linarith only [margin]
  ·have margin : x 4 + (23819675/1666 : ℚ) ≤ 15000 := by
    linarith only [n1, n3, p9, p10, p11, p13, p14, p15, p16, mv.dn, mv.tn, mv.un, gate.short41b, ye, paid71, c, p, bb]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (3123647000/1 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, mv.bn, mv.dn, mv.tn, mv.un, ye, paid71, c, p, bb]
   linarith only [margin]

end ProximityPrize.SubmissionBinaryLower.T60

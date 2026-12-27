import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.EdgeBill70
import ProximityPrize.SubmissionBinaryLower.Work73

set_option Elab.async false

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit2 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
 (pay:EdgeLine2 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,ll,row2_42⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row2_42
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
  ·have margin : x 4+x 5 + (4104654591/308000 : ℚ) ≤ 19000 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll, row2_42]
   linarith only [margin]
  ·have margin : x 6 + (3129550/349 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll]
   linarith only [margin]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, ll, row2_42]
  ·linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll, row2_42]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short41b, gate.crossFour68, lo, ll]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, ll, row2_42]
  ·linarith only [n0, p8, p9, p10, p11, p14, p15, gate.cross15, gate.crossFour68, lo, ll, row2_42]
  ·have margin : x 1+3*(x 4+x 5) + (900496571/77000 : ℚ) ≤ 343800 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll, row2_42]
   linarith only [margin]
  ·linarith only [n0, n1, p9, p10, p11, p13, p15, p16, p17, odd, gate.short41b, gate.crossFour68, lo, ll, cc]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (256237540733/2464000 : ℚ) ≤ 163308 := by
    linarith only [n0, p9, p10, p11, p13, p15, p16, p17, odd, gate.short41b, lo, ll, row2_42, cc]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (7705731/349 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, gate.short41b, lo, ll]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, n1, p9, p10, p11, p13, p15, p16, p17, odd, gate.short41b, gate.crossFour68, lo, ll, cc]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·have margin : x 4+x 5 + (21230633957/1232000 : ℚ) ≤ 19000 := by
    linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, lo, ll, row2_42, c, p]
   linarith only [margin]
  ·have margin : x 6 + (4526275/349 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, gate.short41b, lo, ll, c, p]
   linarith only [margin]
  ·linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, ll, row2_42, c, p]
  ·linarith only [n0, p8, p9, p10, p11, p13, p15, p16, gate.short41b, lo, ll, row2_42, c, p]
  ·linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, gate.short41b, gate.crossFour68, lo, ll, c, p]
  ·linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, gate.crossFour68, lo, ll, row2_42, c, p]
  ·linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, gate.crossFour68, lo, ll, row2_42, c, p]
  ·have margin : x 1+3*(x 4+x 5) + (24222619973/1232000 : ℚ) ≤ 343800 := by
    linarith only [n0, p8, p9, p10, p11, p13, p15, p16, gate.short41b, lo, ll, row2_42, c, p]
   linarith only [margin]
  ·linarith only [n0, n1, p8, p9, p10, p11, p12, p13, p15, p16, gate.short41b, gate.crossFour68, lo, ll, c, bb]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (256237540733/2464000 : ℚ) ≤ 163308 := by
    linarith only [n0, p9, p10, p11, p12, p13, p15, p16, gate.short41b, lo, ll, row2_42, c, p, bb]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (14242404/349 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, p17, gate.short41b, lo, ll, c, p]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, n1, p8, p9, p10, p11, p12, p13, p15, p16, gate.short41b, gate.crossFour68, lo, ll, c, bb]

theorem edgePrice2 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine2 x db (2*dt+du)) :
 PriceShape72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,ll,row2_42⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row2_42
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
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (111710792955/752797 : ℚ) ≤ 160000 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, lo, ll, row2_42]
   linarith only [margin]
  ·have margin : x 4 + (41272654591/2868000 : ℚ) ≤ 15000 := by
    linarith only [n1, p8, p9, p10, p11, p14, p15, mv.dn, mv.tn, mv.un, gate.short41b, lo, ll, row2_42]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (262763348777/80 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, mv.bn, mv.dn, mv.tn, mv.un, lo, ll, row2_42]
   linarith only [margin]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_⟩
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (470903249785/3011188 : ℚ) ≤ 160000 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, lo, ll, row2_42, c, p]
   linarith only [margin]
  ·have margin : x 4 + (56634211319/3824000 : ℚ) ≤ 15000 := by
    linarith only [n1, p9, p10, p11, p13, p14, p15, p16, mv.dn, mv.tn, mv.un, gate.short41b, lo, ll, row2_42, c, p]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (5032491115451/1280 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, mv.bn, mv.dn, mv.tn, mv.un, lo, ll, row2_42, c, p]
   linarith only [margin]

end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit3 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
 (pay:EdgeLine3 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,row4_83⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row4_83
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 unfold sRow qDegree at s
 rcases div with cc|⟨c,p,bb⟩
 ·exfalso
  linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, gate.short41b, hi, row4_83]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  exfalso
  linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, gate.short41b, hi, row4_83, c, p]

theorem edgePrice3 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine3 x db (2*dt+du)) :
 PriceShape72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,row4_83⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row4_83
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 unfold sRow qDegree at s
 rcases div with cc|⟨c,p,bb⟩
 ·exfalso
  linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, mv.dn, mv.tn, mv.un, gate.short41b, hi, row4_83]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  exfalso
  linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, mv.dn, mv.tn, mv.un, gate.short41b, hi, row4_83, c, p]

end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit4 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
 (pay:EdgeLine4 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,base7,row4_83,boost⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll base7 row4_83 boost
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
  ·have margin : x 4+x 5 + (719507275/44286 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.short41b, hi, row4_83]
   linarith only [margin]
  ·have margin : x 6 + (33104769502/2628895 : ℚ) ≤ 19800 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, hi, row4_83, boost]
   linarith only [margin]
  ·linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, hi, row4_83]
  ·linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, hi, row4_83, boost]
  ·linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, gate.crossFour68, hi, row4_83, boost]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.crossFour68, hi, row4_83, boost]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.short41b, gate.crossFour68, hi, row4_83]
  ·have margin : x 1+3*(x 4+x 5) + (83628235987/5257790 : ℚ) ≤ 343800 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, hi, row4_83, boost]
   linarith only [margin]
  ·linarith only [n0, p9, p10, p11, p13, p14, p15, p16, p17, gate.short41b, gate.crossFour68, hi, row4_83, boost, cc]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (2976986125/22143 : ℚ) ≤ 163308 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, p17, gate.short41b, hi, row4_83, cc]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (147053061067/2628895 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, p17, gate.short41b, hi, row4_83, boost]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, p9, p10, p11, p13, p14, p15, p16, p17, gate.short41b, gate.crossFour68, hi, row4_83, boost, cc]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·have margin : x 4+x 5 + (406351850/22143 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.short41b, hi, row4_83, c, p]
   linarith only [margin]
  ·have margin : x 6 + (35909911822/2628895 : ℚ) ≤ 19800 := by
    linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, hi, row4_83, boost, c, p]
   linarith only [margin]
  ·linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, hi, row4_83, c, p]
  ·linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, hi, row4_83, boost, c, p]
  ·linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, gate.crossFour68, hi, row4_83, boost, c, p]
  ·linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, hi, row4_83, boost, c, p]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.short41b, gate.crossFour68, hi, row4_83, c, p]
  ·have margin : x 1+3*(x 4+x 5) + (54695522311/2628895 : ℚ) ≤ 343800 := by
    linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, hi, row4_83, boost, c, p]
   linarith only [margin]
  ·linarith only [n0, n1, p9, p10, p11, p13, p15, p16, gate.short41b, gate.crossFour68, hi, row4_83, boost, c, p, bb]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (434117381/3188 : ℚ) ≤ 163308 := by
    linarith only [n0, n1, n3, p9, p10, p11, p13, p15, p16, gate.short41b, hi, row4_83, c, p, bb]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (2457914706879/37736120 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p9, p10, p11, p13, p15, p16, gate.short41b, hi, row4_83, boost, c, p, bb]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, n1, p9, p10, p11, p13, p15, p16, gate.short41b, gate.crossFour68, hi, row4_83, boost, c, p, bb]

theorem edgePrice4 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine4 x db (2*dt+du)) :
 PriceShape72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,base7,row4_83,boost⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll base7 row4_83 boost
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
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (2069883965/13394 : ℚ) ≤ 160000 := by
    linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, hi, row4_83]
   linarith only [margin]
  ·have margin : x 4 + (6205403275/421822 : ℚ) ≤ 15000 := by
    linarith only [n1, n3, p8, p9, p10, p11, p14, p15, mv.dn, mv.tn, mv.un, gate.short41b, hi, row4_83]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (10482751324232/2793 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, mv.bn, mv.dn, mv.tn, mv.un, hi, row4_83, boost]
   linarith only [margin]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_⟩
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (1062900910/6697 : ℚ) ≤ 160000 := by
    linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, hi, row4_83, c, p]
   linarith only [margin]
  ·have margin : x 4 + (3149299850/210911 : ℚ) ≤ 15000 := by
    linarith only [n1, n3, p9, p10, p11, p13, p14, p15, p16, mv.dn, mv.tn, mv.un, gate.short41b, hi, row4_83, c, p]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (3817759882534/931 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, mv.bn, mv.dn, mv.tn, mv.un, hi, row4_83, boost, c, p]
   linarith only [margin]

end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit5 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
 (pay:EdgeLine5 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,base7,row4_83,boost⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll base7 row4_83 boost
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
  ·have margin : x 4+x 5 + (13277047169475/926585656 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.short41b, base7, row4_83]
   linarith only [margin]
  ·have margin : x 6 + (10217076642/863425 : ℚ) ≤ 19800 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, hi, base7, boost]
   linarith only [margin]
  ·linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, hi, row4_83]
  ·linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, base7, row4_83, boost]
  ·linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, gate.crossFour68, hi, base7, boost]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.crossFour68, hi, row4_83, boost]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, hi, base7, row4_83]
  ·have margin : x 1+3*(x 4+x 5) + (716435718786179/48369867166 : ℚ) ≤ 343800 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, base7, row4_83, boost]
   linarith only [margin]
  ·linarith only [n0, p9, p10, p11, p13, p15, p16, odd, gate.short41b, gate.crossFour68, hi, base7, row4_83, boost, cc]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (5177766536219/42953100 : ℚ) ≤ 163308 := by
    linarith only [n0, n3, p9, p10, p11, p13, p15, p16, odd, gate.short41b, hi, base7, row4_83, cc]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (41258890869/863425 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, p17, gate.short41b, hi, base7, boost]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, p9, p10, p11, p13, p15, p16, odd, gate.short41b, gate.crossFour68, hi, base7, row4_83, boost, cc]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·have margin : x 4+x 5 + (26853521115625/1767265112 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.short41b, base7, row4_83, c, p]
   linarith only [margin]
  ·have margin : x 6 + (10761341317/863425 : ℚ) ≤ 19800 := by
    linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, hi, base7, boost, c, p]
   linarith only [margin]
  ·linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, hi, row4_83, c, p]
  ·linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, base7, row4_83, boost, c, p]
  ·linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, gate.crossFour68, hi, base7, boost, c, p]
  ·linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, hi, row4_83, boost, c, p]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, hi, base7, row4_83, c, p]
  ·have margin : x 1+3*(x 4+x 5) + (762780815969333/46028334566 : ℚ) ≤ 343800 := by
    linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, base7, row4_83, boost, c, p]
   linarith only [margin]
  ·linarith only [n0, p9, p10, p11, p12, p13, p15, p16, gate.crossFour68, hi, base7, row4_83, boost, c, p, bb]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (326525447/2708 : ℚ) ≤ 163308 := by
    linarith only [n0, n3, p8, p9, p10, p11, p13, p15, p16, gate.short41b, hi, base7, c, p, bb]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (178932613551/3453700 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, p8, p9, p10, p11, p13, p15, p16, gate.short41b, hi, base7, boost, c, p, bb]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, p9, p10, p11, p12, p13, p15, p16, gate.crossFour68, hi, base7, row4_83, boost, c, p, bb]

theorem edgePrice5 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine5 x db (2*dt+du)) :
 PriceShape72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,base7,row4_83,boost⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll base7 row4_83 boost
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
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (1941944765/13394 : ℚ) ≤ 160000 := by
    linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, hi, row4_83]
   linarith only [margin]
  ·have margin : x 4 + (5992171275/421822 : ℚ) ≤ 15000 := by
    linarith only [n1, n3, p8, p9, p10, p11, p14, p15, mv.dn, mv.tn, mv.un, gate.short41b, hi, row4_83]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (41307912320744/13965 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, mv.bn, mv.dn, mv.tn, mv.un, hi, row4_83, boost]
   linarith only [margin]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_⟩
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (1006592110/6697 : ℚ) ≤ 160000 := by
    linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, hi, row4_83, c, p]
   linarith only [margin]
  ·have margin : x 4 + (3055451850/210911 : ℚ) ≤ 15000 := by
    linarith only [n1, n3, p9, p10, p11, p13, p14, p15, p16, mv.dn, mv.tn, mv.un, gate.short41b, hi, row4_83, c, p]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (15830062363198/4655 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, mv.bn, mv.dn, mv.tn, mv.un, hi, row4_83, boost, c, p]
   linarith only [margin]

end ProximityPrize.SubmissionBinaryLower.T60
end

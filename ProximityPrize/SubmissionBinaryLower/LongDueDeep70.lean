import ProximityPrize.SubmissionBinaryLower.LLBill69
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.Work73
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem LLFit69Deep {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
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
 unfold sRow qDegree at s
 rcases div with cc|⟨c,p,bb⟩
 ·refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·have margin : x 4+x 5 + (2492075/224 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p8, p9, p10, p11, p14, p15, p17, gate.short41b, ye, ll]
   linarith only [margin]
  ·have margin : x 6 + (1344675/157 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, gate.short41b, ye, ll]
   linarith only [margin]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, p17, gate.crossFour68, ye, ll, paid71]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, gate.short41b, ye, ll]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, gate.short41b, gate.cross15, ye, ll]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, p17, gate.crossFour68, ye, ll, paid71]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, p17, gate.crossFour68, ye, ll, paid71]
  ·have margin : x 1+3*(x 4+x 5) + (9856095/628 : ℚ) ≤ 343800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, gate.short41b, ye, ll]
   linarith only [margin]
  ·linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, p17, gate.short41b, gate.cross15, ye, ll, cc]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (15953355/112 : ℚ) ≤ 163308 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, p17, gate.short41b, ye, ll, cc]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (7725076/157 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, gate.short41b, ye, ll]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, p17, gate.short41b, gate.cross15, ye, ll, cc]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·have margin : x 4+x 5 + (21420675/1792 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.short41b, ye, ll, c, p, bb]
   linarith only [margin]
  ·have margin : x 6 + (12241475/1256 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, ye, ll, c, p, bb]
   linarith only [margin]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, ye, ll, paid71, c, p, bb]
  ·linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, ye, ll, c, p, bb]
  ·linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, gate.crossFour68, ye, ll, c, p, bb]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, ye, ll, paid71, c, p, bb]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, ye, ll, paid71, c, p, bb]
  ·have margin : x 1+3*(x 4+x 5) + (86031683/5024 : ℚ) ≤ 343800 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, ye, ll, c, p, bb]
   linarith only [margin]
  ·linarith only [n0, n1, p9, p11, p13, p14, p16, p17, gate.short41b, gate.crossFour68, ye, ll, c, p, bb]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (12016703/84 : ℚ) ≤ 163308 := by
    linarith only [n0, n3, p9, p11, p13, p14, p16, p17, gate.short41b, ye, ll, c, p, bb]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (8683072/157 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, gate.short41b, ye, ll, c, p, bb]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, n1, p9, p11, p13, p14, p16, p17, gate.short41b, gate.crossFour68, ye, ll, c, p, bb]

theorem LLPrice69Deep {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:LLDeep70 x db (2*dt+du)) :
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
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (434770735268575/3076536128 : ℚ) ≤ 160000 := by
    linarith only [n0, n3, p8, p11, p14, p15, p17, mv.dn, mv.un, mv.sn, mv.ht, mv.ha, mv.hb, mv.roof.low, gate.crossFour68, ye, ll, paid71]
   linarith only [margin]
  ·have margin : x 4 + (3691882283/269312 : ℚ) ≤ 15000 := by
    linarith only [n3, p8, p9, p10, p11, p14, p15, p17, mv.dn, mv.tn, mv.un, gate.short41b, ye, ll, paid71]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (1297001864625/526 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n3, p8, p9, p10, p11, p14, p15, p17, mv.bn, mv.dn, mv.tn, mv.un, ye, ll, paid71]
   linarith only [margin]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_⟩
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (10610674692511525/73836867072 : ℚ) ≤ 160000 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, mv.dn, mv.un, mv.sn, mv.ht, mv.ha, gate.crossFour68, ye, ll, paid71, c, p, bb]
   linarith only [margin]
  ·have margin : x 4 + (29925112067/2154496 : ℚ) ≤ 15000 := by
    linarith only [n3, p9, p10, p11, p13, p14, p15, p16, mv.dn, mv.tn, mv.un, gate.short41b, ye, ll, paid71, c, p, bb]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (11448674389625/4208 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, mv.bn, mv.dn, mv.tn, mv.un, ye, ll, paid71, c, p, bb]
   linarith only [margin]

end ProximityPrize.SubmissionBinaryLower.T60

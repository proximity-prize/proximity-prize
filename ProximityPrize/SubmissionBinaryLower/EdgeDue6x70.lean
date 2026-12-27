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
theorem edgeFit6 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
 (pay:EdgeLine6 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,base7,row4_83,row6_11683⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll base7 row4_83 row6_11683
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
  ·have margin : x 4+x 5 + (516910765/34527 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.short41b, lo, base7]
   linarith only [margin]
  ·have margin : x 6 + (12573475/4233 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short63, lo, base7]
   linarith only [margin]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, base7, row4_83, row6_11683]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short63, lo, base7]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short63, gate.cross15, lo, base7]
  ·linarith only [n0, p8, p9, p10, p11, p14, p15, gate.crossFour68, ll, base7, row4_83, row6_11683]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, base7, row4_83, row6_11683]
  ·have margin : x 1+3*(x 4+x 5) + (757286279/84660 : ℚ) ≤ 343800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short63, lo, base7]
   linarith only [margin]
  ·linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, odd, gate.short41b, gate.cross15, lo, base7, cc]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (271861563110931759/2406824415460 : ℚ) ≤ 163308 := by
    linarith only [n0, n3, p9, p10, p11, p13, p15, p16, odd, gate.short41b, base7, row4_83, row6_11683, cc]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (2369448/415 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, gate.short63, lo, base7]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, odd, gate.short41b, gate.cross15, lo, base7, cc]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·have margin : x 4+x 5 + (263765559520175/16933165192 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.short41b, base7, row4_83, c, p]
   linarith only [margin]
  ·have margin : x 6 + (170599885/32844 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, lo, base7, c, p]
   linarith only [margin]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, base7, row4_83, row6_11683, c, p]
  ·linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, lo, base7, c, p]
  ·linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, gate.cross15, lo, base7, c, p]
  ·linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, ll, base7, row4_83, row6_11683, c, p]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, base7, row4_83, row6_11683, c, p]
  ·have margin : x 1+3*(x 4+x 5) + (7630344497/656880 : ℚ) ≤ 343800 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, lo, base7, c, p]
   linarith only [margin]
  ·linarith only [n0, n1, p9, p10, p11, p12, p13, p15, p16, gate.short41b, gate.cross15, lo, base7, c, p, bb]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (5376235639/46036 : ℚ) ≤ 163308 := by
    linarith only [n0, n3, p8, p9, p10, p12, p13, p15, p16, p17, gate.short41b, hi, base7, c, bb]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (266677003/15640 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p9, p10, p11, p13, p15, p16, p17, odd, gate.short41b, lo, base7, c, p]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, n1, p9, p10, p11, p12, p13, p15, p16, gate.short41b, gate.cross15, lo, base7, c, p, bb]

theorem edgePrice6 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine6 x db (2*dt+du)) :
 PriceShape72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,base7,row4_83,row6_11683⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll base7 row4_83 row6_11683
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
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (732121053141143/5303198706 : ℚ) ≤ 160000 := by
    linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, row4_83, row6_11683]
   linarith only [margin]
  ·have margin : x 4 + (478113565773325/34458433432 : ℚ) ≤ 15000 := by
    linarith only [n1, n3, p8, p9, p10, p11, p14, p15, mv.dn, mv.tn, mv.un, gate.short41b, base7, row4_83]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (14772882808183214125/6027839949 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, mv.bn, mv.dn, mv.tn, mv.un, ll, row4_83, row6_11683]
   linarith only [margin]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_⟩
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (763164992409017/5296373274 : ℚ) ≤ 160000 := by
    linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, row4_83, row6_11683, c, p]
   linarith only [margin]
  ·have margin : x 4 + (963395821632175/68090693384 : ℚ) ≤ 15000 := by
    linarith only [n1, n3, p9, p10, p11, p13, p14, p15, p16, mv.dn, mv.tn, mv.un, gate.short41b, base7, row4_83, c, p]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (213218208805085535125/72228673608 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, mv.bn, mv.dn, mv.tn, mv.un, ll, row4_83, row6_11683, c, p]
   linarith only [margin]

end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit7 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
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
 unfold sRow qDegree at s
 rcases div with cc|⟨c,p,bb⟩
 ·refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·have margin : x 4+x 5 + (10930175/677 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll]
   linarith only [margin]
  ·have margin : x 6 + (1254975/161 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll]
   linarith only [margin]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, ll, row6_11683]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short41b, gate.cross15, lo, ll]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, ll, row6_11683]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, ll, row6_11683]
  ·have margin : x 1+3*(x 4+x 5) + (9507243/644 : ℚ) ≤ 343800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll]
   linarith only [margin]
  ·linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, odd, gate.short41b, gate.crossFour68, lo, ll, cc]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (1242289404415/11013872 : ℚ) ≤ 163308 := by
    linarith only [n0, n3, p9, p10, p11, p13, p15, p16, odd, gate.short41b, lo, ll, row6_11683, cc]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (3879620/161 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, gate.short41b, lo, ll]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, odd, gate.short41b, gate.crossFour68, lo, ll, cc]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·have margin : x 4+x 5 + (45512575/2708 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.short41b, lo, ll, c, p]
   linarith only [margin]
  ·have margin : x 6 + (6811775/644 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, lo, ll, c, p]
   linarith only [margin]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, ll, row6_11683, c, p]
  ·linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, lo, ll, c, p]
  ·linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, gate.crossFour68, lo, ll, c, p]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, ll, row6_11683, c, p]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, ll, row6_11683, c, p]
  ·have margin : x 1+3*(x 4+x 5) + (46701647/2576 : ℚ) ≤ 343800 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, lo, ll, c, p]
   linarith only [margin]
  ·linarith only [n0, n1, p9, p10, p11, p12, p13, p15, p16, gate.short41b, gate.crossFour68, lo, ll, c, p, bb]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (5142281395025/45138898 : ℚ) ≤ 163308 := by
    linarith only [n0, n3, p9, p10, p11, p12, p13, p15, p16, gate.short41b, ll, row6_11683, c, p, bb]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (49486105/1288 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, gate.short41b, lo, ll, c, p, bb]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, n1, p9, p10, p11, p12, p13, p15, p16, gate.short41b, gate.crossFour68, lo, ll, c, p, bb]

theorem edgePrice7 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine7 x db (2*dt+du)) :
 PriceShape72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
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
 unfold sRow qDegree at s
 rcases div with cc|⟨c,p,bb⟩
 ·refine ⟨?_,?_,?_⟩
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (849567326675/5989067 : ℚ) ≤ 160000 := by
    linarith only [n0, n3, p8, p9, p10, p11, p14, p15, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, lo, ll, row6_11683]
   linarith only [margin]
  ·have margin : x 4 + (25502175/1829 : ℚ) ≤ 15000 := by
    linarith only [n1, n3, p8, p9, p10, p11, p14, p15, mv.dn, mv.tn, mv.un, gate.short41b, lo, ll]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (67452941783000/24609 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, mv.bn, mv.dn, mv.tn, mv.un, lo, ll, row6_11683]
   linarith only [margin]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_⟩
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (3546285420875/23956268 : ℚ) ≤ 160000 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, lo, ll, row6_11683, c, p]
   linarith only [margin]
  ·have margin : x 4 + (387979262725/27139584 : ℚ) ≤ 15000 := by
    linarith only [n3, p9, p10, p11, p13, p14, p15, p16, mv.dn, mv.tn, mv.un, gate.short41b, lo, ll, row6_11683, c, p]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (2053886563250/631 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, mv.bn, mv.dn, mv.tn, mv.un, lo, ll, row6_11683, c, p]
   linarith only [margin]

end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit8 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
 (pay:EdgeLine8 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,row8_29,row8_32⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row8_29 row8_32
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
  ·have margin : x 4+x 5 + (416925867969594/27999842221 : ℚ) ≤ 19000 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, hi, row8_29, row8_32]
   linarith only [margin]
  ·have margin : x 6 + (173568940450/11849879 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short41b, hi, row8_32]
   linarith only [margin]
  ·linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, hi, row8_29]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short41b, hi, row8_32]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.crossFour68, hi, row8_29, row8_32]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.crossFour68, hi, row8_29, row8_32]
  ·linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, hi, row8_29]
  ·have margin : x 1+3*(x 4+x 5) + (1173664255721077/55999684442 : ℚ) ≤ 343800 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, hi, row8_29, row8_32]
   linarith only [margin]
  ·linarith only [n0, n1, p9, p10, p11, p13, p15, p16, odd, gate.short41b, gate.crossFour68, hi, row8_29, row8_32, cc]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (10883341583064735/83241833488 : ℚ) ≤ 163308 := by
    linarith only [n0, n1, p9, p10, p11, p13, p15, p16, odd, gate.short41b, hi, row8_29, row8_32, cc]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (792975488657/11849879 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, gate.short41b, hi, row8_32]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, n1, p9, p10, p11, p13, p15, p16, odd, gate.short41b, gate.crossFour68, hi, row8_29, row8_32, cc]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·have margin : x 4+x 5 + (773952167343425/50403336148 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.short41b, row8_29, row8_32, c, p]
   linarith only [margin]
  ·have margin : x 6 + (177646420250/11849879 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, hi, row8_32, c, p]
   linarith only [margin]
  ·linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, row8_29, c, p]
  ·linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, hi, row8_32, c, p]
  ·linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, hi, row8_29, row8_32, c, p]
  ·linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, row8_29, row8_32, c, p]
  ·linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, row8_29, c, p]
  ·have margin : x 1+3*(x 4+x 5) + (609356173795825/27999842221 : ℚ) ≤ 343800 := by
    linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, hi, row8_29, row8_32, c, p]
   linarith only [margin]
  ·linarith only [n0, n1, p9, p10, p11, p12, p13, p15, p16, gate.crossFour68, hi, row8_29, row8_32, c, p, bb]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (14873003877461097/111999368884 : ℚ) ≤ 163308 := by
    linarith only [n0, p9, p10, p11, p12, p13, p15, p16, gate.short41b, hi, row8_29, row8_32, c, p, bb]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (821598438506/11849879 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p9, p10, p11, p12, p13, p15, p16, odd, gate.short41b, hi, row8_32, c, p]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, n1, p9, p10, p11, p12, p13, p15, p16, gate.crossFour68, hi, row8_29, row8_32, c, p, bb]

theorem edgePrice8 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine8 x db (2*dt+du)) :
 PriceShape72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,row8_29,row8_32⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row8_29 row8_32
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
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (2079373609386485/14794071531 : ℚ) ≤ 160000 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, hi, row8_29, row8_32]
   linarith only [margin]
  ·have margin : x 4 + (1809423139085594/128299618221 : ℚ) ≤ 15000 := by
    linarith only [n1, p8, p9, p10, p11, p14, p15, mv.dn, mv.tn, mv.un, gate.short41b, hi, row8_29, row8_32]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (4116578406319859/1567184 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, mv.bn, mv.dn, mv.tn, mv.un, hi, row8_29, row8_32]
   linarith only [margin]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_⟩
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (8327732719180495/59176286124 : ℚ) ≤ 160000 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, lo, row8_29, row8_32, c, p]
   linarith only [margin]
  ·have margin : x 4 + (2979756557471425/210897851796 : ℚ) ≤ 15000 := by
    linarith only [n1, n3, p9, p10, p11, p13, p14, p15, p16, mv.dn, mv.tn, mv.un, gate.short41b, row8_29, row8_32, c, p]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (16869845266646953/6268736 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, mv.bn, mv.dn, mv.tn, mv.un, lo, row8_29, row8_32, c, p]
   linarith only [margin]

end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit9 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
 (pay:EdgeLine9 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,ll,row8_32,row9_83,boost⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row8_32 row9_83 boost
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
  ·have margin : x 4+x 5 + (1835525/364 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll]
   linarith only [margin]
  ·have margin : x 6 + (1845659120522/182550435 : ℚ) ≤ 19800 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, lo, row8_32, boost]
   linarith only [margin]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, ll, row9_83]
  ·linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, ll, row8_32, boost]
  ·linarith only [n0, p8, p9, p10, p11, p14, p15, gate.cross15, lo, ll, row8_32, boost]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, ll, row9_83]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.short41b, gate.cross15, lo, ll]
  ·have margin : x 1+3*(x 4+x 5) + (42844018487/29565163 : ℚ) ≤ 343800 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll, row8_32]
   linarith only [margin]
  ·linarith only [n0, p9, p10, p11, p13, p15, p16, p17, odd, gate.cross15, lo, ll, row8_32, boost, cc]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (20798105/182 : ℚ) ≤ 163308 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, p17, gate.short41b, lo, ll, cc]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (1338840430268903/28616568411 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, p17, gate.short41b, ll, row8_32, boost]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, p9, p10, p11, p13, p15, p16, p17, odd, gate.cross15, lo, ll, row8_32, boost, cc]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·have margin : x 4+x 5 + (5149275/728 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.short41b, lo, ll, c, p]
   linarith only [margin]
  ·have margin : x 6 + (636331890862/60850145 : ℚ) ≤ 19800 := by
    linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, lo, row8_32, boost, c, p]
   linarith only [margin]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, ll, row9_83, c, p]
  ·linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, ll, row8_32, boost, c, p]
  ·linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.cross15, lo, ll, row8_32, boost, c, p]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, ll, row9_83, c, p]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.short41b, gate.cross15, lo, ll, c, p]
  ·have margin : x 1+3*(x 4+x 5) + (781988570937/236521304 : ℚ) ≤ 343800 := by
    linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, lo, ll, row8_32, c, p]
   linarith only [margin]
  ·linarith only [n0, p8, p9, p10, p11, p12, p15, p16, gate.cross15, lo, ll, row8_32, boost, c, p, bb]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (41959431/364 : ℚ) ≤ 163308 := by
    linarith only [n0, n3, p8, p9, p10, p11, p13, p15, p16, gate.short41b, lo, ll, c, p, bb]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (5982860613331557/120596220632 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, p8, p9, p10, p11, p13, p15, p16, gate.short41b, ll, row8_32, boost, c, p, bb]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, p8, p9, p10, p11, p12, p15, p16, gate.cross15, lo, ll, row8_32, boost, c, p, bb]

theorem edgePrice9 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine9 x db (2*dt+du)) :
 PriceShape72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,ll,row8_32,row9_83,boost⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row8_32 row9_83 boost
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
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (18378768955/132022 : ℚ) ≤ 160000 := by
    linarith only [n0, n3, p8, p9, p10, p11, p14, p15, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, lo, ll, row9_83]
   linarith only [margin]
  ·have margin : x 4 + (2056696597/149312 : ℚ) ≤ 15000 := by
    linarith only [n3, p8, p9, p10, p11, p14, p15, mv.dn, mv.tn, mv.un, gate.short41b, lo, ll, row9_83]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (76251634162625/30753 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, mv.bn, mv.dn, mv.tn, mv.un, lo, ll, row9_83, boost]
   linarith only [margin]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_⟩
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (9432848135/66011 : ℚ) ≤ 160000 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, lo, ll, row9_83, c, p]
   linarith only [margin]
  ·have margin : x 4 + (1044579209/74656 : ℚ) ≤ 15000 := by
    linarith only [n3, p9, p10, p11, p13, p14, p15, p16, mv.dn, mv.tn, mv.un, gate.short41b, lo, ll, row9_83, c, p]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (114243772320625/41004 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, p9, p10, p11, p13, p14, p15, p16, mv.bn, mv.dn, mv.tn, mv.un, lo, ll, row9_83, boost, c, p]
   linarith only [margin]

end ProximityPrize.SubmissionBinaryLower.T60
end

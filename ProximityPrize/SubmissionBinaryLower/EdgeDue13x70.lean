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
theorem edgeFit13 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
 (pay:EdgeLine13 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,ll,row12_29⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row12_29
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
  ·have margin : x 4+x 5 + (4430875540/252937 : ℚ) ≤ 19000 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, gate.short63, lo, row12_29]
   linarith only [margin]
  ·have margin : x 6 + (84800/411 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short63, lo, ll]
   linarith only [margin]
  ·linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, row12_29]
  ·linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short63, lo, ll, row12_29]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short63, gate.cross22, lo, ll]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, ll, row12_29]
  ·linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, row12_29]
  ·have margin : x 1+3*(x 4+x 5) + (1251912922511/305062918 : ℚ) ≤ 343800 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short63, lo, ll, row12_29]
   linarith only [margin]
  ·linarith only [n0, p9, p10, p11, p13, p15, p16, p17, odd, gate.short63, gate.cross15, lo, ll, row12_29, cc]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (3274937756665/23443696 : ℚ) ≤ 163308 := by
    linarith only [n0, n1, p9, p10, p11, p13, p15, p16, odd, gate.short41b, lo, ll, row12_29, cc]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (985385/137 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, gate.short63, lo, ll]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, p9, p10, p11, p13, p15, p16, p17, odd, gate.short63, gate.cross15, lo, ll, row12_29, cc]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·have margin : x 4+x 5 + (4460725360/252937 : ℚ) ≤ 19000 := by
    linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, gate.short63, lo, row12_29, c, p]
   linarith only [margin]
  ·have margin : x 6 + (2896525/3288 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, gate.short63, lo, ll, c, p]
   linarith only [margin]
  ·linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, row12_29, c, p]
  ·linarith only [n0, p8, p9, p10, p11, p13, p15, p16, gate.short63, lo, ll, row12_29, c, p]
  ·linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, gate.short63, gate.cross15, lo, ll, c, p]
  ·linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, ll, row12_29, c, p]
  ·linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, row12_29, c, p]
  ·have margin : x 1+3*(x 4+x 5) + (775481174548/152531459 : ℚ) ≤ 343800 := by
    linarith only [n0, p8, p9, p10, p11, p13, p15, p16, gate.short63, lo, ll, row12_29, c, p]
   linarith only [margin]
  ·linarith only [n0, p8, p9, p10, p11, p12, p13, p15, p16, gate.short63, gate.cross15, lo, ll, row12_29, c, bb]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (4964270026835/35508959 : ℚ) ≤ 163308 := by
    linarith only [n0, n1, p9, p10, p11, p12, p13, p15, p16, gate.short41b, ll, row12_29, c, p, bb]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (11201395/1096 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, gate.short63, lo, ll, c, p, bb]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, p8, p9, p10, p11, p12, p13, p15, p16, gate.short63, gate.cross15, lo, ll, row12_29, c, bb]

theorem edgePrice13 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine13 x db (2*dt+du)) :
 PriceShape72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,ll,row12_29⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row12_29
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
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (5804146125/42223 : ℚ) ≤ 160000 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, lo, ll, row12_29]
   linarith only [margin]
  ·have margin : x 4 + (69900373050/4888393 : ℚ) ≤ 15000 := by
    linarith only [n1, p8, p9, p10, p11, p14, p15, mv.dn, mv.tn, mv.un, gate.short41b, lo, ll, row12_29]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (1043053526925/443 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, mv.bn, mv.dn, mv.tn, mv.un, lo, ll, row12_29]
   linarith only [margin]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_⟩
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (258715830025/1857812 : ℚ) ≤ 160000 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, lo, ll, row12_29, c, p]
   linarith only [margin]
  ·have margin : x 4 + (1543808328045/107544646 : ℚ) ≤ 15000 := by
    linarith only [n1, p9, p10, p11, p13, p14, p15, p16, mv.dn, mv.tn, mv.un, gate.short41b, lo, ll, row12_29, c, p]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (4436024478615/1772 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, mv.bn, mv.dn, mv.tn, mv.un, lo, ll, row12_29, c, p]
   linarith only [margin]

end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit14 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
 (pay:EdgeLine14 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,row14_83⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row14_83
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
  ·have margin : x 4+x 5 + (47033950/2747 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll]
   linarith only [margin]
  ·have margin : x 6 + (1340875/198 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll]
   linarith only [margin]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, ll, row14_83]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short41b, gate.cross15, lo, ll]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, ll, row14_83]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, ll, row14_83]
  ·have margin : x 1+3*(x 4+x 5) + (973817/72 : ℚ) ≤ 343800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll]
   linarith only [margin]
  ·linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, odd, gate.short41b, gate.cross15, lo, ll, cc]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (454267277329/3133904 : ℚ) ≤ 163308 := by
    linarith only [n0, n3, p9, p10, p11, p13, p15, p16, odd, gate.short41b, lo, ll, row14_83, cc]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (897917/22 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, gate.short41b, lo, ll]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, odd, gate.short41b, gate.cross15, lo, ll, cc]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·have margin : x 4+x 5 + (377550975/21976 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p8, p9, p10, p11, p13, p15, p16, gate.short41b, lo, ll, c, p]
   linarith only [margin]
  ·have margin : x 6 + (22733375/3168 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, gate.short41b, lo, ll, c, p]
   linarith only [margin]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, ll, row14_83, c, p]
  ·linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, gate.short41b, lo, ll, c, p]
  ·linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, gate.short41b, gate.cross15, lo, ll, c, p]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, ll, row14_83, c, p]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, ll, row14_83, c, p]
  ·have margin : x 1+3*(x 4+x 5) + (16143997/1152 : ℚ) ≤ 343800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, gate.short41b, lo, ll, c, p]
   linarith only [margin]
  ·linarith only [n0, n1, p9, p10, p11, p12, p13, p15, p16, gate.short41b, gate.cross15, lo, ll, c, p, bb]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (162028572683955905/1057183206567 : ℚ) ≤ 163308 := by
    linarith only [base.hz, n0, n3, p12, p13, p16, p17, odd, gate.short41b, gate.crossFour68, hi, ll, row14_83, c, bb]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (15031947/352 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p9, p10, p11, p13, p15, p16, p17, odd, gate.short41b, lo, ll, c, p]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, n1, p9, p10, p11, p12, p13, p15, p16, gate.short41b, gate.cross15, lo, ll, c, p, bb]

theorem edgePrice14 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine14 x db (2*dt+du)) :
 PriceShape72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,row14_83⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row14_83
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
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (132827948405/956018 : ℚ) ≤ 160000 := by
    linarith only [n0, n3, p8, p9, p10, p11, p14, p15, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, lo, ll, row14_83]
   linarith only [margin]
  ·have margin : x 4 + (82125950/5819 : ℚ) ≤ 15000 := by
    linarith only [n1, n3, p8, p9, p10, p11, p14, p15, mv.dn, mv.tn, mv.un, gate.short41b, lo, ll]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (1174639335875/471 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, mv.bn, mv.dn, mv.tn, mv.un, lo, ll, row14_83]
   linarith only [margin]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_⟩
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (467904898240/3346063 : ℚ) ≤ 160000 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, lo, ll, row14_83, c, p]
   linarith only [margin]
  ·have margin : x 4 + (658286975/46552 : ℚ) ≤ 15000 := by
    linarith only [n1, n3, p8, p9, p10, p11, p13, p15, p16, mv.dn, mv.tn, mv.un, gate.short41b, lo, ll, c, p]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (9678861975875/3768 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, mv.bn, mv.dn, mv.tn, mv.un, lo, ll, row14_83, c, p]
   linarith only [margin]

end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit15 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
 (pay:EdgeLine15 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,ll,row15_29⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row15_29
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
  ·have margin : x 4+x 5 + (33580088580/1897583 : ℚ) ≤ 19000 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, gate.short63, lo, row15_29]
   linarith only [margin]
  ·have margin : x 6 + (372800/411 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short63, lo, ll]
   linarith only [margin]
  ·linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, row15_29]
  ·linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short63, lo, ll, row15_29]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short63, gate.cross15, lo, ll]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, ll, row15_29]
  ·linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, row15_29]
  ·have margin : x 1+3*(x 4+x 5) + (6645423069115/1379138258 : ℚ) ≤ 343800 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short63, lo, ll, row15_29]
   linarith only [margin]
  ·linarith only [n0, p9, p10, p11, p13, p15, p16, p17, odd, gate.short63, gate.cross15, lo, ll, row15_29, cc]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (14858645686481/105221648 : ℚ) ≤ 163308 := by
    linarith only [n0, n1, p9, p10, p11, p13, p15, p16, odd, gate.short41b, lo, ll, row15_29, cc]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (1416233/137 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, gate.short63, lo, ll]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, p9, p10, p11, p13, p15, p16, p17, odd, gate.short63, gate.cross15, lo, ll, row15_29, cc]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·have margin : x 4+x 5 + (33803388930/1897583 : ℚ) ≤ 19000 := by
    linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, gate.short63, lo, row15_29, c, p]
   linarith only [margin]
  ·have margin : x 6 + (6224275/3288 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, gate.short63, lo, ll, c, p]
   linarith only [margin]
  ·linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, row15_29, c, p]
  ·linarith only [n0, p8, p9, p10, p11, p13, p15, p16, gate.short63, lo, ll, row15_29, c, p]
  ·linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, gate.short63, gate.cross15, lo, ll, c, p]
  ·linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, ll, row15_29, c, p]
  ·linarith only [n0, n1, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, row15_29, c, p]
  ·have margin : x 1+3*(x 4+x 5) + (17043642201155/2758276516 : ℚ) ≤ 343800 := by
    linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short63, lo, ll, row15_29, c, p]
   linarith only [margin]
  ·linarith only [n0, p8, p9, p10, p11, p12, p15, p16, gate.short63, gate.cross15, lo, ll, row15_29, c, p, bb]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (30542882090254/212492629 : ℚ) ≤ 163308 := by
    linarith only [n0, n1, p9, p10, p11, p12, p13, p15, p16, gate.short41b, ll, row15_29, c, p, bb]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (16179709/1096 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, gate.short63, lo, ll, c, p, bb]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, p8, p9, p10, p11, p12, p15, p16, gate.short63, gate.cross15, lo, ll, row15_29, c, p, bb]

theorem edgePrice15 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine15 x db (2*dt+du)) :
 PriceShape72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,ll,row15_29⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row15_29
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
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (7906953718915/56411353 : ℚ) ≤ 160000 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, lo, ll, row15_29]
   linarith only [margin]
  ·have margin : x 4 + (3480846993522/242001913 : ℚ) ≤ 15000 := by
    linarith only [n1, p8, p9, p10, p11, p14, p15, mv.dn, mv.tn, mv.un, gate.short41b, lo, ll, row15_29]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (25540211101335/9967 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, mv.bn, mv.dn, mv.tn, mv.un, lo, ll, row15_29]
   linarith only [margin]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_⟩
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (32031767358685/225645412 : ℚ) ≤ 160000 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, lo, ll, row15_29, c, p]
   linarith only [margin]
  ·have margin : x 4 + (6988624152579/484003826 : ℚ) ≤ 15000 := by
    linarith only [n1, p9, p10, p11, p13, p14, p15, p16, mv.dn, mv.tn, mv.un, gate.short41b, lo, ll, row15_29, c, p]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (108083149928565/39868 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, mv.bn, mv.dn, mv.tn, mv.un, lo, ll, row15_29, c, p]
   linarith only [margin]

end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit1 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
 (pay:EdgeLine1 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,row1_83,row2_42,boost⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row1_83 row2_42 boost
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 unfold sRow qDegree at s
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only [directObjective, leadingObjective, evenObjective47] at op1 op2 op3
 rcases div with cc|⟨c,p,bb⟩
 ·exfalso
  linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, gate.short41b, hi, boost]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  exfalso
  linarith only [n0, n1, n3, p8, p9, p10, p11, p13, p14, p15, p16, gate.short41b, boost, c, p]

theorem edgePrice1 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine1 x db (2*dt+du)) :
 PriceShape72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,row1_83,row2_42,boost⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row1_83 row2_42 boost
 have div:=cut_disjunction base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.Predicate0 at n0;unfold terminalSmall.Predicate1 at n1;unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8;unfold terminalSmall.Predicate9 at p9;unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11;unfold terminalSmall.Predicate12 at p12;unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14;unfold terminalSmall.Predicate15 at p15;unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 unfold sRow qDegree at s
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only [directObjective, leadingObjective, evenObjective47] at op1 op2 op3
 rcases div with cc|⟨c,p,bb⟩
 ·exfalso
  linarith only [n0, n1, n3, p8, p9, p10, p11, p14, p15, mv.dn, mv.tn, mv.un, gate.short41b, hi, boost]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  exfalso
  linarith only [n0, n1, n3, p8, p9, p10, p11, p13, p14, p15, p16, mv.dn, mv.tn, mv.un, gate.short41b, boost, c, p]

end ProximityPrize.SubmissionBinaryLower.T60
end

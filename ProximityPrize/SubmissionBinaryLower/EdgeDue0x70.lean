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
theorem edgeFit0 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
 (pay:EdgeLine0 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,ll,boost⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll boost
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
  linarith only [n0, n1, p8, p9, p10, p11, p15, p17, odd, s, gate.short63, ll, boost]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  exfalso
  linarith only [n0, n1, p8, p9, p10, p11, p13, p15, odd, s, gate.short63, ll, boost, bb]

theorem edgePrice0 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine0 x db (2*dt+du)) :
 PriceShape72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,ll,boost⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll boost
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
  linarith only [n0, n1, p8, p9, p10, p11, p15, odd, mv.dn, mv.tn, mv.un, gate.short63, fit.high, ll, boost]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  exfalso
  linarith only [n0, n1, p8, p9, p10, p11, p15, odd, mv.dn, mv.tn, mv.un, gate.short63, fit.high, ll, boost]

end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit10 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
 (pay:EdgeLine10 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,row10_30,row10_83⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row10_30 row10_83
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
  ·have margin : x 4+x 5 + (40446875/11448 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p8, p9, p10, p11, p15, odd, gate.short41b, lo, ll]
   linarith only [margin]
  ·have margin : x 6 + (7423850/711 : ℚ) ≤ 19800 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, hi, row10_30]
   linarith only [margin]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, ll, row10_83]
  ·linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll, row10_30]
  ·linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, gate.cross15, lo, ll, row10_30]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, ll, row10_83]
  ·linarith only [n0, n3, p8, p9, p10, p11, p15, odd, gate.short41b, gate.cross15, lo, ll]
  ·have margin : x 1+3*(x 4+x 5) + (72109217/226098 : ℚ) ≤ 343800 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll, row10_30]
   linarith only [margin]
  ·linarith only [n0, p9, p10, p11, p13, p15, p16, p17, odd, gate.short41b, gate.cross15, hi, ll, row10_30, cc]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (722752529/5724 : ℚ) ≤ 163308 := by
    linarith only [n0, n3, p9, p10, p11, p13, p15, p16, p17, odd, gate.short41b, hi, ll, cc]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (4368609/79 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, gate.short41b, hi, row10_30]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, p9, p10, p11, p13, p15, p16, p17, odd, gate.short41b, gate.cross15, hi, ll, row10_30, cc]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·have margin : x 4+x 5 + (40446875/11448 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p8, p9, p10, p11, p15, odd, gate.short41b, lo, ll]
   linarith only [margin]
  ·have margin : x 6 + (7531340/711 : ℚ) ≤ 19800 := by
    linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, hi, row10_30, c, p]
   linarith only [margin]
  ·linarith only [n0, n3, p8, p9, p10, p11, p13, p15, p16, gate.crossFour68, lo, ll, row10_83, c, p]
  ·linarith only [n0, p8, p9, p10, p11, p13, p15, p16, gate.short41b, lo, ll, row10_30, c, p]
  ·linarith only [n0, p8, p9, p10, p11, p13, p15, p16, gate.short41b, gate.cross15, lo, ll, row10_30, c, p]
  ·linarith only [n0, n3, p8, p9, p10, p11, p13, p15, p16, gate.crossFour68, lo, ll, row10_83, c, p]
  ·linarith only [n0, n3, p8, p9, p10, p11, p15, odd, gate.short41b, gate.cross15, lo, ll]
  ·have margin : x 1+3*(x 4+x 5) + (145415707/452196 : ℚ) ≤ 343800 := by
    linarith only [n0, p8, p9, p10, p11, p13, p15, p16, gate.short41b, lo, ll, row10_30, c, p]
   linarith only [margin]
  ·linarith only [n0, p8, p9, p10, p11, p12, p15, p16, odd, gate.short41b, gate.cross15, hi, ll, row10_30, c, bb]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (722752529/5724 : ℚ) ≤ 163308 := by
    linarith only [n0, n3, p8, p9, p10, p11, p12, p15, p16, odd, gate.short41b, hi, ll, c, bb]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (222482823/3950 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p12, p13, p15, p16, gate.short41b, hi, row10_30, c, p]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, p8, p9, p10, p11, p12, p15, p16, odd, gate.short41b, gate.cross15, hi, ll, row10_30, c, bb]

theorem edgePrice10 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine10 x db (2*dt+du)) :
 PriceShape72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,row10_30,row10_83⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row10_30 row10_83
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
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (1524417425790/10873579 : ℚ) ≤ 160000 := by
    linarith only [n0, n3, p8, p9, p10, p11, p14, p15, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, lo, ll, row10_83]
   linarith only [margin]
  ·have margin : x 4 + (254951678579/18432480 : ℚ) ≤ 15000 := by
    linarith only [n3, p8, p9, p10, p11, p14, p15, mv.dn, mv.tn, mv.un, gate.short41b, lo, ll, row10_83]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (23186970877699900/9064047 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, mv.bn, mv.dn, mv.tn, mv.un, lo, ll, row10_30, row10_83]
   linarith only [margin]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_⟩
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (6107429769945/43494316 : ℚ) ≤ 160000 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, lo, ll, row10_83, c, p]
   linarith only [margin]
  ·have margin : x 4 + (2041565441989/147459840 : ℚ) ≤ 15000 := by
    linarith only [n3, p9, p10, p11, p13, p14, p15, p16, mv.dn, mv.tn, mv.un, gate.short41b, lo, ll, row10_83, c, p]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (23355909623018425/9064047 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, p9, p10, p11, p13, p14, p15, p16, mv.bn, mv.dn, mv.tn, mv.un, lo, ll, row10_30, row10_83, c, p]
   linarith only [margin]

end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit11 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
 (pay:EdgeLine11 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,ll,row11_83⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row11_83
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
  ·have margin : x 4+x 5 + (4737600/457 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll]
   linarith only [margin]
  ·have margin : x 6 + (2014400/301 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll]
   linarith only [margin]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, ll, row11_83]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short41b, gate.cross15, lo, ll]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, ll, row11_83]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, ll, row11_83]
  ·have margin : x 1+3*(x 4+x 5) + (4042055/301 : ℚ) ≤ 343800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll]
   linarith only [margin]
  ·linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, odd, gate.short41b, gate.cross15, lo, ll, cc]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (247474805/1828 : ℚ) ≤ 163308 := by
    linarith only [n0, n3, p8, p9, p10, p11, p13, p15, p16, odd, gate.short41b, lo, ll, cc]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (11094029/301 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, gate.short41b, lo, ll]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, n1, p8, p9, p10, p11, p13, p15, p16, odd, gate.short41b, gate.cross15, lo, ll, cc]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·have margin : x 4+x 5 + (9987075/914 : ℚ) ≤ 19000 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.short41b, lo, ll, c, p]
   linarith only [margin]
  ·have margin : x 6 + (4540675/602 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, lo, ll, c, p]
   linarith only [margin]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, ll, row11_83, c, p]
  ·linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, lo, ll, c, p]
  ·linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, gate.cross15, lo, ll, c, p]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, ll, row11_83, c, p]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, ll, row11_83, c, p]
  ·have margin : x 1+3*(x 4+x 5) + (34813915/2408 : ℚ) ≤ 343800 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, lo, ll, c, p]
   linarith only [margin]
  ·linarith only [n0, n1, p8, p9, p10, p11, p12, p15, p16, gate.short41b, gate.cross15, lo, ll, c, p, bb]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (247474805/1828 : ℚ) ≤ 163308 := by
    linarith only [n0, n3, p8, p9, p10, p11, p12, p15, p16, gate.short41b, lo, ll, c, p, bb]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (102646567/2408 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p12, p13, p15, p16, gate.short41b, lo, ll, c, p]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, n1, p8, p9, p10, p11, p12, p15, p16, gate.short41b, gate.cross15, lo, ll, c, p, bb]

theorem edgePrice11 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine11 x db (2*dt+du)) :
 PriceShape72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,ll,row11_83⟩:=pay
 unfold yDegree at lo
 unfold qDegree uDegree yDegree at ll row11_83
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
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (57844848345745/410654311 : ℚ) ≤ 160000 := by
    linarith only [n0, n3, p8, p9, p10, p11, p14, p15, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, lo, ll, row11_83]
   linarith only [margin]
  ·have margin : x 4 + (6442116172383/464407040 : ℚ) ≤ 15000 := by
    linarith only [n3, p8, p9, p10, p11, p14, p15, mv.dn, mv.tn, mv.un, gate.short41b, lo, ll, row11_83]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (3100021583337125/1166329 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, mv.bn, mv.dn, mv.tn, mv.un, lo, ll, row11_83]
   linarith only [margin]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_⟩
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (234317738786155/1642617244 : ℚ) ≤ 160000 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, lo, ll, row11_83, c, p]
   linarith only [margin]
  ·have margin : x 4 + (25964354383077/1857628160 : ℚ) ≤ 15000 := by
    linarith only [n3, p9, p10, p11, p13, p14, p15, p16, mv.dn, mv.tn, mv.un, gate.short41b, lo, ll, row11_83, c, p]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (13092676693685375/4665316 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, mv.bn, mv.dn, mv.tn, mv.un, lo, ll, row11_83, c, p]
   linarith only [margin]

end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
theorem edgeFit12 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard72 x z)
 (pay:EdgeLine12 x 0 0) : FitsBare69 x z := by
 obtain ⟨lo,hi,ll,row12_29,row12_83⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row12_29 row12_83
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
  ·have margin : x 4+x 5 + (981284423990/58776493 : ℚ) ≤ 19000 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll, row12_29]
   linarith only [margin]
  ·have margin : x 6 + (10521650/1859 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll]
   linarith only [margin]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, row12_29, row12_83]
  ·linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll, row12_29]
  ·linarith only [n0, n1, p8, p9, p10, p11, p14, p15, gate.short41b, gate.cross15, lo, ll]
  ·linarith only [n0, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, ll, row12_29, row12_83]
  ·linarith only [n0, n3, p8, p9, p10, p11, p14, p15, gate.crossFour68, lo, row12_29, row12_83]
  ·have margin : x 1+3*(x 4+x 5) + (1104676876757/117552986 : ℚ) ≤ 343800 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, gate.short41b, lo, ll, row12_29]
   linarith only [margin]
  ·linarith only [n0, p8, p9, p10, p11, p13, p14, p15, p16, gate.short41b, gate.cross15, lo, ll, row12_29, cc]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (14371386804235163/98132090736 : ℚ) ≤ 163308 := by
    linarith only [n0, n3, p9, p10, p11, p13, p15, p16, odd, gate.short41b, lo, row12_29, row12_83, cc]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (5348353/143 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p8, p9, p10, p11, p14, p15, p17, gate.short41b, lo, ll]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, p8, p9, p10, p11, p13, p14, p15, p16, gate.short41b, gate.cross15, lo, ll, row12_29, cc]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·have margin : x 4+x 5 + (1966034605913/117552986 : ℚ) ≤ 19000 := by
    linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, lo, ll, row12_29, c, p]
   linarith only [margin]
  ·have margin : x 6 + (10930850/1859 : ℚ) ≤ 19800 := by
    linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, lo, ll, c, p]
   linarith only [margin]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, row12_29, row12_83, c, p]
  ·linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, lo, ll, row12_29, c, p]
  ·linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, gate.short41b, gate.cross15, lo, ll, c, p]
  ·linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, ll, row12_29, row12_83, c, p]
  ·linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, gate.crossFour68, lo, row12_29, row12_83, c, p]
  ·have margin : x 1+3*(x 4+x 5) + (1140169833113/117552986 : ℚ) ≤ 343800 := by
    linarith only [n0, p9, p10, p11, p13, p14, p15, p16, gate.short41b, lo, ll, row12_29, c, p]
   linarith only [margin]
  ·linarith only [n0, p8, p9, p10, p11, p13, p15, p16, gate.short41b, gate.cross15, lo, ll, row12_29, c, p, bb]
  ·have margin : 2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5 + (9161844841419635357663/60574042558511760 : ℚ) ≤ 163308 := by
    linarith only [base.hz, n0, p11, p12, p13, p16, p17, odd, gate.short41b, gate.crossFour68, hi, row12_29, row12_83, c, bb]
   linarith only [margin]
  ·have margin : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5) + (5569321/143 : ℚ) ≤ 5*x 6 := by
    linarith only [n0, n1, p9, p10, p11, p12, p13, p15, p16, p17, gate.short41b, lo, ll, c, p]
   linarith only [margin, le_max_left (x 6) (x 23), le_max_right (0:ℚ) (max (x 6) (x 23))]
  ·left
   linarith only [n0, p8, p9, p10, p11, p13, p15, p16, gate.short41b, gate.cross15, lo, ll, row12_29, c, p, bb]

theorem edgePrice12 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeLine12 x db (2*dt+du)) :
 PriceShape72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 obtain ⟨lo,hi,ll,row12_29,row12_83⟩:=pay
 unfold yDegree at lo hi
 unfold qDegree uDegree yDegree at ll row12_29 row12_83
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
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (4833922244236975/34976079664 : ℚ) ≤ 160000 := by
    linarith only [n0, n3, p8, p9, p10, p11, p14, p15, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, lo, row12_29, row12_83]
   linarith only [margin]
  ·have margin : x 4 + (5188471355970/372991879 : ℚ) ≤ 15000 := by
    linarith only [n1, p8, p9, p10, p11, p14, p15, mv.dn, mv.tn, mv.un, gate.short41b, lo, ll, row12_29]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (164818448890806884750/67491831041 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, p8, p9, p10, p11, p14, p15, mv.bn, mv.dn, mv.tn, mv.un, lo, ll, row12_29, row12_83]
   linarith only [margin]
 ·unfold terminalSmall.Predicate33 at c;unfold terminalSmall.Predicate35 at p
  refine ⟨?_,?_,?_⟩
  ·have margin : 15*(db+dt+ix)+10*(x 4+dt)+ix + (9699216091231115/69952159328 : ℚ) ≤ 160000 := by
    linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, mv.tn, mv.un, mv.sn, mv.ha, gate.short41b, lo, row12_29, row12_83, c, p]
   linarith only [margin]
  ·have margin : x 4 + (10387339985739/745983758 : ℚ) ≤ 15000 := by
    linarith only [n1, p9, p10, p11, p13, p14, p15, p16, mv.dn, mv.tn, mv.un, gate.short41b, lo, ll, row12_29, c, p]
   linarith only [margin]
  ·intro eqdb eqdt eqdu eqix
   have margin : 341668128000 + (334663502798551126375/134983662082 : ℚ) ≤ 1100000*x 1+20000*back+1433000*x 4+1403000*x 5-1346750*x 6 := by
    linarith only [n0, p9, p10, p11, p13, p14, p15, p16, mv.bn, mv.dn, mv.tn, mv.un, lo, ll, row12_29, row12_83, c, p]
   linarith only [margin]

end ProximityPrize.SubmissionBinaryLower.T60
end

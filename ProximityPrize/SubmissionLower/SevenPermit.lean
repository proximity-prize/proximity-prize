import ProximityPrize.SubmissionLower.UpperSevenRates
import ProximityPrize.SubmissionLower.SevenSide11113
import ProximityPrize.SubmissionLower.SevenSide11113
import ProximityPrize.SubmissionLower.SevenSide11122
import ProximityPrize.SubmissionLower.SevenSide111112
import ProximityPrize.SubmissionLower.SevenSide1111111
import ProximityPrize.SubmissionLower.SevenBudget
import ProximityPrize.SubmissionLower.SevenApex
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
variable{k ι:Type} [Field k][Fintype ι][CharP k 2130706433]
 {pin msg:ι→k}{μ:ι→ℕ}{P:k[X][X]}{h n:ℕ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000
section
def price7_14_0_4:Rate:=
 ⟨7236498,1381750,690875,17927371,
  fun i=>([0,2216797607512,4433595429024,6991232598486,9431620615736,11843717574405,14212461085872][i]?).getD 0,
  fun _ i=>([0,2216797607512,4433595429024,6991232598486,9431620615736,11843717574405,14212461085872][i]?).getD 0,14212461181380⟩

theorem paid7_14_0_4:Paid7 price7_14_0_4 6 178305 132130:=
 checked7 (rows:=[⟨1236774,0,8763224⟩,⟨9999998,2072625,5854748⟩,⟨18618246,690875,7236498⟩,⟨20488424,2561053,0⟩,⟨29632703,1184952,4372517⟩,⟨38945990,690875,5854748⟩]) Kq

theorem cover7_14_0_4:price7_14_0_4.cover7 (dues7 4) 6 10000000 14 131709472=true:=
 by decide+kernel

theorem bill7_14_0_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*14≤n):
  1083941+2*132130*14≤(∑i,(14-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1083941) paid7_14_0_4 cover7_14_0_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_14_0_5:Rate:=
 ⟨5000000,0,2500000,17500000,
  fun i=>([0,2159690000000,4361935000000,6993955000000,9306229431795][i]?).getD 0,
  fun _ i=>([0,2159690000000,4361935000000,6993955000000,9306229431795][i]?).getD 0,9306230000000⟩

theorem paid7_14_0_5:Paid7 price7_14_0_5 4 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2500000,5000000⟩,⟨15000000,2500000,5000000⟩,⟨20408088,2397978,714147⟩]) Kq

theorem cover7_14_0_5:price7_14_0_5.cover7 (dues7 5) 4 10000000 14 122500000=true:=
 by decide+kernel

theorem bill7_14_0_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*14≤n):
  1083941+2*132130*14≤(∑i,(14-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1083941) paid7_14_0_5 cover7_14_0_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_14_0_6:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2159690000000,5242880000000][i]?).getD 0,
  fun _ i=>([0,2159690000000,5242880000000][i]?).getD 0,5285200000000⟩

theorem paid7_14_0_6:Paid7 price7_14_0_6 2 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨20000000,0,0⟩]) Kq

theorem cover7_14_0_6:price7_14_0_6.cover7 (dues7 6) 2 10000000 14 130000000=true:=
 by decide+kernel

theorem bill7_14_0_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤2)
  (hv:∀i j,j≤2→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*14≤n):
  1083941+2*132130*14≤(∑i,(14-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1083941) paid7_14_0_6 cover7_14_0_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_14_0_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0][i]?).getD 0,
  fun _ i=>([0][i]?).getD 0,0⟩

theorem paid7_14_0_7:Paid7 price7_14_0_7 0 178305 132130:=
 checked7 (rows:=[]) Kq

theorem cover7_14_0_7:price7_14_0_7.cover7 (dues7 7) 0 10000000 14 120000000=true:=
 by decide+kernel

theorem bill7_14_0_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤0)
  (hv:∀i j,j≤0→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*14≤n):
  1083941+2*132130*14≤(∑i,(14-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1083941) paid7_14_0_7 cover7_14_0_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_14_1_4:Rate:=
 ⟨7927374,2072625,0,17927373,
  fun i=>([0,2159690000000,4433595953312,6991233384918,9431621664312,11843718885125,14212462658736,16581206463461][i]?).getD 0,
  fun _ i=>([0,2159690000000,4433595953312,6991233384918,9431621664312,11843718885125,14212462658736,16581206463461][i]?).getD 0,16581206561430⟩

theorem paid7_14_1_4:Paid7 price7_14_1_4 7 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2072625,5854748⟩,⟨18618249,690875,7236498⟩,⟨20488428,2561053,0⟩,⟨29632708,1184952,4372517⟩,⟨38945996,690875,5854748⟩,⟨42653482,825079,3801977⟩]) Kq

theorem cover7_14_1_4:price7_14_1_4.cover7 (dues7 4) 7 10000000 14 131709486=true:=
 by decide+kernel

theorem bill7_14_1_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*14≤n):
  1083941+2*132130*14≤(∑i,(14-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1083941) paid7_14_1_4 cover7_14_1_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_14_1_5:Rate:=
 ⟨6666666,0,1666666,18333330,
  fun i=>([0,2159690000000,4501665822226,7269968754913,9479188259301,12114734396037][i]?).getD 0,
  fun _ i=>([0,2159690000000,4501665822226,7269968754913,9479188259301,12114734396037][i]?).getD 0,12114734540713⟩

theorem paid7_14_1_5:Paid7 price7_14_1_5 5 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,1666666,6666666⟩,⟨18377442,811277,8377445⟩,⟨23333331,1666666,3333333⟩,⟨26666665,1666666,3333333⟩]) Kq

theorem cover7_14_1_5:price7_14_1_5.cover7 (dues7 5) 5 10000000 14 124999980=true:=
 by decide+kernel

theorem bill7_14_1_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*14≤n):
  1083941+2*132130*14≤(∑i,(14-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1083941) paid7_14_1_5 cover7_14_1_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_14_1_6:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2159690000000,4781130000000,7927799912961][i]?).getD 0,
  fun _ i=>([0,2159690000000,4781130000000,7927799912961][i]?).getD 0,7927800000000⟩

theorem paid7_14_1_6:Paid7 price7_14_1_6 3 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨20000000,0,12431969⟩]) Kq

theorem cover7_14_1_6:price7_14_1_6.cover7 (dues7 6) 3 10000000 14 130000000=true:=
 by decide+kernel

theorem bill7_14_1_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤3)
  (hv:∀i j,j≤3→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*14≤n):
  1083941+2*132130*14≤(∑i,(14-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1083941) paid7_14_1_6 cover7_14_1_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_14_1_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2642599923535][i]?).getD 0,
  fun _ i=>([0,2642599923535][i]?).getD 0,2642600000000⟩

theorem paid7_14_1_7:Paid7 price7_14_1_7 1 178305 132130:=
 checked7 (rows:=[⟨0,0,12236015⟩]) Kq

theorem cover7_14_1_7:price7_14_1_7.cover7 (dues7 7) 1 10000000 14 120000000=true:=
 by decide+kernel

theorem bill7_14_1_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤1)
  (hv:∀i j,j≤1→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*14≤n):
  1083941+2*132130*14≤(∑i,(14-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1083941) paid7_14_1_7 cover7_14_1_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_14_2_4:Rate:=
 ⟨8042582,1957417,0,18042581,
  fun i=>([0,2159690000000,4452913800336,7014097962845,9492232786984,11919831043704,14303797285441,16687763502023,19071730278524][i]?).getD 0,
  fun _ i=>([0,2159690000000,4452913800336,7014097962845,9492232786984,11919831043704,14303797285441,16687763502023,19071730278524][i]?).getD 0,19071730278524⟩

theorem paid7_14_2_4:Paid7 price7_14_2_4 8 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,1957417,6085164⟩,⟨18695056,652472,7390109⟩,⟨20620096,2577511,0⟩,⟨28826051,1316647,4092640⟩,⟨32545103,1354006,1875961⟩,⟨41647561,902350,3530831⟩,⟨56689572,391483,6085164⟩]) Kq

theorem cover7_14_2_4:price7_14_2_4.cover7 (dues7 4) 8 10000000 14 132170318=true:=
 by decide+kernel

theorem bill7_14_2_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*14≤n):
  1080799+2*132130*14≤(∑i,(14-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1080799) paid7_14_2_4 cover7_14_2_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_14_2_5:Rate:=
 ⟨6666666,0,1666666,18333330,
  fun i=>([0,2159690000000,4501665822226,7130158628450,9479188259301,12114734396037,14470817357400][i]?).getD 0,
  fun _ i=>([0,2159690000000,4501665822226,7130158628450,9479188259301,12114734396037,14470817357400][i]?).getD 0,14537117288937⟩

theorem paid7_14_2_5:Paid7 price7_14_2_5 6 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,1666666,6666666⟩,⟨16666664,1666666,6666666⟩,⟨23333331,1666666,3333333⟩,⟨26666665,1666666,3333333⟩,⟨30000000,1666666,0⟩]) Kq

theorem cover7_14_2_5:price7_14_2_5.cover7 (dues7 5) 6 10000000 14 124999978=true:=
 by decide+kernel

theorem bill7_14_2_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*14≤n):
  1080799+2*132130*14≤(∑i,(14-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1080799) paid7_14_2_5 cover7_14_2_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_14_2_6:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2159690000000,4781130000000,7864320000000,10570399730922][i]?).getD 0,
  fun _ i=>([0,2159690000000,4781130000000,7864320000000,10570399730922][i]?).getD 0,10570400000000⟩

theorem paid7_14_2_6:Paid7 price7_14_2_6 4 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨30000000,0,0⟩,⟨23208636,2263788,4153482⟩]) Kq

theorem cover7_14_2_6:price7_14_2_6.cover7 (dues7 6) 4 10000000 14 130000000=true:=
 by decide+kernel

theorem bill7_14_2_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*14≤n):
  1080799+2*132130*14≤(∑i,(14-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1080799) paid7_14_2_6 cover7_14_2_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_14_2_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2159690000000,5242880000000][i]?).getD 0,
  fun _ i=>([0,2159690000000,5242880000000][i]?).getD 0,5285200000000⟩

theorem paid7_14_2_7:Paid7 price7_14_2_7 2 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨20000000,0,0⟩]) Kq

theorem cover7_14_2_7:price7_14_2_7.cover7 (dues7 7) 2 10000000 14 120000000=true:=
 by decide+kernel

theorem bill7_14_2_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤2)
  (hv:∀i j,j≤2→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*14≤n):
  1080799+2*132130*14≤(∑i,(14-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1080799) paid7_14_2_7 cover7_14_2_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_14_3_4:Rate:=
 ⟨7651098,1565934,391483,18042579,
  fun i=>([0,2159690000000,4452913276048,7014097176413,9492231738408,11919829732984,14303795712577,16687761667015,19071728181372,21455693627103][i]?).getD 0,
  fun _ i=>([0,2159690000000,4452913276048,7014097176413,9492231738408,11919829732984,14303795712577,16687761667015,19071728181372,21455693627103][i]?).getD 0,21455694144642⟩

theorem paid7_14_3_4:Paid7 price7_14_3_4 9 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,1957417,6085164⟩,⟨18695053,652472,7390109⟩,⟨20620092,2577511,0⟩,⟨28826046,1316647,4092640⟩,⟨32545097,1354006,1875961⟩,⟨41647554,902350,3530831⟩,⟨56689564,391483,6085164⟩,⟨53317711,717587,3019471⟩]) Kq

theorem cover7_14_3_4:price7_14_3_4.cover7 (dues7 4) 9 10000000 14 132170304=true:=
 by decide+kernel

theorem bill7_14_3_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*14≤n):
  1080799+2*132130*14≤(∑i,(14-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1080799) paid7_14_3_4 cover7_14_3_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_14_3_5:Rate:=
 ⟨7296591,0,1351704,18648294,
  fun i=>([0,2395536954206,4781129737856,7186610838525,9582147773631,12319995413878,14719423937268,17247993585471][i]?).getD 0,
  fun _ i=>([0,2395536954206,4791073908412,7186610862618,9582147816824,12319995413878,14719423937268,17247993585471][i]?).getD 0,17247993603540⟩

theorem paid7_14_3_5:Paid7 price7_14_3_5 7 178305 132130:=
 checked7 (rows:=[⟨5107681,0,4892318⟩,⟨9999999,0,10000000⟩,⟨17357432,1321283,7357433⟩,⟨24593181,1351704,4593183⟩,⟨26856449,1791850,2521638⟩,⟨30515397,1695299,0⟩,⟨50988634,450568,6395455⟩]) Kq

theorem cover7_14_3_5:price7_14_3_5.cover7 (dues7 5) 7 10000000 14 125944875=true:=
 by decide+kernel

theorem bill7_14_3_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*14≤n):
  1080799+2*132130*14≤(∑i,(14-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1080799) paid7_14_3_5 cover7_14_3_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_14_3_6:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2159690000000,4781130000000,7731563346609,10024010000000,13107200000000][i]?).getD 0,
  fun _ i=>([0,2159690000000,4781130000000,7731563346609,10024010000000,13107200000000][i]?).getD 0,13213000000000⟩

theorem paid7_14_3_6:Paid7 price7_14_3_6 5 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨16666668,3333333,3333333⟩,⟨30000000,0,10000000⟩,⟨50000000,0,0⟩]) Kq

theorem cover7_14_3_6:price7_14_3_6.cover7 (dues7 6) 5 10000000 14 130000000=true:=
 by decide+kernel

theorem bill7_14_3_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*14≤n):
  1080799+2*132130*14≤(∑i,(14-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1080799) paid7_14_3_6 cover7_14_3_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_14_3_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2159690000000,4781130000000,7927799912961][i]?).getD 0,
  fun _ i=>([0,2159690000000,4781130000000,7927799912961][i]?).getD 0,7927800000000⟩

theorem paid7_14_3_7:Paid7 price7_14_3_7 3 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨20000000,0,12431969⟩]) Kq

theorem cover7_14_3_7:price7_14_3_7.cover7 (dues7 7) 3 10000000 14 120000000=true:=
 by decide+kernel

theorem bill7_14_3_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤3)
  (hv:∀i j,j≤3→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*14≤n):
  1080799+2*132130*14≤(∑i,(14-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1080799) paid7_14_3_7 cover7_14_3_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_14_4_4:Rate:=
 ⟨8077017,1922982,0,18077017,
  fun i=>([0,2159689784031,4458687746091,7020931688047,9482658804633,11942580591689,14331096753089,16719612834674,19108128930127,21496645004436,23885161747162][i]?).getD 0,
  fun _ i=>([0,2159689784031,4458687746091,7020931688047,9482658804633,11942580591689,14331096753089,16719612834674,19108128930127,21496645004436,23885161747162][i]?).getD 0,23885162562100⟩

theorem paid7_14_4_4:Paid7 price7_14_4_4 10 178305 132130:=
 checked7 (rows:=[⟨0,0,9999999⟩,⟨9999999,1922982,6154035⟩,⟨18718010,640994,7436023⟩,⟨20577015,2500000,577017⟩,⟨28584946,1356010,4008985⟩,⟨30631893,1552214,686713⟩,⟨41346895,925446,3449786⟩,⟨50274825,664582,4683343⟩,⟨52954071,733689,2941188⟩,⟨69231806,384596,5384842⟩]) Kq

theorem cover7_14_4_4:price7_14_4_4.cover7 (dues7 4) 10 10000000 14 132308058=true:=
 by decide+kernel

theorem bill7_14_4_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*14≤n):
  1079860+2*132130*14≤(∑i,(14-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1079860) paid7_14_4_4 cover7_14_4_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_14_4_5:Rate:=
 ⟨7296591,0,1351704,18648294,
  fun i=>([0,2390564737856,4781129737856,7359711981159,9750276734770,12319995413878,14719423937268,17247993585471,19684689152336][i]?).getD 0,
  fun _ i=>([0,2390564737856,4781129737856,7359711981159,9750276734770,12319995413878,14719423962318,17247993585471,19684689152336][i]?).getD 0,19711992689760⟩

theorem paid7_14_4_5:Paid7 price7_14_4_5 8 178305 132130:=
 checked7 (rows:=[⟨4999999,0,5000000⟩,⟨9999999,0,10000000⟩,⟨21153078,1351704,3440103⟩,⟨21257756,2463513,1257754⟩,⟨26856449,1791850,2521638⟩,⟨30515397,1695299,0⟩,⟨50988634,450568,6395455⟩,⟨40000014,1243219,0⟩]) Kq

theorem cover7_14_4_5:price7_14_4_5.cover7 (dues7 5) 8 10000000 14 125944875=true:=
 by decide+kernel

theorem bill7_14_4_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*14≤n):
  1079860+2*132130*14≤(∑i,(14-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1079860) paid7_14_4_5 cover7_14_4_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_14_4_6:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2159690000000,4781130000000,7402570000000,10024010000000,13154222217520,15786349064940][i]?).getD 0,
  fun _ i=>([0,2159690000000,4781130000000,7402570000000,10024010000000,13154222217520,15786349064940][i]?).getD 0,15855600000000⟩

theorem paid7_14_4_6:Paid7 price7_14_4_6 6 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨20000000,0,10000000⟩,⟨30000000,0,10000000⟩,⟨27777780,2222222,0⟩,⟨32727285,1818181,0⟩]) Kq

theorem cover7_14_4_6:price7_14_4_6.cover7 (dues7 6) 6 10000000 14 130000000=true:=
 by decide+kernel

theorem bill7_14_4_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*14≤n):
  1079860+2*132130*14≤(∑i,(14-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1079860) paid7_14_4_6 cover7_14_4_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_14_4_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2159690000000,4781130000000,7402570000000,10522034274832][i]?).getD 0,
  fun _ i=>([0,2159690000000,4781130000000,7402570000000,10522034274832][i]?).getD 0,10570400000000⟩

theorem paid7_14_4_7:Paid7 price7_14_4_7 4 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨20000000,0,10000000⟩,⟨22857148,2857142,0⟩]) Kq

theorem cover7_14_4_7:price7_14_4_7.cover7 (dues7 7) 4 10000000 14 120000000=true:=
 by decide+kernel

theorem bill7_14_4_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 14 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*14≤n):
  1079860+2*132130*14≤(∑i,(14-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1079860) paid7_14_4_7 cover7_14_4_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

end
section
def price7_15_0_4:Rate:=
 ⟨5384373,2307813,1153906,16538277,
  fun i=>([0,2159690000000,4434480601186,6715551395757,8975425701189,11256496267223,13505774453351,15684200101676][i]?).getD 0,
  fun _ i=>([0,2159690000000,4434480601186,6715551395757,8975425701189,11256496267223,13505774453351,15690977096946][i]?).getD 0,15690977096946⟩

theorem paid7_15_0_4:Paid7 price7_15_0_4 7 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2067346,5865306⟩,⟨17692185,1153906,5384373⟩,⟨19999998,2179426,1282293⟩,⟨24871613,1666666,1538279⟩,⟨31537495,1153906,3076559⟩,⟨32899154,1272175,0⟩]) Kq

theorem cover7_15_0_4:price7_15_0_4.cover7 (dues7 4) 7 10000000 15 136153094=true:=
 by decide+kernel

theorem bill7_15_0_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  1125992+2*132130*15≤(∑i,(15-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1125992) paid7_15_0_4 cover7_15_0_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_15_0_5:Rate:=
 ⟨3314818,2246909,2219136,15533953,
  fun i=>([0,2159690000000,4319379522267,6554597667266,8761453014016,10921142910610][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6554597667266,8761453014016,10921143014016][i]?).getD 0,10921143014016⟩

theorem paid7_15_0_5:Paid7 price7_15_0_5 5 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999999,2753790,4492419⟩,⟨15561726,2219136,3314818⟩,⟨19999999,2219136,0⟩,⟨24419761,1666666,533954⟩]) Kq

theorem cover7_15_0_5:price7_15_0_5.cover7 (dues7 5) 5 10000000 15 124354945=true:=
 by decide+kernel

theorem bill7_15_0_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  1125992+2*132130*15≤(∑i,(15-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1125992) paid7_15_0_5 cover7_15_0_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_15_0_6:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2159690000000,4781130000000,7889712000000][i]?).getD 0,
  fun _ i=>([0,2159690000000,4781130000000,7889712000000][i]?).getD 0,7927800000000⟩

theorem paid7_15_0_6:Paid7 price7_15_0_6 3 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨18000000,4000000,0⟩]) Kq

theorem cover7_15_0_6:price7_15_0_6.cover7 (dues7 6) 3 10000000 15 140000000=true:=
 by decide+kernel

theorem bill7_15_0_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤3)
  (hv:∀i j,j≤3→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  1125992+2*132130*15≤(∑i,(15-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1125992) paid7_15_0_6 cover7_15_0_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_15_0_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2621440000000][i]?).getD 0,
  fun _ i=>([0,2621440000000][i]?).getD 0,2642600000000⟩

theorem paid7_15_0_7:Paid7 price7_15_0_7 1 178305 132130:=
 checked7 (rows:=[⟨10000000,0,0⟩]) Kq

theorem cover7_15_0_7:price7_15_0_7.cover7 (dues7 7) 1 10000000 15 130000000=true:=
 by decide+kernel

theorem bill7_15_0_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤1)
  (hv:∀i j,j≤1→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  1125992+2*132130*15≤(∑i,(15-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1125992) paid7_15_0_7 cover7_15_0_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_15_1_4:Rate:=
 ⟨5771514,2818990,704747,16476262,
  fun i=>([0,2159690000000,4190275871088,6703242976150,8960506695047,11217770076009,13536075041848,15635215157744,17921013650588][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6703242976150,8960506695047,11217770076009,13536075041848,15695765041848,17921013650588][i]?).getD 0,17921013650588⟩

theorem paid7_15_1_4:Paid7 price7_15_1_4 8 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3523737,2952524⟩,⟨17650838,1174579,5301682⟩,⟨19999995,2158754,1364983⟩,⟨25207391,1609838,1646745⟩,⟨28987042,1497842,0⟩,⟨32813291,1267404,0⟩,⟨46038588,704747,2952524⟩]) Kq

theorem cover7_15_1_4:price7_15_1_4.cover7 (dues7 4) 8 10000000 15 135905022=true:=
 by decide+kernel

theorem bill7_15_1_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  1117464+2*132130*15≤(∑i,(15-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1117464) paid7_15_1_4 cover7_15_1_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_15_1_5:Rate:=
 ⟨6152930,513736,1666666,17819594,
  fun i=>([0,2207761714112,4415523597218,7111806765444,9374918947648,11869110535869,14223613464263][i]?).getD 0,
  fun _ i=>([0,2207761714112,4415523597218,7111806765444,9374918947648,11869110535869,14223613530888][i]?).getD 0,14223613530888⟩

theorem paid7_15_1_5:Paid7 price7_15_1_5 6 178305 132130:=
 checked7 (rows:=[⟨1041086,0,8958912⟩,⟨9999998,2180402,5639194⟩,⟨17799750,1100123,7286016⟩,⟨20365252,2545656,0⟩,⟨26152929,1666666,2819597⟩,⟨30102744,1563919,616483⟩]) Kq

theorem cover7_15_1_5:price7_15_1_5.cover7 (dues7 5) 6 10000000 15 132945034=true:=
 by decide+kernel

theorem bill7_15_1_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  1117464+2*132130*15≤(∑i,(15-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1117464) paid7_15_1_5 cover7_15_1_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_15_1_6:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2159690000000,4781130000000,7402570000000,10522034274832][i]?).getD 0,
  fun _ i=>([0,2159690000000,4781130000000,7402570000000,10522034274832][i]?).getD 0,10570400000000⟩

theorem paid7_15_1_6:Paid7 price7_15_1_6 4 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨20000000,0,10000000⟩,⟨22857148,2857142,0⟩]) Kq

theorem cover7_15_1_6:price7_15_1_6.cover7 (dues7 6) 4 10000000 15 140000000=true:=
 by decide+kernel

theorem bill7_15_1_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  1117464+2*132130*15≤(∑i,(15-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1117464) paid7_15_1_6 cover7_15_1_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_15_1_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2159690000000,5242880000000][i]?).getD 0,
  fun _ i=>([0,2159690000000,5242880000000][i]?).getD 0,5285200000000⟩

theorem paid7_15_1_7:Paid7 price7_15_1_7 2 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨20000000,0,0⟩]) Kq

theorem cover7_15_1_7:price7_15_1_7.cover7 (dues7 7) 2 10000000 15 130000000=true:=
 by decide+kernel

theorem bill7_15_1_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤2)
  (hv:∀i j,j≤2→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  1117464+2*132130*15≤(∑i,(15-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1117464) paid7_15_1_7 cover7_15_1_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_15_2_4:Rate:=
 ⟨6974068,3025931,0,16974067,
  fun i=>([0,2159690000000,4273747463669,6802039494356,9080260470513,11449256959687,13727478507261,16028409148692,18286734152169,20504096523168][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6802039494356,9080260470513,11449256959687,13727478507261,16028409148692,18286734152169,20529518001617][i]?).getD 0,20529518001617⟩

theorem paid7_15_2_4:Paid7 price7_15_2_4 9 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999999,3025931,3948137⟩,⟨17982715,1008643,5965424⟩,⟨20000001,2324689,701241⟩,⟨25991094,1568996,2267079⟩,⟨33861707,1008643,3948137⟩,⟨33502563,1305697,0⟩,⟨49423669,605186,3948137⟩,⟨41981712,998474,0⟩]) Kq

theorem cover7_15_2_4:price7_15_2_4.cover7 (dues7 4) 9 10000000 15 137896261=true:=
 by decide+kernel

theorem bill7_15_2_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  1113359+2*132130*15≤(∑i,(15-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1113359) paid7_15_2_4 cover7_15_2_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_15_2_5:Rate:=
 ⟨5324603,2013095,1331150,16655753,
  fun i=>([0,2159690000000,4220372730664,6750231262531,9015549316504,11374907929345,13575632385487,15776356924554][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6750231262531,9015549316504,11374907929345,13575632385487,15776356924554][i]?).getD 0,15776357217125⟩

theorem paid7_15_2_5:Paid7 price7_15_2_5 7 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3344245,3311508⟩,⟨17337696,1331150,5324603⟩,⟨19999996,2379393,0⟩,⟨24846555,1809192,373025⟩,⟨30000003,1331150,2013095⟩,⟨35691936,1114748,1082010⟩]) Kq

theorem cover7_15_2_5:price7_15_2_5.cover7 (dues7 5) 7 10000000 15 127954144=true:=
 by decide+kernel

theorem bill7_15_2_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  1113359+2*132130*15≤(∑i,(15-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1113359) paid7_15_2_5 cover7_15_2_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_15_2_6:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2159690000000,4781130000000,7864320000000,10402062500000,13107200000000][i]?).getD 0,
  fun _ i=>([0,2159690000000,4781130000000,7864320000000,10402062500000,13107200000000][i]?).getD 0,13213000000000⟩

theorem paid7_15_2_6:Paid7 price7_15_2_6 5 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨30000000,0,0⟩,⟨22500000,2500000,2500000⟩,⟨50000000,0,0⟩]) Kq

theorem cover7_15_2_6:price7_15_2_6.cover7 (dues7 6) 5 10000000 15 140000000=true:=
 by decide+kernel

theorem bill7_15_2_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  1113359+2*132130*15≤(∑i,(15-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1113359) paid7_15_2_6 cover7_15_2_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_15_2_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2159690000000,4781130000000,7927799912961][i]?).getD 0,
  fun _ i=>([0,2159690000000,4781130000000,7927799912961][i]?).getD 0,7927800000000⟩

theorem paid7_15_2_7:Paid7 price7_15_2_7 3 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨20000000,0,12431969⟩]) Kq

theorem cover7_15_2_7:price7_15_2_7.cover7 (dues7 7) 3 10000000 15 130000000=true:=
 by decide+kernel

theorem bill7_15_2_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤3)
  (hv:∀i j,j≤3→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  1113359+2*132130*15≤(∑i,(15-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1113359) paid7_15_2_7 cover7_15_2_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_15_3_4:Rate:=
 ⟨6334784,2443477,610869,16945653,
  fun i=>([0,2159690000000,4268982939474,6796399970933,9073424987984,11393223706232,13713022648478,15971465954245,18308389476407,20482936895664,22786447730052][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6796399970933,9073424987984,11393223706232,13713022648478,15971465954245,18308389476407,20509422619411,22786447730052][i]?).getD 0,22786447738187⟩

theorem paid7_15_3_4:Paid7 price7_15_3_4 10 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,3054346,3891306⟩,⟨17963770,1018115,5927537⟩,⟨20000003,2315217,739128⟩,⟨27823425,1303175,3036128⟩,⟨33710156,1018115,3891306⟩,⟨33891302,1250000,695653⟩,⟨38986709,1064614,976439⟩,⟨41961636,996803,0⟩,⟨57013065,610869,2669568⟩]) Kq

theorem cover7_15_3_4:price7_15_3_4.cover7 (dues7 4) 10 10000000 15 137782601=true:=
 by decide+kernel

theorem bill7_15_3_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  1102268+2*132130*15≤(∑i,(15-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1102268) paid7_15_3_4 cover7_15_3_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_15_3_5:Rate:=
 ⟨7151193,465075,1191865,18343059,
  fun i=>([0,2159690000000,4503296658454,7239247099259,9650313212280,12120234065000,14478494253192,16981477907079,19405145688451][i]?).getD 0,
  fun _ i=>([0,2159690000000,4503296658454,7239247099259,9650313212280,12120234065000,14478494253192,16981477907079,19405145688451][i]?).getD 0,19405146292749⟩

theorem paid7_15_3_5:Paid7 price7_15_3_5 8 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,1656940,6686118⟩,⟨19230572,384712,8765499⟩,⟨20963490,2620437,0⟩,⟨26674448,1668611,3325552⟩,⟨30015918,1667550,0⟩,⟨48488655,552313,5581491⟩,⟨40000004,1191865,465075⟩]) Kq

theorem cover7_15_3_5:price7_15_3_5.cover7 (dues7 5) 8 10000000 15 134564077=true:=
 by decide+kernel

theorem bill7_15_3_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  1102268+2*132130*15≤(∑i,(15-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1102268) paid7_15_3_5 cover7_15_3_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_15_3_6:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2390565000000,4781130000000,7402570000000,10402062500000,13057169978840,15786349064940][i]?).getD 0,
  fun _ i=>([0,2390565000000,4781130000000,7402570000000,10402062500000,13057169978840,15786349064940][i]?).getD 0,15855600000000⟩

theorem paid7_15_3_6:Paid7 price7_15_3_6 6 178305 132130:=
 checked7 (rows:=[⟨5000000,0,5000000⟩,⟨10000000,0,10000000⟩,⟨20000000,0,10000000⟩,⟨22500000,2500000,2500000⟩,⟨28000010,1999999,2000000⟩,⟨32727285,1818181,0⟩]) Kq

theorem cover7_15_3_6:price7_15_3_6.cover7 (dues7 6) 6 10000000 15 140000000=true:=
 by decide+kernel

theorem bill7_15_3_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  1102268+2*132130*15≤(∑i,(15-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1102268) paid7_15_3_6 cover7_15_3_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_15_3_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2159690000000,4781130000000,7864320000000,10570399730922][i]?).getD 0,
  fun _ i=>([0,2159690000000,4781130000000,7864320000000,10570399730922][i]?).getD 0,10570400000000⟩

theorem paid7_15_3_7:Paid7 price7_15_3_7 4 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨30000000,0,0⟩,⟨23208636,2263788,4153482⟩]) Kq

theorem cover7_15_3_7:price7_15_3_7.cover7 (dues7 7) 4 10000000 15 130000000=true:=
 by decide+kernel

theorem bill7_15_3_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  1102268+2*132130*15≤(∑i,(15-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1102268) paid7_15_3_7 cover7_15_3_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_15_4_4:Rate:=
 ⟨7384289,2615710,0,17500000,
  fun i=>([0,2159690000000,4460466170877,6883452256341,9176446531328,11569217656985,13965472108831,16285590590872,18597865424115,20910140223504,23222415134533,25534689944140][i]?).getD 0,
  fun _ i=>([0,2159690000000,4460466170877,6883452256341,9176446531328,11569217656985,13965472108831,16285590590872,18597865424115,20910140223504,23222415134533,25534689944140][i]?).getD 0,25534690590872⟩

theorem paid7_15_4_4:Paid7 price7_15_4_4 11 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,5057855,2326433⟩,⟨18256194,871903,6512385⟩,⟨19884287,2500000,0⟩,⟨29740386,1091986,4108329⟩,⟨29768575,1500000,999999⟩,⟨35383376,1211575,1326412⟩,⟨43842904,871903,3024771⟩,⟨43042375,1003810,357616⟩,⟨59257605,587058,3274877⟩,⟨51203835,833333,0⟩]) Kq

theorem cover7_15_4_4:price7_15_4_4.cover7 (dues7 4) 11 10000000 15 139537145=true:=
 by decide+kernel

theorem bill7_15_4_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  1101605+2*132130*15≤(∑i,(15-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1101605) paid7_15_4_4 cover7_15_4_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_15_4_5:Rate:=
 ⟨6414609,877203,1354093,17768702,
  fun i=>([0,2159690000000,4406989841377,6991798780301,9348143534256,11844777499022,14186615261280,16656049900940,19003828251306,21351606833078][i]?).getD 0,
  fun _ i=>([0,2159690000000,4406989841377,6991798780301,9348143534256,11844777499022,14186615261280,16656049900940,19003828251306,21351606833078][i]?).getD 0,21351607091460⟩

theorem paid7_15_4_5:Paid7 price7_15_4_5 9 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2231297,5537405⟩,⟨17291810,1354093,6414609⟩,⟨20307084,2538386,0⟩,⟨26102036,1666666,2768702⟩,⟨29692020,1615336,0⟩,⟨34602815,1366823,0⟩,⟨40244287,1109814,1121482⟩,⟨52347245,743765,2562342⟩]) Kq

theorem cover7_15_4_5:price7_15_4_5.cover7 (dues7 5) 9 10000000 15 132428881=true:=
 by decide+kernel

theorem bill7_15_4_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  1101605+2*132130*15≤(∑i,(15-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1101605) paid7_15_4_5 cover7_15_4_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_15_4_6:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2159690000000,4781130000000,7402570000000,10402062500000,13154222217520,15786349064940,18418443052996][i]?).getD 0,
  fun _ i=>([0,2159690000000,4781130000000,7402570000000,10402062500000,13154222217520,15786349064940,18418443052996][i]?).getD 0,18498200000000⟩

theorem paid7_15_4_6:Paid7 price7_15_4_6 7 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨20000000,0,10000000⟩,⟨22500000,2500000,2500000⟩,⟨27777780,2222222,0⟩,⟨32727285,1818181,0⟩,⟨37692319,1538461,0⟩]) Kq

theorem cover7_15_4_6:price7_15_4_6.cover7 (dues7 6) 7 10000000 15 140000000=true:=
 by decide+kernel

theorem bill7_15_4_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  1101605+2*132130*15≤(∑i,(15-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1101605) paid7_15_4_6 cover7_15_4_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_15_4_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2159690000000,4781130000000,7731563346609,10024010000000,13107200000000][i]?).getD 0,
  fun _ i=>([0,2159690000000,4781130000000,7731563346609,10024010000000,13107200000000][i]?).getD 0,13213000000000⟩

theorem paid7_15_4_7:Paid7 price7_15_4_7 5 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨16666668,3333333,3333333⟩,⟨30000000,0,10000000⟩,⟨50000000,0,0⟩]) Kq

theorem cover7_15_4_7:price7_15_4_7.cover7 (dues7 7) 5 10000000 15 130000000=true:=
 by decide+kernel

theorem bill7_15_4_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  1101605+2*132130*15≤(∑i,(15-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1101605) paid7_15_4_7 cover7_15_4_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

end
section
def price7_16_0_4:Rate:=
 ⟨6476262,3523737,0,16476262,
  fun i=>([0,2159690000000,4326609191076,6703243762582,8960507481479,11217771386729,13536076614712,15635216992752,17921015747740][i]?).getD 0,
  fun _ i=>([0,2159690000000,4326609191076,6703243762582,8960507481479,11217771386729,13536076614712,15695766614712,17921015747740][i]?).getD 0,17921015747740⟩

theorem paid7_16_0_4:Paid7 price7_16_0_4 8 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨12952524,3523737,0⟩,⟨17650841,1174579,5301682⟩,⟨19999998,2158754,1364983⟩,⟨25207396,1609838,1646745⟩,⟨28987048,1497842,0⟩,⟨32813298,1267404,0⟩,⟨46038596,704747,2952524⟩]) Kq

theorem cover7_16_0_4:price7_16_0_4.cover7 (dues7 4) 8 10000000 16 145905036=true:=
 by decide+kernel

theorem bill7_16_0_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*16≤n):
  1161908+2*132130*16≤(∑i,(16-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1161908) paid7_16_0_4 cover7_16_0_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_16_0_5:Rate:=
 ⟨2651561,2898192,2225122,14876684,
  fun i=>([0,2159690000000,4319378997979,6427398493932,8638757428544,10649170763168,12958136240988][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6479070000000,8638760000000,10798450000000,12958140000000][i]?).getD 0,12958140000000⟩

theorem paid7_16_0_5:Paid7 price7_16_0_5 6 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999997,2753790,4492419⟩,⟨14999994,2500000,2376684⟩,⟨20099876,2125240,0⟩,⟨23960297,1652964,0⟩,⟨29601793,1250000,1126684⟩]) Kq

theorem cover7_16_0_5:price7_16_0_5.cover7 (dues7 5) 6 10000000 16 131731830=true:=
 by decide+kernel

theorem bill7_16_0_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*16≤n):
  1161908+2*132130*16≤(∑i,(16-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1161908) paid7_16_0_5 cover7_16_0_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_16_0_6:Rate:=
 ⟨6445587,1739518,907446,17353031,
  fun i=>([0,2159689784031,4337290984360,6878567397371,9171423417722][i]?).getD 0,
  fun _ i=>([0,2159689784031,4337290984360,6878567397371,9171423417722][i]?).getD 0,9171423944120⟩

theorem paid7_16_0_6:Paid7 price7_16_0_6 4 178305 132130:=
 checked7 (rows:=[⟨0,0,9999999⟩,⟨9999997,2646965,4706068⟩,⟨18185102,907446,6445587⟩,⟨19999994,2451011,195954⟩]) Kq

theorem cover7_16_0_6:price7_16_0_6.cover7 (dues7 6) 4 10000000 16 136765138=true:=
 by decide+kernel

theorem bill7_16_0_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*16≤n):
  1161908+2*132130*16≤(∑i,(16-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1161908) paid7_16_0_6 cover7_16_0_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_16_0_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2159690000000,5242880000000][i]?).getD 0,
  fun _ i=>([0,2159690000000,5242880000000][i]?).getD 0,5285200000000⟩

theorem paid7_16_0_7:Paid7 price7_16_0_7 2 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨20000000,0,0⟩]) Kq

theorem cover7_16_0_7:price7_16_0_7.cover7 (dues7 7) 2 10000000 16 140000000=true:=
 by decide+kernel

theorem bill7_16_0_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤2)
  (hv:∀i j,j≤2→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*16≤n):
  1161908+2*132130*16≤(∑i,(16-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1161908) paid7_16_0_7 cover7_16_0_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_16_1_4:Rate:=
 ⟨6016638,3983361,0,16016638,
  fun i=>([0,2159690000000,4113207516129,6612026124535,8849939765382,11009629439807,13247543045518,15347474363220,17622228068496,19791143841072][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6612026124535,8849939765382,11009629765382,13247543045518,15461965889917,17699879530764,19859569530764][i]?).getD 0,19859569530764⟩

theorem paid7_16_1_4:Paid7 price7_16_1_4 9 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999999,3983361,2033277⟩,⟨17344424,1327787,4688851⟩,⟨19999999,2005546,1977814⟩,⟨24344170,1672472,964383⟩,⟨29766634,1250000,2266638⟩,⟨32464095,1232049,0⟩,⟨37084434,1067775,0⟩,⟨41305863,942155,0⟩]) Kq

theorem cover7_16_1_4:price7_16_1_4.cover7 (dues7 4) 9 10000000 16 144066540=true:=
 by decide+kernel

theorem bill7_16_1_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*16≤n):
  1155777+2*132130*16≤(∑i,(16-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1155777) paid7_16_1_4 cover7_16_1_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_16_1_5:Rate:=
 ⟨4617797,1927416,1727392,16345190,
  fun i=>([0,2159689784031,4472601764664,6744550266246,8945203050824,11217151723651,13530064172691,15654912920392][i]?).getD 0,
  fun _ i=>([0,2159689784031,4472601764664,6744550266246,8945203529328,11217152030910,13530064172691,15689753956722][i]?).getD 0,15689754127391⟩

theorem paid7_16_1_5:Paid7 price7_16_1_5 7 178305 132130:=
 checked7 (rows:=[⟨0,0,9999999⟩,⟨9999997,1839997,6320004⟩,⟨14999994,2500000,3845190⟩,⟨19999991,2335027,0⟩,⟨24557222,1787964,253507⟩,⟨30458343,1269038,2385771⟩,⟨33101863,1257322,0⟩]) Kq

theorem cover7_16_1_5:price7_16_1_5.cover7 (dues7 5) 7 10000000 16 137108121=true:=
 by decide+kernel

theorem bill7_16_1_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*16≤n):
  1155777+2*132130*16≤(∑i,(16-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1155777) paid7_16_1_5 cover7_16_1_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_16_1_6:Rate:=
 ⟨6790311,1604844,802422,17592732,
  fun i=>([0,2159689784031,4377484019714,6924820039695,9237093092677,11622638369642][i]?).getD 0,
  fun _ i=>([0,2159689784031,4377484019714,6924820039695,9237093092677,11622638369642][i]?).getD 0,11622638395800⟩

theorem paid7_16_1_6:Paid7 price7_16_1_6 5 178305 132130:=
 checked7 (rows:=[⟨0,0,9999999⟩,⟨10000000,2407266,5185466⟩,⟨18395154,802422,6790311⟩,⟨20370935,2407266,370933⟩,⟨31975777,802422,5185466⟩]) Kq

theorem cover7_16_1_6:price7_16_1_6.cover7 (dues7 6) 5 10000000 16 137963655=true:=
 by decide+kernel

theorem bill7_16_1_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*16≤n):
  1155777+2*132130*16≤(∑i,(16-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1155777) paid7_16_1_6 cover7_16_1_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_16_1_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2159690000000,4781130000000,7889712000000][i]?).getD 0,
  fun _ i=>([0,2159690000000,4781130000000,7889712000000][i]?).getD 0,7927800000000⟩

theorem paid7_16_1_7:Paid7 price7_16_1_7 3 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨18000000,4000000,0⟩]) Kq

theorem cover7_16_1_7:price7_16_1_7.cover7 (dues7 7) 3 10000000 16 140000000=true:=
 by decide+kernel

theorem bill7_16_1_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤3)
  (hv:∀i j,j≤3→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*16≤n):
  1155777+2*132130*16≤(∑i,(16-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1155777) paid7_16_1_7 cover7_16_1_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_16_2_4:Rate:=
 ⟨6334784,2443477,610869,16945652,
  fun i=>([0,2159690000000,4448663994024,6796399970933,9073424987984,11393223706232,13713022648478,15990047724076,18308389476407,20482936895664,22786447730052][i]?).getD 0,
  fun _ i=>([0,2159690000000,4448663994024,6796399970933,9073424987984,11393223706232,13713022648478,15990047724076,18308389476407,20509422619411,22786447730052][i]?).getD 0,22786447730052⟩

theorem paid7_16_2_4:Paid7 price7_16_2_4 10 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨13891306,3054346,0⟩,⟨17963770,1018115,5927537⟩,⟨20000003,2315217,739128⟩,⟨27823425,1303175,3036128⟩,⟨33710156,1018115,3891306⟩,⟨33660746,1278821,320968⟩,⟨38986709,1064614,976439⟩,⟨41961636,996803,0⟩,⟨57013065,610869,2669568⟩]) Kq

theorem cover7_16_2_4:price7_16_2_4.cover7 (dues7 4) 10 10000000 16 147782600=true:=
 by decide+kernel

theorem bill7_16_2_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*16≤n):
  1147581+2*132130*16≤(∑i,(16-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1147581) paid7_16_2_4 cover7_16_2_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_16_2_5:Rate:=
 ⟨3734046,2369481,1948236,15682282,
  fun i=>([0,2159690000000,4057143416936,6601383736970,8795050506128,10934281261368,13270721965822,15385746130420,17590101093738][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6601383736970,8795050506128,10954740506128,13270721965822,15430411965822,17590101965822][i]?).getD 0,17590101965822⟩

theorem paid7_16_2_5:Paid7 price7_16_2_5 8 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,4317717,1364564⟩,⟨14999998,2500000,3182282⟩,⟨19999997,2240326,0⟩,⟨24145572,1742475,0⟩,⟨30130531,1249999,1932282⟩,⟨33154570,1206329,0⟩,⟨38312795,1000000,682282⟩]) Kq

theorem cover7_16_2_5:price7_16_2_5.cover7 (dues7 5) 8 10000000 16 134677354=true:=
 by decide+kernel

theorem bill7_16_2_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*16≤n):
  1147581+2*132130*16≤(∑i,(16-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1147581) paid7_16_2_5 cover7_16_2_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_16_2_6:Rate:=
 ⟨7927374,2072625,0,17927374,
  fun i=>([0,2368743725756,4737487465793,7106231298918,9411112540974,11843718885125,14212462658736][i]?).getD 0,
  fun _ i=>([0,2368743725756,4737487465793,7106231298918,9474975024674,11843718885125,14212462658736][i]?).getD 0,14212463559720⟩

theorem paid7_16_2_6:Paid7 price7_16_2_6 6 178305 132130:=
 checked7 (rows:=[⟨4527427,0,5472572⟩,⟨9999999,260273,9479453⟩,⟨21108729,690875,4746018⟩,⟨20427372,2500000,427374⟩,⟨29632708,1184952,4372517⟩,⟨38945996,690875,5854748⟩]) Kq

theorem cover7_16_2_6:price7_16_2_6.cover7 (dues7 6) 6 10000000 16 139636860=true:=
 by decide+kernel

theorem bill7_16_2_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*16≤n):
  1147581+2*132130*16≤(∑i,(16-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1147581) paid7_16_2_6 cover7_16_2_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_16_2_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2159690000000,4781130000000,7402570000000,10522034274832][i]?).getD 0,
  fun _ i=>([0,2159690000000,4781130000000,7402570000000,10522034274832][i]?).getD 0,10570400000000⟩

theorem paid7_16_2_7:Paid7 price7_16_2_7 4 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨20000000,0,10000000⟩,⟨22857148,2857142,0⟩]) Kq

theorem cover7_16_2_7:price7_16_2_7.cover7 (dues7 7) 4 10000000 16 140000000=true:=
 by decide+kernel

theorem bill7_16_2_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*16≤n):
  1147581+2*132130*16≤(∑i,(16-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1147581) paid7_16_2_7 cover7_16_2_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_16_3_4:Rate:=
 ⟨6476262,3523737,0,16476261,
  fun i=>([0,2159690000000,4190276395376,6703243762582,8960507481479,11148266960964,13475991904861,15635216992752,17921015747740,20133404381424,22374739678044,24615219659588][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6703243762582,8960507481479,11148266960964,13475991904861,15663751244061,17921015747740,20179235667443,22436499386340,24624259510322][i]?).getD 0,24624259510322⟩

theorem paid7_16_3_4:Paid7 price7_16_3_4 11 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,3523737,2952524⟩,⟨17650841,1174579,5301682⟩,⟨19999998,2158754,1364983⟩,⟨28254207,1174579,2952524⟩,⟨30827911,1212461,2725233⟩,⟨32813298,1267404,0⟩,⟨46038596,704747,2952524⟩,⟨41630331,969191,0⟩,⟨46015176,867171,0⟩,⟨50399227,784583,0⟩]) Kq

theorem cover7_16_3_4:price7_16_3_4.cover7 (dues7 4) 11 10000000 16 145905036=true:=
 by decide+kernel

theorem bill7_16_3_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*16≤n):
  1140687+2*132130*16≤(∑i,(16-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1140687) paid7_16_3_4 cover7_16_3_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_16_3_5:Rate:=
 ⟨5310748,1866510,1411370,16722118,
  fun i=>([0,2159690000000,4231500681134,6768777440276,9030581486576,11398021209390,13659825387264,15862187499376,18219109879031,20428602584928][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6768777440276,9030581486576,11398021209390,13659825387264,15862187499376,18219109879031,20428602827540][i]?).getD 0,20428603330371⟩

theorem paid7_16_3_5:Paid7 price7_16_3_5 9 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3277880,3444238⟩,⟨17177256,1411370,5310748⟩,⟨19999994,2388874,0⟩,⟨24932652,1789462,616958⟩,⟨29121156,1520192,0⟩,⟨33278764,1286316,0⟩,⟨39855625,999999,1722119⟩,⟨42231552,983654,0⟩]) Kq

theorem cover7_16_3_5:price7_16_3_5.cover7 (dues7 5) 9 10000000 16 138299820=true:=
 by decide+kernel

theorem bill7_16_3_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*16≤n):
  1140687+2*132130*16≤(∑i,(16-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1140687) paid7_16_3_5 cover7_16_3_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_16_3_6:Rate:=
 ⟨7236498,1381750,690875,17927371,
  fun i=>([0,2159690000000,4433595429024,7106230503358,9431620615736,11843717574405,14212461085872,16581204628453][i]?).getD 0,
  fun _ i=>([0,2159690000000,4433595429024,7106230503358,9431620615736,11843717574405,14212461085872,16581204628453][i]?).getD 0,16581204711610⟩

theorem paid7_16_3_6:Paid7 price7_16_3_6 7 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2072625,5854748⟩,⟨15424907,2502464,4995070⟩,⟨20488424,2561053,0⟩,⟨29632703,1184952,4372517⟩,⟨38945990,690875,5854748⟩,⟨42653475,825079,3801977⟩]) Kq

theorem cover7_16_3_6:price7_16_3_6.cover7 (dues7 6) 7 10000000 16 139636845=true:=
 by decide+kernel

theorem bill7_16_3_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*16≤n):
  1140687+2*132130*16≤(∑i,(16-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1140687) paid7_16_3_6 cover7_16_3_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_16_3_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2159690000000,4781130000000,7864320000000,10402062500000,13107200000000][i]?).getD 0,
  fun _ i=>([0,2159690000000,4781130000000,7864320000000,10402062500000,13107200000000][i]?).getD 0,13213000000000⟩

theorem paid7_16_3_7:Paid7 price7_16_3_7 5 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,0,10000000⟩,⟨30000000,0,0⟩,⟨22500000,2500000,2500000⟩,⟨50000000,0,0⟩]) Kq

theorem cover7_16_3_7:price7_16_3_7.cover7 (dues7 7) 5 10000000 16 140000000=true:=
 by decide+kernel

theorem bill7_16_3_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*16≤n):
  1140687+2*132130*16≤(∑i,(16-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1140687) paid7_16_3_7 cover7_16_3_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_16_4_4:Rate:=
 ⟨7059680,1960212,490053,17549734,
  fun i=>([0,2159690000000,4493402977958,6956537764599,9232943558912,11622042337050,14020340764032,16418639570198,18765297844688,21084143837490,23402989820837,25721481774412,28040681656255][i]?).getD 0,
  fun _ i=>([0,2159690000000,4493402977958,6956537764599,9232943558912,11622042337050,14020340764032,16418639570198,18765297844688,21084143837490,23402989820837,25721835609287,28040681907248][i]?).getD 0,28040683258368⟩

theorem paid7_16_4_4:Paid7 price7_16_4_4 12 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,5000000,2549734⟩,⟨16833744,1583126,5966607⟩,⟨20056838,2507104,0⟩,⟨31057640,927441,4767410⟩,⟨36931910,816755,5099468⟩,⟨35099458,1250000,1299734⟩,⟨39916556,1084493,1282336⟩,⟨43435500,1011247,358530⟩,⟨56077243,681332,2780405⟩,⟨51785098,835701,0⟩,⟨71775845,490053,3139255⟩]) Kq

theorem cover7_16_4_4:price7_16_4_4.cover7 (dues7 4) 12 10000000 16 150198908=true:=
 by decide+kernel

theorem bill7_16_4_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤12)
  (hv:∀i j,j≤12→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*16≤n):
  1132705+2*132130*16≤(∑i,(16-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1132705) paid7_16_4_4 cover7_16_4_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_16_4_5:Rate:=
 ⟨5091421,2362867,1272855,16364274,
  fun i=>([0,2159690000000,4171498450258,6699162260389,8933567353680,11176831162389,13420095171191,15550450853880,17938603129872,20131342329024,22353662363524][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6699162260389,8933567353680,11176831162389,13420095171191,15632729614069,17938603129872,20131342329024,22353662524871][i]?).getD 0,22353662524871⟩

theorem paid7_16_4_5:Paid7 price7_16_4_5 10 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3635722,2728554⟩,⟨17637131,1181433,5274265⟩,⟨19999999,2121425,1514296⟩,⟨24689533,1674744,1291573⟩,⟨29999997,1272855,2362867⟩,⟨32672295,1258790,0⟩,⟨37637143,1090951,0⟩,⟨41861511,962604,0⟩,⟨47032352,833333,530944⟩]) Kq

theorem cover7_16_4_5:price7_16_4_5.cover7 (dues7 5) 10 10000000 16 136729937=true:=
 by decide+kernel

theorem bill7_16_4_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*16≤n):
  1132705+2*132130*16≤(∑i,(16-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1132705) paid7_16_4_5 cover7_16_4_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_16_4_6:Rate:=
 ⟨7651098,1565934,391483,18042579,
  fun i=>([0,2226456540187,4452913276048,7151898060063,9492231738408,11919829732984,14303795712577,16687761667015,19071728181372][i]?).getD 0,
  fun _ i=>([0,2226456540187,4452913276048,7151898060063,9492231738408,11919829732984,14303796120126,16687761667015,19071728181372][i]?).getD 0,19071728181372⟩

theorem paid7_16_4_6:Paid7 price7_16_4_6 8 178305 132130:=
 checked7 (rows:=[⟨1445955,0,8554043⟩,⟨9999998,1957417,6085164⟩,⟨21679371,652472,4405791⟩,⟨20620092,2577511,0⟩,⟨28826046,1316647,4092640⟩,⟨32545097,1354006,1875961⟩,⟨41647554,902350,3530831⟩,⟨56689564,391483,6085164⟩]) Kq

theorem cover7_16_4_6:price7_16_4_6.cover7 (dues7 6) 8 10000000 16 140212885=true:=
 by decide+kernel

theorem bill7_16_4_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*16≤n):
  1132705+2*132130*16≤(∑i,(16-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1132705) paid7_16_4_6 cover7_16_4_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_16_4_7:Rate:=
 ⟨10000000,0,0,20000000,
  fun i=>([0,2390565000000,4781130000000,7402570000000,10402062500000,13057169978840,15786349064940][i]?).getD 0,
  fun _ i=>([0,2390565000000,4781130000000,7402570000000,10402062500000,13057169978840,15786349064940][i]?).getD 0,15855600000000⟩

theorem paid7_16_4_7:Paid7 price7_16_4_7 6 178305 132130:=
 checked7 (rows:=[⟨5000000,0,5000000⟩,⟨10000000,0,10000000⟩,⟨20000000,0,10000000⟩,⟨22500000,2500000,2500000⟩,⟨28000010,1999999,2000000⟩,⟨32727285,1818181,0⟩]) Kq

theorem cover7_16_4_7:price7_16_4_7.cover7 (dues7 7) 6 10000000 16 140000000=true:=
 by decide+kernel

theorem bill7_16_4_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 16 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*16≤n):
  1132705+2*132130*16≤(∑i,(16-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1132705) paid7_16_4_7 cover7_16_4_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

end
section
def price7_17_0_4:Rate:=
 ⟨6016638,3983361,0,16016638,
  fun i=>([0,2159690000000,4207094081604,6612026124535,8849939765382,11009629439807,13247543045518,15347474363220,17622228068496,19791143841072][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6612026124535,8849939765382,11009629765382,13247543045518,15461965889917,17699879530764,19859569530764][i]?).getD 0,19859569530764⟩




def price7_17_0_5:Rate:=
 ⟨2651561,2898192,2225122,14876684,
  fun i=>([0,2159690000000,3953427138104,6412960860769,8638757428544,10649170763168,12958136240988,15098187175712][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6479070000000,8638760000000,10798450000000,12958140000000,15117830000000][i]?).getD 0,15117830000000⟩




def price7_17_0_6:Rate:=
 ⟨6790311,1604844,802422,17592733,
  fun i=>([0,2159690000000,4377484019714,6924820039695,9251116328541,11622638369642][i]?).getD 0,
  fun _ i=>([0,2159690000000,4377484019714,6924820039695,9251116328541,11622638369642][i]?).getD 0,11622639056450⟩




def price7_17_0_7:Rate:=
 ⟨6461822,1769088,884544,17346364,
  fun i=>([0,2159689784031,4336173337278,6875925174590][i]?).getD 0,
  fun _ i=>([0,2159689784031,4336173337278,6875925174590][i]?).getD 0,6875925225960⟩




def price7_17_1_4:Rate:=
 ⟨4802172,3347555,925135,15727308,
  fun i=>([0,2159690000000,4064692500132,6554604024909,8780336455316,10868759178780,13109208251932,15212293575424,17398599748112,19575690095472,21656615846676][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6554604024909,8780336455316,10940026455316,13109208251932,15334940480225,17560672910632,19720362910632,21889544707248][i]?).getD 0,21889544707248⟩

theorem paid7_17_1_4:Paid7 price7_17_1_4 10 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999997,4272691,1454616⟩,⟨17151534,1424230,4303077⟩,⟨19999996,1909102,2363588⟩,⟨24060637,1666666,727308⟩,⟨29477295,1250000,1977308⟩,⟨32419591,1209792,0⟩,⟨36775783,1048487,0⟩,⟨41101638,925135,0⟩,⟨45063879,827753,0⟩]) Kq

theorem cover7_17_1_4:price7_17_1_4.cover7 (dues7 4) 10 10000000 17 152909189=true:=
 by decide+kernel

theorem bill7_17_1_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*17≤n):
  1196053+2*132130*17≤(∑i,(17-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1196053) paid7_17_1_4 cover7_17_1_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_17_1_5:Rate:=
 ⟨3928931,2564366,1753351,15682282,
  fun i=>([0,2159690000000,4122077105996,6601383736970,8769506594039,10883193327928,13219634032382,15334658196980,17539013625338][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6601383736970,8769506594039,10929196594039,13219634032382,15379324032382,17539014032382][i]?).getD 0,17539014032382⟩

theorem paid7_17_1_5:Paid7 price7_17_1_5 8 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10454854,5227427,0⟩,⟨14999998,2500000,3182282⟩,⟨19999998,1894094,2423623⟩,⟨23950687,1742475,0⟩,⟨29935646,1249999,1932282⟩,⟨32959685,1206329,0⟩,⟨38117940,999999,682282⟩]) Kq

theorem cover7_17_1_5:price7_17_1_5.cover7 (dues7 5) 8 10000000 17 144482469=true:=
 by decide+kernel

theorem bill7_17_1_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*17≤n):
  1196053+2*132130*17≤(∑i,(17-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1196053) paid7_17_1_5 cover7_17_1_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_17_1_6:Rate:=
 ⟨7927374,2072625,0,17927373,
  fun i=>([0,2159690000000,4433595953312,7063807040168,9431621664312,11843718885125,14212462658736][i]?).getD 0,
  fun _ i=>([0,2159690000000,4433595953312,7063807040168,9431621664312,11843718885125,14212462658736][i]?).getD 0,14212462766940⟩

theorem paid7_17_1_6:Paid7 price7_17_1_6 6 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,2072625,5854748⟩,⟨15854749,2072625,5854748⟩,⟨20488428,2561053,0⟩,⟨29632708,1184952,4372517⟩,⟨38945996,690875,5854748⟩]) Kq

theorem cover7_17_1_6:price7_17_1_6.cover7 (dues7 6) 6 10000000 17 149636859=true:=
 by decide+kernel

theorem bill7_17_1_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*17≤n):
  1196053+2*132130*17≤(∑i,(17-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1196053) paid7_17_1_6 cover7_17_1_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_17_1_7:Rate:=
 ⟨6445587,1739518,907446,17353031,
  fun i=>([0,2159689784031,4337290984360,6878567397371,9171423417722][i]?).getD 0,
  fun _ i=>([0,2159689784031,4337290984360,6878567397371,9171423417722][i]?).getD 0,9171423944120⟩

theorem paid7_17_1_7:Paid7 price7_17_1_7 4 178305 132130:=
 checked7 (rows:=[⟨0,0,9999999⟩,⟨9999997,2646965,4706068⟩,⟨18185102,907446,6445587⟩,⟨19999994,2451011,195954⟩]) Kq

theorem cover7_17_1_7:price7_17_1_7.cover7 (dues7 7) 4 10000000 17 136765138=true:=
 by decide+kernel

theorem bill7_17_1_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*17≤n):
  1196053+2*132130*17≤(∑i,(17-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1196053) paid7_17_1_7 cover7_17_1_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_17_2_4:Rate:=
 ⟨6476262,3523737,0,16476261,
  fun i=>([0,2159690000000,4190276395376,6703243762582,8960507481479,11148266960964,13475991904861,15635216992752,17921015747740,20133404381424,22374739678044,24615219659588][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6703243762582,8960507481479,11148266960964,13475991904861,15663751244061,17921015747740,20179235667443,22436499386340,24624259510322][i]?).getD 0,24624259510322⟩

theorem paid7_17_2_4:Paid7 price7_17_2_4 11 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,3523737,2952524⟩,⟨17650841,1174579,5301682⟩,⟨19999998,2158754,1364983⟩,⟨28254207,1174579,2952524⟩,⟨30827911,1212461,2725233⟩,⟨32813298,1267404,0⟩,⟨46038596,704747,2952524⟩,⟨41630331,969191,0⟩,⟨46015176,867171,0⟩,⟨50399227,784583,0⟩]) Kq

theorem cover7_17_2_4:price7_17_2_4.cover7 (dues7 4) 11 10000000 17 155905035=true:=
 by decide+kernel

theorem bill7_17_2_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*17≤n):
  1189129+2*132130*17≤(∑i,(17-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1189129) paid7_17_2_4 cover7_17_2_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_17_2_5:Rate:=
 ⟨3549638,2952468,1748946,15298585,
  fun i=>([0,2159690000000,3992805347082,6479068730078,8677203145691,10691143411024,13035026961033,15161971077016,17258352469872,19479010248384][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6479070000000,8677203145691,10836893145691,13035026961033,15194716961033,17354406961033,19514096961033][i]?).getD 0,19514096961033⟩

theorem paid7_17_2_5:Paid7 price7_17_2_5 9 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,4701414,597170⟩,⟨16502104,1748946,3549638⟩,⟨19999995,1766195,2935219⟩,⟨23647846,1699842,0⟩,⟨29547522,1250000,1548585⟩,⟨32925754,1176814,0⟩,⟨37047538,1019905,0⟩,⟨41648046,899916,0⟩]) Kq

theorem cover7_17_2_5:price7_17_2_5.cover7 (dues7 5) 9 10000000 17 142943260=true:=
 by decide+kernel

theorem bill7_17_2_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*17≤n):
  1189129+2*132130*17≤(∑i,(17-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1189129) paid7_17_2_5 cover7_17_2_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_17_2_6:Rate:=
 ⟨7236498,1381750,690875,17927371,
  fun i=>([0,2159690000000,4433595429024,6991232598486,9425419533848,11843717574405,14212461085872,16581204628453][i]?).getD 0,
  fun _ i=>([0,2159690000000,4433595429024,6991232598486,9425419533848,11843717574405,14212461085872,16581204628453][i]?).getD 0,16581204711610⟩

theorem paid7_17_2_6:Paid7 price7_17_2_6 7 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2072625,5854748⟩,⟨18618246,690875,7236498⟩,⟨23418992,2072625,0⟩,⟨29632703,1184952,4372517⟩,⟨38945990,690875,5854748⟩,⟨42653475,825079,3801977⟩]) Kq

theorem cover7_17_2_6:price7_17_2_6.cover7 (dues7 6) 7 10000000 17 149636843=true:=
 by decide+kernel

theorem bill7_17_2_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*17≤n):
  1189129+2*132130*17≤(∑i,(17-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1189129) paid7_17_2_6 cover7_17_2_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_17_2_7:Rate:=
 ⟨6790311,1604844,802422,17592732,
  fun i=>([0,2159689784031,4377484019714,6924820039695,9237093092677,11622638369642][i]?).getD 0,
  fun _ i=>([0,2159689784031,4377484019714,6924820039695,9237093092677,11622638369642][i]?).getD 0,11622638395800⟩

theorem paid7_17_2_7:Paid7 price7_17_2_7 5 178305 132130:=
 checked7 (rows:=[⟨0,0,9999999⟩,⟨10000000,2407266,5185466⟩,⟨18395154,802422,6790311⟩,⟨20370935,2407266,370933⟩,⟨31975777,802422,5185466⟩]) Kq

theorem cover7_17_2_7:price7_17_2_7.cover7 (dues7 7) 5 10000000 17 137963655=true:=
 by decide+kernel

theorem bill7_17_2_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*17≤n):
  1189129+2*132130*17≤(∑i,(17-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1189129) paid7_17_2_7 cover7_17_2_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_17_3_4:Rate:=
 ⟨6250000,3750000,0,16250000,
  fun i=>([0,2159690000000,4271301665256,6679558760422,8906078447266,11132597909770,13359117500000,15456505000000,17802596067632,19964919074208,22139476078988,24385187731932,26512528450632][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6679558760422,8906078447266,11132597909770,13359117520844,15585637207688,17812156894532,20038676357036,22265195968110,24491715654954,26718235341798][i]?).getD 0,26718235341798⟩

theorem paid7_17_3_4:Paid7 price7_17_3_4 12 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10833334,5416666,0⟩,⟨16692023,1653989,4596010⟩,⟨20000003,2083333,1666666⟩,⟨24551442,1698562,962938⟩,⟨30000000,1250000,2500000⟩,⟨32500000,1250000,0⟩,⟨37333343,1083333,0⟩,⟨41470602,955882,0⟩,⟨45657902,855263,0⟩,⟨50119078,773809,0⟩,⟨54130488,706521,0⟩]) Kq

theorem cover7_17_3_4:price7_17_3_4.cover7 (dues7 4) 12 10000000 17 155000000=true:=
 by decide+kernel

theorem bill7_17_3_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤12)
  (hv:∀i j,j≤12→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*17≤n):
  1176697+2*132130*17≤(∑i,(17-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1176697) paid7_17_3_4 cover7_17_3_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_17_3_5:Rate:=
 ⟨5091421,2362867,1272855,16364274,
  fun i=>([0,2159690000000,4297489431208,6710047570760,8933567353680,11173303124709,13420095171191,15550450853880,17938603129872,20131342329024,22353662363524][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6710047570760,8933567353680,11173303124709,13420095171191,15643614924440,17938603129872,20131342329024,22353662524871][i]?).getD 0,22353662524871⟩

theorem paid7_17_3_5:Paid7 price7_17_3_5 10 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨12728552,3635722,0⟩,⟨16470788,1764604,4599672⟩,⟨19999999,2121425,1514296⟩,⟨24697609,1666666,1364277⟩,⟨29999997,1272855,2362867⟩,⟨32672295,1258790,0⟩,⟨37637143,1090951,0⟩,⟨41861511,962604,0⟩,⟨47032352,833333,530944⟩]) Kq

theorem cover7_17_3_5:price7_17_3_5.cover7 (dues7 5) 10 10000000 17 146729935=true:=
 by decide+kernel

theorem bill7_17_3_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*17≤n):
  1176697+2*132130*17≤(∑i,(17-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1176697) paid7_17_3_5 cover7_17_3_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_17_3_6:Rate:=
 ⟨8042582,1957417,0,18042582,
  fun i=>([0,2159690000000,4452913800336,7082637326936,9466194983478,11919831043704,14303797285441,16687763502023,19071730278524][i]?).getD 0,
  fun _ i=>([0,2159690000000,4452913800336,7082637326936,9466194983478,11919831043704,14303797285441,16687763502023,19071730278524][i]?).getD 0,19071730877280⟩

theorem paid7_17_3_6:Paid7 price7_17_3_6 8 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,1957417,6085164⟩,⟨16085165,1957417,6085164⟩,⟨20542580,2500000,542582⟩,⟨28826051,1316647,4092640⟩,⟨32545103,1354006,1875961⟩,⟨41647561,902350,3530831⟩,⟨56689572,391483,6085164⟩]) Kq

theorem cover7_17_3_6:price7_17_3_6.cover7 (dues7 6) 8 10000000 17 150212899=true:=
 by decide+kernel

theorem bill7_17_3_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*17≤n):
  1176697+2*132130*17≤(∑i,(17-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1176697) paid7_17_3_6 cover7_17_3_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_17_3_7:Rate:=
 ⟨7927374,2072625,0,17927374,
  fun i=>([0,2368743725756,4737487465793,7106231298918,9411112540974,11843718885125,14212462658736][i]?).getD 0,
  fun _ i=>([0,2368743725756,4737487465793,7106231298918,9474975024674,11843718885125,14212462658736][i]?).getD 0,14212463559720⟩

theorem paid7_17_3_7:Paid7 price7_17_3_7 6 178305 132130:=
 checked7 (rows:=[⟨4527427,0,5472572⟩,⟨9999999,260273,9479453⟩,⟨21108729,690875,4746018⟩,⟨20427372,2500000,427374⟩,⟨29632708,1184952,4372517⟩,⟨38945996,690875,5854748⟩]) Kq

theorem cover7_17_3_7:price7_17_3_7.cover7 (dues7 7) 6 10000000 17 139636860=true:=
 by decide+kernel

theorem bill7_17_3_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*17≤n):
  1176697+2*132130*17≤(∑i,(17-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1176697) paid7_17_3_7 cover7_17_3_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_17_4_4:Rate:=
 ⟨6538279,3461720,0,16538278,
  fun i=>([0,2159690000000,4347075346076,6715552182189,8975426487621,11174617497343,13505775501927,15684201150252,18022136413925,20179585520880,22439224375900,24678269863772,26831855607032,29130306174824][i]?).getD 0,
  fun _ i=>([0,2159690000000,4347075346076,6715552182189,8975426487621,11174617497343,13505775501927,15690978669810,18022136413925,20221327684116,22481201989548,24737688596114,27011551003854,29196754171737][i]?).getD 0,29196754171737⟩

theorem paid7_17_4_4:Paid7 price7_17_4_4 13 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨11025519,5512759,0⟩,⟨17692188,1153906,5384373⟩,⟨20000001,2179426,1282293⟩,⟨28460938,1153906,3076559⟩,⟨31537499,1153906,3076559⟩,⟨32899158,1272175,0⟩,⟨37734334,1095873,100181⟩,⟨41674110,972839,0⟩,⟨46113100,870435,0⟩,⟨50475963,787537,0⟩,⟨54514703,719055,0⟩,⟨59107376,661531,0⟩]) Kq

theorem cover7_17_4_4:price7_17_4_4.cover7 (dues7 4) 13 10000000 17 156153103=true:=
 by decide+kernel

theorem bill7_17_4_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤13)
  (hv:∀i j,j≤13→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*17≤n):
  1170570+2*132130*17≤(∑i,(17-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1170570) paid7_17_4_4 cover7_17_4_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_17_4_5:Rate:=
 ⟨4547738,2560793,1445734,15993472,
  fun i=>([0,2159690000000,4109323133756,6613217916962,8844366875359,11004056771784,13293068042752,15393134325532,17688733785280,19906260951936,22031067107956,24301952365100][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6613217916962,8844366875359,11004056875359,13293068042752,15457584792321,17688733785280,19906285959714,22137434918111,24301952365100][i]?).getD 0,24301952365100⟩

theorem paid7_17_4_5:Paid7 price7_17_4_5 11 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,4006527,1986944⟩,⟨17108530,1445734,4547738⟩,⟨19999998,1997824,2008703⟩,⟨24308403,1685073,827808⟩,⟨28723708,1453952,0⟩,⟨32675998,1230267,0⟩,⟨38432673,1000000,993472⟩,⟨41794464,940792,0⟩,⟨45856849,841761,0⟩,⟨52283328,714285,993472⟩]) Kq

theorem cover7_17_4_5:price7_17_4_5.cover7 (dues7 5) 11 10000000 17 145419610=true:=
 by decide+kernel

theorem bill7_17_4_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*17≤n):
  1170570+2*132130*17≤(∑i,(17-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1170570) paid7_17_4_5 cover7_17_4_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_17_4_6:Rate:=
 ⟨8042582,1957417,0,18042581,
  fun i=>([0,2159690000000,4452913800336,7014097962845,9492232786984,11919831043704,14303797285441,16687763502023,19071730278524,21455695986399][i]?).getD 0,
  fun _ i=>([0,2159690000000,4452913800336,7014097962845,9492232786984,11919831043704,14303797285441,16687763502023,19071730278524,21455695986399][i]?).getD 0,21455696506054⟩

theorem paid7_17_4_6:Paid7 price7_17_4_6 9 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,1957417,6085164⟩,⟨18695056,652472,7390109⟩,⟨20620096,2577511,0⟩,⟨28826051,1316647,4092640⟩,⟨32545103,1354006,1875961⟩,⟨41647561,902350,3530831⟩,⟨56689572,391483,6085164⟩,⟨53317720,717587,3019471⟩]) Kq

theorem cover7_17_4_6:price7_17_4_6.cover7 (dues7 6) 9 10000000 17 150212899=true:=
 by decide+kernel

theorem bill7_17_4_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*17≤n):
  1170570+2*132130*17≤(∑i,(17-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1170570) paid7_17_4_6 cover7_17_4_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def price7_17_4_7:Rate:=
 ⟨7236498,1381750,690875,17927371,
  fun i=>([0,2159690000000,4433595429024,7106230503358,9431620615736,11843717574405,14212461085872,16581204628453][i]?).getD 0,
  fun _ i=>([0,2159690000000,4433595429024,7106230503358,9431620615736,11843717574405,14212461085872,16581204628453][i]?).getD 0,16581204711610⟩

theorem paid7_17_4_7:Paid7 price7_17_4_7 7 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2072625,5854748⟩,⟨15424907,2502464,4995070⟩,⟨20488424,2561053,0⟩,⟨29632703,1184952,4372517⟩,⟨38945990,690875,5854748⟩,⟨42653475,825079,3801977⟩]) Kq

theorem cover7_17_4_7:price7_17_4_7.cover7 (dues7 7) 7 10000000 17 139636845=true:=
 by decide+kernel

theorem bill7_17_4_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 17 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*17≤n):
  1170570+2*132130*17≤(∑i,(17-μ i))+2*n+34*(1059-h):=
 bill7 (G:=1170570) paid7_17_4_7 cover7_17_4_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

end
end Aster71.Odd
end
noncomputable section
namespace Aster71.Contact
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
section
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
namespace Seven
open Aster71.Bevel Aster71.Contact.Triple.LineEight
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem guard1222(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)
  (h:z^m∣T H)(hb:b≤17)(j:ℕ)(hj:j≤13):
  z^(Aster71.Odd.dues7 4 (min b m) j)∣T (iter 0 j (pd 1 (pd 2 (pd 2 (pd 2 H))))):=by
 have hidx:Raw.index (pd 1 (pd 2 (pd 2 (pd 2 H))))≤0:=(index_lo 1 (index_lo 2 (index_lo 2 (index_lo 2 hi))))
 have h₁:=dvd_trans (pow_dvd_pow _ (min_le_right b m)) h
 have base:=step17_1222 α β hi ht hm h₁
 have h₀:=sevenIter hidx base j
 have hn:=(min_le_left b m).trans hb
 interval_cases j
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step1_1222 α β hi ht hm h₁)) (step3_1222 α β hi ht hm h₁)) (step5_1222 α β hi ht hm h₁)) (step7_1222 α β hi ht hm h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 4 n 0) (fun n=>(max (max (max (max (min n 17-4-0) (min n 1-0)) (min n 3-1)) (min n 5-2)) (min n 7-3))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step2_01222 α β hi ht hm h₁)) (step4_01222 α β hi ht hm h₁)) (step6_01222 α β hi ht hm h₁)) (step8_01222 α β hi ht hm h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 4 n 1) (fun n=>(max (max (max (max (min n 17-4-1) (min n 2-1)) (min n 4-2)) (min n 6-3)) (min n 8-4))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step3_001222 α β hi ht hm h₁)) (step5_001222 α β hi ht hm h₁)) (step7_001222 α β hi ht hm h₁)) (step9_001222 α β hi ht hm h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 4 n 2) (fun n=>(max (max (max (max (min n 17-4-2) (min n 3-2)) (min n 5-3)) (min n 7-4)) (min n 9-5))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step4_0001222 α β hi ht hm h₁)) (step6_0001222 α β hi ht hm h₁)) (step8_0001222 α β hi ht hm h₁)) (step10_0001222 α β hi ht hm h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 4 n 3) (fun n=>(max (max (max (max (min n 17-4-3) (min n 4-3)) (min n 6-4)) (min n 8-5)) (min n 10-6))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step5_00001222 α β hi ht hm h₁)) (step7_00001222 α β hi ht hm h₁)) (step9_00001222 α β hi ht hm h₁)) (step11_00001222 α β hi ht hm h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 4 n 4) (fun n=>(max (max (max (max (min n 17-4-4) (min n 5-4)) (min n 7-5)) (min n 9-6)) (min n 11-7))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step6_000001222 α β hi ht hm h₁)) (step8_000001222 α β hi ht hm h₁)) (step10_000001222 α β hi ht hm h₁)) (step12_000001222 α β hi ht hm h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 4 n 5) (fun n=>(max (max (max (max (min n 17-4-5) (min n 6-5)) (min n 8-6)) (min n 10-7)) (min n 12-8))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step7_0000001222 α β hi ht hm h₁)) (step9_0000001222 α β hi ht hm h₁)) (step11_0000001222 α β hi ht hm h₁)) (step13_0000001222 α β hi ht hm h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 4 n 6) (fun n=>(max (max (max (max (min n 17-4-6) (min n 7-6)) (min n 9-7)) (min n 11-8)) (min n 13-9))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step8_00000001222 α β hi ht hm h₁)) (step10_00000001222 α β hi ht hm h₁)) (step12_00000001222 α β hi ht hm h₁)) (step14_00000001222 α β hi ht hm h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 4 n 7) (fun n=>(max (max (max (max (min n 17-4-7) (min n 8-7)) (min n 10-8)) (min n 12-9)) (min n 14-10))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step9_000000001222 α β hi ht hm h₁)) (step11_000000001222 α β hi ht hm h₁)) (step13_000000001222 α β hi ht hm h₁)) (step15_000000001222 α β hi ht hm h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 4 n 8) (fun n=>(max (max (max (max (min n 17-4-8) (min n 9-8)) (min n 11-9)) (min n 13-10)) (min n 15-11))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step10_0000000001222 α β hi ht hm h₁)) (step12_0000000001222 α β hi ht hm h₁)) (step14_0000000001222 α β hi ht hm h₁)) (step16_0000000001222 α β hi ht hm h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 4 n 9) (fun n=>(max (max (max (max (min n 17-4-9) (min n 10-9)) (min n 12-10)) (min n 14-11)) (min n 16-12))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step11_00000000001222 α β hi ht hm h₁)) (step13_00000000001222 α β hi ht hm h₁)) (step15_00000000001222 α β hi ht hm h₁)) (step17_00000000001222 α β hi ht hm h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 4 n 10) (fun n=>(max (max (max (max (min n 17-4-10) (min n 11-10)) (min n 13-11)) (min n 15-12)) (min n 17-13))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step12_000000000001222 α β hi ht hm h₁)) (step14_000000000001222 α β hi ht hm h₁)) (step16_000000000001222 α β hi ht hm h₁)) (step17_000000000001222 α β hi ht hm h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 4 n 11) (fun n=>(max (max (max (max (min n 17-4-11) (min n 12-11)) (min n 14-12)) (min n 16-13)) (min n 17-14))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower h₀ (step13_0000000000001222 α β hi ht hm h₁)) (step15_0000000000001222 α β hi ht hm h₁)) (step17_0000000000001222 α β hi ht hm h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 4 n 12) (fun n=>(max (max (max (min n 17-4-12) (min n 13-12)) (min n 15-13)) (min n 17-14))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower h₀ (step14_00000000000001222 α β hi ht hm h₁)) (step16_00000000000001222 α β hi ht hm h₁)) (step17_00000000000001222 α β hi ht hm h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 4 n 13) (fun n=>(max (max (max (min n 17-4-13) (min n 14-13)) (min n 16-14)) (min n 17-15))) Kq)).trans hv

theorem guard11113(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)
  (h:z^m∣T H)(hb:b≤17)(j:ℕ)(hj:j≤12):
  z^(Aster71.Odd.dues7 5 (min b m) j)∣T (iter 0 j (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))):=by
 have hidx:Raw.index (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))≤0:=(index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi)))))
 have h₁:=dvd_trans (pow_dvd_pow _ (min_le_right b m)) h
 have base:=step17_11113 α β hi ht hm h1222 h₁
 have h₀:=sevenIter hidx base j
 have hn:=(min_le_left b m).trans hb
 interval_cases j
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step2_11113 α β hi ht hm h1222 h₁)) (step4_11113 α β hi ht hm h1222 h₁)) (step6_11113 α β hi ht hm h1222 h₁)) (step9_11113 α β hi ht hm h1222 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 0) (fun n=>(max (max (max (max (min n 17-5-0) (min n 2-1)) (min n 4-2)) (min n 6-3)) (min n 9-4))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step3_011113 α β hi ht hm h1222 h₁)) (step5_011113 α β hi ht hm h1222 h₁)) (step7_011113 α β hi ht hm h1222 h₁)) (step10_011113 α β hi ht hm h1222 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 1) (fun n=>(max (max (max (max (min n 17-5-1) (min n 3-2)) (min n 5-3)) (min n 7-4)) (min n 10-5))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step4_0011113 α β hi ht hm h1222 h₁)) (step6_0011113 α β hi ht hm h1222 h₁)) (step8_0011113 α β hi ht hm h1222 h₁)) (step11_0011113 α β hi ht hm h1222 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 2) (fun n=>(max (max (max (max (min n 17-5-2) (min n 4-3)) (min n 6-4)) (min n 8-5)) (min n 11-6))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step5_00011113 α β hi ht hm h1222 h₁)) (step7_00011113 α β hi ht hm h1222 h₁)) (step9_00011113 α β hi ht hm h1222 h₁)) (step12_00011113 α β hi ht hm h1222 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 3) (fun n=>(max (max (max (max (min n 17-5-3) (min n 5-4)) (min n 7-5)) (min n 9-6)) (min n 12-7))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step6_000011113 α β hi ht hm h1222 h₁)) (step8_000011113 α β hi ht hm h1222 h₁)) (step10_000011113 α β hi ht hm h1222 h₁)) (step13_000011113 α β hi ht hm h1222 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 4) (fun n=>(max (max (max (max (min n 17-5-4) (min n 6-5)) (min n 8-6)) (min n 10-7)) (min n 13-8))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step7_0000011113 α β hi ht hm h1222 h₁)) (step9_0000011113 α β hi ht hm h1222 h₁)) (step11_0000011113 α β hi ht hm h1222 h₁)) (step14_0000011113 α β hi ht hm h1222 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 5) (fun n=>(max (max (max (max (min n 17-5-5) (min n 7-6)) (min n 9-7)) (min n 11-8)) (min n 14-9))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step8_00000011113 α β hi ht hm h1222 h₁)) (step10_00000011113 α β hi ht hm h1222 h₁)) (step12_00000011113 α β hi ht hm h1222 h₁)) (step15_00000011113 α β hi ht hm h1222 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 6) (fun n=>(max (max (max (max (min n 17-5-6) (min n 8-7)) (min n 10-8)) (min n 12-9)) (min n 15-10))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step9_000000011113 α β hi ht hm h1222 h₁)) (step11_000000011113 α β hi ht hm h1222 h₁)) (step13_000000011113 α β hi ht hm h1222 h₁)) (step16_000000011113 α β hi ht hm h1222 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 7) (fun n=>(max (max (max (max (min n 17-5-7) (min n 9-8)) (min n 11-9)) (min n 13-10)) (min n 16-11))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step10_0000000011113 α β hi ht hm h1222 h₁)) (step12_0000000011113 α β hi ht hm h1222 h₁)) (step14_0000000011113 α β hi ht hm h1222 h₁)) (step17_0000000011113 α β hi ht hm h1222 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 8) (fun n=>(max (max (max (max (min n 17-5-8) (min n 10-9)) (min n 12-10)) (min n 14-11)) (min n 17-12))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step11_00000000011113 α β hi ht hm h1222 h₁)) (step13_00000000011113 α β hi ht hm h1222 h₁)) (step15_00000000011113 α β hi ht hm h1222 h₁)) (step17_00000000011113 α β hi ht hm h1222 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 9) (fun n=>(max (max (max (max (min n 17-5-9) (min n 11-10)) (min n 13-11)) (min n 15-12)) (min n 17-13))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step12_000000000011113 α β hi ht hm h1222 h₁)) (step14_000000000011113 α β hi ht hm h1222 h₁)) (step16_000000000011113 α β hi ht hm h1222 h₁)) (step17_000000000011113 α β hi ht hm h1222 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 10) (fun n=>(max (max (max (max (min n 17-5-10) (min n 12-11)) (min n 14-12)) (min n 16-13)) (min n 17-14))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower h₀ (step13_0000000000011113 α β hi ht hm h1222 h₁)) (step15_0000000000011113 α β hi ht hm h1222 h₁)) (step17_0000000000011113 α β hi ht hm h1222 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 11) (fun n=>(max (max (max (min n 17-5-11) (min n 13-12)) (min n 15-13)) (min n 17-14))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower h₀ (step14_00000000000011113 α β hi ht hm h1222 h₁)) (step16_00000000000011113 α β hi ht hm h1222 h₁)) (step17_00000000000011113 α β hi ht hm h1222 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 12) (fun n=>(max (max (max (min n 17-5-12) (min n 14-13)) (min n 16-14)) (min n 17-15))) Kq)).trans hv

theorem guard11122(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)
  (h:z^m∣T H)(hb:b≤17)(j:ℕ)(hj:j≤12):
  z^(Aster71.Odd.dues7 5 (min b m) j)∣T (iter 0 j (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))):=by
 have hidx:Raw.index (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))≤0:=(index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi)))))
 have h₁:=dvd_trans (pow_dvd_pow _ (min_le_right b m)) h
 have base:=step17_11122 α β hi ht hm h1222 h11113 h₁
 have h₀:=sevenIter hidx base j
 have hn:=(min_le_left b m).trans hb
 interval_cases j
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step2_11122 α β hi ht hm h1222 h11113 h₁)) (step4_11122 α β hi ht hm h1222 h11113 h₁)) (step6_11122 α β hi ht hm h1222 h11113 h₁)) (step9_11122 α β hi ht hm h1222 h11113 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 0) (fun n=>(max (max (max (max (min n 17-5-0) (min n 2-1)) (min n 4-2)) (min n 6-3)) (min n 9-4))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step3_011122 α β hi ht hm h1222 h11113 h₁)) (step5_011122 α β hi ht hm h1222 h11113 h₁)) (step7_011122 α β hi ht hm h1222 h11113 h₁)) (step10_011122 α β hi ht hm h1222 h11113 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 1) (fun n=>(max (max (max (max (min n 17-5-1) (min n 3-2)) (min n 5-3)) (min n 7-4)) (min n 10-5))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step4_0011122 α β hi ht hm h1222 h11113 h₁)) (step6_0011122 α β hi ht hm h1222 h11113 h₁)) (step8_0011122 α β hi ht hm h1222 h11113 h₁)) (step11_0011122 α β hi ht hm h1222 h11113 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 2) (fun n=>(max (max (max (max (min n 17-5-2) (min n 4-3)) (min n 6-4)) (min n 8-5)) (min n 11-6))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step5_00011122 α β hi ht hm h1222 h11113 h₁)) (step7_00011122 α β hi ht hm h1222 h11113 h₁)) (step9_00011122 α β hi ht hm h1222 h11113 h₁)) (step12_00011122 α β hi ht hm h1222 h11113 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 3) (fun n=>(max (max (max (max (min n 17-5-3) (min n 5-4)) (min n 7-5)) (min n 9-6)) (min n 12-7))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step6_000011122 α β hi ht hm h1222 h11113 h₁)) (step8_000011122 α β hi ht hm h1222 h11113 h₁)) (step10_000011122 α β hi ht hm h1222 h11113 h₁)) (step13_000011122 α β hi ht hm h1222 h11113 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 4) (fun n=>(max (max (max (max (min n 17-5-4) (min n 6-5)) (min n 8-6)) (min n 10-7)) (min n 13-8))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step7_0000011122 α β hi ht hm h1222 h11113 h₁)) (step9_0000011122 α β hi ht hm h1222 h11113 h₁)) (step11_0000011122 α β hi ht hm h1222 h11113 h₁)) (step14_0000011122 α β hi ht hm h1222 h11113 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 5) (fun n=>(max (max (max (max (min n 17-5-5) (min n 7-6)) (min n 9-7)) (min n 11-8)) (min n 14-9))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step8_00000011122 α β hi ht hm h1222 h11113 h₁)) (step10_00000011122 α β hi ht hm h1222 h11113 h₁)) (step12_00000011122 α β hi ht hm h1222 h11113 h₁)) (step15_00000011122 α β hi ht hm h1222 h11113 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 6) (fun n=>(max (max (max (max (min n 17-5-6) (min n 8-7)) (min n 10-8)) (min n 12-9)) (min n 15-10))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step9_000000011122 α β hi ht hm h1222 h11113 h₁)) (step11_000000011122 α β hi ht hm h1222 h11113 h₁)) (step13_000000011122 α β hi ht hm h1222 h11113 h₁)) (step16_000000011122 α β hi ht hm h1222 h11113 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 7) (fun n=>(max (max (max (max (min n 17-5-7) (min n 9-8)) (min n 11-9)) (min n 13-10)) (min n 16-11))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step10_0000000011122 α β hi ht hm h1222 h11113 h₁)) (step12_0000000011122 α β hi ht hm h1222 h11113 h₁)) (step14_0000000011122 α β hi ht hm h1222 h11113 h₁)) (step17_0000000011122 α β hi ht hm h1222 h11113 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 8) (fun n=>(max (max (max (max (min n 17-5-8) (min n 10-9)) (min n 12-10)) (min n 14-11)) (min n 17-12))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step11_00000000011122 α β hi ht hm h1222 h11113 h₁)) (step13_00000000011122 α β hi ht hm h1222 h11113 h₁)) (step15_00000000011122 α β hi ht hm h1222 h11113 h₁)) (step17_00000000011122 α β hi ht hm h1222 h11113 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 9) (fun n=>(max (max (max (max (min n 17-5-9) (min n 11-10)) (min n 13-11)) (min n 15-12)) (min n 17-13))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step12_000000000011122 α β hi ht hm h1222 h11113 h₁)) (step14_000000000011122 α β hi ht hm h1222 h11113 h₁)) (step16_000000000011122 α β hi ht hm h1222 h11113 h₁)) (step17_000000000011122 α β hi ht hm h1222 h11113 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 10) (fun n=>(max (max (max (max (min n 17-5-10) (min n 12-11)) (min n 14-12)) (min n 16-13)) (min n 17-14))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower h₀ (step13_0000000000011122 α β hi ht hm h1222 h11113 h₁)) (step15_0000000000011122 α β hi ht hm h1222 h11113 h₁)) (step17_0000000000011122 α β hi ht hm h1222 h11113 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 11) (fun n=>(max (max (max (min n 17-5-11) (min n 13-12)) (min n 15-13)) (min n 17-14))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower h₀ (step14_00000000000011122 α β hi ht hm h1222 h11113 h₁)) (step16_00000000000011122 α β hi ht hm h1222 h11113 h₁)) (step17_00000000000011122 α β hi ht hm h1222 h11113 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 5 n 12) (fun n=>(max (max (max (min n 17-5-12) (min n 14-13)) (min n 16-14)) (min n 17-15))) Kq)).trans hv

theorem guard111112(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)
  (h:z^m∣T H)(hb:b≤17)(j:ℕ)(hj:j≤11):
  z^(Aster71.Odd.dues7 6 (min b m) j)∣T (iter 0 j (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))):=by
 have hidx:Raw.index (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))≤0:=(index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi))))))
 have h₁:=dvd_trans (pow_dvd_pow _ (min_le_right b m)) h
 have base:=step17_111112 α β hi ht hm h1222 h11113 h11122 h₁
 have h₀:=sevenIter hidx base j
 have hn:=(min_le_left b m).trans hb
 interval_cases j
 · have hv:=(maxPower (maxPower (maxPower (maxPower (maxPower h₀ (step2_111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step4_111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step6_111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step8_111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step10_111112 α β hi ht hm h1222 h11113 h11122 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 6 n 0) (fun n=>(max (max (max (max (max (min n 17-6-0) (min n 2-1)) (min n 4-2)) (min n 6-3)) (min n 8-4)) (min n 10-5))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower (maxPower h₀ (step3_0111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step5_0111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step7_0111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step9_0111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step11_0111112 α β hi ht hm h1222 h11113 h11122 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 6 n 1) (fun n=>(max (max (max (max (max (min n 17-6-1) (min n 3-2)) (min n 5-3)) (min n 7-4)) (min n 9-5)) (min n 11-6))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower (maxPower h₀ (step4_00111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step6_00111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step8_00111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step10_00111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step12_00111112 α β hi ht hm h1222 h11113 h11122 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 6 n 2) (fun n=>(max (max (max (max (max (min n 17-6-2) (min n 4-3)) (min n 6-4)) (min n 8-5)) (min n 10-6)) (min n 12-7))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower (maxPower h₀ (step5_000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step7_000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step9_000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step11_000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step13_000111112 α β hi ht hm h1222 h11113 h11122 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 6 n 3) (fun n=>(max (max (max (max (max (min n 17-6-3) (min n 5-4)) (min n 7-5)) (min n 9-6)) (min n 11-7)) (min n 13-8))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower (maxPower h₀ (step6_0000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step8_0000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step10_0000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step12_0000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step14_0000111112 α β hi ht hm h1222 h11113 h11122 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 6 n 4) (fun n=>(max (max (max (max (max (min n 17-6-4) (min n 6-5)) (min n 8-6)) (min n 10-7)) (min n 12-8)) (min n 14-9))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower (maxPower h₀ (step7_00000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step9_00000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step11_00000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step13_00000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step15_00000111112 α β hi ht hm h1222 h11113 h11122 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 6 n 5) (fun n=>(max (max (max (max (max (min n 17-6-5) (min n 7-6)) (min n 9-7)) (min n 11-8)) (min n 13-9)) (min n 15-10))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower (maxPower h₀ (step8_000000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step10_000000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step12_000000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step14_000000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step16_000000111112 α β hi ht hm h1222 h11113 h11122 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 6 n 6) (fun n=>(max (max (max (max (max (min n 17-6-6) (min n 8-7)) (min n 10-8)) (min n 12-9)) (min n 14-10)) (min n 16-11))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower (maxPower h₀ (step9_0000000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step11_0000000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step13_0000000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step15_0000000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step17_0000000111112 α β hi ht hm h1222 h11113 h11122 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 6 n 7) (fun n=>(max (max (max (max (max (min n 17-6-7) (min n 9-8)) (min n 11-9)) (min n 13-10)) (min n 15-11)) (min n 17-12))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower (maxPower h₀ (step10_00000000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step12_00000000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step14_00000000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step16_00000000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step17_00000000111112 α β hi ht hm h1222 h11113 h11122 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 6 n 8) (fun n=>(max (max (max (max (max (min n 17-6-8) (min n 10-9)) (min n 12-10)) (min n 14-11)) (min n 16-12)) (min n 17-13))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step11_000000000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step13_000000000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step15_000000000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step17_000000000111112 α β hi ht hm h1222 h11113 h11122 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 6 n 9) (fun n=>(max (max (max (max (min n 17-6-9) (min n 11-10)) (min n 13-11)) (min n 15-12)) (min n 17-13))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step12_0000000000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step14_0000000000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step16_0000000000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step17_0000000000111112 α β hi ht hm h1222 h11113 h11122 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 6 n 10) (fun n=>(max (max (max (max (min n 17-6-10) (min n 12-11)) (min n 14-12)) (min n 16-13)) (min n 17-14))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower h₀ (step13_00000000000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step15_00000000000111112 α β hi ht hm h1222 h11113 h11122 h₁)) (step17_00000000000111112 α β hi ht hm h1222 h11113 h11122 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 6 n 11) (fun n=>(max (max (max (min n 17-6-11) (min n 13-12)) (min n 15-13)) (min n 17-14))) Kq)).trans hv

theorem guard1111111(hi:Raw.index H≤7)(ht:pd 3 (pd 3 H)=0)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)(h111112:(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0)
  (h:z^m∣T H)(hb:b≤17)(j:ℕ)(hj:j≤10):
  z^(Aster71.Odd.dues7 7 (min b m) j)∣T (iter 0 j (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))):=by
 have hidx:Raw.index (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))≤0:=(index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi)))))))
 have h₁:=dvd_trans (pow_dvd_pow _ (min_le_right b m)) h
 have base:=step17_1111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁
 have h₀:=sevenIter hidx base j
 have hn:=(min_le_left b m).trans hb
 interval_cases j
 · have hv:=(maxPower (maxPower (maxPower (maxPower (maxPower h₀ (step3_1111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step5_1111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step7_1111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step9_1111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step11_1111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 7 n 0) (fun n=>(max (max (max (max (max (min n 17-7-0) (min n 3-2)) (min n 5-3)) (min n 7-4)) (min n 9-5)) (min n 11-6))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower (maxPower h₀ (step4_01111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step6_01111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step8_01111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step10_01111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step12_01111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 7 n 1) (fun n=>(max (max (max (max (max (min n 17-7-1) (min n 4-3)) (min n 6-4)) (min n 8-5)) (min n 10-6)) (min n 12-7))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower (maxPower h₀ (step5_001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step7_001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step9_001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step11_001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step13_001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 7 n 2) (fun n=>(max (max (max (max (max (min n 17-7-2) (min n 5-4)) (min n 7-5)) (min n 9-6)) (min n 11-7)) (min n 13-8))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower (maxPower h₀ (step6_0001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step8_0001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step10_0001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step12_0001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step14_0001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 7 n 3) (fun n=>(max (max (max (max (max (min n 17-7-3) (min n 6-5)) (min n 8-6)) (min n 10-7)) (min n 12-8)) (min n 14-9))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower (maxPower h₀ (step7_00001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step9_00001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step11_00001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step13_00001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step15_00001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 7 n 4) (fun n=>(max (max (max (max (max (min n 17-7-4) (min n 7-6)) (min n 9-7)) (min n 11-8)) (min n 13-9)) (min n 15-10))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower (maxPower h₀ (step8_000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step10_000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step12_000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step14_000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step16_000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 7 n 5) (fun n=>(max (max (max (max (max (min n 17-7-5) (min n 8-7)) (min n 10-8)) (min n 12-9)) (min n 14-10)) (min n 16-11))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower (maxPower h₀ (step9_0000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step11_0000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step13_0000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step15_0000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step17_0000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 7 n 6) (fun n=>(max (max (max (max (max (min n 17-7-6) (min n 9-8)) (min n 11-9)) (min n 13-10)) (min n 15-11)) (min n 17-12))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower (maxPower h₀ (step10_00000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step12_00000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step14_00000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step16_00000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step17_00000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 7 n 7) (fun n=>(max (max (max (max (max (min n 17-7-7) (min n 10-9)) (min n 12-10)) (min n 14-11)) (min n 16-12)) (min n 17-13))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step11_000000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step13_000000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step15_000000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step17_000000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 7 n 8) (fun n=>(max (max (max (max (min n 17-7-8) (min n 11-10)) (min n 13-11)) (min n 15-12)) (min n 17-13))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower (maxPower h₀ (step12_0000000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step14_0000000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step16_0000000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step17_0000000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 7 n 9) (fun n=>(max (max (max (max (min n 17-7-9) (min n 12-11)) (min n 14-12)) (min n 16-13)) (min n 17-14))) Kq)).trans hv
 · have hv:=(maxPower (maxPower (maxPower h₀ (step13_00000000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step15_00000000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁)) (step17_00000000001111111 α β hi ht hm h1222 h11113 h11122 h111112 h₁))
   exact(pow_dvd_pow _ (tinyBound hn (fun n=>Aster71.Odd.dues7 7 n 10) (fun n=>(max (max (max (min n 17-7-10) (min n 13-12)) (min n 15-13)) (min n 17-14))) Kq)).trans hv


end Seven
end Triple
end
section
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
namespace Seven
open Aster71.Bevel Aster71.Contact.Triple.LineEight
open LineEight

variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem singleSeven(hi:Raw.index H=7)(hu:ord x=7)
  (hm:topSlope H≤r+2*x.degree)(hx:x 0=0)
  (hn:cut x H≠0)(d:ℕ):
  ∃P:Polynomial (Polynomial k),Odd.lift P=cut x H∧P≠0∧P.natDegree≤r ∧
   Odd.height d P+d*x.degree≤altitude d H:=by
 have hs (y:Shape) (hy:y∈(cut x H).support):y=Finsupp.single 0 (y 0)∧y.degree≤r:=by
  unfold cut at hy
  have hv:=step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
  rw[show y+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2)
    + Finsupp.single 3 (x 3)=y+x by ext i;fin_cases i<;>simp] at hv
  have hl:ord (y+x)≤7:=(Finset.le_sup (f:=ord) hv).trans hi.le
  have he:ord (y+x)=7∧y 1=0∧y 2=0∧y 3=0:=by
   rw[ord_eq] at hu hl ⊢
   simp only[Finsupp.add_apply] at hl ⊢
   omega
  have hd:=(Finset.le_sup (f:=Finsupp.weight slope) hv).trans hm
  rw[slope_eq,map_add Finsupp.degree] at hd
  have hx':=deg_eq x
  simp only[Finsupp.add_apply] at hd
  refine⟨?_,by omega⟩
  ext i
  fin_cases i<;>simp[he.2.1,he.2.2.1,he.2.2.2]
 obtain⟨P,hp⟩:=Odd.from_single (G:=cut x H) (fun y hy=>(hs y hy).1)
 have hp':P≠0:=by intro he;exact hn (hp.symm.trans (by simp[he,Odd.lift]))
 have hy (i:ℕ) (hc:P.coeff i≠0):Finsupp.single 0 i∈(cut x H).support:=by
  rwa[MvPolynomial.mem_support_iff,←hp,Odd.lift_coeff]
 refine⟨P,hp,hp',?_,?_⟩
 · simpa using (hs _ (hy _ (Polynomial.leadingCoeff_ne_zero.mpr hp'))).2
 have hv:Odd.height d P≤altitude d (cut x H):=by
  refine Odd.height_upper hp' fun i hc=> ?_
  have hx:=Raw.ceiling d _ _ (hy i hc)
  rwa[←hp,Odd.lift_coeff,Finsupp.degree_single,hp] at hx
 rw[Nat.mul_comm d]
 exact(Nat.add_le_add_right hv _).trans (cut_cost hn d)


theorem noSeven(hu:Raw.index H=7)(ht:Clipped.endWeight H≤1)
  (hb:H.totalDegree≤17)(hm:pd 2 (pd 3 H)=0)(h1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))=0)(h11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0)(h11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0)(h111112:(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0)(h1111111:(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0):False:=by

 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,hh⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) ord
 have he:ord x=7:=hh.symm.trans hu
 have h3:=(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hx).trans ht
 rw[Clipped.tag_eq] at h3
 have hv:=cut_ne7 hx ((le_totalDegree hx).trans hb)
 rw[ord_eq] at he
 have hall:(x 1=1∧x 2=3∧x 3=0)∨(x 1=4∧x 2=0∧x 3=1)∨(x 1=3∧x 2=2∧x 3=0)∨(x 1=5∧x 2=1∧x 3=0)∨(x 1=7∧x 2=0∧x 3=0)∨(x 1=2∧x 2=1∧x 3=1)∨(x 1=0∧x 2=2∧x 3=1):=by omega
 unfold cut at hv
 apply hv
 rcases hall with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c]
   change iter 0 _ (pd 1 (pd 2 (pd 2 (pd 2 H))))=0
   simp only[h1222,map_zero,axisNil]
 · rw[a,b,c]
   change iter 0 _ (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0
   simp only[h11113,map_zero,axisNil]
 · rw[a,b,c]
   change iter 0 _ (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0
   simp only[h11122,map_zero,axisNil]
 · rw[a,b,c]
   change iter 0 _ (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0
   simp only[h111112,map_zero,axisNil]
 · rw[a,b,c]
   change iter 0 _ (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0
   simp only[h1111111,map_zero,axisNil]
 · rw[a,b,c]
   change iter 0 _ (pd 1 (pd 1 (pd 2 (pd 3 H))))=0
   simp only[hm,map_zero,axisNil]
 · rw[a,b,c]
   change iter 0 _ (pd 2 (pd 2 (pd 3 H)))=0
   simp only[hm,map_zero,axisNil]

theorem chooseSeven(hu:Raw.index H=7)(ht:Clipped.endWeight H≤1)
  (hm:pd 2 (pd 3 H)=0)(hb:H.totalDegree=b)(hb':b≤17)
  (hp:∀i,Precision (pin i) (msg i) H (μ i)):
  ∃x:Shape,x 0=0∧ord x=7∧4≤x.degree∧x.degree≤7∧cut x H≠0 ∧
   ∀i j,j≤17-x.degree→lineX (pin i)^(Odd.dues7 x.degree (min b (μ i)) j) ∣
    tube (pin i) (msg i) (iter 0 j (cut x H)):=by
 have ht':=two_zero ht
 by_cases v1222:(pd 1 (pd 2 (pd 2 (pd 2 H))))≠0
 · refine⟨axis22 1 3 0,rfl,(axisOrd ..).trans Dp,
    by rw[axisDegree]<;>decide,by rw[axisDegree]<;>decide, ?_, ?_⟩
   · rw[axisCut]
     exact v1222
   intro i j hj
   rw[axisDegree] at hj ⊢
   rw[axisCut]
   exact guard1222 _ _ hu.le ht' hm (hp i).divides hb' j hj
 have h1222:=not_ne_iff.mp v1222
 by_cases v11113:(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))≠0
 · refine⟨axis22 4 0 1,rfl,(axisOrd ..).trans Dp,
    by rw[axisDegree]<;>decide,by rw[axisDegree]<;>decide, ?_, ?_⟩
   · rw[axisCut]
     exact v11113
   intro i j hj
   rw[axisDegree] at hj ⊢
   rw[axisCut]
   exact guard11113 _ _ hu.le ht' hm h1222 (hp i).divides hb' j hj
 have h11113:=not_ne_iff.mp v11113
 by_cases v11122:(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))≠0
 · refine⟨axis22 3 2 0,rfl,(axisOrd ..).trans Dp,
    by rw[axisDegree]<;>decide,by rw[axisDegree]<;>decide, ?_, ?_⟩
   · rw[axisCut]
     exact v11122
   intro i j hj
   rw[axisDegree] at hj ⊢
   rw[axisCut]
   exact guard11122 _ _ hu.le ht' hm h1222 h11113 (hp i).divides hb' j hj
 have h11122:=not_ne_iff.mp v11122
 by_cases v111112:(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))≠0
 · refine⟨axis22 5 1 0,rfl,(axisOrd ..).trans Dp,
    by rw[axisDegree]<;>decide,by rw[axisDegree]<;>decide, ?_, ?_⟩
   · rw[axisCut]
     exact v111112
   intro i j hj
   rw[axisDegree] at hj ⊢
   rw[axisCut]
   exact guard111112 _ _ hu.le ht' hm h1222 h11113 h11122 (hp i).divides hb' j hj
 have h111112:=not_ne_iff.mp v111112
 by_cases v1111111:(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))≠0
 · refine⟨axis22 7 0 0,rfl,(axisOrd ..).trans Dp,
    by rw[axisDegree]<;>decide,by rw[axisDegree]<;>decide, ?_, ?_⟩
   · rw[axisCut]
     exact v1111111
   intro i j hj
   rw[axisDegree] at hj ⊢
   rw[axisCut]
   exact guard1111111 _ _ hu.le ht' hm h1222 h11113 h11122 h111112 (hp i).divides hb' j hj
 have h1111111:=not_ne_iff.mp v1111111
 exact(noSeven hu ht (by omega) hm h1222 h11113 h11122 h111112 h1111111).elim

def Billed(b v G:ℕ):Prop:=
 ∀{k ι:Type} [Field k] [Fintype ι] [CharP k 2130706433]
  {pin msg:ι→k}{h l n:ℕ}{μ:ι→ℕ}{P:Polynomial (Polynomial k)},
 4≤l→l≤7→Odd.Samples pin msg (131071+h) 178305→h≤1059→ P≠0 →
  P.natDegree≤b+v-2*l →
  (∀i j,j≤b+v-2*l→(Polynomial.X-Polynomial.C (pin i))^(Odd.dues7 l (min b (μ i)) j) ∣
   (Polynomial.taylor (Polynomial.C (msg i)) P).coeff j) →
  Odd.height (131071+h) P+(131071+h)*l≤n→(131071+h)*b≤n →
   G+2*132130*b≤(∑i,(b-μ i))+2*n+34*(1059-h)

theorem contact{G:ℕ}(g:Odd.Samples pin msg (131071+h) 178305)
  (hh:h≤1059)(hu:Raw.index H=7)(ht:Clipped.endWeight H≤1)
  (hm:pd 2 (pd 3 H)=0)(hb:H.totalDegree=b)(hs:topSlope H=b+v)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))(hb':b≤17)(hv:v≤4)
  (hg:Billed b v G):
  G+2*132130*b≤(∑i,(b-μ i))+2*altitude (131071+h) H+34*(1059-h):=by
 obtain⟨x,hx,ho,hl,hr,hx',he⟩:=chooseSeven hu ht hm hb hb' hp
 obtain⟨P,hP,hn,hdeg,hc⟩:=singleSeven (r:=b+v-2*x.degree) hu ho (by omega) hx hx' (131071+h)
 have hnH:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 have h₀:=Raw.altitude_degree (131071+h) hnH
 rw[hb] at h₀
 exact hg hl hr g hh hn hdeg (fun i j hj=>mapCut7 hP (by omega) (he i j (by omega))) hc h₀

end Seven
end Triple
end
end Aster71.Contact
end
noncomputable section
namespace Aster71.Odd
open Polynomial Finset
variable{k ι:Type} [Field k][Fintype ι][CharP k 2130706433]
 {pin msg:ι→k}{μ:ι→ℕ}{P:k[X][X]}{h n:ℕ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000
def priceSlope7_15_2_12_160_4:Rate:=
 ⟨6010388,3979223,0,15999999,
  fun i=>([0,2157446298059,4314892611181,6605158103264,8840746602848,10998192696621,13233781628776,15331531558740,17603922120800,19770585070464][i]?).getD 0,
  fun _ i=>([0,2157446298059,4314892611181,6605158103264,8840746602848,10998192900907,13233781628776,15445904706112,17681493205696,19838939732040][i]?).getD 0,19838939732040⟩

theorem paidSlope7_15_2_12_160_4:Paid7 priceSlope7_15_2_12_160_4 9 178305 132130:=
 checked7 (rows:=[⟨0,0,9989611⟩,⟨9989611,2750929,4487753⟩,⟨17326411,1326407,4683980⟩,⟨19979227,2003462,1975760⟩,⟨24318878,1670735,963381⟩,⟨29735720,1248701,2264284⟩,⟨32430375,1230769,0⟩,⟨37045905,1066666,0⟩,⟨41262966,941176,0⟩]) Kq

theorem coverSlope7_15_2_12_160_4:priceSlope7_15_2_12_160_4.cover7 (dues7 4) 9 10000000 12 103958440=true:=
 by decide+kernel

theorem billSlope7_15_2_12_160_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*318498+160*132130*15≤100*(∑i,(12-μ i))+160*n+160*15*(1059-h):=
 billSlope7 (b:=15) (γ:=160) (G:=318498) paidSlope7_15_2_12_160_4 coverSlope7_15_2_12_160_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_12_160_5:Rate:=
 ⟨4506672,2506672,1493327,15999999,
  fun i=>([0,2159690000000,4110417259743,6617126749476,8845936473311,11005625942603,13303373387823,15408527183700][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6617126749476,8845936473311,11005626473311,13303373387823,15463063387823][i]?).getD 0,15463063387823⟩

theorem paidSlope7_15_2_12_160_5:Paid7 priceSlope7_15_2_12_160_5 7 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,4000000,1999999⟩,⟨17013342,1493327,4506672⟩,⟨19999995,2000000,1999999⟩,⟨24318471,1681523,866291⟩,⟨29993318,1250000,2249999⟩,⟨32724090,1230769,0⟩]) Kq

theorem coverSlope7_15_2_12_160_5:priceSlope7_15_2_12_160_5.cover7 (dues7 5) 7 10000000 12 95493309=true:=
 by decide+kernel

theorem billSlope7_15_2_12_160_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*318498+160*132130*15≤100*(∑i,(12-μ i))+160*n+160*15*(1059-h):=
 billSlope7 (b:=15) (γ:=160) (G:=318498) paidSlope7_15_2_12_160_5 coverSlope7_15_2_12_160_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_12_160_6:Rate:=
 ⟨6905335,2189328,0,15999998,
  fun i=>([0,1964165489416,3981174470535,6342239209641,8400825477287,10570398725831][i]?).getD 0,
  fun _ i=>([0,1964165489416,3981174470535,6342239209641,8400825477287,10570398725831][i]?).getD 0,10570398725831⟩

theorem paidSlope7_15_2_12_160_6:Paid7 priceSlope7_15_2_12_160_6 5 178305 132130:=
 checked7 (rows:=[⟨0,0,9094664⟩,⟨9094663,2189328,4716007⟩,⟨15041058,1574134,5331201⟩,⟨18526677,2189328,337351⟩,⟨29080892,729776,4716007⟩]) Kq

theorem coverSlope7_15_2_12_160_6:priceSlope7_15_2_12_160_6.cover7 (dues7 6) 5 10000000 12 89094653=true:=
 by decide+kernel

theorem billSlope7_15_2_12_160_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*318498+160*132130*15≤100*(∑i,(12-μ i))+160*n+160*15*(1059-h):=
 billSlope7 (b:=15) (γ:=160) (G:=318498) paidSlope7_15_2_12_160_6 coverSlope7_15_2_12_160_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_12_160_7:Rate:=
 ⟨8000000,0,0,16000000,
  fun i=>([0,1727752000000,3824904000000,6311769600000][i]?).getD 0,
  fun _ i=>([0,1727752000000,3824904000000,6311769600000][i]?).getD 0,6342240000000⟩

theorem paidSlope7_15_2_12_160_7:Paid7 priceSlope7_15_2_12_160_7 3 178305 132130:=
 checked7 (rows:=[⟨0,0,8000000⟩,⟨8000000,0,8000000⟩,⟨14400000,3200000,0⟩]) Kq

theorem coverSlope7_15_2_12_160_7:priceSlope7_15_2_12_160_7.cover7 (dues7 7) 3 10000000 12 80000000=true:=
 by decide+kernel

theorem billSlope7_15_2_12_160_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤3)
  (hv:∀i j,j≤3→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*318498+160*132130*15≤100*(∑i,(12-μ i))+160*n+160*15*(1059-h):=
 billSlope7 (b:=15) (γ:=160) (G:=318498) paidSlope7_15_2_12_160_7 coverSlope7_15_2_12_160_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_12_170_4:Rate:=
 ⟨6974068,3025931,0,16974067,
  fun i=>([0,2159690000000,4319379522267,6802039494356,9080260470513,11449256959687,13727478507261,16028409148692,18286734152169,20504096523168][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6802039494356,9080260470513,11449256959687,13727478507261,16028409148692,18286734152169,20529518001617][i]?).getD 0,20529518001617⟩

theorem paidSlope7_15_2_12_170_4:Paid7 priceSlope7_15_2_12_170_4 9 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999999,2753790,4492419⟩,⟨17982715,1008643,5965424⟩,⟨20000001,2324689,701241⟩,⟨25991094,1568996,2267079⟩,⟨33861707,1008643,3948137⟩,⟨33502563,1305697,0⟩,⟨49423669,605186,3948137⟩,⟨41981712,998474,0⟩]) Kq

theorem coverSlope7_15_2_12_170_4:priceSlope7_15_2_12_170_4.cover7 (dues7 4) 9 10000000 12 107896264=true:=
 by decide+kernel

theorem billSlope7_15_2_12_170_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*326927+170*132130*15≤100*(∑i,(12-μ i))+170*n+170*15*(1059-h):=
 billSlope7 (b:=15) (γ:=170) (G:=326927) paidSlope7_15_2_12_170_4 coverSlope7_15_2_12_170_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_12_170_5:Rate:=
 ⟨5324603,2013095,1331150,16655751,
  fun i=>([0,2159690000000,4220372730664,6772671250506,9003685403261,11312662067610,13575632385487,15776356924554][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6772671250506,9003685403261,11312662067610,13575632385487,15776356924554][i]?).getD 0,15776356924554⟩

theorem paidSlope7_15_2_12_170_5:Paid7 priceSlope7_15_2_12_170_5 7 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3344245,3311508⟩,⟨17823673,1331150,4838626⟩,⟨19999998,2218584,1125661⟩,⟨24989086,1666666,1655754⟩,⟨30000003,1331150,2013095⟩,⟨35691936,1114748,1082010⟩]) Kq

theorem coverSlope7_15_2_12_170_5:priceSlope7_15_2_12_170_5.cover7 (dues7 5) 7 10000000 12 97954148=true:=
 by decide+kernel

theorem billSlope7_15_2_12_170_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*326927+170*132130*15≤100*(∑i,(12-μ i))+170*n+170*15*(1059-h):=
 billSlope7 (b:=15) (γ:=170) (G:=326927) paidSlope7_15_2_12_170_5 coverSlope7_15_2_12_170_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_12_170_6:Rate:=
 ⟨7336919,2326161,0,16999999,
  fun i=>([0,2086925724520,4229998143882,6738629609465,8925877633468,11231049357502][i]?).getD 0,
  fun _ i=>([0,2086925724520,4229998143882,6738629609465,8925877633468,11231049357502][i]?).getD 0,11231049357502⟩

theorem paidSlope7_15_2_12_170_6:Paid7 priceSlope7_15_2_12_170_6 5 178305 132130:=
 checked7 (rows:=[⟨0,0,9663080⟩,⟨9663080,2326161,5010758⟩,⟨15981124,1672518,5664401⟩,⟨19684596,2326161,358436⟩,⟨30898450,775387,5010758⟩]) Kq

theorem coverSlope7_15_2_12_170_6:priceSlope7_15_2_12_170_6.cover7 (dues7 6) 5 10000000 12 94663075=true:=
 by decide+kernel

theorem billSlope7_15_2_12_170_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*326927+170*132130*15≤100*(∑i,(12-μ i))+170*n+170*15*(1059-h):=
 billSlope7 (b:=15) (γ:=170) (G:=326927) paidSlope7_15_2_12_170_6 coverSlope7_15_2_12_170_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_2_12_170_7:Rate:=
 ⟨8500000,0,0,17000000,
  fun i=>([0,1835736500000,4063960500000,6706255193652][i]?).getD 0,
  fun _ i=>([0,1835736500000,4063960500000,6706255193652][i]?).getD 0,6738630000000⟩

theorem paidSlope7_15_2_12_170_7:Paid7 priceSlope7_15_2_12_170_7 3 178305 132130:=
 checked7 (rows:=[⟨0,0,8500000⟩,⟨8500000,0,8500000⟩,⟨15300003,3399999,0⟩]) Kq

theorem coverSlope7_15_2_12_170_7:priceSlope7_15_2_12_170_7.cover7 (dues7 7) 3 10000000 12 85000000=true:=
 by decide+kernel

theorem billSlope7_15_2_12_170_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤3)
  (hv:∀i j,j≤3→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*326927+170*132130*15≤100*(∑i,(12-μ i))+170*n+170*15*(1059-h):=
 billSlope7 (b:=15) (γ:=170) (G:=326927) paidSlope7_15_2_12_170_7 coverSlope7_15_2_12_170_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_11_170_4:Rate:=
 ⟨6945653,3054346,0,16945652,
  fun i=>([0,2159690000000,4478057908651,6796399970933,9073424987984,11393223706232,13713022648478,15990047724076,18308389476407,20482936895664,22786447730052][i]?).getD 0,
  fun _ i=>([0,2159690000000,4478057908651,6796399970933,9073424987984,11393223706232,13713022648478,15990047724076,18308389476407,20509422619411,22786447730052][i]?).getD 0,22786447730052⟩

theorem paidSlope7_15_3_11_170_4:Paid7 priceSlope7_15_3_11_170_4 10 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999999,1807462,6385075⟩,⟨17963770,1018115,5927537⟩,⟨20000003,2315217,739128⟩,⟨27823425,1303175,3036128⟩,⟨33710156,1018115,3891306⟩,⟨33660746,1278821,320968⟩,⟨38986709,1064614,976439⟩,⟨41961636,996803,0⟩,⟨57013065,610869,2669568⟩]) Kq

theorem coverSlope7_15_3_11_170_4:priceSlope7_15_3_11_170_4.cover7 (dues7 4) 10 10000000 11 97782605=true:=
 by decide+kernel

theorem billSlope7_15_3_11_170_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*52141+170*132130*15≤100*(∑i,(11-μ i))+170*n+170*15*(1059-h):=
 billSlope7 (b:=15) (γ:=170) (G:=52141) paidSlope7_15_3_11_170_4 coverSlope7_15_3_11_170_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_11_170_5:Rate:=
 ⟨5999999,2000000,1000000,16999999,
  fun i=>([0,2159690000000,4517280475699,6839724551368,9086498398690,11477251388015,13799695643720,16048890766704,18316975949023][i]?).getD 0,
  fun _ i=>([0,2159690000000,4517280475699,6839724551368,9086498398690,11477251388015,13799695643720,16048890766704,18316976119419][i]?).getD 0,18316976119419⟩

theorem paidSlope7_15_3_11_170_5:Paid7 priceSlope7_15_3_11_170_5 8 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999999,1573546,6852907⟩,⟨18704693,1000000,5295304⟩,⟨19999999,2333333,666666⟩,⟨25333336,1666666,1999999⟩,⟨29272730,1545454,0⟩,⟨33538461,1307692,0⟩,⟨39999993,1000000,1999999⟩]) Kq

theorem coverSlope7_15_3_11_170_5:priceSlope7_15_3_11_170_5.cover7 (dues7 5) 8 10000000 11 88999990=true:=
 by decide+kernel

theorem billSlope7_15_3_11_170_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*52141+170*132130*15≤100*(∑i,(11-μ i))+170*n+170*15*(1059-h):=
 billSlope7 (b:=15) (γ:=170) (G:=52141) paidSlope7_15_3_11_170_5 coverSlope7_15_3_11_170_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_11_170_6:Rate:=
 ⟨8500000,0,0,17000000,
  fun i=>([0,1835736500000,4063960500000,6706255193652,8520408500000,11181088870080,13418396709960][i]?).getD 0,
  fun _ i=>([0,1835736500000,4063960500000,6706255193652,8541991693652,11181088870080,13418396709960][i]?).getD 0,13477260000000⟩

theorem paidSlope7_15_3_11_170_6:Paid7 priceSlope7_15_3_11_170_6 6 178305 132130:=
 checked7 (rows:=[⟨0,0,8500000⟩,⟨8500000,0,8500000⟩,⟨15300003,3399999,0⟩,⟨25500000,0,8500000⟩,⟨23611120,1888888,0⟩,⟨27818190,1545454,0⟩]) Kq

theorem coverSlope7_15_3_11_170_6:priceSlope7_15_3_11_170_6.cover7 (dues7 6) 6 10000000 11 85000000=true:=
 by decide+kernel

theorem billSlope7_15_3_11_170_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*52141+170*132130*15≤100*(∑i,(11-μ i))+170*n+170*15*(1059-h):=
 billSlope7 (b:=15) (γ:=170) (G:=52141) paidSlope7_15_3_11_170_6 coverSlope7_15_3_11_170_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_11_170_7:Rate:=
 ⟨6314456,1704129,888985,16999998,
  fun i=>([0,2115752618733,4468437616680,6738628336324,8984837786183][i]?).getD 0,
  fun _ i=>([0,2115752618733,4468437616680,6738628336324,8984837786183][i]?).getD 0,8984838942960⟩

theorem paidSlope7_15_3_11_170_7:Paid7 priceSlope7_15_3_11_170_7 4 178305 132130:=
 checked7 (rows:=[⟨0,0,9796557⟩,⟨11333330,5666666,0⟩,⟨17815140,888985,6314456⟩,⟨19593110,2401147,191967⟩]) Kq

theorem coverSlope7_15_3_11_170_7:priceSlope7_15_3_11_170_7.cover7 (dues7 7) 4 10000000 11 77796539=true:=
 by decide+kernel

theorem billSlope7_15_3_11_170_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*52141+170*132130*15≤100*(∑i,(11-μ i))+170*n+170*15*(1059-h):=
 billSlope7 (b:=15) (γ:=170) (G:=52141) paidSlope7_15_3_11_170_7 coverSlope7_15_3_11_170_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_162_4:Rate:=
 ⟨6230769,3738461,0,16200000,
  fun i=>([0,2153044633870,4306089412917,6637852872883,8878674390442,11084455934137,13318011822415,15408946021684,17747817591808,19903487038032,22071353232620][i]?).getD 0,
  fun _ i=>([0,2153044633870,4306089412917,6637852872883,8878674390442,11084455934137,13318011822415,15516527263325,17757348780884,19963130324579,22196686212857][i]?).getD 0,22196686212857⟩

theorem paidSlope7_15_3_12_162_4:Paid7 priceSlope7_15_3_12_162_4 10 178305 132130:=
 checked7 (rows:=[⟨0,0,9969230⟩,⟨9969231,2745316,4478597⟩,⟨17446157,1246153,4984615⟩,⟨19938460,2076923,1661538⟩,⟨24507695,1661538,1246153⟩,⟨29907703,1246153,2492307⟩,⟨32400016,1246153,0⟩,⟨37218457,1080000,0⟩,⟨41342988,952941,0⟩,⟨45517430,852631,0⟩]) Kq

theorem coverSlope7_15_3_12_162_4:priceSlope7_15_3_12_162_4.cover7 (dues7 4) 10 10000000 12 104676916=true:=
 by decide+kernel

theorem billSlope7_15_3_12_162_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*310323+162*132130*15≤100*(∑i,(12-μ i))+162*n+162*15*(1059-h):=
 billSlope7 (b:=15) (γ:=162) (G:=310323) paidSlope7_15_3_12_162_4 coverSlope7_15_3_12_162_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_162_5:Rate:=
 ⟨4958422,2558422,1241577,16199999,
  fun i=>([0,2159690000000,4143952811452,6648415895917,8894048613349,11094760155408,13397020786852,15433141912884,17788096999391][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6648415895917,8894048613349,11094760155408,13397020786852,15556710786852,17788097226698][i]?).getD 0,17788097226698⟩

theorem paidSlope7_15_3_12_162_5:Paid7 priceSlope7_15_3_12_162_5 8 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3799999,2400000⟩,⟨17466665,1266666,4933333⟩,⟨19999998,2066666,1733333⟩,⟨24533332,1666666,1200000⟩,⟨28836358,1472727,0⟩,⟨32492316,1246153,0⟩,⟨38641565,1000000,1199999⟩]) Kq

theorem coverSlope7_15_3_12_162_5:priceSlope7_15_3_12_162_5.cover7 (dues7 5) 8 10000000 12 96041559=true:=
 by decide+kernel

theorem billSlope7_15_3_12_162_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*310323+162*132130*15≤100*(∑i,(12-μ i))+162*n+162*15*(1059-h):=
 billSlope7 (b:=15) (γ:=162) (G:=310323) paidSlope7_15_3_12_162_5 coverSlope7_15_3_12_162_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_162_6:Rate:=
 ⟨7163540,1872919,0,16199999,
  fun i=>([0,1951595013771,4006401255960,6317600318809,8504314232931,10702529241903,12843035113780][i]?).getD 0,
  fun _ i=>([0,1951595013771,4006401255960,6317600318809,8504314232931,10702529241903,12843035113780][i]?).getD 0,12843035207220⟩

theorem paidSlope7_15_3_12_162_6:Paid7 priceSlope7_15_3_12_162_6 6 178305 132130:=
 checked7 (rows:=[⟨0,0,9036459⟩,⟨9036460,1872919,5290620⟩,⟨16824308,624306,6539233⟩,⟨18459119,2259114,386195⟩,⟨26777480,1070777,3951207⟩,⟨35193400,624306,5290620⟩]) Kq

theorem coverSlope7_15_3_12_162_6:priceSlope7_15_3_12_162_6.cover7 (dues7 6) 6 10000000 12 90036454=true:=
 by decide+kernel

theorem billSlope7_15_3_12_162_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*310323+162*132130*15≤100*(∑i,(12-μ i))+162*n+162*15*(1059-h):=
 billSlope7 (b:=15) (γ:=162) (G:=310323) paidSlope7_15_3_12_162_6 coverSlope7_15_3_12_162_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_162_7:Rate:=
 ⟨8100000,0,0,16200000,
  fun i=>([0,1936357650000,3872715300000,6262566293652,8522847762360][i]?).getD 0,
  fun _ i=>([0,1936357650000,3872715300000,6262566293652,8522847762360][i]?).getD 0,8562024000000⟩

theorem paidSlope7_15_3_12_162_7:Paid7 priceSlope7_15_3_12_162_7 4 178305 132130:=
 checked7 (rows:=[⟨4050000,0,4050000⟩,⟨8100000,0,8100000⟩,⟨13500003,2699999,2700000⟩,⟨18514290,2314285,0⟩]) Kq

theorem coverSlope7_15_3_12_162_7:priceSlope7_15_3_12_162_7.cover7 (dues7 7) 4 10000000 12 81000000=true:=
 by decide+kernel

theorem billSlope7_15_3_12_162_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*310323+162*132130*15≤100*(∑i,(12-μ i))+162*n+162*15*(1059-h):=
 billSlope7 (b:=15) (γ:=162) (G:=310323) paidSlope7_15_3_12_162_7 coverSlope7_15_3_12_162_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_164_4:Rate:=
 ⟨6399999,3600000,0,16399998,
  fun i=>([0,2159690000000,4319379522267,6688108459743,8942161598690,11188794150860,13435426873311,15574980667560,17918529810480,20076614926224,22295442159492][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6688108459743,8942161598690,11188794150860,13435426873311,15630270058433,17918529810480,20130955749550,22377588472001][i]?).getD 0,22377588472001⟩

theorem paidSlope7_15_3_12_164_4:Paid7 priceSlope7_15_3_12_164_4 10 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999999,2753790,4492419⟩,⟨17599998,1200000,5199999⟩,⟨19999999,2133333,1466666⟩,⟨24803005,1656713,1429860⟩,⟨30799995,1200000,2799999⟩,⟨32707695,1261538,0⟩,⟨37493335,1093333,0⟩,⟨41576496,964705,0⟩,⟨45894768,863157,0⟩]) Kq

theorem coverSlope7_15_3_12_164_4:priceSlope7_15_3_12_164_4.cover7 (dues7 4) 10 10000000 12 105599988=true:=
 by decide+kernel

theorem billSlope7_15_3_12_164_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*311642+164*132130*15≤100*(∑i,(12-μ i))+164*n+164*15*(1059-h):=
 billSlope7 (b:=15) (γ:=164) (G:=311642) paidSlope7_15_3_12_164_4 coverSlope7_15_3_12_164_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_164_5:Rate:=
 ⟨5356126,2556126,1043873,16399999,
  fun i=>([0,2159690000000,4177488459743,6688108151424,8942160812258,11190382801583,13497689181324,15574979618984,17884321482015][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6688108151424,8942160812258,11190382801583,13497689181324,15657379181324,17884321624516][i]?).getD 0,17884321624516⟩

theorem paidSlope7_15_3_12_164_5:Paid7 priceSlope7_15_3_12_164_5 8 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3600000,2799999⟩,⟨17599996,1200000,5200000⟩,⟨19999996,2133333,1466666⟩,⟨24733333,1666666,1399999⟩,⟨28945446,1490909,0⟩,⟨32707691,1261538,0⟩,⟨38843861,1000000,1399999⟩]) Kq

theorem coverSlope7_15_3_12_164_5:priceSlope7_15_3_12_164_5.cover7 (dues7 5) 8 10000000 12 96643855=true:=
 by decide+kernel

theorem billSlope7_15_3_12_164_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*311642+164*132130*15≤100*(∑i,(12-μ i))+164*n+164*15*(1059-h):=
 billSlope7 (b:=15) (γ:=164) (G:=311642) paidSlope7_15_3_12_164_5 coverSlope7_15_3_12_164_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_164_6:Rate:=
 ⟨7251978,1896042,0,16399998,
  fun i=>([0,1975688947349,4055862755784,6395594817764,8609305296554,10834658615764,13001590362728][i]?).getD 0,
  fun _ i=>([0,1975688947349,4055862755784,6395594817764,8609305296554,10834658615764,13001590362728][i]?).getD 0,13001590414440⟩

theorem paidSlope7_15_3_12_164_6:Paid7 priceSlope7_15_3_12_164_6 6 178305 132130:=
 checked7 (rows:=[⟨0,0,9148021⟩,⟨9148020,1896042,5355936⟩,⟨17032012,632014,6619964⟩,⟨18687004,2287005,390962⟩,⟨27108068,1083996,3999988⟩,⟨35627876,632014,5355936⟩]) Kq

theorem coverSlope7_15_3_12_164_6:priceSlope7_15_3_12_164_6.cover7 (dues7 6) 6 10000000 12 91148010=true:=
 by decide+kernel

theorem billSlope7_15_3_12_164_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*311642+164*132130*15≤100*(∑i,(12-μ i))+164*n+164*15*(1059-h):=
 billSlope7 (b:=15) (γ:=164) (G:=311642) paidSlope7_15_3_12_164_6 coverSlope7_15_3_12_164_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_164_7:Rate:=
 ⟨8199999,0,0,16399999,
  fun i=>([0,1960263084031,3920526121887,6339881160177,8628067063896][i]?).getD 0,
  fun _ i=>([0,1960263084031,3920526168062,6339881160177,8628067063896][i]?).getD 0,8667727471480⟩

theorem paidSlope7_15_3_12_164_7:Paid7 priceSlope7_15_3_12_164_7 4 178305 132130:=
 checked7 (rows:=[⟨4100000,0,4099999⟩,⟨8199999,0,8199999⟩,⟨13666665,2733333,2733333⟩,⟨18742854,2342857,0⟩]) Kq

theorem coverSlope7_15_3_12_164_7:priceSlope7_15_3_12_164_7.cover7 (dues7 7) 4 10000000 12 81999990=true:=
 by decide+kernel

theorem billSlope7_15_3_12_164_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*311642+164*132130*15≤100*(∑i,(12-μ i))+164*n+164*15*(1059-h):=
 billSlope7 (b:=15) (γ:=164) (G:=311642) paidSlope7_15_3_12_164_7 coverSlope7_15_3_12_164_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_170_4:Rate:=
 ⟨6945653,3054346,0,16945652,
  fun i=>([0,2159690000000,4319379522267,6796399970933,9073424987984,11393223706232,13713022648478,15990047724076,18308389476407,20482936895664,22786447730052][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6796399970933,9073424987984,11393223706232,13713022648478,15990047724076,18308389476407,20509422619411,22786447730052][i]?).getD 0,22786447730052⟩

theorem paidSlope7_15_3_12_170_4:Paid7 priceSlope7_15_3_12_170_4 10 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999999,2753790,4492419⟩,⟨17963770,1018115,5927537⟩,⟨20000003,2315217,739128⟩,⟨27823425,1303175,3036128⟩,⟨33710156,1018115,3891306⟩,⟨33660746,1278821,320968⟩,⟨38986709,1064614,976439⟩,⟨41961636,996803,0⟩,⟨57013065,610869,2669568⟩]) Kq

theorem coverSlope7_15_3_12_170_4:priceSlope7_15_3_12_170_4.cover7 (dues7 4) 10 10000000 12 107782604=true:=
 by decide+kernel

theorem billSlope7_15_3_12_170_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*314285+170*132130*15≤100*(∑i,(12-μ i))+170*n+170*15*(1059-h):=
 billSlope7 (b:=15) (γ:=170) (G:=314285) paidSlope7_15_3_12_170_4 coverSlope7_15_3_12_170_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_170_5:Rate:=
 ⟨5999999,1999999,1000000,16999997,
  fun i=>([0,2159690000000,4278095259743,6807184735455,9086497612258,11477250601583,13799694595144,16048889718128,18316975057168][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6807184735455,9086497612258,11477250601583,13799694595144,16048889718128,18316975057168][i]?).getD 0,18316975057168⟩

theorem paidSlope7_15_3_12_170_5:Paid7 priceSlope7_15_3_12_170_5 8 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3000000,3999999⟩,⟨17999996,1000000,5999999⟩,⟨19999996,2333333,666666⟩,⟨25333333,1666666,1999999⟩,⟨29272726,1545454,0⟩,⟨33538457,1307692,0⟩,⟨40000017,999999,2000000⟩]) Kq

theorem coverSlope7_15_3_12_170_5:priceSlope7_15_3_12_170_5.cover7 (dues7 5) 8 10000000 12 98999982=true:=
 by decide+kernel

theorem billSlope7_15_3_12_170_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*314285+170*132130*15≤100*(∑i,(12-μ i))+170*n+170*15*(1059-h):=
 billSlope7 (b:=15) (γ:=170) (G:=314285) paidSlope7_15_3_12_170_5 coverSlope7_15_3_12_170_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_170_6:Rate:=
 ⟨7517295,1965409,0,16999999,
  fun i=>([0,2047970100176,4204248253425,6629580615054,8924280420658,11231049231313,13477259145645][i]?).getD 0,
  fun _ i=>([0,2047970100176,4204248253425,6629580615054,8924280420658,11231049231313,13477259145645][i]?).getD 0,13477259207220⟩

theorem paidSlope7_15_3_12_170_6:Paid7 priceSlope7_15_3_12_170_6 6 178305 132130:=
 checked7 (rows:=[⟨0,0,9482704⟩,⟨9482705,1965409,5551885⟩,⟨17655138,655136,6862158⟩,⟨19370676,2370676,405266⟩,⟨28099823,1123655,4146329⟩,⟨36931345,655136,5551885⟩]) Kq

theorem coverSlope7_15_3_12_170_6:priceSlope7_15_3_12_170_6.cover7 (dues7 6) 6 10000000 12 94482699=true:=
 by decide+kernel

theorem billSlope7_15_3_12_170_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*314285+170*132130*15≤100*(∑i,(12-μ i))+170*n+170*15*(1059-h):=
 billSlope7 (b:=15) (γ:=170) (G:=314285) paidSlope7_15_3_12_170_6 coverSlope7_15_3_12_170_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_3_12_170_7:Rate:=
 ⟨8500000,0,0,17000000,
  fun i=>([0,2031980250000,4063960500000,6571828846609,8943729137416][i]?).getD 0,
  fun _ i=>([0,2031980250000,4063960500000,6571828846609,8943729137416][i]?).getD 0,8984840000000⟩

theorem paidSlope7_15_3_12_170_7:Paid7 priceSlope7_15_3_12_170_7 4 178305 132130:=
 checked7 (rows:=[⟨4250000,0,4250000⟩,⟨8500000,0,8500000⟩,⟨14166668,2833333,2833333⟩,⟨19428574,2428571,0⟩]) Kq

theorem coverSlope7_15_3_12_170_7:priceSlope7_15_3_12_170_7.cover7 (dues7 7) 4 10000000 12 85000000=true:=
 by decide+kernel

theorem billSlope7_15_3_12_170_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤4)
  (hv:∀i j,j≤4→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*314285+170*132130*15≤100*(∑i,(12-μ i))+170*n+170*15*(1059-h):=
 billSlope7 (b:=15) (γ:=170) (G:=314285) paidSlope7_15_3_12_170_7 coverSlope7_15_3_12_170_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_11_170_4:Rate:=
 ⟨6097833,2346611,777777,16999997,
  fun i=>([0,2159690000000,4319379260123,6782498800428,9053889782242,11317943427174,13689798386914,15951066228080,18225242997832,20425581288048,22761531760441,25007741624390][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6782498800428,9053889782242,11317943427174,13689798386914,15951066228080,18225242997832,20472297187342,22761531760441,25007741814088][i]?).getD 0,25007741814088⟩

theorem paidSlope7_15_4_11_170_4:Paid7 priceSlope7_15_4_11_170_4 11 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2753790,4492419⟩,⟨17917074,1041462,5834148⟩,⟨19875607,2333333,666666⟩,⟨29585374,1041462,3751222⟩,⟨30676058,1307516,2154898⟩,⟨33165290,1307692,0⟩,⟨39452702,1012438,1813416⟩,⟨41626857,999999,0⟩,⟨47384127,856234,731537⟩,⟨51724694,777777,666666⟩]) Kq

theorem coverSlope7_15_4_11_170_4:priceSlope7_15_4_11_170_4.cover7 (dues7 4) 11 10000000 11 97502426=true:=
 by decide+kernel

theorem billSlope7_15_4_11_170_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*52141+170*132130*15≤100*(∑i,(11-μ i))+170*n+170*15*(1059-h):=
 billSlope7 (b:=15) (γ:=170) (G:=52141) paidSlope7_15_4_11_170_4 coverSlope7_15_4_11_170_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_11_170_5:Rate:=
 ⟨5984121,1984121,1015878,16999999,
  fun i=>([0,2159689784031,4278095211452,6808018695649,9086497612258,11477250555408,13759328086879,16048889718128,18321137222879,20527567362672][i]?).getD 0,
  fun _ i=>([0,2159689784031,4319379568062,6808018695649,9086497612258,11477250555408,13759328086879,16048889718128,18321137222879,20567346782528][i]?).getD 0,20567347090749⟩

theorem paidSlope7_15_4_11_170_5:Paid7 priceSlope7_15_4_11_170_5 9 178305 132130:=
 checked7 (rows:=[⟨0,0,9999999⟩,⟨9999998,2999999,4000000⟩,⟨17968240,1015878,5984121⟩,⟨19999996,2333333,666666⟩,⟨25333332,1666666,2000000⟩,⟨29999992,1400000,1599999⟩,⟨33538457,1307692,0⟩,⟨40015867,1000000,1999999⟩,⟨42015903,999999,0⟩]) Kq

theorem coverSlope7_15_4_11_170_5:priceSlope7_15_4_11_170_5.cover7 (dues7 5) 9 10000000 11 89015862=true:=
 by decide+kernel

theorem billSlope7_15_4_11_170_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*52141+170*132130*15≤100*(∑i,(11-μ i))+170*n+170*15*(1059-h):=
 billSlope7 (b:=15) (γ:=170) (G:=52141) paidSlope7_15_4_11_170_5 coverSlope7_15_4_11_170_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_11_170_6:Rate:=
 ⟨8500000,0,0,17000000,
  fun i=>([0,1835736500000,4063960500000,6706255193652,8841753171175,11098594546175,13418396709960,15655676601712][i]?).getD 0,
  fun _ i=>([0,1835736500000,4063960500000,6706255193652,8841753171175,11098594546175,13418396709960,15655676601712][i]?).getD 0,15723470000000⟩

theorem paidSlope7_15_4_11_170_6:Paid7 priceSlope7_15_4_11_170_6 7 178305 132130:=
 checked7 (rows:=[⟨0,0,8500000⟩,⟨8500000,0,8500000⟩,⟨15300003,3399999,0⟩,⟨19125001,2125000,2124999⟩,⟨23800001,1700000,1699999⟩,⟨27818190,1545454,0⟩,⟨32038468,1307692,0⟩]) Kq

theorem coverSlope7_15_4_11_170_6:priceSlope7_15_4_11_170_6.cover7 (dues7 6) 7 10000000 11 85000000=true:=
 by decide+kernel

theorem billSlope7_15_4_11_170_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*52141+170*132130*15≤100*(∑i,(11-μ i))+170*n+170*15*(1059-h):=
 billSlope7 (b:=15) (γ:=170) (G:=52141) paidSlope7_15_4_11_170_6 coverSlope7_15_4_11_170_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_11_170_7:Rate:=
 ⟨7336919,2326161,0,16999999,
  fun i=>([0,2086925724520,4229998143882,6738629609465,8939428396057,11231049357502][i]?).getD 0,
  fun _ i=>([0,2086925724520,4229998143882,6738629609465,8939428396057,11231049357502][i]?).getD 0,11231049357502⟩

theorem paidSlope7_15_4_11_170_7:Paid7 priceSlope7_15_4_11_170_7 5 178305 132130:=
 checked7 (rows:=[⟨0,0,9663080⟩,⟨9663080,2326161,5010758⟩,⟨15981124,1672518,5664401⟩,⟨19415769,2415770,89609⟩,⟨30898450,775387,5010758⟩]) Kq

theorem coverSlope7_15_4_11_170_7:priceSlope7_15_4_11_170_7.cover7 (dues7 7) 5 10000000 11 77663076=true:=
 by decide+kernel

theorem billSlope7_15_4_11_170_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*52141+170*132130*15≤100*(∑i,(11-μ i))+170*n+170*15*(1059-h):=
 billSlope7 (b:=15) (γ:=170) (G:=52141) paidSlope7_15_4_11_170_7 coverSlope7_15_4_11_170_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_12_168_4:Rate:=
 ⟨6799999,3200000,0,16799999,
  fun i=>([0,2159690000000,4244559921887,6767493482349,9038386199781,11285818312303,13645218105349,15890920718844,18163542954877,20374475402544,22711252043196,24931036126281][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6767493482349,9038386199781,11285818312303,13645218105349,15890920718844,18163542954877,20412711587698,22711252043196,24931036437226][i]?).getD 0,24931036437226⟩

theorem paidSlope7_15_4_12_168_4:Paid7 priceSlope7_15_4_12_168_4 11 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999999,3200000,3599999⟩,⟨17866668,1066666,5733333⟩,⟨20000001,2266666,933333⟩,⟨29333338,1066666,3599999⟩,⟨31583717,1201628,2790229⟩,⟨33261546,1292307,0⟩,⟨44216372,807651,2761741⟩,⟨41858826,988235,0⟩,⟨46530344,884061,2840⟩,⟨52444466,755555,933333⟩]) Kq

theorem coverSlope7_15_4_12_168_4:priceSlope7_15_4_12_168_4.cover7 (dues7 4) 11 10000000 12 107199988=true:=
 by decide+kernel

theorem billSlope7_15_4_12_168_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*313404+168*132130*15≤100*(∑i,(12-μ i))+168*n+168*15*(1059-h):=
 billSlope7 (b:=15) (γ:=168) (G:=313404) paidSlope7_15_4_12_168_4 coverSlope7_15_4_12_168_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_12_168_5:Rate:=
 ⟨5666957,2066957,1133042,16799999,
  fun i=>([0,2159690000000,4244559611452,6770978700421,9038385413349,11381627955408,13652604646879,15890919670268,18203799400351,20412434115888][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6770978700421,9038385413349,11381627955408,13652604646879,15890919670268,18203799400351,20423583347300][i]?).getD 0,20423583347300⟩

theorem paidSlope7_15_4_12_168_5:Paid7 priceSlope7_15_4_12_168_5 9 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3199999,3600000⟩,⟨17733912,1133042,5666957⟩,⟨19999998,2266666,933333⟩,⟨25133332,1666666,1800000⟩,⟨29999992,1360000,1839999⟩,⟨33261542,1292307,0⟩,⟨39733030,1000000,1799999⟩,⟨42003627,988235,0⟩]) Kq

theorem coverSlope7_15_4_12_168_5:priceSlope7_15_4_12_168_5.cover7 (dues7 5) 9 10000000 12 98333024=true:=
 by decide+kernel

theorem billSlope7_15_4_12_168_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*313404+168*132130*15≤100*(∑i,(12-μ i))+168*n+168*15*(1059-h):=
 billSlope7 (b:=15) (γ:=168) (G:=313404) paidSlope7_15_4_12_168_5 coverSlope7_15_4_12_168_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_12_168_6:Rate:=
 ⟨7428856,1942287,0,16799999,
  fun i=>([0,2159937253692,4154786539748,6659351598565,8819288878922,11098919312004,13318703188180,15538487021083][i]?).getD 0,
  fun _ i=>([0,2159937253692,4319874507384,6659351598565,8819288878922,11098919312004,13318703197130,15538487021083][i]?).getD 0,15538487075090⟩

theorem paidSlope7_15_4_12_168_6:Paid7 priceSlope7_15_4_12_168_6 7 178305 132130:=
 checked7 (rows:=[⟨2946635,0,6424508⟩,⟨9371144,1942287,5486568⟩,⟨19781294,647429,4447561⟩,⟨19142790,2342785,400498⟩,⟨27769243,1110435,4097548⟩,⟨36496852,647429,5486568⟩,⟨39971200,773193,3562887⟩]) Kq

theorem coverSlope7_15_4_12_168_6:priceSlope7_15_4_12_168_6.cover7 (dues7 6) 7 10000000 12 93371138=true:=
 by decide+kernel

theorem billSlope7_15_4_12_168_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*313404+168*132130*15≤100*(∑i,(12-μ i))+168*n+168*15*(1059-h):=
 billSlope7 (b:=15) (γ:=168) (G:=313404) paidSlope7_15_4_12_168_6 coverSlope7_15_4_12_168_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_12_168_7:Rate:=
 ⟨8400000,0,0,16800000,
  fun i=>([0,1814139600000,4016149200000,6627358073652,8737732487304,11010048000000][i]?).getD 0,
  fun _ i=>([0,1814139600000,4016149200000,6627358073652,8737732487304,11010048000000][i]?).getD 0,11098920000000⟩

theorem paidSlope7_15_4_12_168_7:Paid7 priceSlope7_15_4_12_168_7 5 178305 132130:=
 checked7 (rows:=[⟨0,0,8400000⟩,⟨8400000,0,8400000⟩,⟨15120003,3359999,0⟩,⟨18900006,2099999,2100000⟩,⟨42000000,0,0⟩]) Kq

theorem coverSlope7_15_4_12_168_7:priceSlope7_15_4_12_168_7.cover7 (dues7 7) 5 10000000 12 84000000=true:=
 by decide+kernel

theorem billSlope7_15_4_12_168_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*313404+168*132130*15≤100*(∑i,(12-μ i))+168*n+168*15*(1059-h):=
 billSlope7 (b:=15) (γ:=168) (G:=313404) paidSlope7_15_4_12_168_7 coverSlope7_15_4_12_168_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_12_170_4:Rate:=
 ⟨6875611,3124388,0,16999997,
  fun i=>([0,2159690000000,4257238436998,6782499586860,9053890830818,11317944737894,13689799959778,15951068063088,18225245094984,20425583647344,22761534381881,25007744507974][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6782499586860,9053890830818,11317944737894,13689799959778,15951068063088,18225245094984,20472299546638,22761534381881,25007744697672][i]?).getD 0,25007744697672⟩

theorem paidSlope7_15_4_12_170_4:Paid7 priceSlope7_15_4_12_170_4 11 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨10000000,3124388,3751222⟩,⟨17917077,1041462,5834148⟩,⟨19875611,2333333,666666⟩,⟨29585379,1041462,3751222⟩,⟨30676064,1307516,2154898⟩,⟨33165297,1307692,0⟩,⟨39452710,1012438,1813416⟩,⟨41626866,999999,0⟩,⟨47384137,856234,731537⟩,⟨51724705,777777,666666⟩]) Kq

theorem coverSlope7_15_4_12_170_4:priceSlope7_15_4_12_170_4.cover7 (dues7 4) 11 10000000 12 107502436=true:=
 by decide+kernel

theorem billSlope7_15_4_12_170_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*314285+170*132130*15≤100*(∑i,(12-μ i))+170*n+170*15*(1059-h):=
 billSlope7 (b:=15) (γ:=170) (G:=314285) paidSlope7_15_4_12_170_4 coverSlope7_15_4_12_170_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_12_170_5:Rate:=
 ⟨5791551,1791551,1208448,16999999,
  fun i=>([0,2159690000000,4278095259743,6818133049759,9086497612258,11477250555408,13799694595144,16048889718128,18371618292959,20578048432752][i]?).getD 0,
  fun _ i=>([0,2159690000000,4319380000000,6818133049759,9086497612258,11477250555408,13799694595144,16048889718128,18371618292959,20617827644903][i]?).getD 0,20617828160829⟩

theorem paidSlope7_15_4_12_170_5:Paid7 priceSlope7_15_4_12_170_5 9 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,3000000,3999999⟩,⟨17583100,1208448,5791551⟩,⟨19999996,2333333,666666⟩,⟨25333332,1666666,2000000⟩,⟨29272726,1545454,0⟩,⟨33538457,1307692,0⟩,⟨40208437,1000000,1999999⟩,⟨42208473,999999,0⟩]) Kq

theorem coverSlope7_15_4_12_170_5:priceSlope7_15_4_12_170_5.cover7 (dues7 5) 9 10000000 12 99208430=true:=
 by decide+kernel

theorem billSlope7_15_4_12_170_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤9)
  (hv:∀i j,j≤9→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*314285+170*132130*15≤100*(∑i,(12-μ i))+170*n+170*15*(1059-h):=
 billSlope7 (b:=15) (γ:=170) (G:=314285) paidSlope7_15_4_12_170_5 coverSlope7_15_4_12_170_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_12_170_6:Rate:=
 ⟨7517295,1965409,0,16999999,
  fun i=>([0,2185650697951,4204248253425,6738629757629,8924280420658,11231049231313,13477259145645,15723468988622][i]?).getD 0,
  fun _ i=>([0,2185650697951,4371301395902,6738629757629,8924280455580,11231049231313,13477259515258,15723468988622][i]?).getD 0,15723469383128⟩

theorem paidSlope7_15_4_12_170_6:Paid7 priceSlope7_15_4_12_170_6 7 178305 132130:=
 checked7 (rows:=[⟨2981713,0,6500991⟩,⟨9482705,1965409,5551885⟩,⟨20016787,655136,4500509⟩,⟨19370676,2370676,405266⟩,⟨28099823,1123655,4146329⟩,⟨36931345,655136,5551885⟩,⟨40447041,782398,3605302⟩]) Kq

theorem coverSlope7_15_4_12_170_6:priceSlope7_15_4_12_170_6.cover7 (dues7 6) 7 10000000 12 94482699=true:=
 by decide+kernel

theorem billSlope7_15_4_12_170_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤7)
  (hv:∀i j,j≤7→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*314285+170*132130*15≤100*(∑i,(12-μ i))+170*n+170*15*(1059-h):=
 billSlope7 (b:=15) (γ:=170) (G:=314285) paidSlope7_15_4_12_170_6 coverSlope7_15_4_12_170_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_4_12_170_7:Rate:=
 ⟨8500000,0,0,17000000,
  fun i=>([0,1835736500000,4063960500000,6706255193652,8841753171175,11141120000000][i]?).getD 0,
  fun _ i=>([0,1835736500000,4063960500000,6706255193652,8841753171175,11141120000000][i]?).getD 0,11231050000000⟩

theorem paidSlope7_15_4_12_170_7:Paid7 priceSlope7_15_4_12_170_7 5 178305 132130:=
 checked7 (rows:=[⟨0,0,8500000⟩,⟨8500000,0,8500000⟩,⟨15300003,3399999,0⟩,⟨19125001,2125000,2124999⟩,⟨42500000,0,0⟩]) Kq

theorem coverSlope7_15_4_12_170_7:priceSlope7_15_4_12_170_7.cover7 (dues7 7) 5 10000000 12 85000000=true:=
 by decide+kernel

theorem billSlope7_15_4_12_170_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤5)
  (hv:∀i j,j≤5→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*314285+170*132130*15≤100*(∑i,(12-μ i))+170*n+170*15*(1059-h):=
 billSlope7 (b:=15) (γ:=170) (G:=314285) paidSlope7_15_4_12_170_7 coverSlope7_15_4_12_170_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_5_12_164_4:Rate:=
 ⟨6446286,3507427,0,16399999,
  fun i=>([0,2149693442897,4170881285238,6672217376063,8919032879449,11096666355098,13413616937735,15562847856808,17838066550490,20040214921104,22271176013700,24501285323936][i]?).getD 0,
  fun _ i=>([0,2149693442897,4299386885794,6672217376063,8919032879449,11096666355098,13413616937735,15591250255512,17838066550490,20085834313798,22332649817184,24510283926553][i]?).getD 0,24510283926553⟩

theorem paidSlope7_15_5_12_164_4:Paid7 priceSlope7_15_5_12_164_4 11 178305 132130:=
 checked7 (rows:=[⟨0,0,9953713⟩,⟨9953714,3507427,2938858⟩,⟨17569144,1169142,5277143⟩,⟨19907426,2148762,1358665⟩,⟨28123434,1169142,2938858⟩,⟨30685221,1206849,2712619⟩,⟨32661412,1261538,0⟩,⟨45825502,701485,2938858⟩,⟨41437641,964705,0⟩,⟨45802200,863157,0⟩,⟨50165919,780952,0⟩]) Kq

theorem coverSlope7_15_5_12_164_4:priceSlope7_15_5_12_164_4.cover7 (dues7 4) 11 10000000 12 105414848=true:=
 by decide+kernel

theorem billSlope7_15_5_12_164_4(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤11)
  (hv:∀i j,j≤11→(Polynomial.X-Polynomial.C (pin i))^(dues7 4 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*4≤n)(hn:(131071+h)*15≤n):
  100*300516+164*132130*15≤100*(∑i,(12-μ i))+164*n+164*15*(1059-h):=
 billSlope7 (b:=15) (γ:=164) (G:=300516) paidSlope7_15_5_12_164_4 coverSlope7_15_5_12_164_4 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_5_12_164_5:Rate:=
 ⟨5158244,2358244,1241755,16399999,
  fun i=>([0,2159690000000,4423882010162,6700538146638,8942160812258,11190382801583,13439157766879,15574979618984,17957436436528,20149240348560,22381318502222][i]?).getD 0,
  fun _ i=>([0,2159690000000,4423882010162,6700538146638,8942160812258,11190382801583,13439157766879,15642698958896,17957436436528,20149240348560,22381318579137][i]?).getD 0,22381318579137⟩

theorem paidSlope7_15_5_12_164_5:Paid7 priceSlope7_15_5_12_164_5 10 178305 132130:=
 checked7 (rows:=[⟨0,0,10000000⟩,⟨9999998,2130554,5738890⟩,⟨17641752,1179122,5283510⟩,⟨19999996,2133333,1466666⟩,⟨24733333,1666666,1399999⟩,⟨29999992,1280000,2319999⟩,⟨32707691,1261538,0⟩,⟨37641752,1093333,0⟩,⟨41853540,964705,0⟩,⟨47108422,833333,566666⟩]) Kq

theorem coverSlope7_15_5_12_164_5:priceSlope7_15_5_12_164_5.cover7 (dues7 5) 10 10000000 12 96841737=true:=
 by decide+kernel

theorem billSlope7_15_5_12_164_5(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤10)
  (hv:∀i j,j≤10→(Polynomial.X-Polynomial.C (pin i))^(dues7 5 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*5≤n)(hn:(131071+h)*15≤n):
  100*300516+164*132130*15≤100*(∑i,(12-μ i))+164*n+164*15*(1059-h):=
 billSlope7 (b:=15) (γ:=164) (G:=300516) paidSlope7_15_5_12_164_5 coverSlope7_15_5_12_164_5 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_5_12_164_6:Rate:=
 ⟨7310391,1779216,0,16399998,
  fun i=>([0,1963073550152,4047523891143,6375539629351,8529819669735,10834658691057,13001590612463,15168522127019,17335454237143][i]?).getD 0,
  fun _ i=>([0,1963073550152,4047523891143,6375539629351,8529819669735,10834658691057,13001590612463,15168522127019,17335454237143][i]?).getD 0,17335454237143⟩

theorem paidSlope7_15_5_12_164_6:Paid7 priceSlope7_15_5_12_164_6 8 178305 132130:=
 checked7 (rows:=[⟨0,0,9089608⟩,⟨9089607,1779216,5531175⟩,⟨16993070,593072,6717319⟩,⟨20151957,1779216,1972743⟩,⟨26201754,1196780,3720049⟩,⟨29582227,1230738,1705175⟩,⟨37856014,820200,3209387⟩,⟨51528587,355843,5531175⟩]) Kq

theorem coverSlope7_15_5_12_164_6:priceSlope7_15_5_12_164_6.cover7 (dues7 6) 8 10000000 12 91089597=true:=
 by decide+kernel

theorem billSlope7_15_5_12_164_6(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤8)
  (hv:∀i j,j≤8→(Polynomial.X-Polynomial.C (pin i))^(dues7 6 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*6≤n)(hn:(131071+h)*15≤n):
  100*300516+164*132130*15≤100*(∑i,(12-μ i))+164*n+164*15*(1059-h):=
 billSlope7 (b:=15) (γ:=164) (G:=300516) paidSlope7_15_5_12_164_6 coverSlope7_15_5_12_164_6 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

def priceSlope7_15_5_12_164_7:Rate:=
 ⟨8199999,0,0,16399999,
  fun i=>([0,1770945584031,3920526121887,6469563047220,8219687197599,10786460906800,12944804678796][i]?).getD 0,
  fun _ i=>([0,1770945584031,3920526121887,6469563047220,8240508631251,10786460906800,12944804678796][i]?).getD 0,13001591207220⟩

theorem paidSlope7_15_5_12_164_7:Paid7 priceSlope7_15_5_12_164_7 6 178305 132130:=
 checked7 (rows:=[⟨0,0,8199999⟩,⟨8199999,0,8199999⟩,⟨14760000,3279999,0⟩,⟨24599997,0,8199999⟩,⟨22777775,1822222,0⟩,⟨26836359,1490909,0⟩]) Kq

theorem coverSlope7_15_5_12_164_7:priceSlope7_15_5_12_164_7.cover7 (dues7 7) 6 10000000 12 81999990=true:=
 by decide+kernel

theorem billSlope7_15_5_12_164_7(g:Samples pin msg (131071+h) 178305)(hh:h≤1059)
  (hf:P≠0)(hr:P.natDegree≤6)
  (hv:∀i j,j≤6→(Polynomial.X-Polynomial.C (pin i))^(dues7 7 (min 15 (μ i)) j)∣(taylor (C (msg i)) P).coeff j)
  (hm:height (131071+h) P+(131071+h)*7≤n)(hn:(131071+h)*15≤n):
  100*300516+164*132130*15≤100*(∑i,(12-μ i))+164*n+164*15*(1059-h):=
 billSlope7 (b:=15) (γ:=164) (G:=300516) paidSlope7_15_5_12_164_7 coverSlope7_15_5_12_164_7 Dp Dp
  Dp Kq Kq g hh hf hr hv hm hn

end Aster71.Odd
end
noncomputable section
namespace Aster71.Contact
set_option backward.isDefEq.respectTransparency false
section
open MvPolynomial Finset Raw
open Aster71.Bevel
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
namespace Triple
namespace Seven
open LineEight

variable{k:Type} [Field k]{b d h v l t M G n a:ℕ}{H:Form k}{x:Shape}
 {ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}

namespace Summit

/-- A maximal slope term leaves only coefficients in the X variable after cutting. -/
theorem flat[CharP k 2130706433](hx:Finsupp.weight slope x=topSlope H):topSlope (cut x H)≤0:=by
 apply Finset.sup_le
 intro y hy
 unfold cut at hy
 have h:=step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
 rw[show y+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2)
   + Finsupp.single 3 (x 3)=y+x by ext i;fin_cases i<;>simp] at h
 have hs:Finsupp.weight slope (y+x)≤topSlope H:=
  Finset.le_sup (f:=Finsupp.weight slope) h
 rw[map_add,hx] at hs
 omega

def check(b v M G d:ℕ):Bool:=
 decide (14≤b∧b≤17∧5≤v∧M≤b) &&
 ((List.range 8).all fun l=>decide (l<v) ||
  ((List.range (d+1)).any fun c=>
   ((List.range (b+1)).all fun m=>
    decide (G+c*132130*b ≤
     262144*(M-m+c*apexDue (b+v-2*l) m)+c*132130*(b+v-l)))))

structure Paid(b v M G d:ℕ):Prop where
 first:14≤b
 last:b≤17
 gap:5≤v
 cap:M≤b
 cost:∀l,v≤l→l≤7→ ∃c,c≤d∧ ∀m,m≤b →
  G+c*132130*b≤262144*(M-m+c*apexDue (b+v-2*l) m)+c*132130*(b+v-l)

theorem tested(hc:check b v M G d=true):Paid b v M G d:=by
 simp only[check,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,
  List.any_eq_true,decide_eq_true_eq] at hc
 obtain⟨⟨hb,ht,hv,hm⟩,hc⟩:=hc
 refine⟨hb,ht,hv,hm,?_⟩
 intro l hl hr
 obtain⟨c,hd,hc⟩:=(hc l (by omega)).resolve_left (by omega)
 exact⟨c,by omega,fun m hm=>hc m (by omega)⟩

theorem account(rate:Paid b v M G d)(size:Fintype.card ι=262144)
  (hh:h≤1059)(hl:v≤l)(hl':l≤7)
  (ht:t+l=b+v)(ha:a+l=t)(ht':t≤b)(floor:(131071+h)*b≤n)
  (budget:(∑i,apexDue a (min b (μ i)))+t*(131071+h)≤n):
  G+d*132130*b≤(∑i,(M-μ i))+d*n+d*b*(1059-h):=by
 obtain⟨c,hc,hz⟩:=rate.cost l hl hl'
 let z:=fun i=>apexDue a (min b (μ i))
 have each (i:ι):G+c*132130*b ≤
   262144*(M-μ i+c*z i)+c*132130*t:=by
  have hx:=hz (min b (μ i)) (min_le_left ..)
  have hu:=rate.cap
  rwa[show b+v-l=t by omega,show b+v-2*l=a by omega,
   show M-min b (μ i)=M-μ i by omega] at hx
 have hs:=Finset.sum_le_sum (s:=(Finset.univ:Finset ι)) fun i _=>each i
 rw[sum_const,sum_add_distrib, ←mul_sum,sum_const,card_univ,size,
   smul_eq_mul,smul_eq_mul, ←Nat.mul_add] at hs
 have hi:=Nat.le_of_mul_le_mul_left hs (by decide:0<262144)
 rw[sum_add_distrib, ←mul_sum] at hi
 let total:=n+(1059-h)*b
 have hx:131071+h+(1059-h)=132130:=by omega
 have hd: ∑i,z i+132130*t≤total:=by
  rw[←hx,add_mul,mul_comm (131071+h) t,←add_assoc]
  exact Nat.add_le_add budget (Nat.mul_le_mul_left _ ht')
 have hb:132130*b≤total:=by
  rw[←hx,add_mul]
  exact Nat.add_le_add_right floor _
 have cost:G+c*(132130*b)≤(∑i,(M-μ i))+c*total:=by
  apply le_trans (b:=(∑i,(M-μ i))+c*((∑i,z i)+132130*t))
  · simpa only[mul_assoc,mul_add,add_assoc] using hi
  exact Nat.add_le_add_left (Nat.mul_le_mul_left c hd) _
 have step:=Nat.add_le_add cost (Nat.mul_le_mul_left (d-c) hb)
 calc
  G+d*132130*b=G+c*(132130*b)+(d-c)*(132130*b):=by
   rw[add_assoc G,←add_mul,Nat.add_sub_of_le hc,mul_assoc]
  _≤(∑i,(M-μ i))+c*total+(d-c)*total:=step
  _=(∑i,(M-μ i))+d*n+d*b*(1059-h):=by
   rw[add_assoc (∑i,(M-μ i)),←add_mul,Nat.add_sub_of_le hc]
   unfold total
   ring

theorem paid14_5_12_2:Paid 14 5 12 522172 2:=tested Kq
theorem paid14_5_11_4:Paid 14 5 11 520056 4:=tested Kq
theorem paid14_5_12_4:Paid 14 5 12 782200 4:=tested Kq
theorem paid14_6_11_2:Paid 14 6 11 522172 2:=tested Kq
theorem paid14_6_14_2:Paid 14 6 14 1048576 2:=tested Kq
theorem paid14_6_14_3:Paid 14 6 14 1310720 3:=tested Kq
theorem paid14_6_11_4:Paid 14 6 11 782200 4:=tested Kq
theorem paid14_6_14_4:Paid 14 6 14 1568632 4:=tested Kq
theorem paid14_7_12_2:Paid 14 7 12 786432 2:=tested Kq
theorem paid14_7_11_4:Paid 14 7 11 1048576 4:=tested Kq
theorem paid14_7_12_4:Paid 14 7 12 1310720 4:=tested Kq
theorem paid15_5_13_2:Paid 15 5 13 522172 2:=tested Kq
theorem paid15_5_12_4:Paid 15 5 12 520056 4:=tested Kq
theorem paid15_5_14_4:Paid 15 5 14 1044344 4:=tested Kq
theorem paid15_5_15_4:Paid 15 5 15 1304372 4:=tested Kq
theorem paid15_6_12_2:Paid 15 6 12 522172 2:=tested Kq
theorem paid15_6_12_4:Paid 15 6 12 782200 4:=tested Kq
theorem paid15_7_12_4:Paid 15 7 12 1048576 4:=tested Kq
theorem paid16_5_13_4:Paid 16 5 13 520056 4:=tested Kq
theorem paid16_5_15_4:Paid 16 5 15 1044344 4:=tested Kq
theorem paid16_5_16_4:Paid 16 5 16 1304372 4:=tested Kq
theorem paid16_6_13_2:Paid 16 6 13 522172 2:=tested Kq
theorem paid16_6_13_4:Paid 16 6 13 782200 4:=tested Kq
theorem paid16_6_15_4:Paid 16 6 15 1306488 4:=tested Kq
theorem paid16_6_16_4:Paid 16 6 16 1568632 4:=tested Kq
theorem paid16_7_13_4:Paid 16 7 13 1048576 4:=tested Kq
theorem paid16_7_15_4:Paid 16 7 15 1572864 4:=tested Kq
theorem paid17_5_14_4:Paid 17 5 14 520056 4:=tested Kq
theorem paid17_5_17_4:Paid 17 5 17 1304372 4:=tested Kq
theorem paid17_6_14_4:Paid 17 6 14 782200 4:=tested Kq
theorem paid17_7_14_4:Paid 17 7 14 1048576 4:=tested Kq

end Summit

variable[CharP k 2130706433]

theorem summit(g:Odd.Samples pin msg (131071+h) 178305)
  (hh:h≤1059)(hu:Raw.index H=7)(ht:Clipped.endWeight H≤1)
  (hm:pderiv 2 (pderiv 3 H)=0)(hb:H.totalDegree=b)(hs:topSlope H=b+v)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (rate:Summit.Paid b v M G d):
  G+d*132130*b≤(∑i,(M-μ i))+d*altitude (131071+h) H+d*b*(1059-h):=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (Finsupp.weight slope)
 have hw:Finsupp.weight slope x=topSlope H:=he.symm
 have hsl:=hw.trans hs
 rw[slope_eq] at hsl
 have hd:x.degree≤b:=(le_totalDegree hx).trans_eq hb
 have ho:ord x≤7:=(Finset.le_sup (f:=fun y:Shape=>ord y) hx).trans hu.le
 rw[ord_eq] at ho
 have hn':=cut_ne7 hx (hd.trans rate.last)
 have hc:=cut_cost hn' (131071+h)
 have hflat:=Summit.flat hw
 obtain⟨y,hy⟩:=support_nonempty.mpr hn'
 let val:=fun i=>apexDue (x 0) (min b (μ i))
 have hr:=g.roots _ val (mem_support_iff.mp hy) (fun i=>
  line_coeff.mp (to_flat_dvd hflat (apex (pin i) (msg i) hu ht hm hb
   rate.first rate.last rate.gap hs hx hw (hp i).divides)) y)
 have ceil:=Raw.ceiling (131071+h) _ y hy
 have floor:=Raw.altitude_degree (131071+h) hn
 rw[hb] at floor
 exact Summit.account (a:=x 0) (l:=x 1+x 2+x 3) rate g.size hh (by omega) (by omega) hsl
  (by rw[deg_eq];omega) hd floor
  (Nat.add_le_add_right (hr.trans ((Nat.le_add_right _ _).trans ceil)) _ |>.trans hc)

end Seven
end Triple
end
section
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
namespace Seven
open Aster71.Bevel Aster71.Contact.Triple.LineEight
open LineEight

variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem billed14_0:Billed 14 0 1083941:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hs:=Odd.bill7_14_0_4 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_14_0_5 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_14_0_6 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_14_0_7 g hh hn ht hv hm h₀
   omega
theorem billed14_1:Billed 14 1 1083941:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hs:=Odd.bill7_14_1_4 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_14_1_5 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_14_1_6 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_14_1_7 g hh hn ht hv hm h₀
   omega
theorem billed14_2:Billed 14 2 1080799:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hs:=Odd.bill7_14_2_4 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_14_2_5 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_14_2_6 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_14_2_7 g hh hn ht hv hm h₀
   omega
theorem billed14_3:Billed 14 3 1080799:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hs:=Odd.bill7_14_3_4 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_14_3_5 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_14_3_6 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_14_3_7 g hh hn ht hv hm h₀
   omega
theorem billed14_4:Billed 14 4 1079860:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hs:=Odd.bill7_14_4_4 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_14_4_5 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_14_4_6 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_14_4_7 g hh hn ht hv hm h₀
   omega
theorem billed15_0:Billed 15 0 1125992:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hs:=Odd.bill7_15_0_4 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_15_0_5 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_15_0_6 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_15_0_7 g hh hn ht hv hm h₀
   omega
theorem billed15_1:Billed 15 1 1117464:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hs:=Odd.bill7_15_1_4 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_15_1_5 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_15_1_6 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_15_1_7 g hh hn ht hv hm h₀
   omega
theorem billed15_2:Billed 15 2 1113359:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hs:=Odd.bill7_15_2_4 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_15_2_5 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_15_2_6 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_15_2_7 g hh hn ht hv hm h₀
   omega
theorem billed15_3:Billed 15 3 1102268:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hs:=Odd.bill7_15_3_4 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_15_3_5 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_15_3_6 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_15_3_7 g hh hn ht hv hm h₀
   omega
theorem billed15_4:Billed 15 4 1101605:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hs:=Odd.bill7_15_4_4 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_15_4_5 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_15_4_6 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_15_4_7 g hh hn ht hv hm h₀
   omega
theorem billed16_0:Billed 16 0 1161908:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hs:=Odd.bill7_16_0_4 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_16_0_5 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_16_0_6 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_16_0_7 g hh hn ht hv hm h₀
   omega
theorem billed16_1:Billed 16 1 1155777:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hs:=Odd.bill7_16_1_4 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_16_1_5 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_16_1_6 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_16_1_7 g hh hn ht hv hm h₀
   omega
theorem billed16_2:Billed 16 2 1147581:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hs:=Odd.bill7_16_2_4 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_16_2_5 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_16_2_6 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_16_2_7 g hh hn ht hv hm h₀
   omega
theorem billed16_3:Billed 16 3 1140687:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hs:=Odd.bill7_16_3_4 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_16_3_5 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_16_3_6 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_16_3_7 g hh hn ht hv hm h₀
   omega
theorem billed16_4:Billed 16 4 1132705:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hs:=Odd.bill7_16_4_4 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_16_4_5 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_16_4_6 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_16_4_7 g hh hn ht hv hm h₀
   omega
theorem billed17_1:Billed 17 1 1196053:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hs:=Odd.bill7_17_1_4 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_17_1_5 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_17_1_6 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_17_1_7 g hh hn ht hv hm h₀
   omega
theorem billed17_2:Billed 17 2 1189129:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hs:=Odd.bill7_17_2_4 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_17_2_5 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_17_2_6 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_17_2_7 g hh hn ht hv hm h₀
   omega
theorem billed17_3:Billed 17 3 1176697:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hs:=Odd.bill7_17_3_4 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_17_3_5 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_17_3_6 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_17_3_7 g hh hn ht hv hm h₀
   omega
theorem billed17_4:Billed 17 4 1170570:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hs:=Odd.bill7_17_4_4 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_17_4_5 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_17_4_6 g hh hn ht hv hm h₀
   omega
 · have hs:=Odd.bill7_17_4_7 g hh hn ht hv hm h₀
   omega

end Seven
end Triple
end
end Aster71.Contact
end
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
namespace Seven
open Aster71.Bevel Aster71.Contact.Triple.LineEight
open LineEight

variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem singleLayer(hi:Raw.index H=7)(hu:ord x=7)
  (hm:topSlope H≤r+2*x.degree∨H.totalDegree≤r+x.degree)(hx:x 0=0)
  (hn:cut x H≠0)(d:ℕ):
  ∃P:Polynomial (Polynomial k),Odd.lift P=cut x H∧P≠0∧P.natDegree≤r ∧
   Odd.height d P+d*x.degree≤altitude d H:=by
 have hs (y:Shape) (hy:y∈(cut x H).support):y=Finsupp.single 0 (y 0)∧y.degree≤r:=by
  unfold cut at hy
  have hv:=step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
  rw[show y+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2)
    + Finsupp.single 3 (x 3)=y+x by ext i;fin_cases i<;>simp] at hv
  have hl:ord (y+x)≤7:=(Finset.le_sup (f:=ord) hv).trans hi.le
  have he:ord (y+x)=7∧y 1=0∧y 2=0∧y 3=0:=by
   rw[ord_eq] at hu hl ⊢
   simp only[Finsupp.add_apply] at hl ⊢
   omega
  have hd:Finsupp.weight slope (y+x)≤topSlope H:=Finset.le_sup (f:=Finsupp.weight slope) hv
  have hF:(y+x).degree≤H.totalDegree:=le_totalDegree hv
  rw[map_add Finsupp.degree] at hF
  rw[slope_eq,map_add Finsupp.degree] at hd
  have hx':=deg_eq x
  simp only[Finsupp.add_apply] at hd
  refine⟨?_,by omega⟩
  ext i
  fin_cases i<;>simp[he.2.1,he.2.2.1,he.2.2.2]
 obtain⟨P,hp⟩:=Odd.from_single (G:=cut x H) (fun y hy=>(hs y hy).1)
 have hp':P≠0:=by intro he;exact hn (hp.symm.trans (by simp[he,Odd.lift]))
 have hy (i:ℕ) (hc:P.coeff i≠0):Finsupp.single 0 i∈(cut x H).support:=by
  rwa[MvPolynomial.mem_support_iff,←hp,Odd.lift_coeff]
 refine⟨P,hp,hp',?_,?_⟩
 · simpa using (hs _ (hy _ (Polynomial.leadingCoeff_ne_zero.mpr hp'))).2
 have hv:Odd.height d P≤altitude d (cut x H):=by
  refine Odd.height_upper hp' fun i hc=> ?_
  have hx:=Raw.ceiling d _ _ (hy i hc)
  rwa[←hp,Odd.lift_coeff,Finsupp.degree_single,hp] at hx
 rw[Nat.mul_comm d]
 exact(Nat.add_le_add_right hv _).trans (cut_cost hn d)


def SignRate(b v M G p q depth:ℕ):Prop:=
 ∀{k ι:Type} [Field k] [Fintype ι] [CharP k 2130706433]
  {pin msg:ι→k}{h l n:ℕ}{μ:ι→ℕ}{P:Polynomial (Polynomial k)},
 4≤l→l≤7→Odd.Samples pin msg (131071+h) 178305→h≤1059→ P≠0 →
  P.natDegree≤ min (b-l) (b+v-2*l) →
  (∀i j,j≤min (b-l) (b+v-2*l)→(Polynomial.X-Polynomial.C (pin i))^(Odd.dues7 l (min b (μ i)) j) ∣
   (Polynomial.taylor (Polynomial.C (msg i)) P).coeff j) →
  Odd.height (131071+h) P+(131071+h)*l≤n→(131071+h)*b≤n →
   q*G+p*132130*b≤q*(∑i,(M-μ i))+p*n+q*depth*(1059-h)

theorem charge{M G p q depth:ℕ}(g:Odd.Samples pin msg (131071+h) 178305)
  (hh:h≤1059)(hu:Raw.index H=7)(ht:Clipped.endWeight H≤1)
  (hm:pd 2 (pd 3 H)=0)(hb:H.totalDegree=b)(hs:topSlope H=b+v)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))(hb':b≤17)
  (hg:SignRate b v M G p q depth):
  q*G+p*132130*b≤q*(∑i,(M-μ i))+p*altitude (131071+h) H+q*depth*(1059-h):=by
 obtain⟨x,hx,ho,hl,hr,hx',he⟩:=chooseSeven hu ht hm hb hb' hp
 obtain⟨P,hP,hn,hdeg,hc⟩:=singleLayer (r:=min (b-x.degree) (b+v-2*x.degree)) hu ho (by omega) hx hx' (131071+h)
 have hnH:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 have h₀:=Raw.altitude_degree (131071+h) hnH
 rw[hb] at h₀
 exact hg hl hr g hh hn hdeg (fun i j hj=>mapCut7 hP (by omega) (he i j (by omega))) hc h₀
theorem small_15_2_12_160:SignRate 15 2 12 318498 160 100 24:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.billSlope7_15_2_12_160_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_2_12_160_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_2_12_160_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_2_12_160_7 g hh hn ht hv hm h₀
   omega
theorem small_15_2_12_170:SignRate 15 2 12 326927 170 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.billSlope7_15_2_12_170_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_2_12_170_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_2_12_170_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_2_12_170_7 g hh hn ht hv hm h₀
   omega
theorem small_15_3_11_170:SignRate 15 3 11 52141 170 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.billSlope7_15_3_11_170_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_3_11_170_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_3_11_170_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_3_11_170_7 g hh hn ht hv hm h₀
   omega
theorem small_15_3_12_162:SignRate 15 3 12 310323 162 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.billSlope7_15_3_12_162_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_3_12_162_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_3_12_162_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_3_12_162_7 g hh hn ht hv hm h₀
   omega
theorem small_15_3_12_164:SignRate 15 3 12 311642 164 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.billSlope7_15_3_12_164_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_3_12_164_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_3_12_164_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_3_12_164_7 g hh hn ht hv hm h₀
   omega
theorem small_15_3_12_170:SignRate 15 3 12 314285 170 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.billSlope7_15_3_12_170_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_3_12_170_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_3_12_170_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_3_12_170_7 g hh hn ht hv hm h₀
   omega
theorem small_15_4_11_170:SignRate 15 4 11 52141 170 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.billSlope7_15_4_11_170_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_4_11_170_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_4_11_170_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_4_11_170_7 g hh hn ht hv hm h₀
   omega
theorem small_15_4_12_168:SignRate 15 4 12 313404 168 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.billSlope7_15_4_12_168_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_4_12_168_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_4_12_168_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_4_12_168_7 g hh hn ht hv hm h₀
   omega
theorem small_15_4_12_170:SignRate 15 4 12 314285 170 100 26:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.billSlope7_15_4_12_170_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_4_12_170_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_4_12_170_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_4_12_170_7 g hh hn ht hv hm h₀
   omega
theorem small_15_5_12_164:SignRate 15 5 12 300516 164 100 25:=by
 intro k ι _ _ _ pin msg h l n μ P hl hr g hh hn ht hv hm h₀
 interval_cases l
 · have hp:=Odd.billSlope7_15_5_12_164_4 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_5_12_164_5 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_5_12_164_6 g hh hn ht hv hm h₀
   omega
 · have hp:=Odd.billSlope7_15_5_12_164_7 g hh hn ht hv hm h₀
   omega

structure Allow where
 b:ℕ
 v:ℕ
 M:ℕ
 G:ℕ
 p:ℕ
 q:ℕ
 depth:ℕ
deriving DecidableEq

def book:List Allow:=[
 ⟨14,0,14,1083941,200,100,34⟩,
 ⟨14,1,14,1083941,200,100,34⟩,
 ⟨14,2,14,1080799,200,100,34⟩,
 ⟨14,3,14,1080799,200,100,34⟩,
 ⟨14,4,14,1079860,200,100,34⟩,
 ⟨14,5,11,520056,400,100,56⟩,
 ⟨14,5,12,522172,200,100,28⟩,
 ⟨14,5,12,782200,400,100,56⟩,
 ⟨14,6,11,522172,200,100,28⟩,
 ⟨14,6,11,782200,400,100,56⟩,
 ⟨14,7,11,1048576,400,100,56⟩,
 ⟨14,7,12,786432,200,100,28⟩,
 ⟨15,0,15,1125992,200,100,34⟩,
 ⟨15,1,15,1117464,200,100,34⟩,
 ⟨15,2,12,318498,160,100,24⟩,
 ⟨15,2,12,326927,170,100,26⟩,
 ⟨15,2,15,1113359,200,100,34⟩,
 ⟨15,3,11,52141,170,100,26⟩,
 ⟨15,3,12,310323,162,100,25⟩,
 ⟨15,3,12,311642,164,100,25⟩,
 ⟨15,3,12,314285,170,100,26⟩,
 ⟨15,3,15,1102268,200,100,34⟩,
 ⟨15,4,11,52141,170,100,26⟩,
 ⟨15,4,12,313404,168,100,26⟩,
 ⟨15,4,12,314285,170,100,26⟩,
 ⟨15,4,15,1101605,200,100,34⟩,
 ⟨15,5,12,300516,164,100,25⟩,
 ⟨15,5,12,520056,400,100,60⟩,
 ⟨15,5,13,522172,200,100,30⟩,
 ⟨15,6,12,522172,200,100,30⟩,
 ⟨15,6,12,782200,400,100,60⟩,
 ⟨15,7,12,1048576,400,100,60⟩,
 ⟨16,0,16,1161908,200,100,34⟩,
 ⟨16,1,16,1155777,200,100,34⟩,
 ⟨16,2,16,1147581,200,100,34⟩,
 ⟨16,3,16,1140687,200,100,34⟩,
 ⟨16,4,16,1132705,200,100,34⟩,
 ⟨16,5,13,520056,400,100,64⟩,
 ⟨16,6,13,522172,200,100,32⟩,
 ⟨16,6,13,782200,400,100,64⟩,
 ⟨16,7,13,1048576,400,100,64⟩,
 ⟨17,1,17,1196053,200,100,34⟩,
 ⟨17,2,17,1189129,200,100,34⟩,
 ⟨17,3,17,1176697,200,100,34⟩,
 ⟨17,4,17,1170570,200,100,34⟩,
 ⟨17,5,14,520056,400,100,68⟩,
 ⟨17,6,14,782200,400,100,68⟩,
 ⟨17,7,14,1048576,400,100,68⟩]

theorem direct(u:Allow)(g:Odd.Samples pin msg (131071+h) 178305)
  (hh:h≤1059)(hu:Raw.index H=7)(ht:Clipped.endWeight H≤1)(hm:pd 2 (pd 3 H)=0)
  (hb:H.totalDegree=u.b)(hs:topSlope H=u.b+u.v)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))(hb':u.b≤17)
  (hu':u∈book):
  u.q*u.G+u.p*132130*u.b≤u.q*(∑i,(u.M-μ i))+u.p*altitude (131071+h) H+u.q*u.depth*(1059-h):=by
 simp only[book,List.mem_cons,List.not_mem_nil,or_false] at hu'
 rcases hu' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · dsimp only at hb hs hb' ⊢
   have ht':=contact g hh hu ht hm hb hs hp hb' Dp billed14_0
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=contact g hh hu ht hm hb hs hp hb' Dp billed14_1
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=contact g hh hu ht hm hb hs hp hb' Dp billed14_2
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=contact g hh hu ht hm hb hs hp hb' Dp billed14_3
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=contact g hh hu ht hm hb hs hp hb' Dp billed14_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_5_11_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_5_12_2
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_5_12_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_6_11_2
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_6_11_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_7_11_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid14_7_12_2
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=contact g hh hu ht hm hb hs hp hb' Dp billed15_0
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=contact g hh hu ht hm hb hs hp hb' Dp billed15_1
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_2_12_160
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_2_12_170
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=contact g hh hu ht hm hb hs hp hb' Dp billed15_2
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_3_11_170
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_3_12_162
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_3_12_164
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_3_12_170
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=contact g hh hu ht hm hb hs hp hb' Dp billed15_3
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_4_11_170
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_4_12_168
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_4_12_170
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=contact g hh hu ht hm hb hs hp hb' Dp billed15_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=charge g hh hu ht hm hb hs hp hb' small_15_5_12_164
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid15_5_12_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid15_5_13_2
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid15_6_12_2
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid15_6_12_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid15_7_12_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=contact g hh hu ht hm hb hs hp hb' Dp billed16_0
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=contact g hh hu ht hm hb hs hp hb' Dp billed16_1
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=contact g hh hu ht hm hb hs hp hb' Dp billed16_2
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=contact g hh hu ht hm hb hs hp hb' Dp billed16_3
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=contact g hh hu ht hm hb hs hp hb' Dp billed16_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid16_5_13_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid16_6_13_2
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid16_6_13_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid16_7_13_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=contact g hh hu ht hm hb hs hp hb' Dp billed17_1
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=contact g hh hu ht hm hb hs hp hb' Dp billed17_2
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=contact g hh hu ht hm hb hs hp hb' Dp billed17_3
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=contact g hh hu ht hm hb hs hp hb' Dp billed17_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid17_5_14_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid17_6_14_4
   omega
 · dsimp only at hb hs hb' ⊢
   have ht':=summit g hh hu ht hm hb hs hp Summit.paid17_7_14_4
   omega

def allowed(b v M G p q depth:ℕ):Bool:=decide (Allow.mk b v M G p q depth∈book)

theorem allow_sound{M G p q depth:ℕ}
  (g:Odd.Samples pin msg (131071+h) 178305)
  (hh:h≤1059)(hu:Raw.index H=7)(ht:Clipped.endWeight H≤1)(hm:pd 2 (pd 3 H)=0)
  (hb:H.totalDegree=b)(hs:topSlope H=b+v)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))(hb':b≤17)
  (hallow:allowed b v M G p q depth=true):
  q*G+p*132130*b≤q*(∑i,(M-μ i))+p*altitude (131071+h) H+q*depth*(1059-h):=
 direct ⟨b,v,M,G,p,q,depth⟩ g hh hu ht hm hb hs hp hb' (of_decide_eq_true hallow)

end Seven
end Triple
end Aster71.Contact
end

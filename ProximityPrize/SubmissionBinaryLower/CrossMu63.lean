import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQM
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem uDcK:affineMoments 1048575 2632 15373 2633 = ![3467661,6084589168,0,6380145044541016,12596001354185100838,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2632 15373 15373 = ![37005711,308010887478,0,322972469167258386,3338376548471848388218,0,0,0]:=by
 apply udB 1048575 2632 15373 2633 6370 0 2632 0 2633 0 0 (by decide) _ _ uDcK
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2632 15373 15374 = ![37008343,308051349214,0,323014896328622190,3339028781223494147110,0,0,0]:=by
 rw[show (15374:ℕ)=15373+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2632 15373 18006 = ![40472055,364339555202,3040561412,382037295844828862,4299589735369990844608,53209606383851528842,50744689111928,4002138525252]:=by
 apply udB 1048575 2632 15373 15374 1316 1 2632 2 2630 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBe5:affineMoments 1048575 2631 15369 2632 = ![3465028,6077659112,0,6372878364535844,12576875452411488134,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2631 15369 15370 = ![36985075,307774845320,0,322724961305346035,3335157365741906563610,0,0,0]:=by
 apply udB 1048575 2631 15369 2632 6369 0 2631 0 2632 0 0 (by decide) _ _ uBe5
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2631 15369 18000 = ![40446155,364005281540,3037097700,381686784893998215,4294476293339670450400,53134660863768532370,50673215417440,3996060866140]:=by
 apply udB 1048575 2631 15369 15370 1315 1 2630 2 2630 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2631 15369 18001 = ![40446155,364005281540,3037097700,381686784893998215,4294476293339670450400,53134660863768532370,50673215417440,3996060866140]:=by
 rw[show (18001:ℕ)=18000+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,821,10737113200,165,154,428091,8427232731,(if q=1 then 19162248779 else 34111982567),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5180 25901 27681743325 214546606 q (704311008*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA5N:rankKerD 5180 2632=55739913866∧localMoment 5180 2632=245946635347210:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5M:rankKerD 5180 2631=55723247650∧localMoment 5180 2631=245850925128410:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5O:rankKerD 5181 2632=55763726803∧localMoment 5181 2632=246087938670938:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5L:rankKerD 5179 2631=55699447706∧localMoment 5179 2631=245709730007154:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6W:rankKerD 6385 2632=88253786601∧localMoment 6385 2632=458855623108050:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6V:rankKerD 6383 2631=88166076460∧localMoment 6383 2631=458250035340762:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6U:rankKerD 6375 2632=87952503556∧localMoment 6375 2632=456712501376570:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6T:rankKerD 6372 2631=87834921262∧localMoment 6372 2631=455895343285618:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQM
namespace ProximityPrize.SubmissionBinaryLower.uAQM
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def _cfg : UgZCore.Cfg :=
  ⟨5180, 2632, 1205, 1195, 1, 15373, 25901, 27681743325, 214546606, 704200464, 704311008, 5936200000000000000, false, 0, 3,
   ⟨true,821,10737113200,165,154,428091,8427232731,19162248779,0,0⟩, ⟨true,821,10737113200,165,154,428091,8427232731,34111982567,0,0⟩,
   40472055, 364339555202, 3040561412, 382037295844828862, 4299589735369990844608, 53209606383851528842, 50744689111928, 4002138525252,
   40446155, 364005281540, 3037097700, 381686784893998215, 4294476293339670450400, 53134660863768532370, 50673215417440, 3996060866140,
   55739913866, 245946635347210, 55723247650, 245850925128410, 55699447706, 245709730007154, 55763726803, 246087938670938, 55699447706, 245709730007154, 88253786601, 458855623108050, 88166076460, 458250035340762, 87952503556, 456712501376570, 87834921262, 455895343285618⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inl rfl), by decide +kernel, uA5N, uA5M, uA5L, uA5O, uA5L, uA6W, uA6V, uA6U, uA6T⟩
private theorem _aw : _cfg.checkAW 18879592875 2632 18874350000 2631 20353991519 (-2410) (-20) (-2408) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8254464179019173018890) 28481836950949760 67032141258014044 33512560622708076 (-31506637668665242) 3740819129988 (-2439091312820092) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8254986673970714077580) 28481835454442025 67032446882338234 33512868008228122 (-31505131654701690) 4047689340452 (-2439203685434992) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8255411358569243538696) 28481723081827125 67032755741537274 33513176867427162 (-31505129091554810) 4356292224804 (-2438978812047848) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-16508928346318196440784) 56963673861453365 134064282420838838 67025121197826790 (-63013275292588578) 7481638255220 (-4878182622176472) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-16509973336221278558164) 56963670868437895 134064893669487218 67025735968866882 (-63010263264661474) 8095378676148 (-4878407367406272) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-16510822705418337480396) 56963446123208095 134065511387885298 67026353687264962 (-63010258138367714) 8712584444852 (-4877957620631984) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<294648*1000000)
  (row:290135*1000000≤1000000*t+2350477*n₀+1175133*n₁-1103560*n₃-85519*tau+146*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

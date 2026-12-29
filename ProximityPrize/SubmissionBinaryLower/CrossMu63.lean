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
 uel' (by decide +kernel)
private theorem ulX:affineMoments 1048575 2632 15373 15373 = ![37005711,308010887478,0,322972469167258386,3338376548471848388218,0,0,0]:=udB_m uDcK (by decide +kernel)
private theorem ulY:affineMoments 1048575 2632 15373 15374 = ![37008343,308051349214,0,323014896328622190,3339028781223494147110,0,0,0]:=udB_s ulX (by decide +kernel)
theorem ufc:affineMoments 1048575 2632 15373 18006 = ![40472055,364339555202,3040561412,382037295844828862,4299589735369990844608,53209606383851528842,50744689111928,4002138525252]:=udB_t ulY (by decide +kernel)
private theorem uBe5:affineMoments 1048575 2631 15369 2632 = ![3465028,6077659112,0,6372878364535844,12576875452411488134,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulS:affineMoments 1048575 2631 15369 15370 = ![36985075,307774845320,0,322724961305346035,3335157365741906563610,0,0,0]:=udB_m uBe5 (by decide +kernel)
private theorem ulT:affineMoments 1048575 2631 15369 18000 = ![40446155,364005281540,3037097700,381686784893998215,4294476293339670450400,53134660863768532370,50673215417440,3996060866140]:=udB_t ulS (by decide +kernel)
theorem ufa:affineMoments 1048575 2631 15369 18001 = ![40446155,364005281540,3037097700,381686784893998215,4294476293339670450400,53134660863768532370,50673215417440,3996060866140]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,783,10737113200,165,161,428004,8050622228,(if q=1 then 18785638276 else 33547066812),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 5180 25901 27681743325 214546606 q (704311008*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA5N:rankKerD 5180 2632=55739913866/\localMoment 5180 2632=245946635347210:=
 ubt.ubs' (by decide +kernel)
theorem uA5M:rankKerD 5180 2631=55723247650/\localMoment 5180 2631=245850925128410:=
 ubt.ubs' (by decide +kernel)
theorem uA5O:rankKerD 5181 2632=55763726803/\localMoment 5181 2632=246087938670938:=
 ubt.ubs' (by decide +kernel)
theorem uA5L:rankKerD 5179 2631=55699447706/\localMoment 5179 2631=245709730007154:=
 ubt.ubs' (by decide +kernel)
theorem uA6W:rankKerD 6385 2632=88253786601/\localMoment 6385 2632=458855623108050:=
 ubt.ubs' (by decide +kernel)
theorem uA6V:rankKerD 6383 2631=88166076460/\localMoment 6383 2631=458250035340762:=
 ubt.ubs' (by decide +kernel)
theorem uA6U:rankKerD 6375 2632=87952503556/\localMoment 6375 2632=456712501376570:=
 ubt.ubs' (by decide +kernel)
theorem uA6T:rankKerD 6372 2631=87834921262/\localMoment 6372 2631=455895343285618:=
 ubt.ubs' (by decide +kernel)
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
  ⟨5180,2632,1205,1195,1,15373,25901,27689022503,216738047,729712071,729822615,5936200000000000000,false,0,3,⟨true,783,10739960243,165,161,428004,8132667402,18870530493,0,0⟩,⟨true,783,10739960243,165,161,428004,8132667402,33675828673,0,0⟩,40472055,364339555202,3040561412,382037295844828862,4299589735369990844608,53209606383851528842,50744689111928,4002138525252,40446155,364005281540,3037097700,381686784893998215,4294476293339670450400,53134660863768532370,50673215417440,3996060866140,55739913866,245946635347210,55723247650,245850925128410,55699447706,245709730007154,55763726803,246087938670938,55699447706,245709730007154,88253786601,458855623108050,88166076460,458250035340762,87952503556,456712501376570,87834921262,455895343285618⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, uA5N, uA5M, uA5L, uA5O, uA5L, uA6W, uA6V, uA6U, uA6T⟩
private theorem _aw : _cfg.checkAW 18879592875 2632 18874350000 2631 20353162719 (-2410) (-20) (-2408) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8569127861042384845862) 29513683361970845 69460571994638794 34726641723432810 (-32648075590968184) 3862152332880 (-2527456172125276) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8569651596299536672552) 29513681865463110 69460877618962984 34726949108952856 (-32646569577004632) 4169022543344 (-2527568544740176) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8570076174681259426468) 29513569492848210 69461186478162024 34727257968151896 (-32646567013857752) 4477625427696 (-2527343671353032) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-17138255710343154174728) 59027366683495535 138921143894088338 69453283399276258 (-65296151137194462) 7724304661004 (-5054912340786840) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-17139303180857457828108) 59027363690480065 138921755142736718 69453898170316350 (-65293139109267358) 8338045081932 (-5055137086016640) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-17140152337620903335940) 59027138945250265 138922372861134798 69454515888714430 (-65293133982973598) 8955250850636 (-5054687339242352) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295232*1000000)
  (row:290668*1000000<=1000000*t+2350477*n₀+1175133*n₁-1103560*n₃-85519*tau+146*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 . apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669469) (n3:(three f).card<=95315)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

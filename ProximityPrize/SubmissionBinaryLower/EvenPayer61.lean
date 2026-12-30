import ProximityPrize.SubmissionBinaryLower.EvenPayer47
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.uAYZ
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem uDcX:affineMoments 1048575 2936 18537 2937 = ![4314453,8444822672,0,8855025710881064,19500980371787823194,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDb2:affineMoments 1048575 2936 18537 18537 = ![50123853,500277449672,0,524578355330657264,6530706066487320311594,0,0,0]:=by
 apply udB 1048575 2936 18537 2937 7800 0 2936 0 2937 0 0 (by decide) _ _ uDcX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDb3:affineMoments 1048575 2936 18537 18538 = ![50126789,500331874304,0,524635423634848084,6531763941642105541934,0,0,0]:=by
 rw[show (18538:ℕ)=18537+1 by decide,momentsNext,uDb2]
 decide +kernel
theorem ufc:affineMoments 1048575 2936 18537 21474 = ![54436837,584447488924,4220254844,612836945798813476,8255283855180739207844,88528297185207194406,84427252678808,6196388635580]:=by
 apply udB 1048575 2936 18537 18538 1468 1 2936 2 2934 2 (-2) (by decide) _ _ uDb3
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfJ:affineMoments 1048575 2935 18533 2936 = ![4311516,8436199640,0,8845983819413180,19474433378438115770,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBei:affineMoments 1048575 2935 18533 18534 = ![50099445,499946727390,0,524231568272528655,6525316317547949592000,0,0,0]:=by
 apply udB 1048575 2935 18533 2936 7799 0 2935 0 2936 0 0 (by decide) _ _ uBfJ
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBet:affineMoments 1048575 2935 18533 21468 = ![54406557,583986378882,4215944796,612353437408170075,8246896910234478874170,88417991995686845310,84322057340208,6187952435940]:=by
 apply udB 1048575 2935 18533 18534 1467 1 2934 2 2934 2 (-2) (by decide) _ _ uBei
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2935 18533 21469 = ![54406557,583986378882,4215944796,612353437408170075,8246896910234478874170,88417991995686845310,84322057340208,6187952435940]:=by
 rw[show (21469:ℕ)=21468+1 by decide,momentsNext,uBet]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,780,10675671167,194,165,427920,8014288744,(if q=1 then 18687862759 else 33369691445),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 6264 30281 32360694901 242372210 q (631698465*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨6243,2936,1391,1558,0,18537,30281,32311054639,244268417,734728142,734851454,5936200000000000000,true,279377044726,3,⟨true,786,11488385070,180,162,427923,8076802688,19563090606,0,0⟩,⟨true,786,11488385070,180,162,427923,8076802688,35088890072,0,0⟩,54436837,584447488924,4220254844,612836945798813476,8255283855180739207844,88528297185207194406,84427252678808,6196388635580,54406557,583986378882,4215944796,612353437408170075,8246896910234478874170,88417991995686845310,84322057340208,6187952435940,91769869390,479462743829582,91744908966,479296297559118,91712564893,479067507390512,91769869390,479462743829582,91680226691,478838790515470,142459621711,874080865145884,142338425568,873095903890842,149309343477,932499586213886,149142619571,931107409352428⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 22516050975 2936 22510808100 2935 24271853623 (-2782) 334 (-2782) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-11727382906590815846716) 39973444333221984 95046921974383996 47519178493469060 (-43943607038576090) 62043763392 (-3166629447666244) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-11728093918074486747604) 39973442320179375 95047361229319810 47519620141866276 (-43941142573455402) 506085187556 (-3166785437623696) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-11728701137202661386872) 39973286330221923 95047804879800642 47520063792347108 (-43941195837028586) 949735668388 (-3166473298237016) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-23454765797221003074596) 79946888612037411 190093843819403442 95038356922261716 (-87887214017342246) 124087526784 (-6333258891022440) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-23456187820188344876372) 79946884585952193 190094722329275070 95039240219056148 (-87882285087100870) 1012170375112 (-6333570870937344) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-23457402258444694154908) 79946572606037289 190095609630236734 95040127520017812 (-87882391614247238) 1899471336776 (-6332946592163984) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (row:293724*1000000≤1000000*t+2378381*n₀+1189100*n₁-1098466*n₃-78933*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.uAYZ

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
 ⟨true,915,10675671167,194,144,428101,9395638878,(if q=1 then 20069212893 else 35441716645),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 6264 30281 32360694901 239261806 q (631698465*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA6P:rankKerD 6264 2936=92450652136∧localMoment 6264 2936=484285931504874:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6O:rankKerD 6264 2935=92425490700∧localMoment 6264 2935=484117842708210:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6N:rankKerD 6263 2935=92393023336∧localMoment 6263 2935=483887510662358:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6Q:rankKerD 6265 2936=92483134965∧localMoment 6265 2936=484516415593470:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7j:rankKerD 7630 2936=142297565085∧localMoment 7630 2936=872712499391720:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7i:rankKerD 7628 2935=142176465226∧localMoment 7628 2935=871728720953438:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7t:rankKerD 7847 2936=151224865012∧localMoment 7847 2936=949037547577638:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7s:rankKerD 7844 2935=151056746110∧localMoment 7844 2935=947627063239430:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨6264, 2936, 1366, 1583, 1, 18537, 30281, 32360694901, 239261806, 631575153, 631698465, 5936200000000000000, false, 0, 3,
   ⟨true,915,10675671167,194,144,428101,9395638878,20069212893,0,0⟩, ⟨true,915,10675671167,194,144,428101,9395638878,35441716645,0,0⟩,
   54436837, 584447488924, 4220254844, 612836945798813476, 8255283855180739207844, 88528297185207194406, 84427252678808, 6196388635580,
   54406557, 583986378882, 4215944796, 612353437408170075, 8246896910234478874170, 88417991995686845310, 84322057340208, 6187952435940,
   92450652136, 484285931504874, 92425490700, 484117842708210, 92393023336, 483887510662358, 92483134965, 484516415593470, 92393023336, 483887510662358, 142297565085, 872712499391720, 142176465226, 871728720953438, 151224865012, 949037547577638, 151056746110, 947627063239430⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inl rfl), by decide +kernel, uA6P, uA6O, uA6N, uA6Q, uA6N, uA7j, uA7i, uA7t, uA7s⟩
private theorem _aw : _cfg.checkAW 22516050975 2936 22510808100 2935 24231020223 (-2732) 434 (-2730) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-10043428596231080026880) 34361245357473111 82014592368721144 41003892520938376 (-38013988110707138) 4485470625390 (-2722035113732772) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-10044099566607950081936) 34361243344430502 82015023623935576 41004326178737744 (-38011522275492952) 4918487393764 (-2722191103690224) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-10044700273961306602804) 34361087354473050 82015459300827608 41004761855629776 (-38011591486243736) 5353845342244 (-2721878964303544) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-20086857176562838906348) 68722490660539665 164029184607584574 82007784976953766 (-76027976161223538) 8970941244640 (-5444070223155496) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-20088199117316579016460) 68722486634454447 164030047118013438 82008652292552502 (-76023044490795166) 9836974781388 (-5444382203070400) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-20089400532023292058196) 68722174654539543 164030918471797502 82009523646336566 (-76023182912296734) 10707690678348 (-5443757924297040) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (row:293160*1000000≤1000000*t+2378381*n₀+1189100*n₁-1098466*n₃-78933*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.uAYZ

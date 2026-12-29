import ProximityPrize.SubmissionBinaryLower.TailCapture49
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAY1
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
private theorem uAPf:affineMoments 1048575 1938 14143 1939 = ![1880830,2430032360,0,2548069966870820,3704256714338454575,0,0,0]:=
 uel' (by decide +kernel)
private theorem uAPd:affineMoments 1048575 1938 14143 14143 = ![25538284,192647794298,0,202005636772849082,1915329352400437226573,0,0,0]:=udB_m uAPf (by decide +kernel)
private theorem uAPe:affineMoments 1048575 1938 14143 14144 = ![25540222,192675203432,0,202034377303656179,1915735829727641999444,0,0,0]:=udB_s uAPd (by decide +kernel)
theorem ufc:affineMoments 1048575 1938 14143 16082 = ![27418144,220448730528,1214076250,231157001052068832,2346855745311124899488,19238647909682748665,18347423574080,1176743170330]:=udB_t uAPe (by decide +kernel)
private theorem uAEG:affineMoments 1048575 1937 14139 1938 = ![1878891,2426274578,0,2544129652489061,3696620385066605633,0,0,0]:=
 uel' (by decide +kernel)
private theorem uAEE:affineMoments 1048575 1937 14139 14140 = ![25520266,192467470566,0,201816553844843292,1913124437754512909808,0,0,0]:=udB_m uAEG (by decide +kernel)
private theorem uAEF:affineMoments 1048575 1937 14139 16076 = ![27396250,220204206670,1212198328,230900599482574420,2343546928909230949940,19203169882837621340,18313589055344,1174316895752]:=udB_t uAEE (by decide +kernel)
theorem ufa:affineMoments 1048575 1937 14139 16077 = ![27396250,220204206670,1212198328,230900599482574420,2343546928909230949940,19203169882837621340,18313589055344,1174316895752]:=udB_s uAEF (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1453,10944133135,137,93,428072,14989411163,(if q=1 then 25931447146 else 44369281971),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 4819 21895 23427321661 399946974 q (378503609*q)
   (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem u0W:rankKerD 4819 1938=37185425390/\localMoment 4819 1938=145221857045565:=
 ubt.ubs' (by decide +kernel)
theorem u0V:rankKerD 4819 1937=37169660079/\localMoment 4819 1937=145146029459047:=
 ubt.ubs' (by decide +kernel)
theorem u0U:rankKerD 4818 1937=37152863407/\localMoment 4818 1937=145056058056844:=
 ubt.ubs' (by decide +kernel)
theorem u0Y:rankKerD 5248 1938=44752096073/\localMoment 5248 1938=187388045742340:=
 ubt.ubs' (by decide +kernel)
theorem u0X:rankKerD 5246 1937=44695928773/\localMoment 5246 1937=187077096699228:=
 ubt.ubs' (by decide +kernel)
theorem u0a:rankKerD 5642 1938=52330021198/\localMoment 5642 1938=232697031069412:=
 ubt.ubs' (by decide +kernel)
theorem u0Z:rankKerD 5640 1937=52267272916/\localMoment 5640 1937=232329461917460:=
 ubt.ubs' (by decide +kernel)
theorem u0c:rankKerD 6048 1938=60768370873/\localMoment 6048 1938=286495708734340:=
 ubt.ubs' (by decide +kernel)
theorem u0b:rankKerD 6045 1937=60676965076/\localMoment 6045 1937=285921984513425:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4819,1938,824,1229,429,14143,21895,23433454581,404507891,391673091,391754487,5939999900000000000,false,0,2,⟨true,1453,10946949748,137,93,428072,15160139788,26104992384,0,0⟩,⟨true,1453,10946949748,137,93,428072,15160139788,44631008145,0,0⟩,27418144,220448730528,1214076250,231157001052068832,2346855745311124899488,19238647909682748665,18347423574080,1176743170330,27396250,220204206670,1212198328,230900599482574420,2343546928909230949940,19203169882837621340,18313589055344,1174316895752,37185425390,145221857045565,37169660079,145146029459047,37152863407,145056058056844,44752096073,187388045742340,44695928773,187077096699228,52350020218,232820468122165,52287254838,232452747849413,60768370873,286495708734340,60676965076,285921984513425⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, u0W, u0V, u0U, u0Y, u0X, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), u0c, u0b⟩
private theorem _aw : _cfg.checkAW 16862134575 1938 16856891700 1937 17688926615 (-1648) 810 (-790) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-3197519590175957677136) 10730153605517080 26312016715014682 13154587910686160 (-11862108486284798) 430108680505450 (-735503742747728) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-3197644587800900280694) 10730152591855830 26312128908877920 13154701347503126 (-11861244253638838) 429205825440792 (-735548594085864) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-3197796132381954836621) 10730107740517694 26312243417049792 13154815855674998 (-11861300534961178) 429260717100852 (-735458821926478) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-6395039172189817820270) 21460307183637910 52624033362850426 26309175787786726 (-23724216942283014) 860217359912660 (-1471007483617534) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-6395289167439703027386) 21460305156315410 52624257750576902 26309402661420658 (-23722488476991094) 858411649783344 (-1471097186293806) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-6395592256601812139240) 21460215453639138 52624486766920646 26309631677764402 (-23722601039635774) 858521433103464 (-1470917641975034) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295232*1000000)
  (row:298294546782<=1000000*t+2449384*n₀+1224559*n₁-1102810*n₃-68473*tau+40456*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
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
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZUtiCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.uAY1

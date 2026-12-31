import ProximityPrize.SubmissionBinaryLower.MuTail72
import ProximityPrize.SubmissionBinaryLower.NewTail711
import ProximityPrize.SubmissionBinaryLower.NewTail713
import ProximityPrize.SubmissionBinaryLower.TwinPayment64
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
section UnitTailBridge47
namespace ProximityPrize.SubmissionBinaryLower.Slope78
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
private theorem uAmD:affineMoments 1048575 756 13109 757 = ![286903, 144599112, 0, 151622941565844, 86008113603225009, 0, 0, 0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAl9:affineMoments 1048575 756 13109 13109 = ![9631191, 64923878760, 0, 68077552568661108, 595559871404098752561, 0, 0, 0]:=by
 apply udB 1048575 756 13109 757 6176 0 756 0 757 0 0 (by decide) _ _ uAmD
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAmA:affineMoments 1048575 756 13109 13110 = ![9631947, 64933789164, 0, 68087944370250018, 595696097531127773751, 0, 0, 0]:=by
 rw[show (13110:ℕ)=13109+1 by decide,momentsNext,uAl9]
 decide +kernel
theorem ufc:affineMoments 1048575 756 13109 13866 = ![9917715, 68752078170, 72156294, 72091706620689270, 649201879473024989850, 1020462600889061631, 973189940436, 27293082390]:=by
 apply udB 1048575 756 13109 13110 378 1 756 2 754 2 (-2) (by decide) _ _ uAmA
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAay:affineMoments 1048575 755 13105 756 = ![286146, 144026820, 0, 151022850768090, 85554444960122985, 0, 0, 0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAav:affineMoments 1048575 755 13105 13106 = ![9616571, 64808540370, 0, 67956611626554965, 594364443850572260985, 0, 0, 0]:=by
 apply udB 1048575 755 13105 756 6175 0 755 0 756 0 0 (by decide) _ _ uAay
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAaw:affineMoments 1048575 755 13105 13860 = ![9901583, 68615493156, 71870526, 71948487000678875, 647694052658992592190, 1016082030526490655, 969012298800, 27149055570]:=by
 apply udB 1048575 755 13105 13106 377 1 754 2 754 2 (-2) (by decide) _ _ uAav
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 755 13105 13861 = ![9901583, 68615493156, 71870526, 71948487000678875, 647694052658992592190, 1016082030526490655, 969012298800, 27149055570]:=by
 rw[show (13861:ℕ)=13860+1 by decide,momentsNext,uAaw]
 decide +kernel
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4472,756,359,1742,566,13109,16133,17043091475,395759407,468726818,468758570,5936200000000000000,true,22679331375,2,⟨true,1232,1817923202,600,164,427841,12662646545,14478472595,0,0⟩,⟨true,1232,1817923202,600,164,427841,12662646545,22626703000,0,0⟩,9917715,68752078170,72156294,72091706620689270,649201879473024989850,1020462600889061631,973189940436,27293082390,9901583,68615493156,71870526,71948487000678875,647694052658992592190,1016082030526490655,969012298800,27149055570,13924831662,45119682710193,13907923848,45059984562957,13901452046,45029772872135,17835283495,64504981790947,17798767806,64342985599745,16348918132,56877825773671,16314914595,56732084164595,27509939731,121028180233259,27448424756,120693187024695⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 14538492375 756 14533249500 755 14712286655 (-718) 2766 414 = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-1621338155836988763054) 4641068837653406 12132493693312936 6065539852096924 (-3340270220815850) 907682455618204 (-133943307322986) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-1621336244438135885800) 4641068471294835 12132500387907788 6065547025605124 (-3339989130026826) 906923026760658 (-133945966532448) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-1621343664359335560910) 4641065812085373 12132507979620476 6065554617317812 (-3340018376095482) 906918649366434 (-133940637540108) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-3242676308215281834584) 9282137665405229 24264987360741686 12131079691253266 (-6680540434505452) 1815364909299556 (-267886614360204) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-3242672485417576080076) 9282136932688087 24265000749931390 12131094038269666 (-6679978252927404) 1813846051584464 (-267891932779128) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-3242687325259975430296) 9282131614269163 24265015933356766 12131109221695042 (-6680036745064716) 1813837296796016 (-267881274794448) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hv:0≤ n₃) (he:0≤ E) (hz:0≤ tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤ t)
  (hi:2097166+11*n₃≤7*t+8*(n₀+n₁))
  (row:2097166+6*n₃≤6*t+7*(n₀+n₁)+E)
  (row79:2097166+n₃+tau≤6*t+7*(n₀+n₁)+2*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hi,row,row79,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[hi,row,row79,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[hi,row,row79,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[hi,row,row79,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[hi,row,row79,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[hi,row,row79,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[hi,row,row79,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[hi,row,row79,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.Slope78
namespace ProximityPrize.SubmissionBinaryLower.Slope77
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
private theorem uAmD:affineMoments 1048575 1056 14165 1057 = ![559153, 393643712, 0, 412764758488544, 327012879912548984, 0, 0, 0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAl9:affineMoments 1048575 1056 14165 14165 = ![14407755, 105788432510, 0, 110927098113750050, 1049316748161246779060, 0, 0, 0]:=by
 apply udB 1048575 1056 14165 1057 6554 0 1056 0 1057 0 0 (by decide) _ _ uAmD
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAmA:affineMoments 1048575 1056 14165 14166 = ![14408811, 105803390750, 0, 110942782949701010, 1049538923862492127460, 0, 0, 0]:=by
 rw[show (14166:ℕ)=14165+1 by decide,momentsNext,uAl9]
 decide +kernel
theorem ufc:affineMoments 1048575 1056 14165 15222 = ![14966379, 113897884014, 196542544, 119430465831471762, 1172795077640830327596, 3028125758055498056, 2887848664800, 103823529040]:=by
 apply udB 1048575 1056 14165 14166 528 1 1056 2 1054 2 (-2) (by decide) _ _ uAmA
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAay:affineMoments 1048575 1055 14161 1056 = ![558096, 392527520, 0, 411594348020240, 325776926458019960, 0, 0, 0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAav:affineMoments 1048575 1055 14161 14162 = ![14391479, 105643825352, 0, 110775466678556815, 1047657831715159149440, 0, 0, 0]:=by
 apply udB 1048575 1055 14161 1056 6553 0 1055 0 1056 0 0 (by decide) _ _ uAay
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAaw:affineMoments 1048575 1055 14161 15216 = ![14947991, 113720576760, 195984976, 119244545894786975, 1170607073046833111480, 3018610550638666280, 2878774246656, 103431001520]:=by
 apply udB 1048575 1055 14161 14162 527 1 1054 2 1054 2 (-2) (by decide) _ _ uAav
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 1055 14161 15217 = ![14947991, 113720576760, 195984976, 119244545894786975, 1170607073046833111480, 3018610550638666280, 2878774246656, 103431001520]:=by
 rw[show (15217:ℕ)=15216+1 by decide,momentsNext,uAaw]
 decide +kernel
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4809,1056,495,1742,579,14165,18389,19425794747,428873351,437085970,437130322,5936200000000000000,true,40019213850,2,⟨true,1321,11002141923,113,97,427908,13578234216,24578278987,0,0⟩,⟨true,1321,11002141923,113,97,427908,13578234216,42368526494,0,0⟩,14966379,113897884014,196542544,119430465831471762,1172795077640830327596,3028125758055498056,2887848664800,103823529040,14947991,113720576760,195984976,119244545894786975,1170607073046833111480,3018610550638666280,2878774246656,103431001520,21950587981,78387001725144,21931977955,78312657445240,21922383196,78263847038608,27865704670,110224123618772,27820169481,109997121933070,26963623756,105151301480304,26919252723,104932892561442,41887430452,198071712255256,41811059086,197612421173588⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15960360075 1056 15955117200 1055 16277926919 (-990) 2494 168 = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-2160171505861148400622) 6533443365417546 16772902786340068 8385531395048944 (-5718841483397678) 887551392693490 (-243697056185264) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-2160175470698019029132) 6533442812341879 16772921883740810 8385551202461852 (-5718366522376802) 886550400295364 (-243704307629376) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-2160197240316948497916) 6533435560897767 16772942307456650 8385571626177692 (-5718417973636706) 886546934452676 (-243689784111136) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-4320343006780567651688) 13066886715887101 33545805534305322 16771062770912592 (-11437682953711282) 1775102783355848 (-487394111812960) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-4320350936454308908708) 13066885609735767 33545843729106806 16771102385738408 (-11436733031669530) 1773100798559596 (-487408614701184) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-4320394475692167846276) 13066871106847543 33545884576538486 16771143233170088 (-11436835934189338) 1773093866874220 (-487379567664704) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hv:0≤ n₃) (he:0≤ E) (hz:0≤ tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤ t)
  (row:330636000000≤1000000*t+1283490*(n₀+n₁)-875310*n₃-37302*tau+135650*E):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.Slope77
namespace ProximityPrize.SubmissionBinaryLower.JetPrice77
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
private theorem uAmD:affineMoments 1048575 1844 13647 1845 = ![1702935, 2093474760, 0, 2195164249729620, 3036460948438496865, 0, 0, 0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAl9:affineMoments 1048575 1844 13647 13647 = ![23471724, 170703632910, 0, 178995540766483134, 1637393689310776258455, 0, 0, 0]:=by
 apply udB 1048575 1844 13647 1845 5901 0 1844 0 1845 0 0 (by decide) _ _ uAmD
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAmA:affineMoments 1048575 1844 13647 13648 = ![23473568, 170728797978, 0, 179021928225961988, 1637753798970284178993, 0, 0, 0]:=by
 rw[show (13648:ℕ)=13647+1 by decide,momentsNext,uAl9]
 decide +kernel
theorem ufc:affineMoments 1048575 1844 13647 15492 = ![25173736, 194976877048, 1045886374, 204447855646713736, 2000719384032409109728, 15977953551125825779, 15237779841648, 964568495670]:=by
 apply udB 1048575 1844 13647 13648 922 1 1844 2 1842 2 (-2) (by decide) _ _ uAmA
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAay:affineMoments 1048575 1843 13643 1844 = ![1701090, 2090072580, 0, 2191596810537210, 3029882590567692825, 0, 0, 0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAav:affineMoments 1048575 1843 13643 13644 = ![23454390, 170536754080, 0, 178820555824170610, 1635427893937566455125, 0, 0, 0]:=by
 apply udB 1048575 1843 13643 1844 5900 0 1843 0 1844 0 0 (by decide) _ _ uAay
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAaw:affineMoments 1048575 1843 13643 15486 = ![25152714, 194751174618, 1044186206, 204211189753129872, 1997779365717352144578, 15947053086994477987, 15208310831548, 962478423090]:=by
 apply udB 1048575 1843 13643 13644 921 1 1842 2 1842 2 (-2) (by decide) _ _ uAav
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 1843 13643 15487 = ![25152714, 194751174618, 1044186206, 204211189753129872, 1997779365717352144578, 15947053086994477987, 15208310831548, 962478423090]:=by
 rw[show (15487:ℕ)=15486+1 by decide,momentsNext,uAaw]
 decide +kernel
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4557,1844,865,1339,446,13647,21023,22247390279,417956847,448444832,448522280,5936200000000000000,true,86989378940,2,⟨true,1288,11123687424,128,101,427904,13233149286,24354739558,0,0⟩,⟨true,1288,11123687424,128,101,427904,13233149286,42093995482,0,0⟩,25173736,194976877048,1045886374,204447855646713736,2000719384032409109728,15977953551125825779,15237779841648,964568495670,25152714,194751174618,1044186206,204211189753129872,1997779365717352144578,15947053086994477987,15208310831548,962478423090,31604920827,116854551475243,31590853883,116790411873667,31575751470,116713861816017,38711562654,154474917984327,38660563985,154205881093747,46056493127,196494909798163,45998808894,196170887278641,55146298934,252525663724305,55060596343,252003647488835⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16243475325 1844 16238232450 1843 17085623079 (-1730) 948 (-838) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-3391638674913557896588) 11279409752288574 27086800619420912 13541755719196284 (-11915996378491854) 540203213210492 (-762407306752874) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-3391801565840810615598) 11279408821638156 27086907388701866 13541863606055800 (-11915134088333536) 539320718072564 (-762445941642496) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-3391935598383572976580) 11279370186748534 27087016216455546 13541972433809480 (-11915193723426304) 539373433481572 (-762368608957036) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-6783277342264528340042) 22558819479424434 54173601178439546 27083511408195116 (-23831992730411608) 1080406425215892 (-1524814611805580) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-6783603124119033778062) 22558817618123598 54173814717001454 27083727181914148 (-23830268150094972) 1078641434940036 (-1524891881584824) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-6783871189204558500026) 22558740348344354 54174032372508814 27083944837421508 (-23830387420280508) 1078746865758052 (-1524737216213904) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hv:0≤ n₃) (he:0≤ E) (hz:0≤ tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤ t)
  (row:300721000000≤1000000*t+1200595*(n₀+n₁)-1056418*n₃-67597*tau+47809*E):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.JetPrice77
namespace ProximityPrize.SubmissionBinaryLower.JetPrice78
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
private theorem uAmD:affineMoments 1048575 1444 13349 1445 = ![1044735, 1005731560, 0, 1054584467661220, 1142378624594016565, 0, 0, 0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAl9:affineMoments 1048575 1444 13349 13349 = ![18240063, 128190978088, 0, 134417841935029348, 1200482800762717982773, 0, 0, 0]:=by
 apply udB 1048575 1444 13349 1445 5952 0 1444 0 1445 0 0 (by decide) _ _ uAmD
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAmA:affineMoments 1048575 1444 13349 13350 = ![18241507, 128210254044, 0, 134438054219550202, 1200752614548786862819, 0, 0, 0]:=by
 rw[show (13350:ℕ)=13349+1 by decide,momentsNext,uAl9]
 decide +kernel
theorem ufc:affineMoments 1048575 1444 13349 14794 = ![19284075, 142629838050, 502343774, 149558068514995950, 1410001647007385734050, 7411961628693581179, 7068604699396, 362817660270]:=by
 apply udB 1048575 1444 13349 13350 722 1 1444 2 1442 2 (-2) (by decide) _ _ uAmA
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAay:affineMoments 1048575 1443 13345 1444 = ![1043290, 1003644980, 0, 1052396533081010, 1139219247060193325, 0, 0, 0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAav:affineMoments 1048575 1443 13345 13346 = ![18223827, 128045128802, 0, 134264908040270861, 1198843598253791729573, 0, 0, 0]:=by
 apply udB 1048575 1443 13345 1444 5951 0 1443 0 1444 0 0 (by decide) _ _ uAay
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAaw:affineMoments 1048575 1443 13345 14788 = ![19264951, 142440229788, 501301206, 149359250055104523, 1407671805797085978350, 7394213355339029387, 7051678609360, 361814015290]:=by
 apply udB 1048575 1443 13345 13346 721 1 1442 2 1442 2 (-2) (by decide) _ _ uAav
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 1443 13345 14789 = ![19264951, 142440229788, 501301206, 149359250055104523, 1407671805797085978350, 7394213355339029387, 7051678609360, 361814015290]:=by
 rw[show (14789:ℕ)=14788+1 by decide,momentsNext,uAaw]
 decide +kernel
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4514,1444,656,1521,481,13349,19125,20305951635,404455927,463420865,463481513,5936200000000000000,true,55490722824,2,⟨true,1246,10740329989,121,103,427902,12806249770,23544482607,0,0⟩,⟨true,1246,10740329989,121,103,427902,12806249770,40686927636,0,0⟩,19284075,142629838050,502343774,149558068514995950,1410001647007385734050,7411961628693581179,7068604699396,362817660270,19264951,142440229788,501301206,149359250055104523,1407671805797085978350,7394213355339029387,7051678609360,361814015290,25232347025,88760569312195,25217442685,88698743250515,25205452613,88639929162735,31338115330,120200349435635,31292576693,119972752010735,33725377305,133261737557235,33677301868,133014828650985,46824744410,211856612889715,46746854908,211394278099017⟩
abbrev udx (q:ℕ) (G:ℤ) := _cfg.udx78 (2*G*JetTail78.rebate _cfg (_cfg.aux1*q)) q
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15511569975 1444 15506327100 1443 16082027663 (-1312) 1730 (-350) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-2763256102910112802098) 8927637739313023 22222896641625110 11110115290416686 (-9194472770757834) 639094244602840 (-483133345839882) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-2763300216382537120244) 8927637026509836 22222945601734732 11110165137791636 (-9193848639857860) 638240980983984 (-483151893984504) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-2763361140309508725570) 8927618478365214 22222996212155724 11110215748212628 (-9193915374635540) 638254482239584 (-483114759120244) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-5526512199857929859264) 17855275459361095 44445793235295706 22220230556859002 (-18388945521675066) 1278188487826172 (-966266690637196) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-5526600426802778495556) 17855274033754721 44445891155514950 22220330251608902 (-18387697259875118) 1276481960588460 (-966303786926440) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-5526722274656721706208) 17855236937465477 44445992376356934 22220431472450886 (-18387830729430478) 1276508963099660 (-966229517197920) = true := by decide +kernel
private theorem rebate1 (G:ℤ):2*G*JetTail78.rebate _cfg (_cfg.aux1*1)=213989219084160*G:=by
  change 2*G*(481*(481-1)*(463420865+1))=_; ring
private theorem rebate2 (G:ℤ):2*G*JetTail78.rebate _cfg (_cfg.aux1*2)=427978437706560*G:=by
  change 2*G*(481*(481-1)*(926841730+1))=_; ring
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau G:ℤ) (ng:0≤G)
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hv:0≤ n₃) (he:0≤ E) (hz:0≤ tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤ t)
  (row:309530000000≤1000000*t+1244463*(n₀+n₁)-1029985*n₃-54119*tau+71490*E+23969*G):
  udx q G t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10,rebate1]; linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm20,rebate2]; linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11,rebate1]; linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm21,rebate2]; linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12,rebate1]; linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm22,rebate2]; linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q (ubQ.ub2.free78 f).card ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 have same:ubQ.ub2.free78 f=(UgZCore.excTwo f).filter (JetTail78.discounted f):=by
  ext i
  simp only [ubQ.ub2.free78,UgZCore.excTwo,uc1.exceptions,Finset.mem_filter,JetTail78.discounted]
 rw[same] at pass
 exact JetTail78.apply78 _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.JetPrice78
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
section
open ubY ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
private theorem uB70 (t a b v e τ:ℤ)
  (an:0≤a) (bn:0≤b) (vn:0≤v) (d:τ≤t)
  (cash:1000000*t+1241726*(a+b)+71386*(e+v)≤309429114904+1098115*v+54409*τ)
  (up:2097163+11*v≤7*t+8*(a+b))
  (tg:¬ (962698*t+1283490*(a+b)+135650*(e+v)≤330636000000+1010960*v ∧
    932403*t+1200595*(a+b)+47809*(e+v)≤300721000000+1104227*v ∧
    945591*t+1241726*(a+b)+71386*(e+v)≤309429114904+1098115*v)):
  330636000000≤1000000*t+1283490*(a+b)-875310*v-37302*τ+135650*e ∨
  300721000000≤1000000*t+1200595*(a+b)-1056418*v-67597*τ+47809*e:=by
 by_contra! bad
 apply tg
 refine ⟨?_,?_,?_⟩ <;> linarith only[an,bn,vn,d,cash,bad.1,bad.2]
theorem uJet78 (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤533485)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤323375000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (cap: ∀ i,f.k i≤3)
  (many:¬(945881*(f.WF-5242874)+1244463*(count f.k 0+count f.k 1)+71490*(exceptionalCount f+count f.k 3)+23969*(ubQ.ub2.free78 f).card≤309530000000+1101475*count f.k 3)):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have h:=window.height
 obtain ⟨den,_,red,_⟩:=uAmW f window.weightCap (by omega)
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 have row:309530000000≤1000000*((f.WF:ℤ)-5242874)+1244463*((count f.k 0:ℤ)+count f.k 1)-
   1029985*count f.k 3-54119*den.natDegree+71490*exceptionalCount f+
   23969*(ubQ.ub2.free78 f).card:=by omega
 have pass:=JetPrice78.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (ubQ.ub2.free78 f).card
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   JetPrice78.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
theorem uB72 (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤533485)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤323375000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (cap: ∀ i,f.k i≤3)
  (up:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1))
  (many: ¬ ((962698*(f.WF-5242874)+1283490*(count f.k 0+count f.k 1)+135650*(exceptionalCount f+count f.k 3)≤330636000000+1010960*count f.k 3 ∧
    932403*(f.WF-5242874)+1200595*(count f.k 0+count f.k 1)+47809*(exceptionalCount f+count f.k 3)≤300721000000+1104227*count f.k 3 ∧
    945591*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(exceptionalCount f+count f.k 3)≤309429114904+1098115*count f.k 3))):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have h:=window.height
 obtain ⟨den,_,red,_⟩:=uAmW f window.weightCap (by omega)
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 by_cases cash:1000000*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(exceptionalCount f+count f.k 3)≤309429114904+1098115*count f.k 3+54409*den.natDegree
 case neg=>exact uBPl hq window plane tight42 native gap cap up den red cash
 have row:=uB70 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) den.natDegree (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (by exact_mod_cast cash) (by omega) (by omega)
 rcases row with row|row
 ·have pass:=Slope77.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Slope77.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=JetPrice77.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   JetPrice77.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitTailBridge47

section UnitTailFinish65
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
section
open ubY ubQ uby ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
open ubQ.ub2 ucP ubY.ubh ucn
theorem uDhk {u₀ u₁:I→ K} {q:ℕ} {f:ucZ.Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap: ∀ i,d.D.k i≤3):
  (tags47 d.D).card≤ exceptionalCount f+count f.k 3:=by
 have sub:tags47 d.D ⊆ uc1.exceptions f ∪ uc1.forced f:=by
  intro i hi
  obtain ⟨hb,ha⟩:=(Finset.mem_filter.mp hi).2
  have hc:=cap i
  by_cases h:d.D.k i=2
  ·refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ h,?_⟩)
   exact (d.slopeFibre i).mp ((uAB6 (D:=d.D) i (by omega)
    (by omega)).mpr ⟨ha,upT (D:=d.D) i hb⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];omega⟩)
 have:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (ueK.exceptional f)
 have e:B.filter (ueK.exceptional f)=uc1.exceptions f:=by
  unfold B uc1.exceptions
  rw[Finset.filter_filter]
 have r:B.filter (fun i=> ¬ ueK.exceptional f i)=regular f:=by
  unfold B regular
  rw[Finset.filter_filter]
 rw[e,r] at eq
 have he:exceptionalCount f=B.card-(regular f).card:=rfl
 change (tags47 d.D).card≤(uc1.exceptions f).card+count f.k 3 at this
 omega
def uAYD {D:ubN} (s:ubh D):Prop:=
 ∃f:Twin s,¬ ujH D ∧
 2097163+11*D.n3≤7*cost D+8*(D.n0+D.n1) ∧
 1000*cost D+1300*(2*D.n0+D.n1)≤319566000+1197*D.n3∧D.gj 1≠0 ∧
 1000*cost D+1278*(2*D.n0+D.n1)≤318431000+1210*D.n3
theorem uCiC (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤533485)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤323375000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (s:ubh d.D) (ab:uAYD s):
  FamilyPayment u₀ u₁ q S P Az (uhT q)∨ui1 s:=by
 have ev:=uqZ window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 obtain ⟨t,ng,up,sh,mid,short41b⟩:=ab
 have tight:=uDhk d low.orderCap
 have wu:=up
 rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at wu
 norm_num[wY] at wu
 have wl:=window.lower
 by_cases sm:uAZU d.D
 ·by_cases flat:t.C0.derivative=0
  ·exact Or.inr ⟨t,flat,ng,up,sh,mid,sm⟩
  left
  have pay78:=t.pressure79 (algebraMap K (AlgebraicClosure K)) flat
  rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at pay78
  norm_num[wY] at pay78
  have pass:=Slope78.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
    Slope78.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 left
 have sm:=(not_and.mp sm) short41b
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at sm
 rcases uAFH hq window plane tight42 native gap cap den red with paid|saved
 ·exact paid

 have ca:(f.WF:ℤ)-5242874+2*((count f.k 0:ℤ)+count f.k 1)≤533485:=by clear * - plane wl;omega
 have cb:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)≤292844:=by clear * - ev threeCount;omega
 have cc:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+count f.k 1)≤323375000+1145*(count f.k 3:ℤ):=by clear * - tight42 wl;omega
 have cd:(f.WF:ℤ)-5242874≤430661:=by clear * - upper;omega
 have ce:(den.natDegree:ℤ)≤(f.WF:ℤ)-5242874:=by clear * - w;omega
 have cf:(three f).card≤97615:=by clear * - cb threeCount;omega
 have cg:5939999900000000000*q+2097152*(42*q)≤uhT q:=by
  unfold uhT escapeReserve denominatorReserve
  clear * - hq;omega
 by_cases small0:1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)-1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(exceptionalCount f:ℤ)<296332000000
 case neg=>
  have row:296332000000≤1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)-1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(exceptionalCount f:ℤ):=le_of_not_gt small0
  have pass:=u51.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   u51.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases small1:1000000*((f.WF:ℤ)-5242874)+2475327*(count f.k 0:ℤ)+1237537*(count f.k 1:ℤ)-1099190*(count f.k 3:ℤ)-63112*(den.natDegree:ℤ)+48622*(exceptionalCount f:ℤ)<302386503977
 case neg=>
  have row:302386503977≤1000000*((f.WF:ℤ)-5242874)+2475327*(count f.k 0:ℤ)+1237537*(count f.k 1:ℤ)-1099190*(count f.k 3:ℤ)-63112*(den.natDegree:ℤ)+48622*(exceptionalCount f:ℤ):=le_of_not_gt small1
  have pass:=uAY0.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   uAY0.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases hotRow75:1000000*((f.WF:ℤ)-5242874)+2457319*(count f.k 0:ℤ)+1228544*(count f.k 1:ℤ)-1085106*(count f.k 3:ℤ)-63156*(den.natDegree:ℤ)+50796*(exceptionalCount f:ℤ)<302435567580
 case neg=>
  have row:302435567580≤1000000*((f.WF:ℤ)-5242874)+2457319*(count f.k 0:ℤ)+1228544*(count f.k 1:ℤ)-1085106*(count f.k 3:ℤ)-63156*(den.natDegree:ℤ)+50796*(exceptionalCount f:ℤ):=le_of_not_gt hotRow75
  have pass:=HotPrice75.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   HotPrice75.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases direct76:1000000*((f.WF:ℤ)-5242874)+2389827*(count f.k 0:ℤ)+1194786*(count f.k 1:ℤ)-1092226*(count f.k 3:ℤ)-75685*(den.natDegree:ℤ)+33948*(exceptionalCount f:ℤ)<295665168235
 case neg=>
  have row:295665168235≤1000000*((f.WF:ℤ)-5242874)+2389827*(count f.k 0:ℤ)+1194786*(count f.k 1:ℤ)-1092226*(count f.k 3:ℤ)-75685*(den.natDegree:ℤ)+33948*(exceptionalCount f:ℤ):=le_of_not_gt direct76
  have pass:=Direct76.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Direct76.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases tagRow76:1000000*((f.WF:ℤ)-5242874)+2703115*(count f.k 0:ℤ)+1351504*(count f.k 1:ℤ)+190079*(count f.k 3:ℤ)-13118*(den.natDegree:ℤ)+514859*(exceptionalCount f:ℤ)<445690818419
 case neg=>
  have row:445690818419≤1000000*((f.WF:ℤ)-5242874)+2703115*(count f.k 0:ℤ)+1351504*(count f.k 1:ℤ)+190079*(count f.k 3:ℤ)-13118*(den.natDegree:ℤ)+514859*(exceptionalCount f:ℤ):=le_of_not_gt tagRow76
  have pass:=Tag76.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Tag76.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 -- Price the residual low-site case before keeping a flat pencil.
 by_cases uzP:1000000*((f.WF:ℤ)-5242874)+2297518*(count f.k 0:ℤ)+1155158*(count f.k 1:ℤ)-
   1107443*(count f.k 3:ℤ)-95867*(den.natDegree:ℤ)<288003*1000000
 case neg=>
  have csh:1000*((f.WF:ℤ)-5242874)+1278*(2*(count f.k 0:ℤ)+(count f.k 1:ℤ))≤318431000+1210*(count f.k 3:ℤ):=by
   have sh:=short41b
   rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at sh
   norm_num[wY] at sh
   clear * - sh wl;omega
  have pass:=uAQ0.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce csh small0 (le_of_not_gt uzP)
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   uAQ0.ugZ hq f window cap upper cf den red S P Az native gap pass
  have cg72:5939900000000000000*q+2097152*(42*q)≤uhT q:=by clear * - cg;omega
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg72⟩
 by_cases uz75:1000000*((f.WF:ℤ)-5242874)+2254000*(count f.k 0:ℤ)+1127000*(count f.k 1:ℤ)-
   1068800*(count f.k 3:ℤ)-95867*(den.natDegree:ℤ)<288398*1000000
 case neg=>
  have csh:1000*((f.WF:ℤ)-5242874)+1278*(2*(count f.k 0:ℤ)+(count f.k 1:ℤ))≤318431000+1210*(count f.k 3:ℤ):=by
   have sh:=short41b
   rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at sh
   norm_num[wY] at sh
   clear * - sh wl;omega
  have pass:=MuAb75.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce csh small0 (le_of_not_gt uz75)
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   MuAb75.ugZ hq f window cap upper cf den red S P Az native gap pass
  have cg72:5939900000000000000*q+2097152*(42*q)≤uhT q:=by clear * - cg;omega
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg72⟩
 have small2:¬(1000000*((f.WF:ℤ)-5242874)+2449384*(count f.k 0:ℤ)+1224559*(count f.k 1:ℤ)-1102810*(count f.k 3:ℤ)-68473*(den.natDegree:ℤ)+40456*(exceptionalCount f:ℤ)<299250575978):=by
  intro fin
  apply sm
  have hit:(↑(tags47 d.D).card:ℤ)≤(↑(exceptionalCount f):ℤ)+count f.k 3:=by exact_mod_cast tight
  exact ⟨by linarith only [hit,small0],by linarith only [hit,small1],by linarith only [hit,fin],uzP,uz75,by linarith only [hit,hotRow75],by linarith only [hit,tagRow76],by linarith only [hit,direct76]⟩
 have row:299250575978≤1000000*((f.WF:ℤ)-5242874)+2449384*(count f.k 0:ℤ)+1224559*(count f.k 1:ℤ)-1102810*(count f.k 3:ℤ)-68473*(den.natDegree:ℤ)+40456*(exceptionalCount f:ℤ):=le_of_not_gt small2
 have pass:=uAY1.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce saved row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAY1.ugZ hq f window cap upper cf den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitTailFinish65

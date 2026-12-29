import ProximityPrize.SubmissionBinaryLower.TailCapture49
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAC0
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
private theorem u8s:affineMoments 1048575 2800 18735 2801 = ![3924201,7325175200,0,7680991922752400,16132003285760728100,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDb6:affineMoments 1048575 2800 18735 18735 = ![48547368,487805129856,0,511500197914887600,6430989556672205652300,0,0,0]:=by
 apply udB 1048575 2800 18735 2801 7967 0 2800 0 2801 0 0 (by decide) _ _ u8s
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDb7:affineMoments 1048575 2800 18735 18736 = ![48550168,487857587856,0,511555204058319000,6432020096769392931300,0,0,0]:=by
 rw[show (18736:ℕ)=18735+1 by decide,momentsNext,uDb6]
 decide +kernel
theorem ufc:affineMoments 1048575 2800 18735 21536 = ![52470168,564959414056,3660626200,592402244148650200,8023977356175185716400,77287963313437753100,73707623203200,5125791346200]:=by
 apply udB 1048575 2800 18735 18736 1400 1 2800 2 2798 2 (-2) (by decide) _ _ uDb7
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem u6V:affineMoments 1048575 2799 18731 2800 = ![3921400,7317332400,0,7672768162663800,16108976757512648100,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBek:affineMoments 1048575 2799 18731 18732 = ![48523034,487476227210,0,511155318879221184,6425608524766471526010,0,0,0]:=by
 apply udB 1048575 2799 18731 2800 7966 0 2799 0 2800 0 0 (by decide) _ _ u6V
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBeu:affineMoments 1048575 2799 18731 21530 = ![52440234,564506006610,3656706200,591926812504080984,8015727316477206242910,77187944623485803100,73612237846000,5118474013800]:=by
 apply udB 1048575 2799 18731 18732 1399 1 2798 2 2798 2 (-2) (by decide) _ _ uBek
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2799 18731 21531 = ![52440234,564506006610,3656706200,591926812504080984,8015727316477206242910,77187944623485803100,73612237846000,5118474013800]:=by
 rw[show (21531:ℕ)=21530+1 by decide,momentsNext,uBeu]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,2052,10885661366,189,77,428168,21115253559,(if q=1 then 31998817773 else 53441118657),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 6400 29935 32146846099 538393300 q (281055926*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA6b:rankKerD 6400 2800=93288109400∧localMoment 6400 2800=492007170018100:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6Y:rankKerD 6399 2799=93229229400∧localMoment 6399 2799=491599431563100:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6a:rankKerD 6400 2799=93261144400∧localMoment 6400 2799=491828734688100:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7B:rankKerD 6950 2800=111695550925∧localMoment 6950 2800=629342811886250:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7A:rankKerD 6948 2799=111592799574∧localMoment 6948 2799=628574592508752:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7h:rankKerD 7600 2800=135634190000∧localMoment 7600 2800=822157217457700:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7g:rankKerD 7598 2799=135516521799∧localMoment 7598 2799=821214256649702:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7v:rankKerD 8000 2800=151541870200∧localMoment 8000 2800=958494593270900:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7u:rankKerD 7997 2799=151373740197∧localMoment 7997 2799=957074966122708:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨6400, 2800, 1200, 1600, 550, 18735, 29935, 32146846099, 538393300, 280938326, 281055926, 5936200000000000000, false, 0, 2,
   ⟨true,2052,10885661366,189,77,428168,21115253559,31998817773,0,0⟩, ⟨true,2052,10885661366,189,77,428168,21115253559,53441118657,0,0⟩,
   52470168, 564959414056, 3660626200, 592402244148650200, 8023977356175185716400, 77287963313437753100, 73707623203200, 5125791346200,
   52440234, 564506006610, 3656706200, 591926812504080984, 8015727316477206242910, 77187944623485803100, 73612237846000, 5118474013800,
   93288109400, 492007170018100, 93261144400, 491828734688100, 93229229400, 491599431563100, 111695550925, 629342811886250, 111592799574, 628574592508752, 135634190000, 822157217457700, 135516521799, 821214256649702, 151541870200, 958494593270900, 151373740197, 957074966122708⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inl rfl), by decide +kernel, uA6b, uA6a, uA6Y, uA7B, uA7A, uA7h, uA7g, uA7v, uA7u⟩
private theorem _aw : _cfg.checkAW 22581062625 2800 22575819750 2799 23936460799 (-2400) 800 (-1300) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-4339702229700292451284) 14731906839240738 35861046451314648 17929211964304648 (-16544238481292500) 458870110201800 (-1101201140013800) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-4340129777461786292878) 14731904898952080 35861390158862974 17929558033562974 (-16541986182127552) 456778916292700 (-1101336438143200) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-4340610181117577909078) 14731769600822680 35861738254862974 17929906129562974 (-16542102214127552) 456967468292700 (-1101065696844400) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-8679404443959341977730) 29463813626041242 71722092774980494 35858423864790494 (-33088476903692596) 917740218770100 (-2202402276107600) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-8680259539482329660918) 29463809745463926 71722780190077146 35859116003307146 (-33083972305362700) 913557830951900 (-2202672872366400) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-8681220346793912893318) 29463539149205126 71723476382077146 35859812195307146 (-33084204369362700) 913934934951900 (-2202131389768800) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (row:294648*1000000≤1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZUtiCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.uAC0

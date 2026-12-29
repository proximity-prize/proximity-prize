import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
/-! An independent interpolation plan for the companion projection, case QA.
At each regular site we keep the exact mixed-height width for every ordinate. -/
namespace ProximityPrize.SubmissionBinaryLower.B71QA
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
private theorem uDcR:affineMoments 1048575 2760 11905 2761 = ![3812941,7015811440,0,7356600972792280,15230003163923217670,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2760 11905 11905 = ![29054953,192102866716,0,201434225131156780,1622727016903783659310,0,0,0]:=by
 apply udB 1048575 2760 11905 2761 4572 0 2760 0 2761 0 0 (by decide) _ _ uDcR
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2760 11905 11906 = ![29057713,192135724516,0,201468678994984360,1623137190152650999210,0,0,0]:=by
 rw[show (11906:ℕ)=11905+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2760 11905 14666 = ![32866513,240985488456,3505999940,252691313210177400,2281783258943856599380,48840608459332458970,46578085226440,4839155940740]:=by
 apply udB 1048575 2760 11905 11906 1380 1 2760 2 2758 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfD:affineMoments 1048575 2759 11901 2760 = ![3810180,7008191080,0,7348610457615460,15207949342035194470,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2759 11901 11902 = ![29037529,191937275210,0,201260590054407959,1620914800553598081320,0,0,0]:=by
 apply udB 1048575 2759 11901 2760 4571 0 2759 0 2760 0 0 (by decide) _ _ uBfD
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2759 11901 14660 = ![32843569,240735148390,3502191140,252428812923550219,2278638845197506447150,48771024278246329570,46511724506800,4832147749660]:=by
 apply udB 1048575 2759 11901 11902 1379 1 2758 2 2758 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2759 11901 14661 = ![32843569,240735148390,3502191140,252428812923550219,2278638845197506447150,48771024278246329570,46511724506800,4832147749660]:=by
 rw[show (14661:ℕ)=14660+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,860,11180527123,141,145,428100,8834870234,(if q=1 then 20013300205 else 35610260851),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4022 22945 24632290993 224953006 q (671821925*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA4Y:rankKerD 4022 2760=32845838393∧localMoment 4022 2760=122166824602172:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4X:rankKerD 4022 2759=32836951187∧localMoment 4022 2759=122119938670248:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4Z:rankKerD 4023 2760=32864239196∧localMoment 4023 2760=122256160985978:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4W:rankKerD 4021 2759=32818561189∧localMoment 4021 2759=122030679045050:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA59:rankKerD 5230 2760=59098972005∧localMoment 5230 2760=265706103993620:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5T:rankKerD 5228 2759=59032132874∧localMoment 5228 2759=265305405350922:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4b:rankKerD 4047 2760=33307514768∧localMoment 4047 2760=124413586183722:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4a:rankKerD 4044 2759=33242927450∧localMoment 4044 2759=124094901866410:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B71QA
namespace ProximityPrize.SubmissionBinaryLower.B71QA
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
  ⟨4022, 2760, 1208, 25, 1, 11905, 22945, 24632290993, 224953006, 671706005, 671821925, 5936200000000000000, true, 132047079772, 3,
   ⟨true,860,11180527123,141,145,428100,8834870234,20013300205,0,0⟩, ⟨true,860,11180527123,141,145,428100,8834870234,35610260851,0,0⟩,
   32866513, 240985488456, 3505999940, 252691313210177400, 2281783258943856599380, 48840608459332458970, 46578085226440, 4839155940740,
   32843569, 240735148390, 3502191140, 252428812923550219, 2278638845197506447150, 48771024278246329570, 46511724506800, 4832147749660,
   32845838393, 122166824602172, 32836951187, 122119938670248, 32818561189, 122030679045050, 32864239196, 122256160985978, 32818561189, 122030679045050, 59098972005, 265706103993620, 59032132874, 265305405350922, 33307514768, 124413586183722, 33242927450, 124094901866410⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inr (by decide +kernel)), by decide +kernel, uA4Y, uA4X, uA4W, uA4Z, uA4W, uA59, uA5T, uA4b, uA4a⟩
private theorem _aw : _cfg.checkAW 15377352375 2760 15372109500 2759 16946259311 (-2416) (-2366) (-2414) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6220513683085979207708) 22060981656409179 49402952914089838 24697787403384238 (-24654130255475210) 1510642406576 (-2558344985888860) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6221228532666790335216) 22060980441197126 49403290910967588 24698126761121840 (-24653761540238272) 1849434099160 (-2558474566961040) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6221721456832546307756) 22060850860124946 49403631387217188 24698467237371440 (-24653428110268672) 2189628497560 (-2558215263891080) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-12441027356911520863860) 44121963279974789 98805905754630722 49395574769999518 (-49308260474246350) 3021284810956 (-5116689967968920) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-12442457056073143118876) 44121960849550683 98806581748386222 49396253485474722 (-49307523043772474) 3698868196124 (-5116949130113280) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-12443442904404655063956) 44121701687406323 98807262700885422 49396934437973922 (-49306856183833274) 4379256992924 (-5116430523973360) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (row:282503*1000000≤1000000*t+2231880*n₀+1115773*n₁-1113741*n₃-115585*tau):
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
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

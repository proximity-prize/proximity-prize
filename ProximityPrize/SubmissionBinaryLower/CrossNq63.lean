import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQN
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
private theorem uDcU:affineMoments 1048575 2840 17911 2841 = ![4037061,7643502160,0,8014781455670920,17073488195942977330,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2840 17911 17911 = ![46843396,451780634720,0,473725814455476920,5698537654417299812630,0,0,0]:=by
 apply udB 1048575 2840 17911 2841 7535 0 2840 0 2841 0 0 (by decide) _ _ uDcU
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2840 17911 17912 = ![46846236,451831501960,0,473779152567628540,5699492993344047478450,0,0,0]:=by
 rw[show (17912:ℕ)=17911+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2840 17911 20752 = ![50879036,527882716020,3819733260,553524546715157900,7205239746455946180040,77426998535500334630,73840218077920,5424975658060]:=by
 apply udB 1048575 2840 17911 17912 1420 1 2840 2 2838 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfG:affineMoments 1048575 2839 17907 2840 = ![4034220,7635433720,0,8006321095232140,17049460772296842130,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2839 17907 17908 = ![46819806,451471713858,0,473401887817490676,5693672606248499947888,0,0,0]:=by
 apply udB 1048575 2839 17907 2840 7534 0 2839 0 2840 0 0 (by decide) _ _ uBfG
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2839 17907 20746 = ![50849766,527451908038,3815700460,553072812302413216,7197667098904627154898,77327247904619283230,73745088361560,5417340224340]:=by
 apply udB 1048575 2839 17907 17908 1419 1 2838 2 2838 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2839 17907 20747 = ![50849766,527451908038,3815700460,553072812302413216,7197667098904627154898,77327247904619283230,73745088361560,5417340224340]:=by
 rw[show (20747:ℕ)=20746+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,731,10763077512,187,173,427832,7508598421,(if q=1 then 18269578781 else 32785966910),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 6112 29271 31448368041 234465948 q (652955409*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
end ProximityPrize.SubmissionBinaryLower.uAQN
namespace ProximityPrize.SubmissionBinaryLower.uAQN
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
  ⟨6102,2840,1175,1434,0,17911,29271,31435028511,241399999,767698608,767817888,5936200000000000000,true,221353787350,3,⟨true,752,10701275834,188,169,427836,7730113903,18429292585,0,0⟩,⟨true,752,10701275834,188,169,427836,7730113903,32994636752,0,0⟩,50879036,527882716020,3819733260,553524546715157900,7205239746455946180040,77426998535500334630,73840218077920,5424975658060,50849766,527451908038,3815700460,553072812302413216,7197667098904627154898,77327247904619283230,73745088361560,5417340224340,84982563713,432982547685672,84958621507,432827247119108,84927999629,432615823560670,84982563713,432982547685672,84897383430,432404469297390,124899275963,732465423025022,124788365530,731603385053990,134752917236,813189015394330,134597209609,811932680563502⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 21758979825 2840 21753736950 2839 22948489519 (-2350) 518 (-2350) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-11482924339882845579396) 39036766920018626 94023976094173580 47007652956373832 (-43841581624212386) 49200728000 (-3095898899161140) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-11483405185772102281554) 39036765038577284 94024322535013582 47008001663232806 (-43839512465123076) 400173185700 (-3096040080078160) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-11483878832783304250214) 39036623857660264 94024673186973582 47008352315192806 (-43839589757767876) 750825145700 (-3095757569030520) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-22965848664808878430194) 78073533789187486 188047952065871006 94015305851515266 (-87683163191316444) 98401456000 (-6191797794289480) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-22966810356587391834510) 78073530026304802 188048644947551010 94016003265233214 (-87679024873137824) 800346371400 (-6192080156123520) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-22967757650609795771830) 78073247664470762 188049346251471010 94016704569153214 (-87679179458427424) 1501650291400 (-6191515134028240) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<296314*1000000)
  (row:294341*1000000≤1000000*t+2409906*n₀+1204858*n₁-1123419*n₃-78860*tau+147*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

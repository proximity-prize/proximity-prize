import ProximityPrize.SubmissionBinaryLower.GroupOfCrossPlan430
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQb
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
private def _cfg : UgZCore.Cfg :=
  ⟨5200, 3400, 1560, 1300, 1, 15505, 29105, 31316955403, 279813887, 545692446, 545835246, 5936200000000000000, false, 0, 3,
   ⟨true,1010,11073333328,181,131,428034,10493436102,21564672278,0,0⟩, ⟨true,1010,11073333328,181,131,428034,10493436102,37883734813,0,0⟩,
   52728153, 498399682256, 6553556100, 522609357196905200, 6100909496638342925700, 118232655486408373050, 112755570366600, 11142683036100,
   52699049, 497992836350, 6547776100, 522182748826840299, 6094328290623164297750, 118097482301282138050, 112626659030000, 11129581703900,
   68453028700, 324353179903550, 68437885200, 324252878672550, 68408308700, 324069063289050, 68482619001, 324537120090450, 68408308700, 324069063289050, 122884050280, 705915924011030, 122775192539, 705082188603032, 112662844350, 628177232166450, 112521684347, 627126188951858⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, uA5R, uA5Q, uA5P, uA5S, uA5P, uA61, uA60, uA6l, uA6k⟩
private theorem _aw : _cfg.checkAW 19823310375 3400 19818067500 3399 21901210239 (-3120) (-520) (-3118) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8146371631349239490424) 28756974747051308 64551162430469408 32272185039610408 (-31687491662710360) 2484535882720 (-3154006171203900) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8147768201135823084788) 28756972797186495 64551825697715934 32272850495517934 (-31685020948086912) 3149133371228 (-3154248438919600) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8148720764973493995888) 28756730529470795 64552492940915934 32273517738717934 (-31684909740886912) 3815948851228 (-3153763689628200) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-16292743247772965964620) 57513949441403567 129102324742646414 64544370020081414 (-63374983267350516) 4969071762036 (-6308012336627800) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-16295536387346133153348) 57513945541673941 129103651277139466 64545700931896466 (-63370041838103620) 6298266739052 (-6308496872059200) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-16297441515021474975548) 57513461006242541 129104985763539466 64547035418296466 (-63369819423703620) 7631897699052 (-6307527373476400) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (row:283368*1000000<=1000000*t+2244772*n₀+1122289*n₁-1101832*n₃-109671*tau+128*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669469) (n3:(three f).card<=95315)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

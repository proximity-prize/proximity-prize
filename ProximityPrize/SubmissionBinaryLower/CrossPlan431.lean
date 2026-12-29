import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQX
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
  ⟨3397, 2664, 1144, 459, 1, 10097, 20753, 22430534095, 219366207, 695808509, 695920397, 5936200000000000000, false, 0, 3,
   ⟨true,791,11128236334,129,155,428010,8230927413,19357066595,0,0⟩, ⟨true,791,11128236334,129,155,428010,8230927413,34599760841,0,0⟩,
   26906121, 171667777248, 3152795604, 180006503695593696, 1404917936955789150708, 37784438273476453314, 36034088713128, 4200311499540,
   26885369, 171468160878, 3149247156, 179797191001500107, 1402732934324204575638, 37727052173533691562, 35979361002288, 4194009456780,
   21848758207, 71741415929618, 21842717693, 71712126040162, 21828168990, 71650669091722, 21863316369, 71802932158372, 21828168990, 71650669091722, 41987374419, 168446327110210, 41934019050, 168161138786170, 29091091084, 103954707636950, 29031978353, 103675884243090⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, uA4H, uA4G, uA4F, uA4I, uA4F, uA4v, uA4u, uA4V, uA4U⟩
private theorem _aw : _cfg.checkAW 13380865575 2664 13375622700 2663 14831255335 (-2288) (-1370) (-2286) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5225167398439861558284) 18706896942102467 40485017539881862 20238917885540712 (-20115429688873860) 1115946077070 (-2469001334217420) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5225860371947376784368) 18706895947343814 40485315988629848 20239217410892720 (-20114750056971260) 1414944152364 (-2469117856362192) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5226295230774598995036) 18706779425199042 40485616386043736 20239517808306608 (-20114570186142140) 1715078981100 (-2468884680780072) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10450334789371054710964) 37413793857319565 80970035021579566 40477835741994672 (-40230859348837780) 2231892152868 (-4938002664886392) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10451720736386085163132) 37413791867802259 80970631919075538 40478434792698688 (-40229500085032580) 2829888303456 (-4938235709175936) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10452590454040529584468) 37413558823512715 80971232713903314 40479035587526464 (-40229140343374340) 3430157960928 (-4937769358011696) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295232*1000000)
  (row:279735*1000000<=1000000*t+2157363*n₀+1078506*n₁-1072975*n₃-131578*tau+63*E):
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

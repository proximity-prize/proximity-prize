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
 ⟨true,885,10820943520,186,147,428098,9089830103,(if q=1 then 19908676471 else 35273546449),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 6112 29271 31448368041 231457006 q (652955409*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA6G:rankKerD 6112 2840=85289188588∧localMoment 6112 2840=435101342940042:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6F:rankKerD 6112 2839=85265152632∧localMoment 6112 2839=434945296435938:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6H:rankKerD 6113 2840=85319882321∧localMoment 6113 2840=435313604222998:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6E:rankKerD 6111 2839=85234473964∧localMoment 6111 2839=434733179301230:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7d:rankKerD 7369 2840=128355769645∧localMoment 7369 2840=760494070747430:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7c:rankKerD 7367 2839=128242728032∧localMoment 7367 2839=759606863098078:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7f:rankKerD 7589 2840=136816269935∧localMoment 7589 2840=830409231670510:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7e:rankKerD 7586 2839=136659008189∧localMoment 7586 2839=829133179799080:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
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
  ⟨6112, 2840, 1257, 1477, 1, 17911, 29271, 31448368041, 231457006, 652836129, 652955409, 5936200000000000000, false, 0, 3,
   ⟨true,885,10820943520,186,147,428098,9089830103,19908676471,0,0⟩, ⟨true,885,10820943520,186,147,428098,9089830103,35273546449,0,0⟩,
   50879036, 527882716020, 3819733260, 553524546715157900, 7205239746455946180040, 77426998535500334630, 73840218077920, 5424975658060,
   50849766, 527451908038, 3815700460, 553072812302413216, 7197667098904627154898, 77327247904619283230, 73745088361560, 5417340224340,
   85289188588, 435101342940042, 85265152632, 434945296435938, 85234473964, 434733179301230, 85319882321, 435313604222998, 85234473964, 434733179301230, 128355769645, 760494070747430, 128242728032, 759606863098078, 136816269935, 830409231670510, 136659008189, 829133179799080⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inl rfl), by decide +kernel, uA6G, uA6F, uA6E, uA6H, uA6E, uA7d, uA7c, uA7f, uA7e⟩
private theorem _aw : _cfg.checkAW 21758979825 2840 21753736950 2839 23324887807 (-2514) 440 (-2512) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-9713282698653599482490) 33196036740688712 80104827503382452 40048966263088868 (-37396637346613474) 4232306294456 (-2632681493849940) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-9713801372008640713448) 33196034859247370 80105198424470664 40049339454398512 (-37394511793112212) 4604897710816 (-2632822674766960) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-9714331182763428998908) 33195893678330350 80105573547461064 40049714577388912 (-37394577447096212) 4979722274016 (-2632540163719320) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-19426565382431042275262) 66392073430527658 160209654884061590 80097932464831758 (-74793274635942262) 8464612583224 (-5265362983667080) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-19427602729141124737178) 66392069667644974 160210396726238014 80098678847451046 (-74789023528939738) 9209795415944 (-5265645345501120) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-19428662350650701308098) 66391787305810934 160211146972218814 80099429093431846 (-74789154836907738) 9959444542344 (-5265080323405840) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<294648*1000000)
  (row:293082*1000000≤1000000*t+2409906*n₀+1204858*n₁-1123419*n₃-78860*tau+147*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

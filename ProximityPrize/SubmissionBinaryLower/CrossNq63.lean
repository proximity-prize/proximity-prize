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
 uel' (by decide +kernel)
private theorem ulX:affineMoments 1048575 2840 17911 17911 = ![46843396,451780634720,0,473725814455476920,5698537654417299812630,0,0,0]:=udB_m uDcU (by decide +kernel)
private theorem ulY:affineMoments 1048575 2840 17911 17912 = ![46846236,451831501960,0,473779152567628540,5699492993344047478450,0,0,0]:=udB_s ulX (by decide +kernel)
theorem ufc:affineMoments 1048575 2840 17911 20752 = ![50879036,527882716020,3819733260,553524546715157900,7205239746455946180040,77426998535500334630,73840218077920,5424975658060]:=udB_t ulY (by decide +kernel)
private theorem uBfG:affineMoments 1048575 2839 17907 2840 = ![4034220,7635433720,0,8006321095232140,17049460772296842130,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulS:affineMoments 1048575 2839 17907 17908 = ![46819806,451471713858,0,473401887817490676,5693672606248499947888,0,0,0]:=udB_m uBfG (by decide +kernel)
private theorem ulT:affineMoments 1048575 2839 17907 20746 = ![50849766,527451908038,3815700460,553072812302413216,7197667098904627154898,77327247904619283230,73745088361560,5417340224340]:=udB_t ulS (by decide +kernel)
theorem ufa:affineMoments 1048575 2839 17907 20747 = ![50849766,527451908038,3815700460,553072812302413216,7197667098904627154898,77327247904619283230,73745088361560,5417340224340]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,844,10820943520,186,153,428012,8683581146,(if q=1 then 19502427514 else 34664173014),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 6112 29271 31448368041 231457006 q (652955409*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA6G:rankKerD 6112 2840=85289188588/\localMoment 6112 2840=435101342940042:=
 ubt.ubs' (by decide +kernel)
theorem uA6F:rankKerD 6112 2839=85265152632/\localMoment 6112 2839=434945296435938:=
 ubt.ubs' (by decide +kernel)
theorem uA6H:rankKerD 6113 2840=85319882321/\localMoment 6113 2840=435313604222998:=
 ubt.ubs' (by decide +kernel)
theorem uA6E:rankKerD 6111 2839=85234473964/\localMoment 6111 2839=434733179301230:=
 ubt.ubs' (by decide +kernel)
theorem uA7d:rankKerD 7369 2840=128355769645/\localMoment 7369 2840=760494070747430:=
 ubt.ubs' (by decide +kernel)
theorem uA7c:rankKerD 7367 2839=128242728032/\localMoment 7367 2839=759606863098078:=
 ubt.ubs' (by decide +kernel)
theorem uA7f:rankKerD 7589 2840=136816269935/\localMoment 7589 2840=830409231670510:=
 ubt.ubs' (by decide +kernel)
theorem uA7e:rankKerD 7586 2839=136659008189/\localMoment 7586 2839=829133179799080:=
 ubt.ubs' (by decide +kernel)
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
  ⟨6112,2840,1257,1477,1,17911,29271,31456569119,233821087,676489142,676608422,5936200000000000000,false,0,3,⟨true,844,10823739723,186,153,428012,8772088121,19593730692,0,0⟩,⟨true,844,10823739723,186,153,428012,8772088121,34802525897,0,0⟩,50879036,527882716020,3819733260,553524546715157900,7205239746455946180040,77426998535500334630,73840218077920,5424975658060,50849766,527451908038,3815700460,553072812302413216,7197667098904627154898,77327247904619283230,73745088361560,5417340224340,85289188588,435101342940042,85265152632,434945296435938,85234473964,434733179301230,85319882321,435313604222998,85234473964,434733179301230,128355769645,760494070747430,128242728032,759606863098078,136816269935,830409231670510,136659008189,829133179799080⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, uA6G, uA6F, uA6E, uA6H, uA6E, uA7d, uA7c, uA7f, uA7e⟩
private theorem _aw : _cfg.checkAW 21758979825 2840 21753736950 2839 23323909887 (-2514) 440 (-2512) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-10084512088294699710184) 34398786916933670 83007130584567534 41499983478220582 (-38751592769272392) 4366844632400 (-2728069364676340) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-10085032601548858109782) 34398785035492328 83007501505655746 41500356669530226 (-38749467215771130) 4739436048760 (-2728210545593360) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-10085562266384682683242) 34398643854575308 83007876628646146 41500731792520626 (-38749532869755130) 5114260611960 (-2727928034545720) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-20169024161684619012250) 68797573783017574 166014261046431754 82999966895095186 (-77503185481260098) 8733689259112 (-5456138725319880) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-20170065188192935811446) 68797570020134890 166015002888608178 83000713277714474 (-77498934374257574) 9478872091832 (-5456421087153920) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-20171124517864584958366) 68797287658300850 166015753134588978 83001463523695274 (-77499065682225574) 10228521218232 (-5455856065058640) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295232*1000000)
  (row:293649*1000000<=1000000*t+2409906*n₀+1204858*n₁-1123419*n₃-78860*tau+147*E):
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

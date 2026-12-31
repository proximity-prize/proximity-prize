import ProximityPrize.SubmissionBinaryLower.P8Pay74x1
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.FourTight69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQ4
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
private theorem uwF:affineMoments 1048575 2510 13719 2511 = ![3153816,5277385440,0,5533731799055280,10418633544671328420,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulX:affineMoments 1048575 2510 13719 13719 = ![31291500,233600625060,0,244947737477836380,2262004442123222481600,0,0,0]:=by
 apply udB 1048575 2510 13719 2511 5604 0 2510 0 2511 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulY:affineMoments 1048575 2510 13719 13720 = ![31294010,233635059750,0,244983844829754335,2262499798884184906245,0,0,0]:=by
 rw[show (13720:ℕ)=13719+1 by decide,momentsNext,ulX]
 decide+kernel
theorem ufc:affineMoments 1048575 2510 13719 16230 = ![34444060,279487712140,2637116440,293063784538514500,2963515497667451274100,41407005918785664220,39488840457600,3310240017240]:=by
 apply udB 1048575 2510 13719 13720 1255 1 2510 2 2508 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uvX:affineMoments 1048575 2509 13715 2510 = ![3151305,5271082830,0,5527123042925835,10402045566786421470,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulS:affineMoments 1048575 2509 13715 13716 = ![31272762,233406405544,0,244744083786419542,2259622223758989599419,0,0,0]:=by
 apply udB 1048575 2509 13715 2510 5603 0 2509 0 2510 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulT:affineMoments 1048575 2509 13715 16224 = ![34420302,279208883034,2633966390,292771411355711052,2959662137796996558264,41345116425173899195,39429817973260,3304968934410]:=by
 apply udB 1048575 2509 13715 13716 1254 1 2508 2 2508 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 2509 13715 16225 = ![34420302,279208883034,2633966390,292771411355711052,2959662137796996558264,41345116425173899195,39429817973260,3304968934410]:=by
 rw[show (16225:ℕ)=16224+1 by decide,momentsNext,ulT]
 decide+kernel
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,1262,11121340697,146,105,427821,12971924928,(if q=1 then 24091168473 else 41697471448),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 4593 23759 25370609621 409616656 q (457546917*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem uqL:rankKerD 4593 2510=41133755091/\localMoment 4593 2510=163832390029918:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqK:rankKerD 4593 2509=41121034484/\localMoment 4593 2509=163765151234692:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqM:rankKerD 4924 2510=47999897945/\localMoment 4924 2510=201480698365725:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uAHR:rankKerD 4592 2509=41101131012/\localMoment 4592 2509=163659292075833:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqJ:rankKerD 4922 2509=47941733187/\localMoment 4922 2509=201155176263573:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqQ:rankKerD 5712 2510=66559570143/\localMoment 5712 2510=313583537770277:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqP:rankKerD 5710 2509=66487091365/\localMoment 5710 2509=313129246744205:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqO:rankKerD 5447 2510=59970113268/\localMoment 5447 2510=272153336694772:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqN:rankKerD 5444 2509=59878407150/\localMoment 5444 2509=271596447913185:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.uAQ4
namespace ProximityPrize.SubmissionBinaryLower.uAQ4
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
private def _cfg:UgZCore.Cfg :=
 ⟨4593,2510,1121,854,327,13719,23759,25370609621,409616656,457441497,457546917,5936200000000000000,true,137837349517,2,
  ⟨true,1262,11121340697,146,105,427821,12971924928,24091168473,0,0⟩,⟨true,1262,11121340697,146,105,427821,12971924928,41697471448,0,0⟩,
  34444060,279487712140,2637116440,293063784538514500,2963515497667451274100,41407005918785664220,39488840457600,3310240017240,
  34420302,279208883034,2633966390,292771411355711052,2959662137796996558264,41345116425173899195,39429817973260,3304968934410,
  41133755091,163832390029918,41121034484,163765151234692,41101131012,163659292075833,47913639675,200994129069365,47855544409,200669195961917,66610642500,313911298574385,66538125812,313456647641593,59970113268,272153336694772,59878407150,271596447913185⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,uqL,uqK,uAHR,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),uqO,uqN⟩
private theorem _aw:_cfg.checkAW 17017323675 2510 17012080800 2509 18264952969 (-2242) (-534) (-1588)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-4562961358083173035076) 15744995127507852 36413713973682846 18204577796873172 (-17285812688077344) 311558011028410 (-1440917738122510)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-4563451112726393263258) 15744993853956678 36413972583214890 18204837879262144 (-17284766898717392) 310955636219086 (-1441015194878940)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-4563800968918528875223) 15744896397200248 36414233892462590 18205099188509844 (-17284704660029492) 311140720556886 (-1440820164814230)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-9125922706192006239610) 31489990220595402 72827427867761842 36409155553949438 (-34571625338366180) 623116021375352 (-2881835473094970)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-9126902215478446695974) 31489987673493054 72827945086825930 36409675718727382 (-34569533759646276) 621911271756704 (-2882030386607830)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-9127601927862717919904) 31489792759980194 72828467705321330 36410198337222782 (-34569409282270476) 622281440432304 (-2881640326478410)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (width:0<=1242171020-1*t-2238*n₀-2238*n₁-530*n₃-1576*E-2510*tau)
  (row:1<=-289859066315063+1000000000*t+2312719386*n₀+1156215107*n₁-1097861693*n₃+19751674*E-91522917*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.uAQ4
namespace ProximityPrize.SubmissionBinaryLower.Companion77x7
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
private theorem uwF:affineMoments 1048575 3158 9589 3159 = ![4991220,10508181840,0,11018611518787080,26100336035126895750,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulX:affineMoments 1048575 3158 9589 9589 = ![25300375,139948582840,0,146746547934282820,964534634223743492905,0,0,0]:=by
 apply udB 1048575 3158 9589 3159 3215 0 3158 0 3159 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulY:affineMoments 1048575 3158 9589 9590 = ![25303533,139978864902,0,146778300942459567,964839113819150319888,0,0,0]:=by
 rw[show (9590:ℕ)=9589+1 by decide,momentsNext,ulX]
 decide+kernel
theorem ufc:affineMoments 1048575 3158 9589 12748 = ![30290015,193045836900,5251596100,202422990607055120,1559916147100367681415,61500104087410603810,58651137520120,8293582517220]:=by
 apply udB 1048575 3158 9589 9590 1579 1 3158 2 3156 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uvX:affineMoments 1048575 3157 9585 3158 = ![4988061,10498205718,0,11008150811648991,26067301121984810688,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulS:affineMoments 1048575 3157 9585 9586 = ![25284471,139816783640,0,146608346623400255,963324591447667817940,0,0,0]:=by
 apply udB 1048575 3157 9585 3158 3214 0 3157 0 3158 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulT:affineMoments 1048575 3157 9585 12742 = ![30267795,192828553798,5246609618,202195153028589193,1557541082925995434795,61416952084591646125,58571837500032,8283084311502]:=by
 apply udB 1048575 3157 9585 9586 1578 1 3156 2 3156 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 3157 9585 12743 = ![30267795,192828553798,5246609618,202195153028589193,1557541082925995434795,61416952084591646125,58571837500032,8283084311502]:=by
 rw[show (12743:ℕ)=12742+1 by decide,momentsNext,ulT]
 decide+kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x7
namespace ProximityPrize.SubmissionBinaryLower.Companion77x7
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
private def _cfg:UgZCore.Cfg :=
 ⟨3127,3158,1219,89,28,9589,22221,23863612101,288178784,650276996,650409632,5939999900000000000,true,125606970467,2,
  ⟨true,888,10755376951,142,141,427785,9131601324,19884881123,0,0⟩,⟨true,888,10755376951,142,141,427785,9131601324,35205055675,0,0⟩,
  30290015,193045836900,5251596100,202422990607055120,1559916147100367681415,61500104087410603810,58651137520120,8293582517220,
  30267795,192828553798,5246609618,202195153028589193,1557541082925995434795,61416952084591646125,58571837500032,8283084311502,
  20545528228,68540422583002,20540637600,68514785911026,20525875033,68453050334903,20961523430,70285626846665,20926673302,70133786492939,43241567580,177008994041067,43186501424,176710560136627,21884935395,74196223112647,21833807282,73973020344454⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 13366185525 3158 13360942650 3157 14346893829 (-2438) (-2260) (-2382)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-5390160281207934251676) 19682257858518842 38390006641029360 19190614786264678 (-19172019118340202) 3405686642084 (-3242541473582556)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-5391433023369410244918) 19682256738610427 38390454505506718 19191063743171994 (-19171467604721442) 3802919079202 (-3242735598138422)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-5392021169187746277811) 19682062614054561 38390904316102010 19191513553767286 (-19171050635096602) 4242397683790 (-3242347164526856)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-10780320554127072157812) 39364515686769889 76780013223022012 38381229543017782 (-38344038207197302) 6811373278972 (-6485082942178630)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-10782866038450024144296) 39364513446953059 76780908951976728 38382127456832414 (-38342935179959782) 7605838153208 (-6485471191290362)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-10784042330086696210082) 39364125197841327 76781808573167312 38383027078022998 (-38342101240710102) 8484795362384 (-6484694324067230)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (width:0<=977508385+(-1)*t+(-2436)*n₀+(-2436)*n₁+(-2258)*n₃+(-2380)*E+(-3157)*tau)
  (row:0<=-273956102888341+1000000000*t+1950552863*n₀+975076301*n₁+(-974036704)*n₃+215508*E+(-164736147)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x7
namespace ProximityPrize.SubmissionBinaryLower.Companion77x68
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
private theorem uwF:affineMoments 1048575 2984 15625 2985 = ![4456605,8865672880,0,9296318507309560,20807484898985622670,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulX:affineMoments 1048575 2984 15625 15625 = ![42180685,359869378400,0,377349972748045640,3972023615473989420590,0,0,0]:=by
 apply udB 1048575 2984 15625 2985 6320 0 2984 0 2985 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulY:affineMoments 1048575 2984 15625 15626 = ![42183669,359916003400,0,377398862552970004,3972787518675932608090,0,0,0]:=by
 rw[show (15626:ℕ)=15625+1 by decide,momentsNext,ulX]
 decide+kernel
theorem ufc:affineMoments 1048575 2984 15625 18610 = ![46635797,433911112284,4430608884,454988274994243172,5264645837715482790364,79523749644656932274,75839839362760,6611575550260]:=by
 apply udB 1048575 2984 15625 15626 1492 1 2984 2 2982 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uvX:affineMoments 1048575 2983 15621 2984 = ![4453620,8856765640,0,9286978602580180,20779614623273152750,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulS:affineMoments 1048575 2983 15621 15622 = ![42159093,359611931382,0,377080020292209639,3968408950314393688084,0,0,0]:=by
 apply udB 1048575 2983 15621 2984 6319 0 2983 0 2984 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulT:affineMoments 1048575 2983 15621 18604 = ![46608237,433538166562,4426156756,454597213498213771,5258727979835423936418,79422954450039702362,75743713470096,6602718784620]:=by
 apply udB 1048575 2983 15621 15622 1491 1 2982 2 2982 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 2983 15621 18605 = ![46608237,433538166562,4426156756,454597213498213771,5258727979835423936418,79422954450039702362,75743713470096,6602718784620]:=by
 rw[show (18605:ℕ)=18604+1 by decide,momentsNext,ulT]
 decide+kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x68
namespace ProximityPrize.SubmissionBinaryLower.Companion77x68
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
private def _cfg:UgZCore.Cfg :=
 ⟨5312,2984,1060,953,293,15625,27561,29681475271,430234704,435785969,435911297,5939999900000000000,true,176700207010,2,
  ⟨true,1325,11108773577,171,104,427822,13624059439,24730735864,0,0⟩,⟨true,1325,11108773577,171,104,427822,13624059439,42650547197,0,0⟩,
  46635797,433911112284,4430608884,454988274994243172,5264645837715482790364,79523749644656932274,75839839362760,6611575550260,
  46608237,433538166562,4426156756,454597213498213771,5258727979835423936418,79422954450039702362,75743713470096,6602718784620,
  65001270212,301557200284918,64984447928,301452833484382,64957201860,301284487838802,73243697455,353680387222370,73166567678,353183761379770,97246748462,518093083504698,97153566909,517431755958516,93687447925,492593573956890,93563655603,491722900999632⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 19512932175 2984 19507689300 2983 20132308863 (-2120) (-214) (-1534)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-5872227748182016950160) 20310781999827143 47487986025920798 23741414645540718 (-22851559252344550) 290413646228244 (-1940100923935276)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-5872815086141151939040) 20310780275322374 47488331490463112 23741762126292064 (-22850041743080472) 289767130945652 (-1940264691735248)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-5873260647508985347756) 20310616507522402 47488680715383432 23742111351212384 (-22850006491130968) 290019824826676 (-1939936991406568)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-11744455482889988521548) 40621563953046049 94975971942869258 47482829236601234 (-45703118452250722) 580827291789620 (-3880201843418424)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-11745630158808258499308) 40621560504036511 94976662871953886 47483524198103926 (-45700083433722566) 579534261224436 (-3880529379018368)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-11746521281543925316740) 40621232968436567 94977361321794526 47484222647944566 (-45700012929823558) 580039648986484 (-3879873978361008)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (width:0<=616871599+(-1)*t+(-2118)*n₀+(-2118)*n₁+(-212)*n₃+(-1532)*E+(-2983)*tau)
  (row:0<=-289172032119878+1000000000*t+2338121353*n₀+1168950990*n₁+(-1125027497)*n₃+14279069*E+(-95513410)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x68
namespace ProximityPrize.SubmissionBinaryLower.Companion77x249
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
private theorem uwF:affineMoments 1048575 3386 18913 3387 = ![5737578,12951626072,0,13580744832634364,34491696688683125969,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulX:affineMoments 1048575 3386 18913 18913 = ![58316377,599178949404,0,628283971392722316,7995636438694826629134,0,0,0]:=by
 apply udB 1048575 3386 18913 3387 7763 0 3386 0 3387 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulY:affineMoments 1048575 3386 18913 18914 = ![58319763,599242988822,0,628351121519720861,7996906449046750110719,0,0,0]:=by
 rw[show (18914:ℕ)=18913+1 by decide,momentsNext,ulX]
 decide+kernel
theorem ufc:affineMoments 1048575 3386 18913 22300 = ![64052261,714134668590,6472945094,748823651692292078,10415265605144038922171,139862192943449384331,133383124126252,10960313563430]:=by
 apply udB 1048575 3386 18913 18914 1693 1 3386 2 3384 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uvX:affineMoments 1048575 3385 18909 3386 = ![5734191,12940157690,0,13568719379712905,34450978505091065795,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulS:affineMoments 1048575 3385 18909 18910 = ![58290693,598813767616,0,627901050969125905,7989476910739757206235,0,0,0]:=by
 apply udB 1048575 3385 18909 3386 7762 0 3385 0 3386 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulT:affineMoments 1048575 3385 18909 22294 = ![64019805,713612759020,6467212596,748276390451879125,10405362018651642615425,139707813632504772210,133235896383504,10947373405740]:=by
 apply udB 1048575 3385 18909 18910 1692 1 3384 2 3384 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 3385 18909 22295 = ![64019805,713612759020,6467212596,748276390451879125,10405362018651642615425,139707813632504772210,133235896383504,10947373405740]:=by
 rw[show (22295:ℕ)=22294+1 by decide,momentsNext,ulT]
 decide+kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x249
namespace ProximityPrize.SubmissionBinaryLower.Companion77x249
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
private def _cfg:UgZCore.Cfg :=
 ⟨6519,3386,1297,1396,471,18913,32457,35196648233,570276688,328801593,328943805,5939999900000000000,true,293768572658,2,
  ⟨true,1755,13651976540,165,83,427843,18052719181,31702598569,0,0⟩,⟨true,1755,13651976540,165,83,427843,18052719181,54379953255,0,0⟩,
  64052261,714134668590,6472945094,748823651692292078,10415265605144038922171,139862192943449384331,133383124126252,10960313563430,
  64019805,713612759020,6467212596,748276390451879125,10405362018651642615425,139707813632504772210,133235896383504,10947373405740,
  113028277336,630975695589439,113002115985,630784515641505,112963706641,630496804419518,131876484040,776579388425870,131762364086,775683726716158,168558908217,1083505362187606,168424168825,1082353473886910,173265588690,1124989361198995,173080438268,1123380213536302⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.BoundedCert77 _cfg 375059582 :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 23382173925 3386 23376931050 3385 24690632325 (-2594) 198 (-1652)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-6154813410383609627186) 21049099998711125 50510680009191566 25253148752340308 (-24244304219061446) 332784219240024 (-1884739588322044)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-6155591915300912612030) 21049097629978340 50511224900987148 25253696486427346 (-24241591621179086) 330944206960972 (-1884978875188096)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-6156371374461059233825) 21048858343112288 50511775094680192 25254246680120390 (-24241633617459434) 331294600168724 (-1884500089353566)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-12309626802050620029040) 42098199933402445 101021359864759298 50506297427875470 (-48488608364385736) 665568437466456 (-3769479170911590)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-12311183811885225998728) 42098195195936875 101022449648350462 50507392896049546 (-48483183168621016) 661888412908352 (-3769957744643694)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-12312742730205519242318) 42097716622204771 101023550035736550 50508493283435634 (-48483267161181712) 662589199323856 (-3769000172974634)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (width:0<=1306337137+(-1)*t+(-2592)*n₀+(-2592)*n₁+200*n₃+(-1650)*E+(-3385)*tau)
  (row:0<=-292488852611280+1000000000*t+2399704450*n₀+1199765389*n₁+(-1151716762)*n₃+15768989*E+(-89533873)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,942*(exceptionalCount f:ℤ)+3386*G_val f.WF f.k (Az z)<=375059582)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=UgZAFuCore.ugZBound77 _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x249

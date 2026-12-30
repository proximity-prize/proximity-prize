import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
import ProximityPrize.SubmissionBinaryLower.CrossFour73
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonflatRatioCost6407
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.B71EF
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
private lemma uAmE:affineMoments 1048575 2664 8133 2665 = ![3552445,6309142320,0,6615605753622840,0xb7759342ff54ef5e,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulX:affineMoments 1048575 2664 8133 8133 = ![18121931,84962513858,0,89089545411167526,0x1aea98257a24ef42ba,0,0,0]:=udB_m uAmE (by decide +kernel)
private lemma ulY:affineMoments 1048575 2664 8133 8134 = ![18124595,84984180170,0,89112264160725810,0x1aed28964268db9df6,0,0,0]:=udB_s ulX (by decide +kernel)
lemma ufc:affineMoments 1048575 2664 8133 10798 = ![21673043,116996503358,3152795604,0x1b3d86d7df77202,0x2b6c17f99323b25e38,0x1b241fa501e98b232,29841998146872,4200311499540]:=udB_t ulY (by decide +kernel)
private lemma uAa0:affineMoments 1048575 2663 8129 2664 = ![3549780,6302042760,0,6608161336045620,0xb72f1e3a564e5dbe,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulS:affineMoments 1048575 2663 8129 8130 = ![18108471,84868020108,0,88990461652466643,0x1ae063b6e9737836de,0,0,0]:=udB_m uAa0 (by decide +kernel)
private lemma ulT:affineMoments 1048575 2663 8129 10792 = ![21654255,116840945400,3149247156,0x1b34413850011b7,0x2b581b1659e16f8f5c,0x1b19010410111bb9a,29794239587904,4194009456780]:=udB_t ulS (by decide +kernel)
lemma ufa:affineMoments 1048575 2663 8129 10793 = ![21654255,116840945400,3149247156,0x1b34413850011b7,0x2b581b1659e16f8f5c,0x1b19010410111bb9a,29794239587904,4194009456780]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,849,10702477262,121,144,427941,8718876432,(if q=1 then 19419256542 else 34480162038),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 2679 18789 20234584563 221911200 q (680776475*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA4B:rankKerD 2679 2664=12771524700/\localMoment 2679 2664=36260591009890:=
 ubt.ubs' (by decide +kernel)
lemma uA4A:rankKerD 2679 2663=12767934720/\localMoment 2679 2663=36244618205330:=
 ubt.ubs' (by decide +kernel)
lemma uA4C:rankKerD 2680 2664=12782256640/\localMoment 2680 2664=36298855287550:=
 ubt.ubs' (by decide +kernel)
lemma uA39:rankKerD 2678 2663=12757210803/\localMoment 2678 2663=36206396831840:=
 ubt.ubs' (by decide +kernel)
lemma uA58:rankKerD 3854 2664=29057098725/\localMoment 3854 2664=0x5e66f64a32cc:=
 ubt.ubs' (by decide +kernel)
lemma uA4T:rankKerD 3852 2663=29015000538/\localMoment 3852 2663=0x5e3883938182:=
 ubt.ubs' (by decide +kernel)
lemma uA4E:rankKerD 2716 2664=13172155594/\localMoment 2716 2664=37695475347010:=
 ubt.ubs' (by decide +kernel)
lemma uA4D:rankKerD 2713 2663=13135717463/\localMoment 2713 2663=37561197163690:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B71EF
namespace ProximityPrize.SubmissionBinaryLower.B71EF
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
  ⟨2679,2664,1180,37,0,8133,18789,20234584563,221911200,680664587,680776475,0x52619e72dbac8000,true,83452990730,3,
   ⟨true,849,10702477262,121,144,427941,8718876432,19419256542,0,0⟩,⟨true,849,10702477262,121,144,427941,8718876432,34480162038,0,0⟩,
   21673043,116996503358,3152795604,0x1b3d86d7df77202,0x2b6c17f99323b25e38,0x1b241fa501e98b232,29841998146872,4200311499540,
   21654255,116840945400,3149247156,0x1b34413850011b7,0x2b581b1659e16f8f5c,0x1b19010410111bb9a,29794239587904,4194009456780,
   12771524700,36260591009890,12767934720,36244618205330,12757210803,36206396831840,12771524700,36260591009890,12746492213,36168203989762,29142119590,0x5ec33b7e07ea,29099942883,0x5e94a76dfb3a,13172155594,37695475347010,13135717463,37561197163690⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inr (by decide +kernel)),by decide +kernel,(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel))⟩
private lemma _aw : _cfg.checkAW 11321464275 2664 11316221400 2663 12861222999 (-2360) (-2286) (-2360) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0xdabce68d59782adcfa) 0x345d31e19b9791 0x67b4515b5c6a3a 0x33d6df94e33e68 (-0x33cccb222fe5b2) 26776503360 (-0x894ad130e340c) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0xdac85eead6cc019cd8) 0x345d31b1da2306 0x67b4992c650bb0 0x33d7279538ca20 (-0x33cc7bd96d9b34) 336812930660 (-0x894c834510810) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0xdace91882d7cb25bc4) 0x345d1690974f02 0x67b4e150ec26b0 0x33d76fb9bfe520 (-0x33cc35f7ff9074) 646663410020 (-0x89491e9f80268) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x1b579cd154ebe6b6780) 0x68ba63c1ecc433 0xcf68a2b42a74de 0x67adbf287f61d4 (-0x6799964318efb4) 53553006720 (-4830541763724024) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x1b590bdd0496618e73c) 0x68ba636269db1d 0xcf6932563bb7ca 0x67ae4f292a7944 (-0x6798f7b1945ab8) 673625861320 (-4830774808013568) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x1b59d230af6c77a6514) 0x68ba2d1fe43315 0xcf69c29f49edca 0x67aedf7238af44 (-0x67986beeb84538) 1293326820040 (-4830308456849328) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(h:0<=n₃)(f:0<=E)(i:0<=tau)(k:t+2*(n₀+n₁)<=531401)(e:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(g:tau<=t)(d:274041*1000000<=1000000*t+1978040*n₀+988800*n₁-987960*n₃-163660*tau):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[d,b,c,h,f,i,e,a,upper,g,k]};{apply UgZCore.aw2_of_check _aw;linarith only[d,b,c,h,f,i,e,a,upper,g,k]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[d,b,c,h,f,i,e,g,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[d,b,c,h,f,i,e,g,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[d,b,c,h,f,i,e,g,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[d,b,c,h,f,i,e,g,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[d,b,c,h,f,i,e,g,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[d,b,c,h,f,i,e,g,upper,a]}}
lemma cross_pass_tight76 (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(h:0<=n₃)(f:0<=E)(i:0<=tau)(k:t+2*(n₀+n₁)<=531401)(e:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(g:tau<=t)(d:273849079149<=1000000*t+1980449*n₀+989979*n₁-989228*n₃+11*E-163876*tau):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[d,b,c,h,f,i,e,a,upper,g,k]};{apply UgZCore.aw2_of_check _aw;linarith only[d,b,c,h,f,i,e,a,upper,g,k]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[d,b,c,h,f,i,e,g,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[d,b,c,h,f,i,e,g,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[d,b,c,h,f,i,e,g,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[d,b,c,h,f,i,e,g,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[d,b,c,h,f,i,e,g,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[d,b,c,h,f,i,e,g,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZ7VCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end ProximityPrize.SubmissionBinaryLower.B71EF
end
namespace ProximityPrize.SubmissionBinaryLower.B76Eighth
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
local notation "K76" => BinaryIRSProfile.Field
local notation "I76" => BinaryIRSProfile.Index
private lemma uAmE:affineMoments 1048575 2484 7267 2485 = ![3088855,5115143880,0,5363609436399060,0x8ab0ea629b6eb341,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulX:affineMoments 1048575 2484 7267 7267 = ![14969734,63040370640,0,0xead7e8c7b4a9dc,0x11e1d1e722a90acf17,0,0,0]:=
udB_m uAmE (by decide +kernel)
private lemma ulY:affineMoments 1048575 2484 7267 7268 = ![14972218,63058421868,0,0xeae91fd0322ad2,0x11e3ba9458abae9639,0,0,0]:=
udB_s ulX (by decide +kernel)
lemma ufc:affineMoments 1048575 2484 7267 9752 = ![18057346,88034075178,2556028134,92310307957061046,0x1d715f579394b07b00,0x13c8087bfb959be9b,21749882013288,3175225563510]:=
udB_t ulY (by decide +kernel)
private lemma uAa0:affineMoments 1048575 2483 7263 2484 = ![3086370,5108971140,0,5357136858639930,0x8a77cba2b95130f9,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulS:affineMoments 1048575 2483 7263 7264 = ![14957500,62962924390,0,0xea8e0d06f4c892,0x11da4f89a8554eb093,0,0,0]:=
udB_m uAa0 (by decide +kernel)
private lemma ulT:affineMoments 1048575 2483 7263 9746 = ![18040144,87905110768,2552943006,92175079131225952,0x1d626a08cbba798c70,0x13bf3efc52e499d6b,21712141644948,3170116592370]:=
udB_t ulS (by decide +kernel)
lemma ufa:affineMoments 1048575 2483 7263 9747 = ![18040144,87905110768,2552943006,92175079131225952,0x1d626a08cbba798c70,0x13bf3efc52e499d6b,21712141644948,3170116592370]:=
udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,838,11058694087,107,144,427941,8607580095,(if q=1 then 19664177030 else 35025647853),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
 uhe.allowance 2368 17203 18488990087 219072504 q (689584421*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA4B:rankKerD 2368 2484=9183229504/\localMoment 2368 2484=23585162956272:=
 ubt.ubs' (by decide +kernel)
lemma uA4A:rankKerD 2368 2483=9180424608/\localMoment 2368 2483=23573769468720:=
 ubt.ubs' (by decide +kernel)
lemma rankOne76:rankKerD 2367 2483=9171739968/\localMoment 2367 2483=23545910283792:=
 ubt.ubs' (by decide +kernel)
lemma uA4C:rankKerD 2390 2484=9375573260/\localMoment 2390 2484=24204225270120:=
 ubt.ubs' (by decide +kernel)
lemma uA39:rankKerD 2388 2483=9355137658/\localMoment 2388 2483=24135853435345:=
 ubt.ubs' (by decide +kernel)
lemma uA58:rankKerD 3475 2484=21839873770/\localMoment 3475 2484=71100156900135:=
 ubt.ubs' (by decide +kernel)
lemma uA4T:rankKerD 3473 2483=21804994773/\localMoment 3473 2483=70949725275795:=
 ubt.ubs' (by decide +kernel)
lemma uA4E:rankKerD 2403 2484=9490339314/\localMoment 2403 2484=24575379999507:=
 ubt.ubs' (by decide +kernel)
lemma uA4D:rankKerD 2400 2483=9460900400/\localMoment 2400 2483=24477609636200:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B76Eighth
namespace ProximityPrize.SubmissionBinaryLower.B76Eighth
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
local notation "K76" => BinaryIRSProfile.Field
local notation "I76" => BinaryIRSProfile.Index
private def _cfg:UgZCore.Cfg :=
  ⟨2368,2484,1111,35,21,7267,17203,18488990087,219072504,689480093,689584421,0x52619e72dbac8000,true,65922447096,3,
   ⟨true,838,11058694087,107,144,427941,8607580095,19664177030,0,0⟩,⟨true,838,11058694087,107,144,427941,8607580095,35025647853,0,0⟩,
   18057346,88034075178,2556028134,92310307957061046,0x1d715f579394b07b00,0x13c8087bfb959be9b,21749882013288,3175225563510,
   18040144,87905110768,2552943006,92175079131225952,0x1d626a08cbba798c70,0x13bf3efc52e499d6b,21712141644948,3170116592370,
   9183229504,23585162956272,9180424608,23573769468720,9171739968,23545910283792,9366779255,24175839967875,9346355788,24107526791887,21896647080,71340460743895,21861710463,71189656148707,9490339314,24575379999507,9460900400,24477609636200⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inr (by decide +kernel)),by decide +kernel,(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel))⟩
private lemma _aw : _cfg.checkAW 10224654825 2484 10219411950 2483 11653333503 (-2222) (-2152) (-2180) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0xb7a22a692c8df28684) 0x2c30819b0e31e0 0x5509209b7f247e 0x2a7d46b5ab03fe (-0x2a7edeb49af398) (-7315169727090) (-0x78e983e43f4b2) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0xb7abe2365d70ef4f74) 0x2c308173452d50 0x55095b67d06114 0x2a7d81a84a8454 (-0x2a7e9ddc6dd142) (-7085266888876) (-0x78eae3c744088) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0xb7b0e5962ec62140aa) 0x2c306b7514e17a 0x55099675fa85c4 0x2a7dbcb674a904 (-0x2a7e64aa88bf02) (-6836420464396) (-0x78e823945df74) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x16f4454cde13a677582) 0x58610335091e70 0xaa124134ec9266 0x54fa8d6a4d5a26 (-0x54fdbd682d2f2e) (-0xd4e642f7b5c) (-0xf1d307c58d61c) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x16f57c4684300610762) 0x586102e5771550 0xaa12b6cd8f0b92 0x54fb034f8c5ad2 (-0x54fd3bb7d2ea82) (-0xce355a1a7d0) (-0xf1d5c78b96dc8) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x16f61cb27e5aac4e9ce) 0x5860d6e9167da4 0xaa132ce9e354f2 0x54fb796be0a432 (-0x54fcc95408c602) (-0xc6f74d37490) (-0xf1d04725caba0) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(h:0<=n₃)(f:0<=E)(i:0<=tau)(k:t+2*(n₀+n₁)<=531401)(e:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(g:tau<=t)(d:272428343462<=1000000*t+1924341*n₀+961526*n₁-961668*n₃-592*E-171022*tau):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[d,b,c,h,f,i,e,a,upper,g,k]};{apply UgZCore.aw2_of_check _aw;linarith only[d,b,c,h,f,i,e,a,upper,g,k]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[d,b,c,h,f,i,e,g,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[d,b,c,h,f,i,e,g,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[d,b,c,h,f,i,e,g,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[d,b,c,h,f,i,e,g,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[d,b,c,h,f,i,e,g,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[d,b,c,h,f,i,e,g,upper,a]}}
lemma ugZ {u₀ u₁:I76->K76} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K76[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K76)(P:K76->K76[X])(Az:K76->Finset I76)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZ7VCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end ProximityPrize.SubmissionBinaryLower.B76Eighth
namespace ProximityPrize.SubmissionBinaryLower.B76Ha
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
local notation "K76" => BinaryIRSProfile.Field
local notation "I76" => BinaryIRSProfile.Index
private lemma uAmE:affineMoments 1048575 2324 7989 2325 = ![2703975,4189358600,0,0xf9b4729f130f4,0x6a4620585ba89989,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulX:affineMoments 1048575 2324 7989 7989 = ![15869943,72079674008,0,75580926782695268,0x1650bf8b07fc2509c9,0,0,0]:=
udB_m uAmE (by decide +kernel)
private lemma ulY:affineMoments 1048575 2324 7989 7990 = ![15872267,72098240444,0,75600395080624642,0x1652e81ac5b508367f,0,0,0]:=
udB_s ulX (by decide +kernel)
lemma ufc:affineMoments 1048575 2324 7989 10314 = ![18572755,95765766970,2093327894,0x164c13ee1750296,0x2229246862fe0b5c0a,0x116c3b0c530c822e7,19156566552116,2432970006950]:=
udB_t ulY (by decide +kernel)
private lemma uAa0:affineMoments 1048575 2323 7985 2324 = ![2701650,4183955300,0,0xf9620002cdcea,0x6a1758d1315daec1,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulS:affineMoments 1048575 2323 7985 7986 = ![15857307,71994790722,0,75491920312336101,0x1647dd912bc19b45d1,0,0,0]:=
udB_m uAa0 (by decide +kernel)
private lemma ulT:affineMoments 1048575 2323 7985 10308 = ![18555471,95630257668,2090627406,0x164400397e8ad3b,0x2218806e2d87b6c06e,0x1164494ce7846b227,19122445888560,2428786051650]:=
udB_t ulS (by decide +kernel)
lemma ufa:affineMoments 1048575 2323 7985 10309 = ![18555471,95630257668,2090627406,0x164400397e8ad3b,0x2218806e2d87b6c06e,0x1164494ce7846b227,19122445888560,2428786051650]:=
udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,743,10812000592,110,161,427924,7631515667,(if q=1 then 18441419107 else 33068164401),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
 uhe.allowance 2640 17285 18583300747 194168024 q (777785305*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA4B:rankKerD 2640 2324=11166593530/\localMoment 2640 2324=29734991242705:=
 ubt.ubs' (by decide +kernel)
lemma uA4A:rankKerD 2640 2323=11163057324/\localMoment 2640 2323=29720629334781:=
 ubt.ubs' (by decide +kernel)
lemma rankOne76:rankKerD 2639 2323=11153488570/\localMoment 2639 2323=29688251172335:=
 ubt.ubs' (by decide +kernel)
lemma uA4C:rankKerD 2641 2324=11176169889/\localMoment 2641 2324=29767407888115:=
 ubt.ubs' (by decide +kernel)
lemma uA39:rankKerD 2639 2323=11153488570/\localMoment 2639 2323=29688251172335:=
 ubt.ubs' (by decide +kernel)
lemma uA58:rankKerD 3757 2324=24761043147/\localMoment 3757 2324=83403731150563:=
 ubt.ubs' (by decide +kernel)
lemma uA4T:rankKerD 3755 2323=24723442024/\localMoment 3755 2323=83235158812511:=
 ubt.ubs' (by decide +kernel)
lemma uA4E:rankKerD 2862 2324=13406589847/\localMoment 2862 2324=37550596745403:=
 ubt.ubs' (by decide +kernel)
lemma uA4D:rankKerD 2859 2323=13370560680/\localMoment 2859 2323=37418792523615:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B76Ha
namespace ProximityPrize.SubmissionBinaryLower.B76Ha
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
local notation "K76" => BinaryIRSProfile.Field
local notation "I76" => BinaryIRSProfile.Index
private def _cfg:UgZCore.Cfg :=
  ⟨2640,2324,1117,222,1,7989,17285,18583300747,194168024,777687697,777785305,0x52619e72dbac8000,true,66812843414,3,
   ⟨true,743,10812000592,110,161,427924,7631515667,18441419107,0,0⟩,⟨true,743,10812000592,110,161,427924,7631515667,33068164401,0,0⟩,
   18572755,95765766970,2093327894,0x164c13ee1750296,0x2229246862fe0b5c0a,0x116c3b0c530c822e7,19156566552116,2432970006950,
   18555471,95630257668,2090627406,0x164400397e8ad3b,0x2218806e2d87b6c06e,0x1164494ce7846b227,19122445888560,2428786051650,
   11166593530,29734991242705,11163057324,29720629334781,11153488570,29688251172335,11176169889,29767407888115,11153488570,29688251172335,24761043147,83403731150563,24723442024,83235158812511,13406589847,37550596745403,13370560680,37418792523615⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inr (by decide +kernel)),by decide +kernel,uA4B,uA4A,uA39,uA4C,uA39,uA58,uA4T,uA4E,uA4D⟩
private lemma _aw : _cfg.checkAW 10813953975 2324 10808711100 2323 12481802367 (-2234) (-1790) (-2232) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0xd83feaaf7fb9aa426a) 0x3344401347057f 0x69b95abd6aea7e 0x34d9664ffbd806 (-0x349f495eea3ba2) 614189666924 (-0x7760a93385e92) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0xd847abdfb50935d084) 0x33443fea5b1014 0x69b98e6b70bef8 0x34d99a28363c74 (-0x349ef4c062086c) 836459285628 (-0x7761c95d4bed8) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0xd84c3c707f143dd6da) 0x33442de7beafce 0x69b9c26434e788 0x34d9ce20fa6504 (-0x349ecb1be4f23c) 1059476386620 (-0x775f88aa75d64) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x1b07fd55a552f28c150) 0x6688802572e8af 0xd372b5788df182 0x69b2cc9ed3d076 (-0x693e92bcb1d86c) 1228379333084 (-0xeec152647885c) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x1b08f57babfce3fdd84) 0x66887fd39afdd9 0xd3731cd4999a76 0x69b3344f489952 (-0x693de97fa17200) 1672918570492 (-0xeec392b8048e8) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x1b09878dc53e44fea30) 0x66885bce623d4d 0xd37384c621eb96 0x69b39c40d0ea72 (-0x693d9636a745a0) 2118952772476 (-0xeebf115258600) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(h:0<=n₃)(f:0<=E)(i:0<=tau)(k:t+2*(n₀+n₁)<=531401)(e:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(g:tau<=t)(d:276502993196<=1000000*t+2062239*n₀+1030870*n₁-1026443*n₃+42*E-145541*tau):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[d,b,c,h,f,i,e,a,upper,g,k]};{apply UgZCore.aw2_of_check _aw;linarith only[d,b,c,h,f,i,e,a,upper,g,k]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[d,b,c,h,f,i,e,g,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[d,b,c,h,f,i,e,g,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[d,b,c,h,f,i,e,g,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[d,b,c,h,f,i,e,g,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[d,b,c,h,f,i,e,g,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[d,b,c,h,f,i,e,g,upper,a]}}
lemma ugZ {u₀ u₁:I76->K76} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K76[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K76)(P:K76->K76[X])(Az:K76->Finset I76)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZ7VCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end ProximityPrize.SubmissionBinaryLower.B76Ha
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQh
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
lemma crossPassF76 (q:ℕ)(k:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(g:0<=n₃)(e:0<=E)(h:0<=tau)(l:t+2*(n₀+n₁)<=531401)(d:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(f:tau<=t)(i:¬274041000000<=1000000*t+1978040*n₀+988800*n₁-987960*n₃-163660*tau)(j:286427512232<=1000000*t+2282276*n₀+1140995*n₁-1098913*n₃-99221*tau+95*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check ugzAw;linarith only[b,c,g,e,h,d,a,upper,f,l]};{apply UgZCore.aw2_of_check ugzAw;linarith only[b,c,g,e,h,d,a,upper,f,l]};{rcases k with rfl | rfl;{rw[UgZCore.rawMargin_of_check ugzRm10];linarith only[i,j,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check ugzRm20];linarith only[i,j,b,c,g,e,h,d,f,upper,a]}};{rcases k with rfl | rfl;{rw[UgZCore.rawMargin_of_check ugzRm11];linarith only[i,j,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check ugzRm21];linarith only[i,j,b,c,g,e,h,d,f,upper,a]}};{rcases k with rfl | rfl;{rw[UgZCore.rawMargin_of_check ugzRm12];linarith only[i,j,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check ugzRm22];linarith only[i,j,b,c,g,e,h,d,f,upper,a]}}
end ProximityPrize.SubmissionBinaryLower.uAQh
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAC3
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
lemma crossPassF76 (q:ℕ)(k:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(h:0<=n₀)(i:0<=n₁)(e:0<=n₃)(c:0<=E)(f:0<=tau)(a:t+2*(n₀+n₁)<=531401)(b:E+3*n₃<=289412)(g:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(d:tau<=t)(l:16201532325+2796*tau<=affineWeight n₀ n₁ n₃ E)(m:16196289450+2795*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874))(j:283440892223<=1000000*t+2228049*n₀+1113873*n₁-1112974*n₃-110522*tau+92*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check ugzAw;unfold affineWeight at l;linarith only[l,e,c,b,a,d,f]};{apply UgZCore.aw2_of_check ugzAw;unfold affineWeight at m;linarith only[m,e,c,b,a,d,f]};{rcases k with rfl | rfl;{rw[UgZCore.rawMargin_of_check ugzRm10];linarith only[j,h,i,e,c,f,b,d,upper,g,a]};{rw[UgZCore.rawMargin_of_check ugzRm20];linarith only[j,h,i,e,c,f,b,d,upper,g,a]}};{rcases k with rfl | rfl;{rw[UgZCore.rawMargin_of_check ugzRm11];linarith only[j,h,i,e,c,f,b,d,upper,g,a]};{rw[UgZCore.rawMargin_of_check ugzRm21];linarith only[j,h,i,e,c,f,b,d,upper,g,a]}};{rcases k with rfl | rfl;{rw[UgZCore.rawMargin_of_check ugzRm12];linarith only[j,h,i,e,c,f,b,d,upper,g,a]};{rw[UgZCore.rawMargin_of_check ugzRm22];linarith only[j,h,i,e,c,f,b,d,upper,g,a]}}

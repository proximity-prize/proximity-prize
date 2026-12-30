import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQ0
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
private lemma sourcePrefix3195:affineMoments 1048575 3194 16661 3195 = ![5105610,10871545560,0,0x287fe6218211bc,0x17b02ede814fd7721,0,0,0]:=
 uel' (by decide +kernel)
private lemma sourcePrefix16661:affineMoments 1048575 3194 16661 16661 = ![48122747,437924176494,0,0x65f6492ee763952,0x1176bfec4af50202888,0,0,0]:=udB_m sourcePrefix3195 (by decide +kernel)
private lemma sourcePrefix16662:affineMoments 1048575 3194 16661 16662 = ![48125941,437977391728,0,0x65f9752eb1c6a7b,0x11778e5ad953c3d99e5,0,0,0]:=udB_s sourcePrefix16661 (by decide +kernel)
lemma ufc:affineMoments 1048575 3194 16661 19856 = ![53226759,528395341200,5433220774,0x7b06c82086510e4,0x172be38a27e3e85b645,0x5a390819c2911ccc3,99201102558884,8678211243270]:=udB_t sourcePrefix16662 (by decide +kernel)
private lemma cofactorPrefix3194:affineMoments 1048575 3193 16657 3194 = ![5102415,10861340730,0,0x28762ab88ba3a9,0x17a8981ac82641e13,0,0,0]:=
 uel' (by decide +kernel)
private lemma cofactorPrefix16658:affineMoments 1048575 3193 16657 16658 = ![48099699,437630886438,0,0x65e4cdefeeb1531,0x1172f07df8a1bbada7b,0,0,0]:=udB_m cofactorPrefix3194 (by decide +kernel)
private lemma cofactorPrefix19850:affineMoments 1048575 3193 16657 19850 = ![53197323,527970129362,5428119956,0x7aed6feaa4056f5,0x1725a4da74ec4df5c51,0x5a1da9129a2c85fd2,99083544009632,8667349902540]:=udB_t cofactorPrefix16658 (by decide +kernel)
lemma ufa:affineMoments 1048575 3193 16657 19851 = ![53197323,527970129362,5428119956,0x7aed6feaa4056f5,0x1725a4da74ec4df5c51,0x5a1da9129a2c85fd2,99083544009632,8667349902540]:=udB_s cofactorPrefix19850 (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1017,10772318438,187,131,427954,10449441734,(if q=1 then 21219663020 else 37215713783),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 5584 29437 31475404543 266060200 q (568344504*q)
   (0x526ec3943d57c000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma local_5584_3194:rankKerD 5584 3194=76564506485/\localMoment 5584 3194=375169102185190:=
 ubt.ubs' (by decide +kernel)
lemma local_5584_3193:rankKerD 5584 3193=76546055920/\localMoment 5584 3193=375047582104670:=
 ubt.ubs' (by decide +kernel)
lemma local_5583_3193:rankKerD 5583 3193=76515490133/\localMoment 5583 3193=374848459265785:=
 ubt.ubs' (by decide +kernel)
lemma local_5582_3193:rankKerD 5582 3193=76484930733/\localMoment 5582 3193=374649407744142:=
 ubt.ubs' (by decide +kernel)
lemma local_7048_3194:rankKerD 7048 3194=128175928409/\localMoment 7048 3194=749975493745062:=
 ubt.ubs' (by decide +kernel)
lemma local_7046_3193:rankKerD 7046 3193=128063832825/\localMoment 7046 3193=749102272962702:=
 ubt.ubs' (by decide +kernel)
lemma local_6716_3194:rankKerD 6716 3194=115271129079/\localMoment 6716 3194=649492666630150:=
 ubt.ubs' (by decide +kernel)
lemma local_6713_3193:rankKerD 6713 3193=115129000938/\localMoment 6713 3193=648421391426235:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQ0
namespace ProximityPrize.SubmissionBinaryLower.uAQ0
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
  ⟨5584,3194,1471,1132,0,16661,29437,31475404543,266060200,568210356,568344504,0x526ec3943d57c000,true,273642822072,3,
   ⟨true,1017,10772318438,187,131,427954,10449441734,21219663020,0,0⟩,⟨true,1017,10772318438,187,131,427954,10449441734,37215713783,0,0⟩,
   53226759,528395341200,5433220774,0x7b06c82086510e4,0x172be38a27e3e85b645,0x5a390819c2911ccc3,99201102558884,8678211243270,
   53197323,527970129362,5428119956,0x7aed6feaa4056f5,0x1725a4da74ec4df5c51,0x5a1da9129a2c85fd2,99083544009632,8667349902540,
   76564506485,375169102185190,76546055920,375047582104670,76515490133,374848459265785,76564506485,375169102185190,76484930733,374649407744142,128455598100,752199320529255,128343336728,751324142710135,115271129079,649492666630150,115129000938,648421391426235⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inr (by decide +kernel)),by decide +kernel,(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel))⟩
private lemma _aw : _cfg.checkAW 20819456625 3194 20814213750 3193 22661160063 (-2942) (-678) (-2942) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x1d6dcedcff954942082) 0x6b630fb73142be 0xf6c869733658c0 0x7b60efa7e5ac6a (-0x7603b0ad8a4696) 67806933568 (-0xa4bf0c2c1d09a) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x1d6ebc4006ca388e94a) 0x6b630f41df5f27 0xf6c8e9c429763e 0x7b61707faa28b6 (-0x7601bb93ddd9f4) 623444121372 (-0xa4c1f85c7b2fe) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x1d6f66f99e827c31eb9) 0x6b62e07ed97cc3 0xf6c96b0b4f4a0a 0x7b61f1c6cffc82 (-0x76019dc8e8a018) 1178688563944 (-0xa4bc1f47c229c) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x3adb9db920bbc777ec8) 0xd6c61f6b36cb71 0x1ed90d2df234cfa 0xf6c1df4c26bf84 (-0xec076157987f42) 135613867136 (-5796494392544290) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x3add787f2f25a611058) 0xd6c61e80930443 0x1ed91d3810987f6 0xf6c2e0fbafb81c (-0xec0377243fa5fe) 1246888242744 (-5796896073421034) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x3adecdf25e962d57b36) 0xd6c5c0fa873f7b 0x1ed92d60f552f8e 0xf6c3e389fb5fb4 (-0xec033b8e553246) 2357377127888 (-5796092334207014) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(h:0<=n₃)(f:0<=E)(i:0<=tau)(m:t+2*(n₀+n₁)<=531401)(e:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(g:tau<=t)(k:1000*t+1278*(2*n₀+n₁)<=317877000+1210*n₃)(l:1000000*t+2416768*n₀+1208279*n₁-1107703*n₃-74453*tau+33295*E<295979000000)(d:287460*1000000<=1000000*t+2297518*n₀+1148640*n₁-1098530*n₃-95867*tau):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[d,b,c,h,f,i,e,a,upper,g,m,k,l]};{apply UgZCore.aw2_of_check _aw;linarith only[d,b,c,h,f,i,e,a,upper,g,m,k,l]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[d,b,c,h,f,i,e,g,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[d,b,c,h,f,i,e,g,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[d,b,c,h,f,i,e,g,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[d,b,c,h,f,i,e,g,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[d,b,c,h,f,i,e,g,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[d,b,c,h,f,i,e,g,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x526ec3943d57c000*q+2097152*(42*q)):=UgZ7VCore.ugZ_zero _cert rfl rfl l f b c j n3 d h S P Az a g e
end ProximityPrize.SubmissionBinaryLower.uAQ0
namespace ProximityPrize.SubmissionBinaryLower.MuAb75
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
private lemma sourcePrefix3195:affineMoments 1048575 3194 16665 3195 = ![5105610,10871545560,0,0x287fe6218211bc,0x17b02ede814fd7721,0,0,0]:=
 uel' (by decide +kernel)
private lemma sourcePrefix16665:affineMoments 1048575 3194 16665 16665 = ![48135525,438137089920,0,0x6602f9fb1ae17f8,0x1179f9edae79fc0d42a,0,0,0]:=udB_m sourcePrefix3195 (by decide +kernel)
private lemma sourcePrefix16666:affineMoments 1048575 3194 16665 16666 = ![48138719,438190317930,0,0x6606262ccd41739,0x117ac8759d9ec464283,0,0,0]:=udB_s sourcePrefix16665 (by decide +kernel)
lemma ufc:affineMoments 1048575 3194 16665 19860 = ![53239537,528628670674,5433220774,0x7b14b072d65695a,0x172fc61461b0381fae7,0x5a3e177aec330522b,99222835441980,8678211243270]:=udB_t sourcePrefix16666 (by decide +kernel)
private lemma cofactorPrefix3194:affineMoments 1048575 3193 16661 3194 = ![5102415,10861340730,0,0x28762ab88ba3a9,0x17a8981ac82641e13,0,0,0]:=
 uel' (by decide +kernel)
private lemma cofactorPrefix16662:affineMoments 1048575 3193 16661 16662 = ![48112473,437843694892,0,0x65f17d22164bfc9,0x117629f10d8177f6523,0,0,0]:=udB_m cofactorPrefix3194 (by decide +kernel)
private lemma cofactorPrefix19854:affineMoments 1048575 3193 16661 19854 = ![53210097,528203328312,5428119956,0x7afb563f182df2d,0x1729869776cc98e95d9,0x5a22b73c6f99e3982,99105256489456,8667349902540]:=udB_t cofactorPrefix16662 (by decide +kernel)
lemma ufa:affineMoments 1048575 3193 16661 19855 = ![53210097,528203328312,5428119956,0x7afb563f182df2d,0x1729869776cc98e95d9,0x5a22b73c6f99e3982,99105256489456,8667349902540]:=udB_s cofactorPrefix19854 (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1017,11164909202,179,130,427955,10449416374,(if q=1 then 21612228424 else 38000856797),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 5494 29441 31226970343 266060200 q (568344816*q)
   (0x526ec3943d57c000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma local_5494_3194:rankKerD 5494 3194=73838455940/\localMoment 5494 3194=357526648647550:=
 ubt.ubs' (by decide +kernel)
lemma local_5494_3193:rankKerD 5494 3193=73820715025/\localMoment 5494 3193=357410651469710:=
 ubt.ubs' (by decide +kernel)
lemma local_5493_3193:rankKerD 5493 3193=73790724068/\localMoment 5493 3193=357217896022735:=
 ubt.ubs' (by decide +kernel)
lemma local_5492_3193:rankKerD 5492 3193=73760739498/\localMoment 5492 3193=357025210743342:=
 ubt.ubs' (by decide +kernel)
lemma local_7048_3194:rankKerD 7048 3194=128175928409/\localMoment 7048 3194=749975493745062:=
 ubt.ubs' (by decide +kernel)
lemma local_7046_3193:rankKerD 7046 3193=128063832825/\localMoment 7046 3193=749102272962702:=
 ubt.ubs' (by decide +kernel)
lemma local_6716_3194:rankKerD 6716 3194=115271129079/\localMoment 6716 3194=649492666630150:=
 ubt.ubs' (by decide +kernel)
lemma local_6713_3193:rankKerD 6713 3193=115129000938/\localMoment 6713 3193=648421391426235:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.MuAb75
namespace ProximityPrize.SubmissionBinaryLower.MuAb75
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
  ⟨5494,3194,1554,1222,0,16665,29441,31226970343,266060200,568210668,568344816,0x526ec3943d57c000,true,292543180909,3,
   ⟨true,1017,11164909202,179,130,427955,10449416374,21612228424,0,0⟩,⟨true,1017,11164909202,179,130,427955,10449416374,38000856797,0,0⟩,
   53239537,528628670674,5433220774,0x7b14b072d65695a,0x172fc61461b0381fae7,0x5a3e177aec330522b,99222835441980,8678211243270,
   53210097,528203328312,5428119956,0x7afb563f182df2d,0x1729869776cc98e95d9,0x5a22b73c6f99e3982,99105256489456,8667349902540,
   73838455940,357526648647550,73820715025,357410651469710,73790724068,357217896022735,73838455940,357526648647550,73760739498,357025210743342,128175928409,749975493745062,128063832825,749102272962702,115271129079,649492666630150,115129000938,648421391426235⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inr (by decide +kernel)),by decide +kernel,local_5494_3194,local_5494_3193,local_5493_3193,local_5494_3194,local_5492_3193,local_7048_3194,local_7046_3193,local_6716_3194,local_6713_3193⟩
private lemma _aw : _cfg.checkAW 20823650925 3194 20818408050 3193 22743488495 (-3108) (-664) (-3108) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x1d7cd9323b099788e7c) 0x6b69ad7c599b30 0xf2243894a9ac38 0x790ed7c8567c26 (-0x72ce388219b4ec) 72635507784 (-0xa4bf120662a42) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x1d7debc94e14d72c07a) 0x6b69ad0700815b 0xf224c037b7b3bc 0x790f5fefacd0ac (-0x72cc1848ac3ca6) 659629887378 (-0xa4c1fe36c0ca6) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x1d7e99c9205a391b5b1) 0x6b697e43fa9ef7 0xf22548ca3b8d64 0x790fe88230aa54 (-0x72cbfb1b342536) 1246203554106 (-0xa4bc252207c44) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x3af9b2639732a6bef34) 0xd6d35af5874a6f 0x1e44871222d09a2 0xf21daf8d19e9d8 (-0xe59c7100cf9d72) 145271015568 (-5796497534648178) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x3afbd791bd492605330) 0xd6d35a0ad516c5 0x1e44980684918aa 0xf21ebfdbc692e4 (-0xe598308df4ace6) 1319259774756 (-5796899215524922) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x3afd339161d3e9e3d9e) 0xd6d2fc84c951fd 0x1e44a918d50cbfa 0xf21fd100ce4634 (-0xe597f633047e06) 2492407108212 (-5796095476310902) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(h:0<=n₃)(f:0<=E)(i:0<=tau)(m:t+2*(n₀+n₁)<=531401)(e:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(g:tau<=t)(k:1000*t+1278*(2*n₀+n₁)<=317877000+1210*n₃)(l:1000000*t+2416768*n₀+1208279*n₁-1107703*n₃-74453*tau+33295*E<295979000000)(d:287931*1000000<=1000000*t+2254000*n₀+1127000*n₁-1068800*n₃-95867*tau):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[d,b,c,h,f,i,e,a,upper,g,m,k,l]};{apply UgZCore.aw2_of_check _aw;linarith only[d,b,c,h,f,i,e,a,upper,g,m,k,l]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[d,b,c,h,f,i,e,g,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[d,b,c,h,f,i,e,g,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[d,b,c,h,f,i,e,g,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[d,b,c,h,f,i,e,g,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[d,b,c,h,f,i,e,g,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[d,b,c,h,f,i,e,g,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x526ec3943d57c000*q+2097152*(42*q)):=UgZ7VCore.ugZ_zero _cert rfl rfl l f b c j n3 d h S P Az a g e

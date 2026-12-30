import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.TailCapture49
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u51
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
private lemma uAPf:affineMoments 1048575 2276 15267 2277 = ![2593503,3935208552,0,0xea8e6e6aa3964,0x61c3e5ddcab73c25,0,0,0]:=
 uel' (by decide +kernel)
private lemma uAPd:affineMoments 1048575 2276 15267 15267 = ![32165238,263323685352,0,0x3d4f4c3847e80f4,0x9959b74ea5b2aaf823,0,0,0]:=udB_m uAPf (by decide +kernel)
private lemma uAPe:affineMoments 1048575 2276 15267 15268 = ![32167514,263358433044,0,0x3d515e6d504cab2,0x99616f8bb0eb2ab61d,0,0,0]:=udB_s uAPd (by decide +kernel)
lemma ufc:affineMoments 1048575 2276 15267 17544 = ![34757602,304867614634,1966308094,0x46fb819ca017d36,0xbf3cb0043d58d32330,0x1d56973a4339e5707,32257775535048,2238149863950]:=udB_t uAPe (by decide +kernel)
private lemma uAEG:affineMoments 1048575 2275 15263 2276 = ![2591226,3930026100,0,0xea3f5a7e0d752,0x6197f50b944b541d,0,0,0]:=
 uel' (by decide +kernel)
private lemma uAEE:affineMoments 1048575 2275 15263 15264 = ![32145420,263105533630,0,0x3d424b7e118c73a,0x99315dc07ecad7276f,0,0,0]:=udB_m uAEG (by decide +kernel)
private lemma uAEF:affineMoments 1048575 2275 15263 17538 = ![34733232,304567026192,1963718006,0x46e997004fc2da0,0xbefedcecd9c5b6a810,0x1d4aa3db748096547,32206447763428,2234219837850]:=udB_t uAEE (by decide +kernel)
lemma ufa:affineMoments 1048575 2275 15263 17539 = ![34733232,304567026192,1963718006,0x46e997004fc2da0,0xbefedcecd9c5b6a810,0x1d4aa3db748096547,32206447763428,2234219837850]:=udB_s uAEF (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1688,10917471761,153,84,428001,17411364317,(if q=1 then 28326738926 else 47948894050),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 5187 24371 26099793351 443694536 q (341090039*q)
   (0x526f1e70055b1800*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma u0W:rankKerD 5187 2276=49785293922/\localMoment 5187 2276=0xc1a8a9a2cb03:=
 ubt.ubs' (by decide +kernel)
lemma u0V:rankKerD 5187 2275=49767600428/\localMoment 5187 2275=0xc1928a80b123:=
 ubt.ubs' (by decide +kernel)
lemma u0U:rankKerD 5186 2275=49746583341/\localMoment 5186 2275=0xc176097e60a3:=
 ubt.ubs' (by decide +kernel)
lemma u0Y:rankKerD 5626 2276=59455078877/\localMoment 5626 2276=0xf6d366f015fb:=
 ubt.ubs' (by decide +kernel)
lemma u0X:rankKerD 5624 2275=59387611800/\localMoment 5624 2275=0xf6743f2cb861:=
 ubt.ubs' (by decide +kernel)
lemma u0a:rankKerD 6160 2276=72400242530/\localMoment 6160 2276=355879899684925:=
 ubt.ubs' (by decide +kernel)
lemma u0Z:rankKerD 6158 2275=72322836111/\localMoment 6158 2275=355376819412543:=
 ubt.ubs' (by decide +kernel)
lemma u0c:rankKerD 6530 2276=82131181665/\localMoment 6530 2276=423720832574675:=
 ubt.ubs' (by decide +kernel)
lemma u0b:rankKerD 6527 2275=82019433978/\localMoment 6527 2275=422951308692627:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg:UgZCore.Cfg :=
  ⟨5187,2276,976,1343,439,15267,24371,26099793351,443694536,340994447,341090039,0x526f1e70055b1800,true,128438977000,2,
   ⟨true,1688,10917471761,153,84,428001,17411364317,28326738926,0,0⟩,⟨true,1688,10917471761,153,84,428001,17411364317,47948894050,0,0⟩,
   34757602,304867614634,1966308094,0x46fb819ca017d36,0xbf3cb0043d58d32330,0x1d56973a4339e5707,32257775535048,2238149863950,
   34733232,304567026192,1963718006,0x46e997004fc2da0,0xbefedcecd9c5b6a810,0x1d4aa3db748096547,32206447763428,2234219837850,
   49785293922,0xc1a8a9a2cb03,49767600428,0xc1928a80b123,49746583341,0xc176097e60a3,59455078877,0xf6d366f015fb,59387611800,0xf6743f2cb861,72476635610,356398458863747,72399171741,355894814362815,82131181665,423720832574675,82019433978,422951308692627⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inr (by decide +kernel)),by decide +kernel,(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel))⟩
private lemma _aw : _cfg.checkAW 18395151225 2276 18389908350 2275 19412511543 (-1952) 734 (-1074) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0xbdbeceb4d282ba0e10) 0x2a13a1c4b06180 0x65d51875fbeb72 0x32e9261f619388 (-0x2ec039a6de49e6) 388939911004296 (-883164118649834) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0xbdc238c1330e8effa0) 0x2a13a17816dc10 0x65d54357f7289c 0x32e9515e104468 (-0x2ebf16c0af7328) 387850668079776 (-883236776216056) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0xbdc5b0a72425b1b53e) 0x2a13908d5c6202 0x65d56ee5ffa99c 0x32e97cec18c568 (-0x2ebf27215f3cd8) 387953592996720 (-883091365250356) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x17b7d9d604f58459caa) 0x542743874ec650 0xcbaa30e6f53276 0x65d24c3c41e6a0 (-0x5d80734b6fb874) 777879820867192 (-0x6467756fc924c) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x17b847179106fef7fca) 0x542742ee1bbb70 0xcbaa86aaebacca 0x65d2a2b99f4860 (-0x5d7e2d7f120af8) 775701335018152 (-0x646992c718668) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x17b8b6144f29e34eb06) 0x54272118a6c754 0xcbaaddc6fcaeca 0x65d2f9d5b04a60 (-0x5d7e4e40719e58) 775907184852040 (-0x64655761b04e0) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(l:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(d:0<=n₀)(e:0<=n₁)(i:0<=n₃)(g:0<=E)(j:0<=tau)(b:t+2*(n₀+n₁)<=531401)(f:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(h:tau<=t)(c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295823*1000000)(k:295979*1000000<=1000000*t+2416768*n₀+1208279*n₁-1107703*n₃-74453*tau+33295*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[d,e,i,g,j,f,a,upper,h,b,c]};{apply UgZCore.aw2_of_check _aw;linarith only[d,e,i,g,j,f,a,upper,h,b,c]};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x526f1e70055b1800*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end

import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.EvenPayer47
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.uAYZ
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
private lemma uDcX:affineMoments 1048575 2936 18537 2937 = ![4314453,8444822672,0,8855025710881064,0x10ea16653d847385a,0,0,0]:=
 uel' (by decide +kernel)
private lemma uDb2:affineMoments 1048575 2936 18537 18537 = ![50123853,500277449672,0,0x747ad3c1e57abf0,0x16207c0c64e7950f72a,0,0,0]:=udB_m uDcX (by decide +kernel)
private lemma uDb3:affineMoments 1048575 2936 18537 18538 = ![50126789,500331874304,0,0x747e1235e577954,0x162166f1a27ab00552e,0,0,0]:=udB_s uDb2 (by decide +kernel)
lemma ufc:affineMoments 1048575 2936 18537 21474 = ![54436837,584447488924,4220254844,0x8813bf48b92d724,0x1bf8513dfeb213962a4,0x4cc93b13f367d1326,84427252678808,6196388635580]:=udB_t uDb3 (by decide +kernel)
private lemma uBfJ:affineMoments 1048575 2935 18533 2936 = ![4311516,8436199640,0,8845983819413180,0x10e4315fa4bd071ba,0,0,0]:=
 uel' (by decide +kernel)
private lemma uBei:affineMoments 1048575 2935 18533 18534 = ![50099445,499946727390,0,0x74671d576ee150f,0x161bcf48a33c9960dc0,0,0,0]:=udB_m uBfJ (by decide +kernel)
private lemma uBet:affineMoments 1048575 2935 18533 21468 = ![54406557,583986378882,4215944796,0x87f8434f9b4105b,0x1bf10af75ed009e8e3a,0x4cb0bcf42f03efb7e,84322057340208,6187952435940]:=udB_t uBei (by decide +kernel)
lemma ufa:affineMoments 1048575 2935 18533 21469 = ![54406557,583986378882,4215944796,0x87f8434f9b4105b,0x1bf10af75ed009e8e3a,0x4cb0bcf42f03efb7e,84322057340208,6187952435940]:=udB_s uBet (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,937,10736635883,193,141,427944,9629827814,(if q=1 then 20364366545 else 35914929514),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 6264 30281 32377767659 245147624 q (616334691*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA6P:rankKerD 6264 2936=92450652136/\localMoment 6264 2936=484285931504874:=
 ubt.ubs' (by decide +kernel)
lemma uA6O:rankKerD 6264 2935=92425490700/\localMoment 6264 2935=484117842708210:=
 ubt.ubs' (by decide +kernel)
lemma uA6N:rankKerD 6263 2935=92393023336/\localMoment 6263 2935=483887510662358:=
 ubt.ubs' (by decide +kernel)
lemma uA6Q:rankKerD 6265 2936=92483134965/\localMoment 6265 2936=484516415593470:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg:UgZCore.Cfg :=
  ⟨6264,2936,1373,1582,1,18537,30281,32377767659,245147624,616211379,616334691,0x52619e72dbac8000,true,275025270274,3,
   ⟨true,937,10736635883,193,141,427944,9629827814,20364366545,0,0⟩,⟨true,937,10736635883,193,141,427944,9629827814,35914929514,0,0⟩,
   54436837,584447488924,4220254844,0x8813bf48b92d724,0x1bf8513dfeb213962a4,0x4cc93b13f367d1326,84427252678808,6196388635580,
   54406557,583986378882,4215944796,0x87f8434f9b4105b,0x1bf10af75ed009e8e3a,0x4cb0bcf42f03efb7e,84322057340208,6187952435940,
   92450652136,484285931504874,92425490700,484117842708210,92393023336,483887510662358,92483134965,484516415593470,92393023336,483887510662358,142581225847,875108080944518,142459957470,874122232009710,151183091097,948675956974496,151015002566,947265872122318⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inr (by decide +kernel)),by decide +kernel,(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel))⟩
private lemma _aw : _cfg.checkAW 22516050975 2936 22510808100 2935 24258375871 (-2746) 418 (-2744) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x2152db453fe051fb628) 0x771b220e512cd1 80018940364596066 0x8e21237d4b1162 (-0x83c4daecb30342) 3843702980588 (-0x96f7377afdae4) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x215372313527425b8b8) 0x771b2196549520 80019373854022716 0x8e2188fa7b53a4 (-0x83c29c8026b090) 4278953961180 (-0x96f97c969b630) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x2153f88b71b1a3fc65c) 0x771afd449ab9d4 80019811763519612 0x8e21eeefebf7e4 (-0x83c2ac055965d0) 4716544514524 (-0x96f4f1c74a6f8) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x42a5b6899780f1d9c3c) 0xee364419642c05 0x238919abfbace12 80011765940190554 (-74179332944140072) 7687405955036 (-5311633016353192) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x42a6e461820ed29a15c) 0xee3643296afca3 0x23892649bb23fc6 80012637724213726 (-74174398679413188) 8557907916220 (-5311944996268096) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x42a7f115fb2395dbca4) 0xee35fa85f7460b 0x238933086938846 80013513543207518 (-74174531997817924) 9433089022908 (-5311320717494736) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(k:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(c:0<=n₀)(d:0<=n₁)(h:0<=n₃)(f:0<=E)(i:0<=tau)(b:t+2*(n₀+n₁)<=531401)(e:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(g:tau<=t)(j:294297*1000000<=1000000*t+2378381*n₀+1189100*n₁-1098466*n₃-78933*tau):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[c,d,h,f,i,e,a,upper,g,b]};{apply UgZCore.aw2_of_check _aw;linarith only[c,d,h,f,i,e,a,upper,g,b]};{rcases k with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[j,c,d,h,f,i,e,g,upper,a,b]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[j,c,d,h,f,i,e,g,upper,a,b]}};{rcases k with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[j,c,d,h,f,i,e,g,upper,a,b]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[j,c,d,h,f,i,e,g,upper,a,b]}};{rcases k with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[j,c,d,h,f,i,e,g,upper,a,b]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[j,c,d,h,f,i,e,g,upper,a,b]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZ7VCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end

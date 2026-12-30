import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.TailCapture49
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAY0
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
private lemma uAPf:affineMoments 1048575 1864 14759 1865 = ![1740045,2162295920,0,0x80e1f85acf958,0x2bff23abe004e4e6,0,0,0]:=
 uel' (by decide +kernel)
private lemma uAPd:affineMoments 1048575 1864 14759 14759 = ![25780908,201977931968,0,0x2f06cf60d964d48,0x71823835625ce9af12,0,0,0]:=udB_m uAPf (by decide +kernel)
private lemma uAPe:affineMoments 1048575 1864 14759 14760 = ![25782772,202005442744,0,0x2f087328b5806d4,0x718820cad88899e566,0,0,0]:=udB_s uAPd (by decide +kernel)
lemma ufc:affineMoments 1048575 1864 14759 16624 = ![27520020,228725764380,1080278404,0x35411a7d84349e4,0x88e98f421d4be87d38,0xf6ab069f33e74862,0xf6ab17697e0,1007089324740]:=udB_t uAPe (by decide +kernel)
private lemma uAEG:affineMoments 1048575 1863 14755 1864 = ![1738180,2158819560,0,0x80acecd7c8aa4,0x2be6ffeebf5ed646,0,0,0]:=
 uel' (by decide +kernel)
private lemma uAEE:affineMoments 1048575 1863 14755 14756 = ![25762422,201788261682,0,0x2efb813e1c28f8c,0x7160f12acead974534,0,0,0]:=udB_m uAEG (by decide +kernel)
private lemma uAEF:affineMoments 1048575 1863 14755 16618 = ![27497806,228472393758,1078541156,0x3532005d98b08b0,0x88b8949f53eea8d4ca,0xf6336548d97369aa,0xf633760ae88,1004930505180]:=udB_t uAEE (by decide +kernel)
lemma ufa:affineMoments 1048575 1863 14755 16619 = ![27497806,228472393758,1078541156,0x3532005d98b08b0,0x88b8949f53eea8d4ca,0xf6336548d97369aa,0xf633760ae88,1004930505180]:=udB_s uAEF (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1637,11102720688,137,84,428001,16837498200,(if q=1 then 27938121736 else 47458588280),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 5037 22215 23766809295 429054952 q (352722555*q)
   (0x526f1e70055b1800*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma u0W:rankKerD 5037 1864=39638506107/\localMoment 5037 1864=0x90f02760437a:=
 ubt.ubs' (by decide +kernel)
lemma u0V:rankKerD 5037 1863=39620782353/\localMoment 5037 1863=0x90dc107122aa:=
 ubt.ubs' (by decide +kernel)
lemma u0U:rankKerD 5036 1863=39603745770/\localMoment 5036 1863=0x90c60d4bd9aa:=
 ubt.ubs' (by decide +kernel)
lemma u0Y:rankKerD 5510 1864=48118717825/\localMoment 5510 1864=0xbd94abd1e2ac:=
 ubt.ubs' (by decide +kernel)
lemma u0X:rankKerD 5508 1863=48059291358/\localMoment 5508 1863=0xbd45c79b5292:=
 ubt.ubs' (by decide +kernel)
lemma u0a:rankKerD 5826 1864=54249009279/\localMoment 5826 1864=0xe005356bd558:=
 ubt.ubs' (by decide +kernel)
lemma u0Z:rankKerD 5824 1863=54184233880/\localMoment 5824 1863=0xdfab5f67c236:=
 ubt.ubs' (by decide +kernel)
lemma u0c:rankKerD 6119 1864=60265804420/\localMoment 6119 1864=285295062436730:=
 ubt.ubs' (by decide +kernel)
lemma u0b:rankKerD 6116 1863=60174829230/\localMoment 6116 1863=284722793514802:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg:UgZCore.Cfg :=
  ⟨5037,1864,791,1082,473,14759,22215,23766809295,429054952,352644267,352722555,0x526f1e70055b1800,true,87987112017,2,
   ⟨true,1637,11102720688,137,84,428001,16837498200,27938121736,0,0⟩,⟨true,1637,11102720688,137,84,428001,16837498200,47458588280,0,0⟩,
   27520020,228725764380,1080278404,0x35411a7d84349e4,0x88e98f421d4be87d38,0xf6ab069f33e74862,0xf6ab17697e0,1007089324740,
   27497806,228472393758,1078541156,0x3532005d98b08b0,0x88b8949f53eea8d4ca,0xf6336548d97369aa,0xf633760ae88,1004930505180,
   39638506107,0x90f02760437a,39620782353,0x90dc107122aa,39603745770,0x90c60d4bd9aa,48118717825,0xbd94abd1e2ac,48059291358,0xbd45c79b5292,54288994414,0xe0402b37a812,54224184525,0xdfe642c0914c,60265804420,285295062436730,60174829230,284722793514802⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inr (by decide +kernel)),by decide +kernel,(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel))⟩
private lemma _aw : _cfg.checkAW 17430462225 1864 17425219350 1863 18193567303 (-1582) 582 (-636) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x9e93f0684d361e79ce) 9696715058593220 0x555db9435365a2 0x2aadac9b3c36c0 (-0x25f3a4a69d4370) 467455654580084 (-612603828972828) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x9e95356fafb1faa5a4) 9696714041174398 0x555dd0642e2806 0x2aadc4073bd66a (-0x25f2ef092f30b6) 466388911650602 (-612643734995600) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x9e970d24a878633be0) 9696674135151626 0x555de8114308c6 0x2aaddbb450b72a (-0x25f2f7befcf076) 466429792570538 (-612563858671880) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x13d27e0c90f405958f6) 0x44e638cf78e63a 0xaabb72829713c6 0x555b593470a050 (-0x4be7494b6c4b3e) 934911307833876 (-0x45a51e31fd818) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x13d2a6ad7d43811b0a2) 0x44e638562fbdae 0xaabba0c44c988e 0x555b880c6fdfa4 (-0x4be5de109025ca) 932777821974912 (-0x45a64784b0300) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x13d2e1a41c5c4e2dd1a) 0x44e625c10492c6 0xaabbd01e765a0e 0x555bb76699a124 (-0x4be5ef7c2ba54a) 932859583814784 (-0x45a3f464b0ff0) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(l:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(d:0<=n₀)(e:0<=n₁)(i:0<=n₃)(g:0<=E)(j:0<=tau)(b:t+2*(n₀+n₁)<=531401)(f:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(h:tau<=t)(c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295823*1000000)(k:301986685084<=1000000*t+2475327*n₀+1237537*n₁-1099190*n₃-63112*tau+48622*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[d,e,i,g,j,f,a,upper,h,b,c]};{apply UgZCore.aw2_of_check _aw;linarith only[d,e,i,g,j,f,a,upper,h,b,c]};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x526f1e70055b1800*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end
end ProximityPrize.SubmissionBinaryLower.uAY0
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.HotPrice75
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
private lemma uAPf:affineMoments 1048575 1864 14763 1865 = ![1740045,2162295920,0,0x80e1f85acf958,0x2bff23abe004e4e6,0,0,0]:=
 uel' (by decide +kernel)
private lemma uAPd:affineMoments 1048575 1864 14763 14763 = ![25788366,202088015778,0,0x2f0d5f1f4bc85e6,0x7199dd65ad655cbbb6,0,0,0]:=udB_m uAPf (by decide +kernel)
private lemma uAPe:affineMoments 1048575 1864 14763 14764 = ![25790230,202115534010,0,0x2f0f030447e2252,0x719fc6cd0ec78443da,0,0,0]:=udB_s uAPd (by decide +kernel)
lemma ufc:affineMoments 1048575 1864 14763 16628 = ![27527478,228842804638,1080278404,0x354814618ff5ce2,0x890451b2821338c45c,0xf6bb1f8d93585252,0xf6bb3058df0,1007089324740]:=udB_t uAPe (by decide +kernel)
private lemma uAEG:affineMoments 1048575 1863 14759 1864 = ![1738180,2158819560,0,0x80acecd7c8aa4,0x2be6ffeebf5ed646,0,0,0]:=
 uel' (by decide +kernel)
private lemma uAEE:affineMoments 1048575 1863 14759 14760 = ![25769876,201898264088,0,0x2f020fbe92a2344,0x717890a67b67a0d756,0,0,0]:=udB_m uAEG (by decide +kernel)
private lemma uAEF:affineMoments 1048575 1863 14759 16622 = ![27505260,228589337700,1078541156,0x3538f8c9688b108,0x88d34f750d3f2e724c,0xf6437796b14e7c1a,0xf6438859c18,1004930505180]:=udB_t uAEE (by decide +kernel)
lemma ufa:affineMoments 1048575 1863 14759 16623 = ![27505260,228589337700,1078541156,0x3538f8c9688b108,0x88d34f750d3f2e724c,0xf6437796b14e7c1a,0xf6438859c18,1004930505180]:=udB_s uAEF (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1637,11051654272,137,84,428001,16837497783,(if q=1 then 27887054903 else 47356454614),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 5000 22219 23657536455 429054952 q (352722629*q)
   (0x526f1e70055b1800*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma u0W:rankKerD 5000 1864=39010332280/\localMoment 5000 1864=0x8dc71297a9b6:=
 ubt.ubs' (by decide +kernel)
lemma u0V:rankKerD 5000 1863=38992910964/\localMoment 5000 1863=0x8db36abfc12e:=
 ubt.ubs' (by decide +kernel)
lemma u0U:rankKerD 4999 1863=38976012280/\localMoment 4999 1863=0x8d9dba17efea:=
 ubt.ubs' (by decide +kernel)
lemma u0Y:rankKerD 5473 1864=47425282769/\localMoment 5473 1864=0xb9cbe47a4672:=
 ubt.ubs' (by decide +kernel)
lemma u0X:rankKerD 5471 1863=47366469540/\localMoment 5471 1863=0xb97e39cc04ba:=
 ubt.ubs' (by decide +kernel)
lemma u0a:rankKerD 5826 1864=54249009279/\localMoment 5826 1864=0xe005356bd558:=
 ubt.ubs' (by decide +kernel)
lemma u0Z:rankKerD 5824 1863=54184233880/\localMoment 5824 1863=0xdfab5f67c236:=
 ubt.ubs' (by decide +kernel)
lemma u0c:rankKerD 6082 1864=59488343807/\localMoment 6082 1864=0xfecddf240258:=
 ubt.ubs' (by decide +kernel)
lemma u0b:rankKerD 6079 1863=59398164820/\localMoment 6079 1863=0xfe4a72310efa:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg:UgZCore.Cfg :=
  ⟨5000,1864,826,1082,473,14763,22219,23657536455,429054952,352644341,352722629,0x526f1e70055b1800,false,0,2,⟨true,1637,11051654272,137,84,428001,16837497783,27887054903,0,0⟩,⟨true,1637,11051654272,137,84,428001,16837497783,47356454614,0,0⟩,27527478,228842804638,1080278404,0x354814618ff5ce2,0x890451b2821338c45c,0xf6bb1f8d93585252,0xf6bb3058df0,1007089324740,27505260,228589337700,1078541156,0x3538f8c9688b108,0x88d34f750d3f2e724c,0xf6437796b14e7c1a,0xf6438859c18,1004930505180,39010332280,0x8dc71297a9b6,38992910964,0x8db36abfc12e,38976012280,0x8d9dba17efea,47425282769,0xb9cbe47a4672,47366469540,0xb97e39cc04ba,54249009279,0xe005356bd558,54184233880,0xdfab5f67c236,59488343807,0xfecddf240258,59398164820,0xfe4a72310efa⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,u0W,u0V,u0U,u0Y,u0X,u0a,u0Z,u0c,u0b⟩
private lemma _aw : _cfg.checkAW 17434656525 1864 17429413650 1863 18231095103 (-1652) 512 (-706) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x9eb16da8a5d9472c0c) 9699345587374920 0x54acfd6d7581b8 0x2a5564529326c8 (-0x2564e35fe7ff38) 493661802777328 (-612603950580188) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x9eb306e395c52e33f0) 9699344569680300 0x54ad159c3e0390 0x2a557ccbe4d078 (-0x25642a00af9f70) 492604328537952 (-612643856602960) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x9eb4e6354157b62fac) 9699304663657528 0x54ad2e55836410 0x2a5595852a30f8 (-0x256431aa4cdf70) 492649708930208 (-612563980279240) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x13d62db49bf606513ca) 0x44eb01bef06424 0xa959fad6e3b69e 0x54aac8a322b5b6 (-0x4ac9c6be088b7c) 987323604154576 (-0x45a51f19f0198) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x13d660dbf9f38332392) 0x44eb01459ed0ec 0xa95a2b3474ba4e 0x54aaf995c60916 (-0x4ac853ff97cbec) 985208655675824 (-0x45a6486ca2c80) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x13d69cc62f65d431b0a) 0x44eaeeb073a604 0xa95a5ca6ff7b4e 0x54ab2b0850ca16 (-0x4ac86352d24bec) 985299416460336 (-0x45a3f54ca3970) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(l:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(d:0<=n₀)(e:0<=n₁)(i:0<=n₃)(g:0<=E)(j:0<=tau)(b:t+2*(n₀+n₁)<=531401)(f:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(h:tau<=t)(c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295823*1000000)(k:301839286233<=1000000*t+2457319*n₀+1228544*n₁-1085106*n₃-63156*tau+50796*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[d,e,i,g,j,f,a,upper,h,b,c]};{apply UgZCore.aw2_of_check _aw;linarith only[d,e,i,g,j,f,a,upper,h,b,c]};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x526f1e70055b1800*q+2097152*(42*q)):=UgZUtiCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end
end ProximityPrize.SubmissionBinaryLower.HotPrice75
namespace ProximityPrize.SubmissionBinaryLower.Tag76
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
private lemma uAPf:affineMoments 1048575 700 26701 701 = ![246051,114823800,0,0x6d811d3be44c,0xe0ad293b2228ef,0,0,0]:=
 uel' (by decide +kernel)
private lemma uAPd:affineMoments 1048575 700 26701 26701 = ![18459051,249642036800,0,0x3a1fcf745124c04,0xfca6efb15c8e677caf,0,0,0]:=udB_m uAPf (by decide +kernel)
private lemma uAPe:affineMoments 1048575 700 26701 26702 = ![18459751,249660727500,0,0x3a20eca6cb15dce,0xfcae32d5f81879e671,0,0,0]:=udB_s uAPd (by decide +kernel)
lemma ufc:affineMoments 1048575 700 26701 27402 = ![18704751,256259761550,57289050,0x3baa41d28ab8202,0x106c8ce966225288a36,0x168d3a29e3bca021,1549740383100,20065459050]:=udB_t uAPe (by decide +kernel)
private lemma uAEG:affineMoments 1048575 699 26697 700 = ![245350,114333100,0,0x6d0950871f7e,0xdf65957cd805a7,0,0,0]:=
 uel' (by decide +kernel)
private lemma uAEE:affineMoments 1048575 699 26697 26698 = ![18430951,249229794898,0,0x3a073d25fe551e9,0xfc34d64646f62dc3db,0,0,0]:=udB_m uAEG (by decide +kernel)
private lemma uAEF:affineMoments 1048575 699 26697 27396 = ![18675251,255808916048,57044050,0x3b8f62790d6c793,0x1064739a149655e672e,0x167394d5628905d9,1542856128800,19951125950]:=udB_t uAEE (by decide +kernel)
lemma ufa:affineMoments 1048575 699 26697 27397 = ![18675251,255808916048,57044050,0x3b8f62790d6c793,0x1064739a149655e672e,0x167394d5628905d9,1542856128800,19951125950]:=udB_s uAEF (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,3031,11405055567,175,58,428027,31231687654,(if q=1 then 42634646069 else 69654556369),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 9196 29501 31185845019 796310600 q (190120771*q)
   (0x526f1e70055b1800*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma u0W:rankKerD 9196 700=57046144156/\localMoment 9196 700=363185407144355:=
 ubt.ubs' (by decide +kernel)
lemma u0V:rankKerD 9196 699=56967761094/\localMoment 9196 699=362666895283695:=
 ubt.ubs' (by decide +kernel)
lemma u0U:rankKerD 9195 699=56955140540/\localMoment 9195 699=362548599488265:=
 ubt.ubs' (by decide +kernel)
lemma u0Y:rankKerD 10471 700=74299551256/\localMoment 10471 700=536156427623705:=
 ubt.ubs' (by decide +kernel)
lemma u0X:rankKerD 10469 699=74168176835/\localMoment 10469 699=535084270466845:=
 ubt.ubs' (by decide +kernel)
lemma u0a:rankKerD 9517 700=61175426203/\localMoment 9517 700=402559764104357:=
 ubt.ubs' (by decide +kernel)
lemma u0Z:rankKerD 9515 699=61065122780/\localMoment 9515 699=401731671901705:=
 ubt.ubs' (by decide +kernel)
lemma u0c:rankKerD 13296 700=120641229806/\localMoment 13296 700=0x3e65b101fe5af:=
 ubt.ubs' (by decide +kernel)
lemma u0b:rankKerD 13293 699=120418430279/\localMoment 13293 699=0x3e4417cba0a3d:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg:UgZCore.Cfg :=
  ⟨9196,700,321,4100,1275,26701,29501,31185845019,796310600,190091371,190120771,0x526f1e70055b1800,false,0,2,⟨true,3031,11405055567,175,58,428027,31231687654,42634646069,0,0⟩,⟨true,3031,11405055567,175,58,428027,31231687654,69654556369,0,0⟩,18704751,256259761550,57289050,0x3baa41d28ab8202,0x106c8ce966225288a36,0x168d3a29e3bca021,1549740383100,20065459050,18675251,255808916048,57044050,0x3b8f62790d6c793,0x1064739a149655e672e,0x167394d5628905d9,1542856128800,19951125950,57046144156,363185407144355,56967761094,362666895283695,56955140540,362548599488265,74299551256,536156427623705,74168176835,535084270466845,61175426203,402559764104357,61065122780,401731671901705,120641229806,0x3e65b101fe5af,120418430279,0x3e4417cba0a3d⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,u0W,u0V,u0U,u0Y,u0X,u0a,u0Z,u0c,u0b⟩
private lemma _aw : _cfg.checkAW 28732003575 700 28726760700 699 28505102303 (-642) 7558 1908 = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x555c284fd1e136513e) 0xc9c7a27797435 9595372655506946 4797492522783170 673842562316452 0x683315491783c (-46565787105950) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x555c509caf6de717c4) 0xc9c79fe49ded6 9595376710685856 4797497511883076 674817339129072 0x67e14300e1010 (-46567897735800) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x555c590c059b4daf66) 0xc9c79807c36fc 9595382530415856 4797503331613076 674748825859072 0x67e102921bdf0 (-46563667411100) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0xaab850981ccfa76528) 7099496346808887 0x442de1923aaaca 9594985020328030 0x4c9b664e953d0 0xd0662a88fb448 (-93131573966900) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0xaab8a131d7e908f234) 7099494964840313 0x442de375a4e806 9594994998527842 0x4cb7c4f5cdc68 0xcfc285f88e3f0 (-93135795226600) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0xaab8b2108443d62178) 7099490743580613 0x442de62b68f8a6 9595006637987842 0x4cb5c67f1ca88 0xcfc2051b03fb0 (-93127334577200) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(l:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(d:0<=n₀)(e:0<=n₁)(j:0<=n₃)(h:0<=E)(k:0<=tau)(b:t+2*(n₀+n₁)<=531401)(g:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(i:tau<=t)(c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295823*1000000)(f:443609317341<=1000000*t+2703115*n₀+1351504*n₁+190079*n₃-13118*tau+514859*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[d,e,j,h,k,g,a,upper,i,b,c,f]};{apply UgZCore.aw2_of_check _aw;linarith only[d,e,j,h,k,g,a,upper,i,b,c,f]};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x526f1e70055b1800*q+2097152*(42*q)):=UgZUtiCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end
end ProximityPrize.SubmissionBinaryLower.Tag76
namespace ProximityPrize.SubmissionBinaryLower.Direct76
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
private lemma uAPf:affineMoments 1048575 2018 13337 2019 = ![2039190,2743390280,0,0xa384c0f38c794,0x3c6e63bf01fe1f63,0,0,0]:=
 uel' (by decide +kernel)
private lemma uAPd:affineMoments 1048575 2018 13337 13337 = ![24884573,178138821092,0,0x2979e3bf4fbcf0c,0x5aa4c0fd97c5067f04,0,0,0]:=udB_m uAPf (by decide +kernel)
private lemma uAPe:affineMoments 1048575 2018 13337 13338 = ![24886591,178165735158,0,0x297b7e6c4621429,0x5aa9fa3166cc0d22d9,0,0,0]:=udB_s uAPd (by decide +kernel)
lemma ufc:affineMoments 1048575 2018 13337 15356 = ![26922753,206692703802,1370676050,0x301fd4f71046c12,0x71689a7de090ec7c4b,0x11e26422fef296fb1,19664061027540,1383354548690]:=udB_t uAPe (by decide +kernel)
private lemma uAEG:affineMoments 1048575 2017 13333 2018 = ![2037171,2739315938,0,0xa3469593608ad,0x3c4fc2a040594675,0,0,0]:=
 uel' (by decide +kernel)
private lemma uAEE:affineMoments 1048575 2017 13333 13334 = ![24867201,177971214032,0,0x296fe644f72df25,0x5a89a03c74c9cb34a5,0,0,0]:=udB_m uAEG (by decide +kernel)
private lemma uAEF:affineMoments 1048575 2017 13333 15350 = ![26901345,206461095872,1368639888,0x301206e99493cf5,0x713ee19ce6926cf7dd,0x11da27e9a2efdd128,19628690859456,1380615232752]:=udB_t uAEE (by decide +kernel)
lemma ufa:affineMoments 1048575 2017 13333 15351 = ![26901345,206461095872,1368639888,0x301206e99493cf5,0x713ee19ce6926cf7dd,0x11da27e9a2efdd128,19628690859456,1380615232752]:=udB_s uAEF (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1500,10733717384,136,90,427995,15411970408,(if q=1 then 26143590640 else 44582288157),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 4488 21409 22809326359 392683112 q (385354260*q)
   (0x526f1e70055b1800*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma u0W:rankKerD 4488 2018=32892811213/\localMoment 4488 2018=0x6f45a6cf9f58:=
 ubt.ubs' (by decide +kernel)
lemma u0V:rankKerD 4488 2017=32879686212/\localMoment 4488 2017=0x6f374ca9c858:=
 ubt.ubs' (by decide +kernel)
lemma u0U:rankKerD 4487 2017=32863612285/\localMoment 4487 2017=0x6f246157145f:=
 ubt.ubs' (by decide +kernel)
lemma u0Y:rankKerD 4876 2018=39436850835/\localMoment 4876 2018=0x8e84f32b1308:=
 ubt.ubs' (by decide +kernel)
lemma u0X:rankKerD 4874 2017=39385600219/\localMoment 4874 2017=0x8e45fabcd960:=
 ubt.ubs' (by decide +kernel)
lemma u0a:rankKerD 5388 2018=49002409363/\localMoment 5388 2018=0xc012891eeb08:=
 ubt.ubs' (by decide +kernel)
lemma u0Z:rankKerD 5386 2017=48942804443/\localMoment 5386 2017=0xbfc3687e5160:=
 ubt.ubs' (by decide +kernel)
lemma u0c:rankKerD 5658 2018=54472932958/\localMoment 5658 2018=0xde517c13be68:=
 ubt.ubs' (by decide +kernel)
lemma u0b:rankKerD 5655 2017=54387924501/\localMoment 5655 2017=0xdddade84c50f:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg:UgZCore.Cfg :=
  ⟨4488,2018,900,1170,388,13337,21409,22809326359,392683112,385269504,385354260,0x526f1e70055b1800,false,0,2,
   ⟨true,1500,10733717384,136,90,427995,15411970408,26143590640,0,0⟩,⟨true,1500,10733717384,136,90,427995,15411970408,44582288157,0,0⟩,
   26922753,206692703802,1370676050,0x301fd4f71046c12,0x71689a7de090ec7c4b,0x11e26422fef296fb1,19664061027540,1383354548690,
   26901345,206461095872,1368639888,0x301206e99493cf5,0x713ee19ce6926cf7dd,0x11da27e9a2efdd128,19628690859456,1380615232752,
   32892811213,0x6f45a6cf9f58,32879686212,0x6f374ca9c858,32863612285,0x6f246157145f,39436850835,0x8e84f32b1308,39385600219,0x8e45fabcd960,49002409363,0xc012891eeb08,48942804443,0xbfc3687e5160,54472932958,0xde517c13be68,54387924501,0xdddade84c50f⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,u0W,u0V,u0U,u0Y,u0X,u0a,u0Z,u0c,u0b⟩
private lemma _aw : _cfg.checkAW 16100869125 2018 16095626250 2017 17029373759 (-1800) 540 (-1024) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0xa5cc108ab6bf8f12dc) 0x24d20f0ecf21bc 0x57fe50922de304 0x2bfdd611687f2e (-0x28381012986768) 352483658088756 (-784442598871166) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0xa5cee848b71cc3b2e2) 0x24d20ed37b4cb7 0x57fe6fa22a76b2 0x2bfdf5684af462 (-0x2837454ba85c70) 351748602024464 (-784493238547022) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0xa5d15a3cd318b054e5) 0x24d203091f2ae7 0x57fe8f350e4502 0x2bfe14fb2ec2b2 (-0x28374ec4864d88) 351825748130320 (-784391883857316) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x14b98210e3592dedef4) 0x49a41e1c03c817 0xaffca12086d272 0x57fbac20e69454 (-0x50702023706f66) 704967315262608 (-0x592e48cc88f3a) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x14b9dd08a364d481f00) 0x49a41da55c1e0d 0xaffcdf407ff9ce 0x57fbeaceab7ebc (-0x506e8a95905976) 703497203134024 (-0x592fc2180d2da) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x14ba2b4726e45216306) 0x49a40610a3da6d 0xaffd1e6647966e 0x57fc29f4731b5c (-0x506e9d874c3ba6) 703651495345736 (-0x592ccef152986) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(l:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(d:0<=n₀)(e:0<=n₁)(j:0<=n₃)(h:0<=E)(k:0<=tau)(b:t+2*(n₀+n₁)<=531401)(g:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(i:tau<=t)(c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295823*1000000)(f:295136890720<=1000000*t+2389827*n₀+1194786*n₁-1092226*n₃-75685*tau+33948*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[d,e,j,h,k,g,a,upper,i,b,c,f]};{apply UgZCore.aw2_of_check _aw;linarith only[d,e,j,h,k,g,a,upper,i,b,c,f]};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x526f1e70055b1800*q+2097152*(42*q)):=UgZUtiCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end

import ProximityPrize.SubmissionBinaryLower.FourthCostLemmas52
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.uAYX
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
private lemma u8s:affineMoments 1048575 2800 14159 2801 = ![3924201,7325175200,0,7680991922752400,0xdfe063847333dc24,0,0,0]:=
 uel' (by decide +kernel)
private lemma uDbh:affineMoments 1048575 2800 14159 14159 = ![35732280,277041783920,0,0x4080f568deaa5c0,0x9650f6c0648beaf16c,0,0,0]:=udB_m u8s (by decide +kernel)
private lemma uDbi:affineMoments 1048575 2800 14159 14160 = ![35735080,277081429120,0,0x40835258c51eaa8,0x965921e3ed3d970d04,0,0,0]:=udB_s uDbh (by decide +kernel)
lemma ufc:affineMoments 1048575 2800 14159 16960 = ![39655080,336245335320,3660626200,0x4e49c2f1b3ab2e8,0xc9341c5f2ca84064d0,0x33cd3a1984dcdcc0c,56956597712000,5125791346200]:=udB_t uDbi (by decide +kernel)
private lemma u6V:affineMoments 1048575 2799 14155 2800 = ![3921400,7317332400,0,7672768162663800,0xdf8e95030e90b5a4,0,0,0]:=
 uel' (by decide +kernel)
private lemma uBeS:affineMoments 1048575 2799 14155 14156 = ![35712522,276826571994,0,0x4074218a3f71460,0x962acf047ab9ae2b2a,0,0,0]:=udB_m u6V (by decide +kernel)
private lemma uBec:affineMoments 1048575 2799 14155 16954 = ![39629722,335931244194,3656706200,0x4e370a4c9df4ef8,0xc8f503e1b9e470750e,0x33bb31e0b2b22775c,56879150274800,5118474013800]:=udB_t uBeS (by decide +kernel)
lemma ufa:affineMoments 1048575 2799 14155 16955 = ![39629722,335931244194,3656706200,0x4e370a4c9df4ef8,0xc8f503e1b9e470750e,0x33bb31e0b2b22775c,56879150274800,5118474013800]:=udB_s uBec (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,894,11221161302,156,142,427943,9185693193,(if q=1 then 20404757343 else 36217768834),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 4800 25359 27351684803 233818824 q (646153282*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA41:rankKerD 4800 2800=49372908600/\localMoment 4800 2800=0xbe220490d1f4:=
 ubt.ubs' (by decide +kernel)
lemma uA40:rankKerD 4800 2799=49359385200/\localMoment 4800 2799=0xbe0fff64c4a4:=
 ubt.ubs' (by decide +kernel)
lemma uA44:rankKerD 4801 2800=49395877601/\localMoment 4801 2800=0xbe40123472ac:=
 ubt.ubs' (by decide +kernel)
lemma uA4y:rankKerD 4799 2799=49336428600/\localMoment 4799 2799=0xbdf1f7b49edc:=
 ubt.ubs' (by decide +kernel)
lemma uA6B:rankKerD 6080 2800=83357984440/\localMoment 6080 2800=422201982071540:=
 ubt.ubs' (by decide +kernel)
lemma uA6A:rankKerD 6078 2799=83273876319/\localMoment 6078 2799=421634651734742:=
 ubt.ubs' (by decide +kernel)
lemma uA56:rankKerD 6000 2800=80965069200/\localMoment 6000 2800=405854754204900:=
 ubt.ubs' (by decide +kernel)
lemma uA54:rankKerD 5997 2799=80852935197/\localMoment 5997 2799=405102681206708:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg:UgZCore.Cfg :=
  ⟨4800,2800,1280,1200,1,14159,25359,27351684803,233818824,646035682,646153282,0x52619e72dbac8000,false,0,3,
   ⟨true,894,11221161302,156,142,427943,9185693193,20404757343,0,0⟩,⟨true,894,11221161302,156,142,427943,9185693193,36217768834,0,0⟩,
   39655080,336245335320,3660626200,0x4e49c2f1b3ab2e8,0xc9341c5f2ca84064d0,0x33cd3a1984dcdcc0c,56956597712000,5125791346200,
   39629722,335931244194,3656706200,0x4e370a4c9df4ef8,0xc8f503e1b9e470750e,0x33bb31e0b2b22775c,56879150274800,5118474013800,
   49372908600,0xbe220490d1f4,49359385200,0xbe0fff64c4a4,49336428600,0xbdf1f7b49edc,49395877601,0xbe40123472ac,49336428600,0xbdf1f7b49edc,83357984440,422201982071540,83273876319,421634651734742,80965069200,405854754204900,80852935197,405102681206708⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,uA41,uA40,uA4y,uA44,uA4y,uA6B,uA6A,uA56,uA54⟩
private lemma _aw : _cfg.checkAW 17782783425 2800 17777540550 2799 19544645119 (-2560) (-160) (-2558) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x18e59b31ea256bffb4c) 0x5af4c5d30470ea 0xd2bb6111d570e0 0x695a93ca8c8350 (-0x663d9da0295724) 2658472456618 (-0x8ff347cf450e8) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x18e633b99d02097f456) 0x5af4c57b9e7ba8 0xd2bbb6cbdae1f6 0x695ae9e9d36896 (-0x663c332842e350) 3027781616372 (-0x8ff53fd59eee0) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x18e6ab7c842a358651e) 0x5af4a5fb38ddb0 0xd2bc0d3f33e1f6 0x695b405d2c6896 (-0x663c2dc10d5350) 3398793936372 (-0x8ff14f3e99070) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x31cb36632ecc0e84d72) 0xb5e98ba3ac2e3a 0x1a576c21e31e49e 0xd2b527925c9dee (-0xcc7b3b3daaf354) 5316944909724 (-5064801422987600) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x31cc677294854983f86) 0xb5e98af4e043b6 0x1a5776d923cc6ca 0xd2b5d3d0ea687a (-0xcc78664dde0bac) 6055563229232 (-5065072019246400) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x31cd56f862d5a192116) 0xb5e94bf41507c6 0x1a5781a78eec6ca 0xd2b680b79c687a (-0xcc785b7f72ebac) 6797587869232 (-5064530536648800) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(g:0<=n₃)(e:0<=E)(h:0<=tau)(k:t+2*(n₀+n₁)<=531401)(d:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(f:tau<=t)(i:287071*1000000<=1000000*t+2316888*n₀+1158323*n₁-1124016*n₃-98910*tau+129*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{apply UgZCore.aw2_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[i,b,c,g,e,h,d,f,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end
end ProximityPrize.SubmissionBinaryLower.uAYX
namespace ProximityPrize.SubmissionBinaryLower.uAC1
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
private lemma uDcZ:affineMoments 1048575 3140 20857 3141 = ![4934511,10329576360,0,0x267b099ef6c284,0x162077843bfbd14ed,0,0,0]:=
 uel' (by decide +kernel)
private lemma uDb8:affineMoments 1048575 3140 20857 20857 = ![60571609,677891301142,0,0x9dd56d292687976,0x21b667bb4818ad0d41d,0,0,0]:=udB_m uDcZ (by decide +kernel)
private lemma uDb9:affineMoments 1048575 3140 20857 20858 = ![60574749,677956792122,0,0x9dd95479075f66c,0x21b7a5c3e2fe3baba63,0,0,0]:=udB_s uDb8 (by decide +kernel)
lemma ufc:affineMoments 1048575 3140 20857 23998 = ![65504549,785939952432,5162321710,0xb6fd9f0446f5700,0x2a214fd5bac50e908c2,0x694c548cd74c0d46b,0x694c5bd283fc,8106135048510]:=udB_t uDb9 (by decide +kernel)
private lemma uBfL:affineMoments 1048575 3139 20853 3140 = ![4931370,10319713620,0,0x2671a1ba988002,0x1619419f6ab955265,0,0,0]:=
 uel' (by decide +kernel)
private lemma uBeq:affineMoments 1048575 3139 20853 20854 = ![60544473,677482308188,0,0x9dbd0c6e35b7e19,0x21aff040a69b4b9a7ef,0,0,0]:=udB_m uBfL (by decide +kernel)
private lemma uBez:affineMoments 1048575 3139 20853 23992 = ![65471133,785375341078,5157391910,0xb6dbf7bd98a86d7,0x2a1761058d2a3518d80,0x692d2f3cf8954c8bb,0x692d36807948,8095815334890]:=udB_t uBeq (by decide +kernel)
lemma ufa:affineMoments 1048575 3139 20853 23993 = ![65471133,785375341078,5157391910,0xb6dbf7bd98a86d7,0x2a1761058d2a3518d80,0x692d2f3cf8954c8bb,0x692d36807948,8095815334890]:=udB_s uBez (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1002,11223957504,206,135,427950,10295903155,(if q=1 then 21517763507 else 37888692919),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 7200 33417 36127215043 262140824 q (576446580*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA7V:rankKerD 7200 3140=132480124410/\localMoment 7200 3140=785540294457045:=
 ubt.ubs' (by decide +kernel)
lemma uA7U:rankKerD 7200 3139=132445956980/\localMoment 7200 3139=785286284925265:=
 ubt.ubs' (by decide +kernel)
lemma uA7X:rankKerD 7201 3140=132520422521/\localMoment 7201 3140=785865951651615:=
 ubt.ubs' (by decide +kernel)
lemma uA7T:rankKerD 7199 3139=132405676410/\localMoment 7199 3139=784960821845835:=
 ubt.ubs' (by decide +kernel)
lemma uA8F:rankKerD 8640 3140=197017022730/\localMoment 8640 3140=0x4cfdd00ad0235:=
 ubt.ubs' (by decide +kernel)
lemma uA8E:rankKerD 8638 3139=196865927479/\localMoment 8638 3139=0x4ce9d76e2e417:=
 ubt.ubs' (by decide +kernel)
lemma uA8J:rankKerD 9000 3140=215186291310/\localMoment 9000 3140=0x56fde4269030d:=
 ubt.ubs' (by decide +kernel)
lemma uA8I:rankKerD 8997 3139=214973884607/\localMoment 8997 3139=0x56e08c2741ac7:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAC1
end

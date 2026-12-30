import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B71QA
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
private lemma uDcR:affineMoments 1048575 2760 11905 2761 = ![3812941,7015811440,0,7356600972792280,0xd35bd72f81b7fd06,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulX:affineMoments 1048575 2760 11905 11905 = ![29054953,192102866716,0,0x2cba35c4a8c752c,0x57f7dc784c3b52b72e,0,0,0]:=udB_m uDcR (by decide +kernel)
private lemma ulY:affineMoments 1048575 2760 11905 11906 = ![29057713,192135724516,0,0x2cbc2b234dcfda8,0x57fd8db2b1c66dc5aa,0,0,0]:=udB_s ulX (by decide +kernel)
lemma ufc:affineMoments 1048575 2760 11905 14666 = ![32866513,240985488456,3505999940,0x381bd6919b83778,0x7bb21a989a85bc6154,0x2a5ccb2a0087319da,46578085226440,4839155940740]:=udB_t ulY (by decide +kernel)
private lemma uBfD:affineMoments 1048575 2759 11901 2760 = ![3810180,7008191080,0,7348610457615460,0xd30d7d59f624b266,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulS:affineMoments 1048575 2759 11901 11902 = ![29037529,191937275210,0,0x2cb0570b97a7f17,0x57deb62f20fa5b5928,0,0,0]:=udB_m uBfD (by decide +kernel)
private lemma ulT:affineMoments 1048575 2759 11901 14660 = ![32843569,240735148390,3502191140,0x380ceaafd61ba0b,0x7b867764f60bae072e,0x2a4d57c2e5cd30ce2,46511724506800,4832147749660]:=udB_t ulS (by decide +kernel)
lemma ufa:affineMoments 1048575 2759 11901 14661 = ![32843569,240735148390,3502191140,0x380ceaafd61ba0b,0x7b867764f60bae072e,0x2a4d57c2e5cd30ce2,46511724506800,4832147749660]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,881,11106398843,142,142,427943,9055054051,(if q=1 then 20159355742 else 35792280035),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 4022 22945 24642379903 230486824 q (655485100*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA4Y:rankKerD 4022 2760=32845838393/\localMoment 4022 2760=0x6f1c2e2f0a3c:=
 ubt.ubs' (by decide +kernel)
lemma uA4X:rankKerD 4022 2759=32836951187/\localMoment 4022 2759=0x6f1143907ea8:=
 ubt.ubs' (by decide +kernel)
lemma uA4Z:rankKerD 4023 2760=32864239196/\localMoment 4023 2760=0x6f30fb0c137a:=
 ubt.ubs' (by decide +kernel)
lemma uA4W:rankKerD 4021 2759=32818561189/\localMoment 4021 2759=0x6efc7b46b3ba:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B71QA
namespace ProximityPrize.SubmissionBinaryLower.B71QA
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
  ⟨4022,2760,1214,25,1,11905,22945,24642379903,230486824,655369180,655485100,0x52619e72dbac8000,true,132572273861,3,
   ⟨true,881,11106398843,142,142,427943,9055054051,20159355742,0,0⟩,⟨true,881,11106398843,142,142,427943,9055054051,35792280035,0,0⟩,
   32866513,240985488456,3505999940,0x381bd6919b83778,0x7bb21a989a85bc6154,0x2a5ccb2a0087319da,46578085226440,4839155940740,
   32843569,240735148390,3502191140,0x380ceaafd61ba0b,0x7b867764f60bae072e,0x2a4d57c2e5cd30ce2,46511724506800,4832147749660,
   32845838393,0x6f1c2e2f0a3c,32836951187,0x6f1143907ea8,32818561189,0x6efc7b46b3ba,32864239196,0x6f30fb0c137a,32818561189,0x6efc7b46b3ba,59249475846,0xf27bbc96d3e2,59182524245,0xf21e3431cdfc,33307514768,0x71274b9c162a,33242927450,0x70dd188b4faa⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inr (by decide +kernel)),by decide +kernel,(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel))⟩
private lemma _aw : _cfg.checkAW 15377352375 2760 15372109500 2759 16970138095 (-2428) (-2378) (-2426) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x14a1007d1f99c823ff8) 0x4c78590855eaf2 0xab3eea35c27bc4 0x559c2f306bdc00 (-0x55757137c830d4) 1474905809756 (-0x8de35869e233c) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x14a1a05a3aa0807344c) 0x4c7858bfe740dd 0xab3f394ccc044c 0x559c7e98927754 (-0x55751af9c9b1b8) 1815389541718 (-0x8de53b2406270) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x14a20e8d026a85d3008) 0x4c783a944501a9 0xab3f88f78f89cc 0x559cce4355fcd4 (-0x5574ccf303df78) 2157275047318 (-0x8de1752958968) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x294200f9b803bcf962c) 0x98f0b20eb6aeb3 96402793251910382 0xab385e5ea6ab42 (-0xaaeae26d605262) 2949811617316 (-4992242569848920) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x294340b3ee112d97ed4) 0x98f0b17dd95a89 96403472629744638 0xab38fd2ef3e1ea (-0xaaea35f163542a) 3630779081240 (-4992501731993280) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x29441d197da5385764c) 0x98f0752694dc21 96404156964458238 0xab399c847aecea (-0xaae999e3d7afaa) 4314550092440 (-4991983125853360) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(g:0<=n₃)(e:0<=E)(h:0<=tau)(k:t+2*(n₀+n₁)<=531401)(d:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(f:tau<=t)(i:283415*1000000<=1000000*t+2231880*n₀+1115773*n₁-1113741*n₃-115585*tau):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{apply UgZCore.aw2_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[i,b,c,g,e,h,d,f,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZ7VCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e

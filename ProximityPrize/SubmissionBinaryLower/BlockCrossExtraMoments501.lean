import ProximityPrize.SubmissionBinaryLower.FourthCostLemmas52
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.fl9
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private lemma u8s:oN 1048575 2800 14159 2801 = ![3924201,7325175200,0,7680991922752400,16132003285760728100,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma nVG:oN 1048575 2800 14159 14159 = ![35732280,277041783920,0,290499040387966400,2772845672961814491500,0,0,0]:=by
 apply Iq 1048575 2800 14159 2801 5679 0 2800 0 2801 0 0 (by decide) _ _ u8s
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nVH:oN 1048575 2800 14159 14160 = ![35735080,277081429120,0,290540611349637800,2773434276208119844100,0,0,0]:=by
 rw[show (14160:ℕ)=14159+1 by decide,Xp,nVG]
 decide+kernel
lemma Vi:oN 1048575 2800 14159 16960 = ![39655080,336245335320,3660626200,352578396975969000,3711550539650346018000,59723256759002713100,56956597712000,5125791346200]:=by
 apply Iq 1048575 2800 14159 14160 1400 1 2800 2 2798 2 (-2) (by decide) _ _ nVH
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma u6V:oN 1048575 2799 14155 2800 = ![3921400,7317332400,0,7672768162663800,16108976757512648100,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma nSr:oN 1048575 2799 14155 14156 = ![35712522,276826571994,0,290273374586213472,2770096300251352541994,0,0,0]:=by
 apply Iq 1048575 2799 14155 2800 5678 0 2799 0 2800 0 0 (by decide) _ _ u6V
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nSz:oN 1048575 2799 14155 16954 = ![39629722,335931244194,3656706200,352249048928833272,3707004017894650574094,59642047323514763100,56879150274800,5118474013800]:=by
 apply Iq 1048575 2799 14155 14156 1399 1 2798 2 2798 2 (-2) (by decide) _ _ nSr
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2799 14155 16955 = ![39629722,335931244194,3656706200,352249048928833272,3707004017894650574094,59642047323514763100,56879150274800,5118474013800]:=by
 rw[show (16955:ℕ)=16954+1 by decide,Xp,nSz]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,758,11156634918,157,164,427682,7789462375,(if q=1 then 18944000141 else 33994369872),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 4800 25359 27368735887 243170112 q (761981109*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma uA41:rankKerD 4800 2800=49372908600/\tH 4800 2800=209053314765300:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma k26:rankKerD 4800 2799=49359385200/\tH 4800 2799=208975918580900:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma k3g:rankKerD 4799 2799=49336428600/\tH 4799 2799=208846940577500:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
private def tT:sN.qZ:=
 ⟨4800,2800,1257,1184,4,14159,25359,27371399887,243197111,761863509,761981109,5936200000000000000,true,170779948963,3,
  ⟨true,756,10813329965,162,165,427681,7770748014,18581980827,0,0⟩,⟨true,756,10813329965,162,165,427681,7770748014,33279688429,0,0⟩,
  39655080,336245335320,3660626200,352578396975969000,3711550539650346018000,59723256759002713100,56956597712000,5125791346200,
  39629722,335931244194,3656706200,352249048928833272,3707004017894650574094,59642047323514763100,56879150274800,5118474013800,
  49372908600,209053314765300,49359385200,208975918580900,49336428600,208846940577500,49464818210,209569948879720,49405315197,209234035850098,82666349853,417457761267612,82582714060,416895250442860,80490787720,402637110981140,80379069429,401889406876180⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,uA41,k26,k3g,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 17782783425 2800 17777540550 2799 19445881727 (-2514) (-146) (-2506)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-8709146084402711392094) 30192102973851416 69950178756666214 34970845234907014 (-33923089007446224) 10669951698500 (-2986445795293800)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-8709822382592230264168) 30192101507551702 69950540273861658 34971208450890858 (-33921550749160974) 11025707685734 (-2986581093423200)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-8710347415074587000368) 30191966209422302 69950904904421658 34971573081450858 (-33921529573320974) 11389177925734 (-2986310352124400)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-17418292157374493594262) 60384205908073110 139900357421517226 69941690423912026 (-67846177970365612) 21339903383048 (-5972891586667600)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-17419644753753531338410) 60384202975473682 139901080455908114 69942416855879714 (-67843101453795112) 22051415357516 (-5973162182926400)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-17420694818718244810810) 60383932379214882 139901809717028114 69943146116999714 (-67843059102115112) 22778355837516 (-5972620700328800)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:288503*1000000<=1000000*t+2316888*n₀+1158323*n₁-1124016*n₃-98910*tau+129*E):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[f,d,e,k,h,l,g,j,c,a,b]
 ·apply sN.agm Xj;linarith only[f,d,e,k,h,l,g,j,c,a,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI acz];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI acC];linarith only[f,d,e,k,h,l,g,j,c,a,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI acA];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI acD];linarith only[f,d,e,k,h,l,g,j,c,a,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI acB];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI acE];linarith only[f,d,e,k,h,l,g,j,c,a,b]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5936200000000000000*q+2097152*(42*q)):=aCF.Tr adI rfl rfl n f b g m n3 d l S P Az a j h
end
end ProximityPrize.SubmissionBinaryLower.fl9
namespace ProximityPrize.SubmissionBinaryLower.ecb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma nV9:oN 1048575 3140 20857 3141 = ![4934511,10329576360,0,10831330366898820,25510490846638445805,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma nVv:oN 1048575 3140 20857 20857 = ![60571609,677891301142,0,710819778593847670,9950179750211925103645,0,0,0]:=by
 apply Iq 1048575 3140 20857 3141 8858 0 3140 0 3141 0 0 (by decide) _ _ nV9
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nVw:oN 1048575 3140 20857 20858 = ![60574749,677956792122,0,710888450793272940,9951612046275337960035,0,0,0]:=by
 rw[show (20858:ℕ)=20857+1 by decide,Xp,nVv]
 decide+kernel
lemma Vi:oN 1048575 3140 20857 23998 = ![65504549,785939952432,5162321710,824116882795616000,12434617971525754095810,121400518977546933355,115776678953980,8106135048510]:=by
 apply Iq 1048575 3140 20857 20858 1570 1 3140 2 3138 2 (-2) (by decide) _ _ nVw
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nS7:oN 1048575 3139 20853 3140 = ![4931370,10319713620,0,10820988549234690,25478017539173077605,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma nSW:oN 1048575 3139 20853 20854 = ![60544473,677482308188,0,710390918877511193,9942724135484437145583,0,0,0]:=by
 apply Iq 1048575 3139 20853 3140 8857 0 3139 0 3140 0 0 (by decide) _ _ nS7
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nS0:oN 1048575 3139 20853 23992 = ![65471133,785375341078,5157391910,823524845530285783,12423166158964337511808,121260250989591840955,115642908834120,8095815334890]:=by
 apply Iq 1048575 3139 20853 20854 1569 1 3138 2 3138 2 (-2) (by decide) _ _ nSW
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 3139 20853 23993 = ![65471133,785375341078,5157391910,823524845530285783,12423166158964337511808,121260250989591840955,115642908834120,8095815334890]:=by
 rw[show (23993:ℕ)=23992+1 by decide,Xp,nS0]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,845,10912550217,212,156,427690,8686184813,(if q=1 then 19596637878 else 34851300872),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 7200 33417 36147926919 271225056 q (683284772*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma k3B:rankKerD 7200 3140=132480124410/\tH 7200 3140=785540294457045:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma k3A:rankKerD 7200 3139=132445956980/\tH 7200 3139=785286284925265:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma k3z:rankKerD 7199 3139=132405676410/\tH 7199 3139=784960821845835:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)

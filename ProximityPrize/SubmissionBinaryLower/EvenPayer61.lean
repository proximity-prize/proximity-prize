import ProximityPrize.SubmissionBinaryLower.EvenPayer47
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.hCM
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
private lemma mGD:oN 1048575 2936 18537 2937 = ![4314453,8444822672,0,8855025710881064,19500980371787823194,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma mFZ:oN 1048575 2936 18537 18537 = ![50123853,500277449672,0,524578355330657264,6530706066487320311594,0,0,0]:=by
 apply Iq 1048575 2936 18537 2937 7800 0 2936 0 2937 0 0 (by decide) _ _ mGD
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma mF0:oN 1048575 2936 18537 18538 = ![50126789,500331874304,0,524635423634848084,6531763941642105541934,0,0,0]:=by
 rw[show (18538:ℕ)=18537+1 by decide,Xp,mFZ]
 decide+kernel
lemma Vi:oN 1048575 2936 18537 21474 = ![54436837,584447488924,4220254844,612836945798813476,8255283855180739207844,88528297185207194406,84427252678808,6196388635580]:=by
 apply Iq 1048575 2936 18537 18538 1468 1 2936 2 2934 2 (-2) (by decide) _ _ mF0
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma lqr:oN 1048575 2935 18533 2936 = ![4311516,8436199640,0,8845983819413180,19474433378438115770,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma lqe:oN 1048575 2935 18533 18534 = ![50099445,499946727390,0,524231568272528655,6525316317547949592000,0,0,0]:=by
 apply Iq 1048575 2935 18533 2936 7799 0 2935 0 2936 0 0 (by decide) _ _ lqr
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma lql:oN 1048575 2935 18533 21468 = ![54406557,583986378882,4215944796,612353437408170075,8246896910234478874170,88417991995686845310,84322057340208,6187952435940]:=by
 apply Iq 1048575 2935 18533 18534 1467 1 2934 2 2934 2 (-2) (by decide) _ _ lqe
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2935 18533 21469 = ![54406557,583986378882,4215944796,612353437408170075,8246896910234478874170,88417991995686845310,84322057340208,6187952435940]:=by
 rw[show (21469:ℕ)=21468+1 by decide,Xp,lql]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,787,10777701035,192,163,427683,8087589382,(if q=1 then 18863193265 else 33683702086),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 6243 30281 32333101045 252496000 q (733873949*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
end
section
private def tT:sN.qZ:=
 ⟨6243,2936,1401,1558,0,18537,30281,32336606545,252496000,733750637,733873949,5936200000000000000,true,281061093361,3,
  ⟨true,785,10949929643,189,163,427683,8067245869,19015078360,0,0⟩,⟨true,785,10949929643,189,163,427683,8067245869,33997644039,0,0⟩,
  54436837,584447488924,4220254844,612836945798813476,8255283855180739207844,88528297185207194406,84427252678808,6196388635580,
  54406557,583986378882,4215944796,612353437408170075,8246896910234478874170,88417991995686845310,84322057340208,6187952435940,
  91769869390,479462743829582,91744908966,479296297559118,91712564893,479067507390512,91769869390,479462743829582,91680226691,478838790515470,142865174386,877508058003214,142743737393,876520135924312,149309343477,932499586213886,149142619571,931107409352428⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 22516050975 2936 22510808100 2935 24310812509 (-2802) 314 (-2802)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-11778083352973026508318) 39920261651721699 94920467843706646 47455957348947440 (-43885142165271020) 62407533792 (-3162416354196004)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-11778807065223917822832) 39920259638679090 94920910290370130 47456402189072326 (-43882674508422662) 509640685626 (-3162572344153456)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-11779420497194833863636) 39920103648721638 94921357130286482 47456849028988678 (-43882724582560326) 956480601978 (-3162260204766776)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-23556166689895064214680) 79840523249036841 189840935558048742 94911914633218476 (-87770284270732106) 124815067584 (-6324832704081960)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-23557614114396846843708) 79840519222951623 189841820451375710 94912804313468248 (-87765348957035390) 1019281371252 (-6325144683996864)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-23558840978338678925316) 79840207243036719 189842714131208414 94913697993300952 (-87765449105310718) 1912961203956 (-6324520405223504)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:295279*1000000<=1000000*t+2378381*n₀+1189100*n₁-1098466*n₃-78933*tau):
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

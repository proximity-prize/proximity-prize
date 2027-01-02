import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ecJ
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma nV1:oN 1048575 2640 19155 2641 = ![3488761,6140219360,0,6438477445302320,12749794961059919180,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulX:oN 1048575 2640 19155 19155 = ![47093978,481328075746,0,504708526407265070,6481757077992956463440,0,0,0]:=by
 apply Iq 1048575 2640 19155 2641 8257 0 2640 0 2641 0 0 (by decide) _ _ nV1
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulY:oN 1048575 2640 19155 19156 = ![47096618,481378644946,0,504761552002671590,6482772783272968354040,0,0,0]:=by
 rw[show (19156:ℕ)=19155+1 by decide,Xp,ulX]
 decide+kernel
lemma Vi:oN 1048575 2640 19155 21796 = ![50581418,551198354906,3068365960,577972748240730150,7951010552386333449820,65877305173353378980,62825559686560,4051009722760]:=by
 apply Iq 1048575 2640 19155 19156 1320 1 2640 2 2638 2 (-2) (by decide) _ _ ulY
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nSg:oN 1048575 2639 19151 2640 = ![3486120,6133247120,0,6431166532230440,12730494150550155980,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulS:oN 1048575 2639 19151 19152 = ![47069544,480996447440,0,504360789310340264,6476261247141276541580,0,0,0]:=by
 apply Iq 1048575 2639 19151 2640 8256 0 2639 0 2640 0 0 (by decide) _ _ nSg
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulT:oN 1048575 2639 19151 21790 = ![50551704,550748174760,3064881160,577500700658629104,7942751714563724583000,65788025191368466580,62740415570800,4044876475640]:=by
 apply Iq 1048575 2639 19151 19152 1319 1 2638 2 2638 2 (-2) (by decide) _ _ ulS
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2639 19151 21791 = ![50551704,550748174760,3064881160,577500700658629104,7942751714563724583000,65788025191368466580,62740415570800,4044876475640]:=by
 rw[show (21791:ℕ)=21790+1 by decide,Xp,ulT]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,709,10871106162,190,178,427668,7293019282,(if q=1 then 18162028292 else 32678657076),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 6686 29715 32273786431 227632528 q (813835668*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
end ProximityPrize.SubmissionBinaryLower.ecJ
namespace ProximityPrize.SubmissionBinaryLower.ecJ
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def tT:sN.qZ:=
 ⟨6686,2640,912,1572,1,19155,29715,32277323431,227639277,813724788,813835668,5936200000000000000,true,177700405784,3,
  ⟨true,708,10988005594,188,178,427668,7274890194,18260798636,0,0⟩,⟨true,708,10988005594,188,178,427668,7274890194,32885262315,0,0⟩,
  50581418,551198354906,3068365960,577972748240730150,7951010552386333449820,65877305173353378980,62825559686560,4051009722760,
  50551704,550748174760,3064881160,577500700658629104,7942751714563724583000,65788025191368466580,62740415570800,4044876475640,
  97813284361,528176901918730,97782742639,527974566760830,97750930725,527738613568460,97845112288,528413015123092,97750930725,527738613568460,129034165681,774183097144218,128919756274,773278238565840,154367796091,993384177724238,154197595240,991926043525300⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 22853692125 2640 22848449250 2639 23567906859 (-1824) 1320 (-1822)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-12461755279913894813762) 41134623670057176 103535072583396772 51763258793228360 (-47732957427729044) 5145532486362 (-2835598324997240)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-12461864307171064601226) 41134621799644128 103535303311257730 51763491875170954 (-47731020820337648) 5378095575588 (-2835711725600160)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-12462194282144407767586) 41134508399041208 103535538493440130 51763727057353354 (-47731191017969648) 5613019882788 (-2835484795456720)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-24923510544514205934654) 82269247289562648 207070145039556446 103526517522843450 (-95465914796797744) 10291064966444 (-5671196646509680)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-24923728599028545509582) 82269243548736552 207070606495278362 103526983686728638 (-95462041582014952) 10756191144896 (-5671423447715520)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-24924388548975231842302) 82269016747530712 207071076859643162 103527454051093438 (-95462381977278952) 11226039759296 (-5670969587428640)=true:=by decide+kernel
lemma abt(q:ℕ)(n:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (e:0<=n₀)(f:0<=n₁)(l:0<=n₃)(j:0<=E)(m:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(h:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(d:t<=434716)(k:tau<=t)
  (c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<297478*1000000)
  (g:303551*1000000<=1000000*t+2521551*n₀+1260696*n₁-1162101*n₃-67279*tau+146*E):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 ·apply sN.agm Xj;linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acz];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acC];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acA];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acD];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acB];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acE];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5936200000000000000*q+2097152*(42*q)):=aCF.Tr adI rfl rfl n f b g m n3 d l S P Az a j h

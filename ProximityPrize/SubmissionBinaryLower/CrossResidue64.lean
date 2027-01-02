import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ecT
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
private lemma nV3:oN 1048575 2758 15305 2759 = ![3807420,7000576240,0,7340625730569880,15185919480116439250,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulX:oN 1048575 2758 15305 15305 = ![38415561,319564004818,0,335086775135770258,3451225446020549987515,0,0,0]:=by
 apply Iq 1048575 2758 15305 2759 6273 0 2758 0 2759 0 0 (by decide) _ _ nV3
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulY:oN 1048575 2758 15305 15306 = ![38418319,319606216008,0,335131036730522605,3451902869728234658350,0,0,0]:=by
 rw[show (15306:ℕ)=15305+1 by decide,Xp,ulX]
 decide+kernel
lemma Vi:oN 1048575 2758 15305 18064 = ![42221601,381313832118,3498385100,399836093300097558,4503416906673114083925,61203146147534769910,58367931128920,4825147173420]:=by
 apply Iq 1048575 2758 15305 15306 1379 1 2758 2 2756 2 (-2) (by decide) _ _ ulY
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nS1:oN 1048575 2757 15301 2758 = ![3804661,6992966918,0,7332646789558391,15163913560806752588,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulS:oN 1048575 2757 15301 15302 = ![38394741,319324097414,0,334835214275622263,3447948443698766589260,0,0,0]:=by
 apply Iq 1048575 2757 15301 2758 6272 0 2757 0 2758 0 0 (by decide) _ _ nS1
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulT:oN 1048575 2757 15301 18058 = ![42195265,380970496956,3494581818,399476080690011801,4498138460144151640223,61120119438810730025,58288750603720,4818154206502]:=by
 apply Iq 1048575 2757 15301 15302 1378 1 2756 2 2756 2 (-2) (by decide) _ _ ulS
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2757 15301 18059 = ![42195265,380970496956,3494581818,399476080690011801,4498138460144151640223,61120119438810730025,58288750603720,4818154206502]:=by
 rw[show (18059:ℕ)=18058+1 by decide,Xp,ulT]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,739,10725035057,168,169,427677,7598319950,(if q=1 then 18321257855 else 32844458009),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 5135 26337 28153248853 237188000 q (781148059*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
end ProximityPrize.SubmissionBinaryLower.ecT
namespace ProximityPrize.SubmissionBinaryLower.ecT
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
 ⟨5135,2758,1215,1132,0,15305,26337,28155795853,237188000,781032223,781148059,5936200000000000000,true,183910899735,3,
  ⟨true,737,10920950816,165,169,427677,7579207439,18498061103,0,0⟩,⟨true,737,10920950816,165,169,427677,7579207439,33207620765,0,0⟩,
  42221601,381313832118,3498385100,399836093300097558,4503416906673114083925,61203146147534769910,58367931128920,4825147173420,
  42195265,380970496956,3494581818,399476080690011801,4498138460144151640223,61120119438810730025,58288750603720,4818154206502,
  56710462784,251430740848846,56694449851,251336966784800,56669932229,251191570541547,56710462784,251430740848846,56645420122,251046230926314,90584018834,473305267147951,90494970202,472686433665159,88010845198,455081125692482,87892780864,454264013529487⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 18940410225 2758 18935167350 2757 20258923029 (-2430) (-166) (-2430)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-9582283546793686864718) 32955480483746079 76587058689321650 38289244051281720 (-36254156478427502) 44085361320 (-2970424091343058)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-9582908247334532938746) 32955478922521274 76587397309920314 38289584486184412 (-36252591921365280) 386334159930 (-2970553390870324)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-9583365024812236363239) 32955349622994008 76587739263004934 38289926439269032 (-36252568561607236) 728287244550 (-2970294651094358)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-19164567081319132735896) 65910960925296893 153174117280583842 76578488053539226 (-72508312910436364) 88170722640 (-5940848178882834)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-19165816482400824883952) 65910957802847283 153174794521781170 76579168923344610 (-72505183796311920) 772668319860 (-5941106777937366)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-19166730037356231732938) 65910699203792751 153175478427950410 76579852829513850 (-72505137076795832) 1456574489100 (-5940589298385434)=true:=by decide+kernel
lemma abt(q:ℕ)(n:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (e:0<=n₀)(f:0<=n₁)(l:0<=n₃)(j:0<=E)(m:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(h:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(d:t<=434716)(k:tau<=t)
  (c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<297478*1000000)
  (g:290883*1000000<=1000000*t+2325379*n₀+1162566*n₁-1100485*n₃-89951*tau+135*E):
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

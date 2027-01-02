import ProximityPrize.SubmissionBinaryLower.TailPayer47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.hCO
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
private lemma mGy:oN 1048575 2576 16679 2577 = ![3321753,5704557152,0,5981653163379824,11558049324940664924,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma mGm:oN 1048575 2576 16679 16679 = ![39655556,355508249060,0,372777012616954348,4174259983413442345196,0,0,0]:=by
 apply Iq 1048575 2576 16679 2577 7051 0 2576 0 2577 0 0 (by decide) _ _ mGy
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma mGn:oN 1048575 2576 16679 16680 = ![39658132,355551214164,0,372822064747564548,4175011407899889870996,0,0,0]:=by
 rw[show (16680:ℕ)=16679+1 by decide,Xp,mGm]
 decide+kernel
lemma Vi:oN 1048575 2576 16679 19256 = ![42976020,413740886460,2850618344,433838294677422660,5246406776695302299400,53705669795308978356,51217772026176,3672308666600]:=by
 apply Iq 1048575 2576 16679 16680 1288 1 2576 2 2574 2 (-2) (by decide) _ _ mGn
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma lp1:oN 1048575 2575 16675 2576 = ![3319176,5697918800,0,5974692356750600,11540118287063783900,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma lqb:oN 1048575 2575 16675 16676 = ![39633726,355243623350,0,372499532759360600,4170391035605795150150,0,0,0]:=by
 apply Iq 1048575 2575 16675 2576 7050 0 2575 0 2576 0 0 (by decide) _ _ lp1
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma lqh:oN 1048575 2575 16675 19250 = ![42949038,413373751406,2847300456,433453326094395200,5240425264995345274850,53629725527848169700,51145345851600,3666610747800]:=by
 apply Iq 1048575 2575 16675 16676 1287 1 2574 2 2574 2 (-2) (by decide) _ _ lqb
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2575 16675 19251 = ![42949038,413373751406,2847300456,433453326094395200,5240425264995345274850,53629725527848169700,51145345851600,3666610747800]:=by
 rw[show (19251:ℕ)=19250+1 by decide,Xp,lqh]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,691,11082058641,166,179,427667,7098124193,(if q=1 then 18178085682 else 32808212668),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 5599 26983 28744286697 221536000 q (836193275*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
end
section
private def tT:sN.qZ:=
 ⟨5599,2576,1159,1453,0,16679,26983,28747555947,221536000,836085083,836193275,5936200000000000000,true,187893720059,3,
  ⟨true,689,10822587284,170,180,427666,7080286780,17900776912,0,0⟩,⟨true,689,10822587284,170,180,427666,7080286780,32262513842,0,0⟩,
  42976020,413740886460,2850618344,433838294677422660,5246406776695302299400,53705669795308978356,51217772026176,3672308666600,
  42949038,413373751406,2847300456,433453326094395200,5240425264995345274850,53629725527848169700,51145345851600,3666610747800,
  65049504576,303340059931524,65029256600,303220185244900,65003732751,303058733094798,65049504576,303340059931524,64978214053,302897338615292,98105588125,531999235857762,98011020246,531320246144520,107591458582,604243988258408,107457560875,603239152201700⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 20190311625 2576 20185068750 2575 21394160693 (-2318) 588 (-2318)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-10630423732183801753078) 35908636455452596 85351219377570074 42671323666772136 (-39132393684867972) 41189116864 (-2773978477510296)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-10630878378374836800296) 35908634866338190 85351500458210738 42671606636177626 (-39130634332279822) 326046906006 (-2774083827627168)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-10631247164636439621344) 35908529516221318 85351785020192946 42671891198159834 (-39130706516251150) 610608888214 (-2773873004631568)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-21260847451653636747434) 71817272867956154 170702438653055054 85342647282506876 (-78264787322931268) 82378233728 (-5547956951702704)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-21261756744035706841870) 71817269689727342 170703000814336382 85343213221317856 (-78261268617754968) 652093812012 (-5548167651936448)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-21262494316558912483966) 71817058989493598 170703569938300798 85343782345282272 (-78261412985697624) 1221217776428 (-5547746005945248)=true:=by decide+kernel
lemma abt(q:ℕ)(n:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (e:0<=n₀)(f:0<=n₁)(l:0<=n₃)(j:0<=E)(m:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(h:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(d:t<=434716)(k:tau<=t)
  (c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<297478*1000000)
  (g:296128*1000000<=1000000*t+2377302*n₀+1188543*n₁-1089606*n₃-77161*tau):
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

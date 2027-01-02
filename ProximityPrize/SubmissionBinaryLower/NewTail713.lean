import ProximityPrize.SubmissionBinaryLower.ThinTotal69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.hCJ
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
private lemma cpy:oN 1048575 1938 14143 1939 = ![1880830,2430032360,0,2548069966870820,3704256714338454575,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma cpw:oN 1048575 1938 14143 14143 = ![25538284,192647794298,0,202005636772849082,1915329352400437226573,0,0,0]:=by
 apply Iq 1048575 1938 14143 1939 6102 0 1938 0 1939 0 0 (by decide) _ _ cpy
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma cpx:oN 1048575 1938 14143 14144 = ![25540222,192675203432,0,202034377303656179,1915735829727641999444,0,0,0]:=by
 rw[show (14144:ℕ)=14143+1 by decide,Xp,cpw]
 decide+kernel
lemma Vi:oN 1048575 1938 14143 16082 = ![27418144,220448730528,1214076250,231157001052068832,2346855745311124899488,19238647909682748665,18347423574080,1176743170330]:=by
 apply Iq 1048575 1938 14143 14144 969 1 1938 2 1936 2 (-2) (by decide) _ _ cpx
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma cpl:oN 1048575 1937 14139 1938 = ![1878891,2426274578,0,2544129652489061,3696620385066605633,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma cpj:oN 1048575 1937 14139 14140 = ![25520266,192467470566,0,201816553844843292,1913124437754512909808,0,0,0]:=by
 apply Iq 1048575 1937 14139 1938 6101 0 1937 0 1938 0 0 (by decide) _ _ cpl
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma cpk:oN 1048575 1937 14139 16076 = ![27396250,220204206670,1212198328,230900599482574420,2343546928909230949940,19203169882837621340,18313589055344,1174316895752]:=by
 apply Iq 1048575 1937 14139 14140 968 1 1936 2 1936 2 (-2) (by decide) _ _ cpj
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 1937 14139 16077 = ![27396250,220204206670,1212198328,230900599482574420,2343546928909230949940,19203169882837621340,18313589055344,1174316895752]:=by
 rw[show (16077:ℕ)=16076+1 by decide,Xp,cpk]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,1295,10715248348,140,102,427744,13311275732,(if q=1 then 24024426928 else 41394309273),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 4814 21895 23439616379 420269984 q (446173070*q)
   (5939999900000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma u0W:rankKerD 4819 1938=37185425390/\tH 4819 1938=145221857045565:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0V:rankKerD 4819 1937=37169660079/\tH 4819 1937=145146029459047:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0U:rankKerD 4818 1937=37152863407/\tH 4818 1937=145056058056844:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0Y:rankKerD 5248 1938=44752096073/\tH 5248 1938=187388045742340:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0X:rankKerD 5246 1937=44695928773/\tH 5246 1937=187077096699228:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0a:rankKerD 5642 1938=52330021198/\tH 5642 1938=232697031069412:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0Z:rankKerD 5640 1937=52267272916/\tH 5640 1937=232329461917460:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0c:rankKerD 6048 1938=60768370873/\tH 6048 1938=286495708734340:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0b:rankKerD 6045 1937=60676965076/\tH 6045 1937=285921984513425:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
private def tT:sN.qZ:=
 ⟨4814,1938,833,1277,428,14143,21895,23442505379,423158983,444020599,444101995,5939999900000000000,true,89251670046,2,
  ⟨true,1301,11113476430,135,101,427745,13373327796,24484707074,0,0⟩,⟨true,1301,11113476430,135,101,427745,13373327796,42283843538,0,0⟩,
  27418144,220448730528,1214076250,231157001052068832,2346855745311124899488,19238647909682748665,18347423574080,1176743170330,
  27396250,220204206670,1212198328,230900599482574420,2343546928909230949940,19203169882837621340,18313589055344,1174316895752,
  37101442300,144772141355620,37085715469,144696545765532,37068938172,144606760983329,44641348598,186748096205412,44585279116,186437964986260,52430055068,233314653968937,52367221276,232946328832225,61699514330,292637253388277,61607169972,292054294448404⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 16862134575 1938 16856891700 1937 17708836619 (-1666) 888 (-810)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-3654001435207938778360) 12164279021562080 29794079506927258 14895328283628234 (-13416523822965834) 491227413928968 (-833808279666104)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-3654134120865343619638) 12164278007900830 29794192956255996 14895442974476950 (-13415636070437818) 490329709083528 (-833853131004240)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-3654287048855475848021) 12164233156562694 29794308715123920 14895558733344874 (-13415697771443050) 490385990405868 (-833763358844854)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-7308002862187144922230) 24328558015727910 59588158946753078 29790656533709624 (-26833047615715328) 982454826751128 (-1667616557454286)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-7308268233501954604786) 24328555988405410 59588385845410554 29790885915407056 (-26831272110659296) 980659417060248 (-1667706260130558)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-7308574089482219061552) 24328466285729138 59588617363146402 29791117433142904 (-26831395512669760) 980771979704928 (-1667526715811786)=true:=by decide+kernel
lemma abt(q:ℕ)(n:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (e:0<=n₀)(f:0<=n₁)(l:0<=n₃)(j:0<=E)(m:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(h:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(d:t<=434716)(k:tau<=t)
  (c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<297478*1000000)
  (g:300476489651<=1000000*t+2449384*n₀+1224559*n₁-1102810*n₃-68473*tau+40456*E):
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
 PC c e q S P Az (5939999900000000000*q+2097152*(42*q)):=ass.Tr adI rfl rfl n f b g m n3 d l S P Az a j h

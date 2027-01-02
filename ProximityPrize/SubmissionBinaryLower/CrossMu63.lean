import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ecG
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
private lemma nV0:oN 1048575 2632 15373 2633 = ![3467661,6084589168,0,6380145044541016,12596001354185100838,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulX:oN 1048575 2632 15373 15373 = ![37005711,308010887478,0,322972469167258386,3338376548471848388218,0,0,0]:=by
 apply Iq 1048575 2632 15373 2633 6370 0 2632 0 2633 0 0 (by decide) _ _ nV0
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulY:oN 1048575 2632 15373 15374 = ![37008343,308051349214,0,323014896328622190,3339028781223494147110,0,0,0]:=by
 rw[show (15374:ℕ)=15373+1 by decide,Xp,ulX]
 decide+kernel
lemma Vi:oN 1048575 2632 15373 18006 = ![40472055,364339555202,3040561412,382037295844828862,4299589735369990844608,53209606383851528842,50744689111928,4002138525252]:=by
 apply Iq 1048575 2632 15373 15374 1316 1 2632 2 2630 2 (-2) (by decide) _ _ ulY
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nSf:oN 1048575 2631 15369 2632 = ![3465028,6077659112,0,6372878364535844,12576875452411488134,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulS:oN 1048575 2631 15369 15370 = ![36985075,307774845320,0,322724961305346035,3335157365741906563610,0,0,0]:=by
 apply Iq 1048575 2631 15369 2632 6369 0 2631 0 2632 0 0 (by decide) _ _ nSf
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulT:oN 1048575 2631 15369 18000 = ![40446155,364005281540,3037097700,381686784893998215,4294476293339670450400,53134660863768532370,50673215417440,3996060866140]:=by
 apply Iq 1048575 2631 15369 15370 1315 1 2630 2 2630 2 (-2) (by decide) _ _ ulS
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2631 15369 18001 = ![40446155,364005281540,3037097700,381686784893998215,4294476293339670450400,53134660863768532370,50673215417440,3996060866140]:=by
 rw[show (18001:ℕ)=18000+1 by decide,Xp,ulT]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,705,11147774171,159,175,427671,7252014116,(if q=1 then 18397691135 else 33170476612),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 5173 25901 27695236361 226352000 q (818452347*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
end ProximityPrize.SubmissionBinaryLower.ecG
namespace ProximityPrize.SubmissionBinaryLower.ecG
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
 ⟨5173,2632,1154,1198,0,15373,25901,27697931861,226352000,818341803,818452347,5936200000000000000,true,169764700545,3,
  ⟨true,704,10743417366,165,176,427670,7233789848,17975110062,0,0⟩,⟨true,704,10743417366,165,176,427670,7233789848,32334426605,0,0⟩,
  40472055,364339555202,3040561412,382037295844828862,4299589735369990844608,53209606383851528842,50744689111928,4002138525252,
  40446155,364005281540,3037097700,381686784893998215,4294476293339670450400,53134660863768532370,50673215417440,3996060866140,
  55573370727,244959038762634,55556758565,244863703708442,55532995462,244722889965218,55573370727,244959038762634,55509237622,244582130662466,86513673820,446518774620506,86427158885,445925632848410,87832137758,455857132878658,87714659080,455041104516182⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 18879592875 2632 18874350000 2631 20115278481 (-2308) 88 (-2308)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-9678750375172153447540) 33098415240051305 77776224339138242 38883825048940096 (-36526199235531720) 39515637280 (-2834444038410460)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-9679256729184239097080) 33098413743543570 77776516887488902 38884119355760378 (-36524700739286110) 335580537722 (-2834556411025360)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-9679650820953840307124) 33098301370928670 77776812674638854 38884415142910330 (-36524712017132382) 631367687674 (-2834331537638216)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-19357500738517509383228) 66196830439656455 155552448583234598 77767650050364512 (-73052398426428694) 79031274560 (-5668888073357208)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-19358513446541680682308) 66196827446640985 155553033679935918 77768238664005076 (-73049401433937474) 671161075444 (-5669112818587008)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-19359301630080883102396) 66196602701411185 155553625254235822 77768830238304980 (-73049423989630018) 1262735375348 (-5668663071812720)=true:=by decide+kernel
lemma abt(q:ℕ)(n:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (e:0<=n₀)(f:0<=n₁)(l:0<=n₃)(j:0<=E)(m:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(h:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(d:t<=434716)(k:tau<=t)
  (c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<297478*1000000)
  (g:292512*1000000<=1000000*t+2350477*n₀+1175133*n₁-1103560*n₃-85519*tau+146*E):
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

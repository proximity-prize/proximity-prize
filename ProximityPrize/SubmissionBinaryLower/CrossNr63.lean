import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ecI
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
private lemma nV2:oN 1048575 2724 15459 2725 = ![3714175,6744941800,0,7072573975464100,14451036775367022325,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulX:oN 1048575 2724 15459 15459 = ![38407958,322163473128,0,337812513218461108,3512959330237182778003,0,0,0]:=by
 apply Iq 1048575 2724 15459 2725 6367 0 2724 0 2725 0 0 (by decide) _ _ nV2
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulY:oN 1048575 2724 15459 15460 = ![38410682,322205583444,0,337856669039352082,3513641935072336345069,0,0,0]:=by
 rw[show (15460:ℕ)=15459+1 by decide,Xp,ulX]
 decide+kernel
lemma Vi:oN 1048575 2724 15459 18184 = ![42120770,382930448330,3370614494,401531237499669270,4557439133460641076080,59452044560261321719,56697948593096,4591619130350]:=by
 apply Iq 1048575 2724 15459 15460 1362 1 2724 2 2722 2 (-2) (by decide) _ _ ulY
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nSi:oN 1048575 2723 15455 2724 = ![3711450,6737518900,0,7064790511808050,14429834620367942125,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulS:oN 1048575 2723 15455 15456 = ![38387052,321921406462,0,337558688209967386,3509628317966515192063,0,0,0]:=by
 apply Iq 1048575 2723 15455 2724 6366 0 2723 0 2724 0 0 (by decide) _ _ nSi
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulT:oN 1048575 2723 15455 18178 = ![42094416,382585621488,3366904406,401169660750753888,4552106616320600882160,59370717736230301687,56620389206180,4584881611450]:=by
 apply Iq 1048575 2723 15455 15456 1361 1 2722 2 2722 2 (-2) (by decide) _ _ ulS
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2723 15455 18179 = ![42094416,382585621488,3366904406,401169660750753888,4552106616320600882160,59370717736230301687,56620389206180,4584881611450]:=by
 rw[show (18179:ℕ)=18178+1 by decide,Xp,ulT]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,734,10781458432,168,170,427676,7542747496,(if q=1 then 18322108776 else 32873946361),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 5232 26355 28301446267 235449056 q (786903265*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
end ProximityPrize.SubmissionBinaryLower.ecI
namespace ProximityPrize.SubmissionBinaryLower.ecI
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
 ⟨5232,2724,1252,1229,2,15459,26355,28304211517,235462555,786788857,786903265,5936200000000000000,true,186884441822,3,
  ⟨true,732,10978603431,165,170,427676,7524205266,18500711545,0,0⟩,⟨true,732,10978603431,165,170,427676,7524205266,33240423019,0,0⟩,
  42120770,382930448330,3370614494,401531237499669270,4557439133460641076080,59452044560261321719,56697948593096,4591619130350,
  42094416,382585621488,3366904406,401169660750753888,4552106616320600882160,59370717736230301687,56620389206180,4584881611450,
  58544691122,262446832015213,58527855308,262347972817897,58503065330,262198892388547,58594302905,262745273419635,58527855308,262347972817897,93865509780,497452571433385,93774200933,496809579574147,93139631459,492202124460935,93017334833,491337092598155⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 19066239225 2724 19060996350 2723 20700537951 (-2504) (-46) (-2500)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-9659117163577526086588) 33119034696723360 78008790051286414 39000131499114646 (-36974423916995040) 7167920768334 (-2918995175734618)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-9659703159271479424428) 33119033139229968 78009130414583080 39000473696869684 (-36972807456425688) 7507174981416 (-2919119751197640)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-9660188830359494837162) 33118908563766946 78009474146816104 39000817429102708 (-36972801141855912) 7850358121416 (-2918870462998340)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-19318234314878941246546) 66238069351352304 156017580003423810 78000262948660230 (-73948847786995606) 14335841527612 (-5837990347759148)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-19319406306266847922226) 66238066236365520 156018260730017142 78000947344170306 (-73945614865856902) 15014349953776 (-5838239498685192)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-19320377648442878747694) 66237817085439476 156018948194483190 78001634808636354 (-73945602236717350) 15700716233776 (-5837740922286592)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:291765*1000000<=1000000*t+2355789*n₀+1177788*n₁-1116839*n₃-87874*tau+139*E):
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

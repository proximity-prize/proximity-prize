import ProximityPrize.SubmissionBinaryLower.CrossPlan434
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ecR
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
private def tT:sN.qZ:=
 ⟨4800,3000,1356,1168,2,14235,26235,28294006951,259198555,714870596,714996596,5936200000000000000,true,196231272994,3,
  ⟨true,806,11177871942,162,156,427690,8280820452,19456595242,0,0⟩,⟨true,806,11177871942,162,156,427690,8280820452,34773882801,0,0⟩,
  42715118,368086848806,4502249500,385966603424751450,4116016681594485869500,74285259066844274750,70844020882000,6754499249500,
  42688884,367754061660,4497749500,385617651203823384,4111113265293180432660,74189787902600249750,70752972385000,6745499250500,
  52038721900,224615211223650,52025578600,224536973325850,52001281900,224398780662550,52087346503,224891861537852,52025578600,224536973325850,90515192746,470057900658670,90426403065,469443318601880,84521834996,428595255236338,84405724905,427808342663030⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,k29,k28,k3h,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 18072190125 3000 18066947250 2999 19861117823 (-2712) (-376) (-2708)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-8740246093302583286294) 30516660022837668 69466906663670388 34729190423704188 (-33938995275131508) 4704969926678 (-3216849126750500)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-8741149016231927499314) 30516658443348960 69467354931232702 34729640489222302 (-33937253452773876) 5151894726432 (-3217015543482000)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-8741795961060924173814) 30516492026617460 69467806479232702 34730092037222302 (-33937190848773876) 5602776726432 (-3216682543519000)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-17480492174379330575550) 61033320002986452 138933813230165974 69458380798826974 (-67877990502786860) 9409939846844 (-6433698249001000)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-17482298020238019001590) 61033316844009036 138934709765290602 69459280929863202 (-67874506858071596) 10303789446352 (-6434031082464000)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-17483591909896012350590) 61032984010546036 138935612861290602 69460184025863202 (-67874381650071596) 11205553446352 (-6433365082538000)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:286466*1000000<=1000000*t+2276421*n₀+1138094*n₁-1113172*n₃-105408*tau+125*E):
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

import ProximityPrize.SubmissionBinaryLower.CrossPlan432
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ecP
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
 ⟨5600,3600,1585,1368,2,16487,30887,33473641751,310798555,602493344,602644544,5936200000000000000,true,314562617115,3,
  ⟨true,956,10930099430,196,139,427707,9827416755,20755419033,0,0⟩,⟨true,956,10930099430,196,139,427707,9827416755,36598242110,0,0⟩,
  59365044,596217976092,7779239400,625179157438428900,7756291686018979542600,149171196874342859700,142260894907200,14004574919400,
  59334158,595759444878,7772759400,624698353155963008,7748411291605411139778,149010262868732489700,142107416110800,13989022920600,
  84409762200,428567734765100,84392078400,428442867754300,84358242200,428217140950500,84477471403,429019555765502,84392078400,428442867754300,147103158105,897372841865780,146980428464,896374674782532,137451068196,819114363364388,137290083105,817832856094380⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,k3q,k3p,k3o,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 21062726025 3600 21057483150 3599 23183887039 (-3170) (-434) (-3166)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-10227417609865262276660) 35747839270062842 81534846488960284 40763127640751884 (-40226804910264084) 4130210030422 (-3904042260600600)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-10228921666610588852746) 35747837074698996 81535601949161200 40763885604831600 (-40223957386928682) 4883739500890 (-3904329852698400)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-10230033486004284542146) 35747549482601196 81536361988361200 40764645644031600 (-40223853331088682) 5642819660890 (-3903754428742800)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-20454835202756317620258) 71495678480791526 163069692842590166 81526255213845766 (-80453609753760084) 8260420054124 (-7808084514721200)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-20457843316246970772430) 71495674090063834 163071203762991998 81527771142005198 (-80447914707089280) 9767478995060 (-7808659698916800)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-20460066955034362151230) 71495098905868234 163072723841391998 81529291220405198 (-80447706595409280) 11285639315060 (-7807508851005600)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:286181*1000000<=1000000*t+2280921*n₀+1140374*n₁-1126357*n₃-109203*tau+126*E):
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

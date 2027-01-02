import ProximityPrize.SubmissionBinaryLower.GroupOfCrossPlan430
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ecS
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
 ⟨5200,3400,1550,1244,2,15505,29105,31341931759,293598555,637750880,637893680,5936200000000000000,true,275655601425,3,
  ⟨true,903,10961114454,183,144,427702,9284525602,20243542904,0,0⟩,⟨true,903,10961114454,183,144,427702,9284525602,35845931363,0,0⟩,
  52728153,498399682256,6553556100,522609357196905200,6100909496638342925700,118232655486408373050,112755570366600,11142683036100,
  52699049,497992836350,6547776100,522182748826840299,6094328290623164297750,118097482301282138050,112626659030000,11129581703900,
  68453028700,324353179903550,68437885200,324252878672550,68408308700,324069063289050,68512216103,324721131021352,68437885200,324252878672550,122482425725,702812567649700,122373805074,701981581694202,110521529090,612223975980730,110382045839,611192405929890⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,k3n,k3m,k3l,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 19823310375 3400 19818067500 3399 21855949599 (-3100) (-612) (-3096)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-9580805893066854336736) 33608366671280574 75440421185202156 37715911247941156 (-36974042980477872) 4403240121126 (-3686103919723900)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-9582199957600177175100) 33608364721415761 75441080173252532 37716572424652532 (-36971636596660038) 5060505373062 (-3686346187439600)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-9583142841997377686200) 33608122453700061 75441743139252532 37717235390652532 (-36971505714340038) 5722615933062 (-3685861438148200)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-19161611771111640226844) 67216733289862099 150880842252111910 75431822436742910 (-73948085902979396) 8806480235460 (-7372207833667800)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-19164399900178285903572) 67216729390132473 150882160228212662 75433144790165662 (-73943273135343728) 10121010739332 (-7372692369099200)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-19166285668972686925772) 67216244854701073 150883486160212662 75434470722165662 (-73943011370703728) 11445231859332 (-7371722870516400)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:285150*1000000<=1000000*t+2244772*n₀+1122289*n₁-1101832*n₃-109671*tau+128*E):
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

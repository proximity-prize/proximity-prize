import ProximityPrize.SubmissionBinaryLower.CrossPlan433
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ecQ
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
 ⟨4400,2800,1236,1076,2,12959,24159,26168689215,241998555,765593004,765710604,5936200000000000000,true,150339423974,3,
  ⟨true,752,10735805047,156,165,427681,7732524690,18466232585,0,0⟩,⟨true,752,10735805047,156,165,427681,7732524690,33067301313,0,0⟩,
  36294480,285973279920,3660626200,299864381188914000,2920262478443076708000,55117127417804713100,52563846272000,5125791346200,
  36270322,285692257194,3656706200,299569707835948872,2916474338380870217094,55040850479116763100,52491102834800,5118474013800,
  40634508400,161615010952100,40623545400,161554554554100,40602828400,161446178631100,40675971203,161831988103702,40623545400,161554554554100,70529910466,336820441379240,70454733405,336341840604210,66177821426,309154217528200,66079035799,308537656081452⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,k3f,k3e,k3d,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 16524493425 2800 16519250550 2799 18176664543 (-2472) (-320) (-2468)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-7951106155663674814464) 27768018938688806 63434193820730804 31712830210576804 (-31236279446737512) 4178791906294 (-3001070119693800)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-7951811672114049157074) 27768017596686892 63434549555633366 31713187478537366 (-31234919430005548) 4533356588840 (-3001205417823200)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-7952335119717638533274) 27767882298557492 63434908094513366 31713546017417366 (-31234873017205548) 4891315308840 (-3000934676524400)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-15902212300942156757402) 55536037841107290 126868387558604806 63425660379730806 (-62472558852674588) 8357583807180 (-6002140235467600)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-15903623333842905442622) 55536035157103462 126869099028409930 63426374915651930 (-62469838819210660) 9066713172272 (-6002410831726400)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-15904670229050084195022) 55535764560844662 126869816106169930 63427091993411930 (-62469745993610660) 9782630612272 (-6001869349128800)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:286390*1000000<=1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau+117*E):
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

import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ecO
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
 ⟨3386,2664,1078,443,0,10097,20753,22418514429,229104000,808563840,808675728,5936200000000000000,true,96661885705,3,
  ⟨true,712,10952448360,131,170,427676,7321423178,18271774386,0,0⟩,⟨true,712,10952448360,131,170,427676,7321423178,32883928519,0,0⟩,
  26906121,171667777248,3152795604,180006503695593696,1404917936955789150708,37784438273476453314,36034088713128,4200311499540,
  26885369,171468160878,3149247156,179797191001500107,1402732934324204575638,37727052173533691562,35979361002288,4194009456780,
  21688970139,71067124613480,21682974945,71038087803532,21668484839,70977028259946,21688970139,71067124613480,21654000060,70916004780150,40412977980,160127372868150,40360931303,159852692474312,28633992775,101830198482290,28575447125,101555487146292⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 13380865575 2664 13375622700 2663 14519782723 (-2156) (-1270) (-2156)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-6101617725923193543876) 21738365622754606 46855872367211980 23423643103485920 (-23258085355709110) 28206741024 (-2869107762993708)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-6102284031920668352252) 21738364627995953 46856153485744492 23423925294286276 (-23257432923951360) 311469415026 (-2869224285138480)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-6102677996706307634408) 21738248105851181 46856436552538348 23424208361080132 (-23257266182379840) 594536208882 (-2868991109556360)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-12203235444300325134308) 43476731218623843 93711744676474190 46847286178002282 (-46516170682653350) 56413482048 (-5738215522438968)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-12204568056295274751060) 43476729229106537 93712306913539214 46847850559602994 (-46514865819137850) 622938830052 (-5738448566728512)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-12205355985866553315372) 43476496184816993 93712873047126926 46848416693190706 (-46514532335994810) 1189072417764 (-5737982215564272)=true:=by decide+kernel
lemma abt(q:ℕ)(n:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (e:0<=n₀)(f:0<=n₁)(l:0<=n₃)(j:0<=E)(m:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(h:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(d:t<=434716)(k:tau<=t)
  (c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<297478*1000000)
  (g:280852*1000000<=1000000*t+2157363*n₀+1078506*n₁-1072975*n₃-131578*tau+63*E):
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
